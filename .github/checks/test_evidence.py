"""Pure data tests for the collector. Never starts a checker or builds a module."""

import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import evidence as ev
from plan import OVERVIEWS


class Collector(unittest.TestCase):
    def setUp(self):
        self.groups = {"first": {"A"}, "second": {"B"} | OVERVIEWS}
        self.needs = {"first": set(), "second": {"first"}}
        self.order = ["A", "B", *sorted(OVERVIEWS)]
        self.identity = dict(commit="abc", run="1", attempt="2")
        self.prints = {m: ([ev.digest([m, i]) for i in range(3)], ev.digest(m)) for m in self.order}
        self.records = {}
        for job, names in self.groups.items():
            built = [m for m in self.order if m in names]
            rows = [[m, *self.prints[m][0], self.prints[m][1], "1.0", "23"]
                    for m in built if m not in OVERVIEWS]
            self.records[job] = dict(job=job, identity=self.identity.copy(), built=built,
                                     files={k: [1, v] for k, v in ev.object_parts(built, self.prints).items()},
                                     inputs={p: ev.digest(self.records[p]) for p in self.needs[job]},
                                     rows=copy.deepcopy(rows),
                                     overviews={m: self.prints[m][0][:] for m in names & OVERVIEWS})

    def collect(self):
        return ev.complete(self.records, self.groups, self.needs, self.identity, self.prints, self.order)

    def test_complete(self):
        self.assertEqual([r[0] for r in self.collect()], ["A", "B"])

    def test_missing_job(self):
        del self.records["second"]
        self.assertRaises(ValueError, self.collect)

    def test_extra_job(self):
        self.records["extra"] = self.records["second"]
        self.assertRaises(ValueError, self.collect)

    def test_duplicate_or_partial_records(self):
        rows = self.records["second"]["rows"]
        rows.append(rows[0])
        self.assertRaises(ValueError, self.collect)
        rows.clear()
        self.assertRaises(ValueError, self.collect)

    def test_equal_count_wrong_domain(self):
        self.records["second"]["rows"] = self.records["first"]["rows"]
        self.assertRaises(ValueError, self.collect)

    def test_changed_part_or_dependency(self):
        row = self.records["second"]["rows"][0]
        for i in (1, 2, 3, 4):
            saved = row[i]
            row[i] = "0" * 64
            self.assertRaises(ValueError, self.collect)
            row[i] = saved

    def test_mixed_attempt(self):
        self.records["second"]["identity"]["attempt"] = "1"
        self.assertRaises(ValueError, self.collect)

    def test_wrong_parent(self):
        self.records["second"]["inputs"] = {}
        self.assertRaises(ValueError, self.collect)

    def test_missing_build(self):
        self.records["second"]["built"].pop()
        self.assertRaises(ValueError, self.collect)

    def test_missing_overview(self):
        self.records["second"]["overviews"].popitem()
        self.assertRaises(ValueError, self.collect)

    def test_missing_private_part(self):
        del self.records["second"]["files"]["lib/lean/B.olean.private"]
        self.assertRaises(ValueError, self.collect)

    def test_foreign_object(self):
        self.records["second"]["files"].update(self.records["first"]["files"])
        self.assertRaises(ValueError, self.collect)

    def test_duplicate_key(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "record.json"
            p.write_text('{"id":0,"id":1}')
            self.assertRaises(ValueError, ev.read_record, p)

    def test_paths(self):
        paths = set()
        file = [4, "0" * 64]
        ev.checked_paths({"lib/a": file}, paths)
        for bad in ["lib/a", "lib/../a", "/lib/b", "lib//c", "other"]:
            self.assertRaises(ValueError, ev.checked_paths, {bad: file}, paths)

    def test_restore_peak(self):
        records = {"A": {"compressed": 10, "files": {"a": [80, "x"]}},
                   "B": {"compressed": 25, "files": {"b": [55, "y"]}}}
        self.assertEqual(ev.restore_peak(records), 25 + 80 + 55 + 2 * 8192)
        self.assertEqual(ev.restore_peak({}), 0)

    def test_bytes(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            path = root / "item"
            path.write_bytes(b"old")
            files = ev.inventory(root)
            ev.verify_files(root, files)
            path.write_bytes(b"new")
            self.assertRaises(ValueError, ev.verify_files, root, files)


class Transfer(unittest.TestCase):
    """Fabricated metadata only. No cache calls, archives or compiled files."""

    def setUp(self):
        self.identity = dict(commit="a" * 40, tree="b" * 40, repository="example/test",
                             run="10", attempt="1")
        self.groups, self.needs, self.kind, self.records = {}, {}, {}, {}
        for i in range(49):
            j, m = f"part-{i}", f"Test.M{i}"
            files = {"lib/lean/" + m.replace(".", "/") + suffix: [1, ev.digest([m, suffix])]
                     for suffix in [".olean", ".trace"]}
            self.groups[j] = {m}
            self.needs[j] = set()
            self.kind[m] = "plain"
            self.records[j] = dict(job=j, identity=self.identity.copy(), archive=ev.digest(j),
                                   compressed=10, inputs={}, files=files, built=[m])

    def index(self):
        return ev.index(self.records, set(self.groups), self.identity, self.groups, self.needs,
                        self.kind, list(self.kind))

    def test_four_groups(self):
        _, outputs = self.index()
        self.assertEqual(list(outputs), [f"group{i}" for i in range(4)])
        batches = [json.loads(v) for v in outputs.values()]
        self.assertEqual([len(b) for b in batches], [16] * 4)
        items = [item for batch in batches for item in batch]
        self.assertEqual(items[:49], [ev.coordinates(j, self.records[j], self.identity)
                                      for j in sorted(self.records)])
        self.assertEqual(items[49:], [{"key": "", "path": ""}] * 15)
        self.assertEqual(len({item["key"] for item in items[:49]}), 49)
        self.assertEqual(ev.index({}, set(), self.identity, {}, {}, {}, []), (0, {}))

    def test_key_binding(self):
        r = self.records["part-0"]
        entry = ev.coordinates(r["job"], r, self.identity)
        self.assertEqual(entry["path"], ".lake/ci-transfer/part-0/delta.tar.gz")
        for field in self.identity:
            other = dict(self.identity, **{field: "other"})
            self.assertRaises(ValueError, ev.coordinates, r["job"], r, other)
            changed = ev.coordinates(r["job"], dict(r, identity=other), other)
            self.assertNotEqual(entry["key"], changed["key"])
        self.assertNotEqual(entry, ev.coordinates(r["job"], dict(r, archive="0" * 64), self.identity))
        self.assertRaises(ValueError, ev.coordinates, r["job"], dict(r, archive="bad"), self.identity)

    def test_incomplete(self):
        del self.records["part-47"]
        self.assertRaises(ValueError, self.index)

    def test_parent_digest(self):
        self.needs["part-1"].add("part-0")
        self.assertRaises(ValueError, self.index)
        self.records["part-1"]["inputs"]["part-0"] = ev.digest(self.records["part-0"])
        self.index()
        self.records["part-0"]["archive"] = "9" * 64
        self.assertRaises(ValueError, self.index)

    def test_trace_and_plugins(self):
        files = self.records["part-0"]["files"]
        self.assertRaises(ValueError, ev.products, "base", self.records["part-0"],
                          self.groups["part-0"], self.kind)
        del files["lib/lean/Test/M0.trace"]
        self.assertRaises(ValueError, self.index)

    def test_shared_path(self):
        for j in ["part-0", "part-1"]:
            self.records[j]["files"]["ir/conflict"] = [1, ev.digest(j)]
        self.assertRaises(ValueError, self.index)

    def test_declared_limits(self):
        for i in range(6):
            self.records[f"part-{i}"]["compressed"] = ev.GIB
        self.assertRaises(ValueError, self.index)
        self.records["part-0"]["compressed"] = 10
        self.index()
        self.records["part-0"]["files"]["ir/large"] = [ev.EXPANDED_LIMIT, ev.digest("file")]
        self.assertRaises(ValueError, self.index)

    def test_only_evidence(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "record.json").write_text("{}")
            ev.check_artifact(root, "base")
            (root / ev.ARCHIVE).write_text("unexpected")
            self.assertRaises(ValueError, ev.check_artifact, root, "base")
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for name in ev.FINAL_FILES:
                (root / name).write_text("example")
            ev.check_artifact(root, "library")
            (root / "accepted.tsv").unlink()
            self.assertRaises(ValueError, ev.check_artifact, root, "library")


if __name__ == "__main__":
    unittest.main()
