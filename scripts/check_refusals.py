#!/usr/bin/env -S python3 -I -B
"""Compile the six files that Lean has to refuse, and compare the errors with the markers. See Tests/README.md.

  scripts/check_refusals.py            run Lean on the six files. The library and the tests have to be built
  scripts/check_refusals.py --items    only compare the marked items with the list below, without Lean

A marked item starts with a line such as

  -- W2 | ismatch | the headline of a split law is not the target

and goes on to the next marker. It has to give exactly one error, and the message has to contain the words between the
bars. Pieces of a message that are separated by ` ... ` have to occur in this order. An error outside all items is a
failure, and so is every warning. Only information may stand beside the errors, and none of it may report a panic of Lean.

For each file Lean has to end with status 1 and write nothing to the standard error, and every error has to name this
file. The last line starts with PASS or FAIL. It counts two kinds of items. In most of them Lean refuses a false step. The
items in SETTING use a name that was never declared, which tests that `autoImplicit` is off.
"""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_files  # noqa: E402

# All items. A file with an item missing, an unknown one or one twice is a failure.
ITEMS = {
    "Tests.RefusedTerms": "G1 G2 G3 G4 G5 G8",
    "Tests.Rejects.GuardProbe": "G1",
    "Tests.Rejects.WrongTerms": "W2 W11",
    "Tests.Lower.Join.RefusedRows": "R2",
    "Tests.Lower.Rejects.Runs": "U1 U2 U3 U4 U5 U6 U7 U8 U9 U10 U11",
    "Tests.Lower.Rejects.StoredSums": "K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11",
}
# These two use a name that was never declared. They test a setting and refuse no false step.
SETTING = {("Tests.Rejects.GuardProbe", "G1"), ("Tests.Lower.Rejects.StoredSums", "K10")}
MARKER = re.compile(r"-- ([A-Z]\d+) \| (\S|\S.*?\S) \| \S.*")
# A comment that begins with one or two letters and a number, or has a bar in it, is meant as a marker.
LIKE_A_MARKER = re.compile(r"\s*--\s*(?:[A-Za-z]{1,2}\d+\b|.*\|)")
BETWEEN = " ... "


def items(name, text):
    """Name, words of the message, first and last line of each marked item, and what is wrong with the markers."""
    found, bad, lines = [], [], text.split("\n")
    for number, line in enumerate(lines, 1):
        if m := MARKER.fullmatch(line):
            if found:
                found[-1][3] = number - 1
            found.append([m[1], m[2], number, len(lines)])
        if LIKE_A_MARKER.match(line) and not (m and all(piece.strip(" .") for piece in m[2].split(BETWEEN))):
            bad.append(f"{name}, line {number}: this is not the form of a marker: {line.strip()[:100]}")
    expected, there = ITEMS[name].split(), [item[0] for item in found]
    for item in sorted({*expected, *there}):
        if there.count(item) != expected.count(item):
            bad.append(f"{name}: item {item} is there {there.count(item)} times and not {expected.count(item)}")
    return found, bad


def fits(words, message):
    """All pieces of the words occur in the message, one after the other."""
    at = 0
    for piece in words.split(BETWEEN):
        if (at := message.find(piece, at)) < 0:
            return False
        at += len(piece)
    return True


def compare(name, marked, errors):
    """What is wrong with the errors of one file. Each error is a pair of line and message."""
    bad = []
    for item, words, first, last in marked:
        mine = [text for line, text in errors if first <= line <= last]
        if len(mine) != 1:
            bad.append(f"{name}, {item}: {len(mine)} errors and not one")
        elif not fits(words, mine[0]):
            bad.append(f"{name}, {item}: another error: {' '.join(mine[0].split())[:300]}")
    outside = [line for line, _ in errors if not any(first <= line <= last for _, _, first, last in marked)]
    return bad + [f"{name}: errors outside the items, in the lines {outside[:5]}"] * bool(outside)


def run(name, path):
    """The errors that Lean reports for one file, and what is wrong with its other messages and with the process itself."""
    done = subprocess.run(["lake", "env", "lean", "--json", "-DautoImplicit=false", path], cwd=ROOT, capture_output=True, text=True)
    errors, bad = [], []
    if done.returncode != 1:
        bad.append(f"{name}: Lean ended with status {done.returncode} and not 1")
    if done.stderr:
        bad.append(f"{name}: Lean wrote to the standard error: {done.stderr.strip()[-300:]}")
    for line in filter(None, done.stdout.split("\n")):
        try:
            message = json.loads(line)
            severity, file, error = message["severity"], message["fileName"], (message["pos"]["line"], message["data"])
        except (ValueError, KeyError, TypeError):
            bad.append(f"{name}: this line is no message of Lean: {line[:200]}")
            continue
        # Lean goes on after a panic and writes its text as information.
        if "PANIC at" in str(error[1]):
            bad.append(f"{name}, line {error[0]}: Lean has panicked: {' '.join(str(error[1]).split())[:300]}")
            continue
        if severity == "information":
            continue
        if severity != "error":
            bad.append(f"{name}, line {error[0]}: a {severity}, which no item allows: {' '.join(str(error[1]).split())[:300]}")
            continue
        errors.append(error)
        if file != path:
            bad.append(f"{name}: an error names the file {file}")
    return errors, bad


def main():
    if sys.argv[1:] not in ([], ["--items"]):
        print(__doc__, file=sys.stderr)
        return 2
    bad, marked, paths = [], {}, {name: name.replace(".", "/") + ".lean" for name in ITEMS}
    if set(ITEMS) != check_files.REFUSED:
        bad.append("scripts/check_files.py names other files that Lean has to refuse")
    for name, path in paths.items():
        if (ROOT / path).is_file():
            marked[name], wrong = items(name, (ROOT / path).read_text(encoding="utf-8"))
            bad += wrong
        else:
            bad.append(f"{path} is not there")
    settings = sum((name, item[0]) in SETTING for name, found in marked.items() for item in found)
    count = f"{sum(map(len, marked.values())) - settings} refusals and {settings} tests of a setting in {len(ITEMS)} files"
    if sys.argv[1:]:
        for name, found in marked.items():
            print(f"{name}: {', '.join(item[0] for item in found)}")
        good = f"PASS items: {count}, all that are expected. Lean did not run"
    else:
        for name, path in paths.items() if not bad else ():
            errors, wrong = run(name, path)
            bad += wrong + compare(name, marked[name], errors)
        good = f"PASS refusals: {count}. Each gives its own error, and Lean writes no other error and no warning"
    print("\n".join([*bad, f"FAIL refusals: {len(bad)} problems" if bad else good]))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
