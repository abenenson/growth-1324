#!/usr/bin/env -S python3 -I -B
"""Let the kernel check the compiled declarations of the library again, module by module. See docs/verification.md.

  scripts/check_replay.py             all modules of data/modules.tsv but the overviews. The library has to be built
  scripts/check_replay.py MODULE...   only these modules

Each module gets a process of its own, which runs scripts/ReplayOne.lean. Two run at a time, each with one thread. The four
overviews declare nothing, which Verify.lean checks during the build, so they are left out here.

A module passes only if its process ends with status 0 and writes the line `accepted MODULE` and nothing else. After the
first other end no further module starts, and no module gets a second try. The last line starts with PASS or FAIL.
"""

import os
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_files  # noqa: E402

AT_A_TIME = 2


def modules():
    """The modules of the list that declare something, and those that do not."""
    rows = [line.split("\t") for line in (ROOT / "data" / "modules.tsv").read_text(encoding="utf-8").splitlines()[1:]]
    return [r[0] for r in rows if r[1] != "overview"], {r[0] for r in rows if r[1] == "overview"}


def main():
    names, overviews = modules()
    if overviews != check_files.OVERVIEWS or len({*names}) != len(names) or not names:
        print("FAIL replay: data/modules.tsv has other overviews than scripts/check_files.py, or a module twice")
        return 1
    if unknown := [name for name in sys.argv[1:] if name not in names]:
        print(f"FAIL replay: data/modules.tsv has no module {unknown[0]} that declares something")
        return 1
    names = sys.argv[1:] or names
    path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, capture_output=True, text=True)
    if path.returncode or not path.stdout.strip():
        print(f"FAIL replay: lake env ended with status {path.returncode} and gave no path")
        return 1
    settings = {**os.environ, "LEAN_PATH": path.stdout.strip(), "LEAN_NUM_THREADS": "1"}
    lock, failed, passed, begin = threading.Lock(), [], [], time.monotonic()

    def replay(name):
        if failed:
            return
        start = time.monotonic()
        done = subprocess.run(["lean", "--run", "scripts/ReplayOne.lean", name], cwd=ROOT, env=settings,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
        with lock:
            if done.returncode == 0 and done.stdout == f"accepted {name}\n":
                passed.append(name)
                print(f"accepted {name} in {time.monotonic() - start:.1f} s", flush=True)
                return
            failed.append(name)
            status = done.returncode if done.returncode >= 0 else 128 - done.returncode
            print(f"{name}: the process ended with status {status}. The last lines that it wrote:", flush=True)
            print("\n".join(done.stdout.splitlines()[-10:]) or "(nothing)", flush=True)

    with ThreadPoolExecutor(AT_A_TIME) as pool:
        # From the end of the list, because the modules that take longest stand there.
        list(pool.map(replay, reversed(names)))
    if failed or sorted(passed) != sorted(names):
        print(f"FAIL replay: {len(passed)} of {len(names)} modules passed, the first that did not is {(failed or ['unknown'])[0]}")
        return 1
    print(f"PASS replay: the kernel has checked all declarations of {len(passed)} modules again, each module in its own process, "
          f"in {time.monotonic() - begin:.0f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
