#!/usr/bin/env bash
# The full check of the library. docs/verification.md describes each step.
#
#   bash scripts/check.sh            all steps. It needs Lean and the tables
#   bash scripts/check.sh --quick    steps 1 to 3 only. They need Python and neither Lean nor the tables
#
# It stops at the first failure. A script counts only if it succeeds and its last line starts with the PASS words that are
# given below. So a script that was emptied or cut does not pass.
#
# The full check is about one commit. At the start and at the end, no file may differ from it.
set -euo pipefail
cd "$(dirname "$0")/.."
# Lake must not take compiled files from a cache.
export LAKE_ARTIFACT_CACHE=false

case "$#:${1-}" in
  0:) quick= ;;
  1:--quick) quick=yes ;;
  *) echo "usage: bash scripts/check.sh [--quick]" >&2; exit 2 ;;
esac

stop() {
  echo "FAILED: the check stopped here. $1" >&2
  exit 1
}

# step WORDS SCRIPT ARGUMENTS: run a script of this folder and show what it writes. Its last line has to start with WORDS.
step() {
  local words=$1
  shift
  python3 -I -B "scripts/$1" "${@:2}" | {
    line='' last=''
    while IFS= read -r line || [ -n "$line" ]; do
      printf '%s\n' "$line"
      last=$line
    done
    [[ $last == "$words"* ]]
  } || stop "scripts/$* did not succeed with a last line that starts with \"$words\""
}

# Which commit is checked. It must be the same at every call.
commit=''
same_commit() {
  local now other
  now=$(git rev-parse --verify HEAD) && [ -z "$(git rev-parse --show-prefix)" ] ||
    stop "This folder is not a Git clone, so nobody could say which version was checked"
  other=$(git status --porcelain --untracked-files=all) || stop "git status failed"
  [ -z "$other" ] || stop "These files differ from the commit:"$'\n'"$other"
  [ "${commit:=$now}" = "$now" ] || stop "The commit was $commit at the start and is now $now"
  echo "Commit $now, no file differs from it"
}
[ -n "$quick" ] || same_commit

echo "1. Settings"
step "PASS settings: " check_files.py settings
echo "2. Text"
step "PASS text: " check_files.py text
echo "3. Modules"
step "PASS modules: " check_files.py modules

if [ -n "$quick" ]; then
  echo "QUICK CHECK ONLY: steps 1 to 3 of 7. No table was compared, nothing was built and no proof was checked."
  exit 0
fi

echo "4. Tables"
step "PASS: " generate
step "PASS tables: " check_files.py tables
step "PASS: " generate --files

echo "5. Build"
# Verify.lean reports how many modules it has seen. It has to be the number of lines of data/modules.tsv without the first.
modules=-1
while IFS= read -r _; do modules=$((modules + 1)); done < data/modules.tsv
report='^info: Verify\.lean:[0-9]+:[0-9]+: [1-9][0-9]* declarations in ([0-9]+) modules, '
lake build --wfail Growth1324 Verify Tests SerialTests LargeTests LabelTests CloseTests 2>&1 | {
  line='' seen='' panic=''
  while IFS= read -r line || [ -n "$line" ]; do
    printf '%s\n' "$line"
    if [[ $line =~ $report ]] && [ "${BASH_REMATCH[1]}" = "$modules" ]; then seen=yes; fi
    if [[ $line == *"PANIC at"* ]]; then panic=yes; fi
  done
  # Lake ends with status 0 although Lean has panicked.
  [ -z "$panic" ] || exit 64
  [ -n "$seen" ]
} || {
  [ $? != 64 ] || stop "Lean has panicked during the build. The line has the words \"PANIC at\""
  stop "The build failed, or Verify.lean did not report its declarations in $modules modules"
}
echo "PASS build: the library, Verify.lean and the tests, with warnings as errors. Verify.lean has seen all $modules modules"

echo "6. Refusals"
step "PASS refusals: " check_refusals.py

echo "7. Replay"
step "PASS replay: " replay --continue

# The list that step 7 has compared may come from the record of another program. Then it names this program.
by=$(sed -n 's/^# written by //p' "replay/$commit.tsv") || stop "There is no list replay/$commit.tsv"
by=${by//$'\n'/; }
same_commit
echo "FULL CHECK PASSED: all 7 steps, for the commit $commit${by:+. In step 7 the modules were not checked by scripts/replay but by $by}"
