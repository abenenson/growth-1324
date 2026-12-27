# Tests

Small cases that must be accepted and inputs that must be refused. The folders `Upper` and `Lower` follow the folders of the library. `Support` holds what several tests share. Nothing in `Growth1324` imports a test.

## Statements from the paper

[The last eight rows of the map](../docs/paper-map.md) point to seven statements and the proof of the lower data conditions in `Paper`. To build them all, use `lake build --wfail Tests`.

Propositions 4 and 14 take the tests of the data as hypotheses. `CheckUpperCriterion` and `FirstHalfAudit` walk the dependencies of these proofs to reject uses of the stored conclusions. `CheckUpperFixture` and `FirstHalfNegative` check that the audit catches an endpoint hidden behind an opaque declaration. Proposition 13 and the lower data proof use the stored facts separately.

## Refusals inside a proof

Most refused inputs stand in files that compile. Such a test proves that a check returns `false` on a damaged input, or that a proposition about it does not hold.

Other tests refuse a term. There the tactic `refuses` of `Support/Shared/Refuses.lean` stands before a tactic that has to fail. `refuses exact h` accepts only an error about a wrong type. `refuses "words" exact h` accepts only an error that contains the words. A misspelled name, another error or a limit of time stops the build. `Support/Shared/RefusesControls.lean` tests this. Do not use `fail_if_success`, because it also accepts a misspelled name.

## Files that Lean has to refuse

Every marked item in these six files has a mistake. No library of the lakefile holds them, so `lake build` does not see them.

- `RefusedTerms.lean`: misuse of the conditional theorem, for example with one hypothesis or with a bound that is not strict.
- `Rejects/GuardProbe.lean`: a name that was never declared, which tests that `autoImplicit` is off.
- `Rejects/WrongTerms.lean`: conclusions of the lower bound that do not fit.
- `Lower/Join/RefusedRows.lean`: a row with the wrong family of predecessors.
- `Lower/Rejects/Runs.lean`: damaged tables of runs.
- `Lower/Rejects/StoredSums.lean`: damaged kept sums, rows and places, and statements about them that do not fit.

A marker stands above each item, for example `-- W2 | ismatch | the headline of a split law is not the target`. The item must give exactly one error, and the message must contain the words between the bars. Words separated by ` ... ` must occur in this order. An item goes on to the next marker, so a term that Lean has to accept stands above the first one. Any other error and any warning is a failure.

`scripts/check_refusals.py` compares this for all items. It needs a finished build of the library and the tests. The script has a list of the 32 items, so nobody can lose or add one without changing that list. In 30 of them Lean refuses a false step. The other two use a name that was never declared and test that `autoImplicit` is off, `G1` of `GuardProbe` and `K10` of `StoredSums`. The last line gives both numbers. With `--items` it only compares the markers with the list, without Lean.
