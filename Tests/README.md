# Tests

Nothing in `Growth1324` imports a test. `lake build --wfail Tests` builds all files but the two that Lean has to refuse.

| File | Contents |
| --- | --- |
| `Statement.lean` | uses of the final theorems, for example bounds for every limit of the roots and for the numbers `a n` themselves, and uses of the steps from the two bounds that Lean refuses |
| `Paper/` | statements in the form in which the paper prints them |
| `Count.lean` | the count for small lengths, and what a weaker definition would miss |
| `Support/` | an independent definition of the count with its bridge to the library, and the tactic `refuses` with its own tests |
| `RefusedTerms.lean`, `GuardProbe.lean` | items that Lean has to refuse |

The library itself has one more test in `Growth1324/Lower/ForestTable/Exchange.lean`. Swapping entries 0 and 1 of the coordinate list makes the claims fail to be closed.

[The map](../docs/paper-map.md) names the steps of the proof in the library.

## Statements from the paper

The folder `Paper` is for every numbered theorem, proposition, lemma and corollary of the paper, and for every numbered formula that makes a claim, in the form in which it is printed.

| Paper | File | Theorem | Remarks |
| --- | --- | --- | --- |
| Theorem 1 | [`Growth1324/GrowthRate`](../Growth1324/GrowthRate.lean) | `strong_growth_rate_1324` | the statement is `StrongGrowthRate1324` in `Growth1324/Bounds` |
| Section 1.2, the key inequality | [`Paper/Upper/KeyInequality`](Paper/Upper/KeyInequality.lean) | `key_inequality` | |
| Section 1.2, the first fact | [`Paper/TwoFacts`](Paper/TwoFacts.lean) | `fact_vector` | |
| Section 1.2, the second fact | [`Paper/TwoFacts`](Paper/TwoFacts.lean) | `fact_none` | |
| Proposition 2 | [`Paper/LimitAndRadius`](Paper/LimitAndRadius.lean) | `limit_and_radius` | |
| Lemma 3 | [`Paper/CrossingRule`](Paper/CrossingRule.lean) | `lemma_crossing` | Gu's crossing rule |
| Theorem 6 | [`Paper/Upper/EntropyFormula`](Paper/Upper/EntropyFormula.lean) | `theorem_entropy` | the entropy formula |
| Lemma 7 | [`Paper/Upper/States`](Paper/Upper/States.lean) | `lemma_states` | |
| Formula (1) | [`Paper/Upper/TotalWeight`](Paper/Upper/TotalWeight.lean) | `eq_kraft` | |
| Proposition 8 | [`Paper/Upper/EntropyBound`](Paper/Upper/EntropyBound.lean) | `proposition_entropybound` | |
| Formula (4) | [`Paper/Upper/EntropyBound`](Paper/Upper/EntropyBound.lean) | `eq_gibbs` | in the proof of Proposition 8 |
| Formula (5) | [`Paper/Upper/EntropyBound`](Paper/Upper/EntropyBound.lean) | `eq_cancel` | in the proof of Proposition 8 |
| Formula (6) | [`Paper/Upper/FirstDescents`](Paper/Upper/FirstDescents.lean) | `eq_descents` | a definition by recursion. The library has the same numbers |
| Formula (7) | [`Paper/Upper/LegalWords`](Paper/Upper/LegalWords.lean) | `eq_nopending` | |
| Lemma 9 | [`Paper/Upper/FirstDescents`](Paper/Upper/FirstDescents.lean) | `lemma_descents_i`, `lemma_descents_ii` | |
| Lemma 10 | [`Paper/Upper/OneGap`](Paper/Upper/OneGap.lean) | `lemma_gap_i`, `lemma_gap_ii`, `lemma_gap_iii` | |
| Formula (9) | [`Paper/Upper/ForestSurvival`](Paper/Upper/ForestSurvival.lean) | `eq_survival` | a definition by recursion. The library has the same numbers |
| Lemma 11 | [`Paper/Upper/ForestSurvival`](Paper/Upper/ForestSurvival.lean) | `lemma_forestsurvival_i`, `lemma_forestsurvival_ii` | |
| Proposition 12 | [`Paper/Upper/SurvivalOfRows`](Paper/Upper/SurvivalOfRows.lean) | `proposition_rows` | |
| Formula (12) | [`Paper/Upper/SurvivalOfRows`](Paper/Upper/SurvivalOfRows.lean) | `eq_ratio` | in the proof of Proposition 12 |
| Formula (13) | [`Paper/Upper/SurvivalOfRows`](Paper/Upper/SurvivalOfRows.lean) | `eq_difference` | in the proof of Proposition 12 |
| Formula (14) | [`Paper/Upper/SurvivalOfRows`](Paper/Upper/SurvivalOfRows.lean) | `eq_backstep` | in the proof of Proposition 12 |
| Proposition 13 | [`Paper/Upper/FiniteCheck`](Paper/Upper/FiniteCheck.lean) | `proposition_uppercheck` | |
| Lemma 16 | [`Paper/ForestCuts`](Paper/ForestCuts.lean) | `lemma_cuts` | |
| Proposition 17 | [`Paper/PartialTraces`](Paper/PartialTraces.lean) | `proposition_count` | |
| Proposition 18 | [`Paper/WeightedChains`](Paper/WeightedChains.lean) | `proposition_chains` | |
| Lemma 21 | [`Paper/LiftedWords`](Paper/LiftedWords.lean) | `lemma_lift` | |
| Proposition 22 | [`Paper/BlockStates`](Paper/BlockStates.lean) | `proposition_renewal` | |
| Lemma 23 | [`Paper/ShapeTransfer`](Paper/ShapeTransfer.lean) | `lemma_transfer` | |
| Corollary 24 | [`Paper/ShapeTransfer`](Paper/ShapeTransfer.lean) | `corollary_iter` | |
| Proposition 25 | [`Paper/FirstRoot`](Paper/FirstRoot.lean) | `proposition_first` | |
| Lemma 26 | [`Paper/TreeLimit`](Paper/TreeLimit.lean) | `lemma_limit` | |
| Proposition 27 | [`Paper/FixedVector`](Paper/FixedVector.lean) | `proposition_fixed` | |
| Formula (27) | [`Paper/TreeLimit`](Paper/TreeLimit.lean) | `formula_tauZ` | |
| Formula (28) | [`Paper/Coefficients`](Paper/Coefficients.lean) | `formula_forget` | |
| Formula (29) | [`Paper/SplitProjections`](Paper/SplitProjections.lean) | `formula_rules` | |
| Proposition 28 | [`Paper/Coefficients`](Paper/Coefficients.lean) | `proposition_coeff` | |
| Lemma 29 | [`Paper/LowValues`](Paper/LowValues.lean) | `lemma_lowvalues` | |
| Lemma 30 | [`Paper/MapBelow`](Paper/MapBelow.lean) | `lemma_below` | |
| Proposition 31 | [`Paper/RowCertificate`](Paper/RowCertificate.lean) | `proposition_cert` | |
| Proposition 32 | [`Paper/StoredTable`](Paper/StoredTable.lean) | `proposition_data` | the stored table passes its tests |
| Formula (37) | [`Paper/Upper/StateZero`](Paper/Upper/StateZero.lean) | `eq_compose` | |
| Lemma 33 | [`Paper/Upper/StateZero`](Paper/Upper/StateZero.lean) | `lemma_statezero_i`, `lemma_statezero_ii` | |
| Formula (38) | [`Paper/Upper/StateZero`](Paper/Upper/StateZero.lean) | `eq_statezero` | a part of Lemma 33 |
| Formula (39) | [`Paper/Upper/StateZero`](Paper/Upper/StateZero.lean) | `eq_tokenback` | |
| Lemma 34 | [`Paper/Upper/Rounding`](Paper/Upper/Rounding.lean) | `lemma_rounding` | |
| Formula (45) | [`Paper/Upper/PartialSums`](Paper/Upper/PartialSums.lean) | `eq_rowerror` | in the proof of Lemma 34 |
| Formula (46) | [`Paper/Upper/PartialSums`](Paper/Upper/PartialSums.lean) | `eq_partialerror` | in the proof of Lemma 34 |

Every other numbered formula is part of a statement of this table, or it makes no claim.

- Part of a statement: (2) and (3) in Proposition 8, (8) in Lemma 10, (11) in Proposition 12, (15) and (16) in Proposition 18, (20) to (25) in Proposition 25, (30) and (31) in Proposition 28, (36) in Proposition 31.
- Definitions and conditions: (10), (17) to (19), (26), (32) to (35), (40) to (44).

Theorem 1 is `Growth1324.strong_growth_rate_1324`. The companion theorems have the namespace `PaperUpper` or `PaperLower`. Two have others: `limit_and_radius` has `Tests`, and `lemma_crossing` has `PaperCells`. The other files define objects as they are printed and compare them with those of the library: `Upper/WordSums`, `ShapeSums` and `WordSums`. `OneLimit` proves that both bounds are about the same number.

## Refusals inside a proof

The tactic `refuses` of `Support/Refuses.lean` stands before a tactic that has to fail. `refuses exact h` accepts only an error about a wrong type. `refuses "words" exact h` accepts only an error that contains the words. A misspelled name, another error or a limit of time stops the build. `Support/RefusesControls.lean` tests this. Do not use `fail_if_success`, because it also accepts a misspelled name.

## Files that Lean has to refuse

Every marked item in these two files has a mistake. No library of the lakefile holds them, so `lake build` does not see them.

- `RefusedTerms.lean`: misuse of the final theorems, for example with one hypothesis, with a bound that is not strict, or for a number larger than the one that is proved.
- `GuardProbe.lean`: a name that was never declared, which tests that `autoImplicit` is off.

A marker stands above each item, for example `-- S1 | mismatch | the weaker theorem in the place of the main theorem`. The item must give exactly one error, and the message must contain the words between the bars. Words separated by ` ... ` must occur in this order. An item goes on to the next marker. Any other error and any warning is a failure.

`scripts/check_refusals.py` compares this for all items. It needs a finished build of the library. The script has a list of the nine items, so nobody can lose or add one without changing that list. With `--items` it only compares the markers with the list, without Lean.
