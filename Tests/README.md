# Tests

Small cases that must be accepted and inputs that must be refused. The folders `Upper` and `Lower` follow the folders of the library. `Support` holds what several tests share. Nothing in `Growth1324` imports a test.

## Statements from the paper

Every numbered theorem, proposition and lemma of the paper, and every numbered formula that makes a claim, is proved in Lean in the form in which it is printed. The table below leads from each of these numbers to its theorem. Steps of the written proofs that have no number are not listed there, and some of them go another way in Lean. The theorems in `Paper` are derived from the library, and Theorem 1 does not depend on them.

The table follows the order of the paper. Files are relative to `Tests/`, and a theorem is given without its namespace. [The map](../docs/paper-map.md) names the steps in the library. To build all statements, use `lake build --wfail Tests`.

Numbers that are in neither table belong to definitions and conditions: (3)–(5), (22) and (32).

| Section | Paper | File | Theorem | Assumptions and remarks |
| --- | --- | --- | --- | --- |
| 1 | Theorem 1 with (1) | `../Growth1324/GrowthRate`, `Statement` | `growth_rate_1324`, `growth_rate_ends` | Theorem 1 is `growth_rate_1324` in the library, and [`Verify.lean`](../Verify.lean) writes its statement out. `growth_rate_ends` gives (1) |
| 1.2 | (2) | `Paper/TreeSurvival`, `Paper/ExactSurvival`, `Paper/UpperData` | `eq_sandwich`, `eq_sandwich_exact`, `eq_sandwich_data` | `eq_sandwich` is for the record and `eq_sandwich_exact` for the exact rule, both under (U1)–(U3). `eq_sandwich_data` proves both for the data of the paper, without a hypothesis |
| 2.1 | Proposition 2 | `Paper/LimitAndRadius` | `proposition2` | |
| 2.3 | Lemma 3 | `Paper/Crossing` | `column_contains_iff_crossing` | |
| 3.1 | Proposition 4 | `Paper/UpperCriterion` | `proposition4` | (U1)–(U3) |
| 3.2 | (10) | `Paper/SkewSums` | `eq_indec` | |
| 3.2 | Lemma 5 | `Paper/Layers` | `printed_layers` | |
| 3.2 | (11) | `Paper/LayerSums` | `eq_layers` | |
| 3.2 | Lemma 6 with (12) | `Paper/Supersolution` | `lemma6` | |
| 3.3 | (13) | `Paper/TreeSurvival` | `eq_reader` | (U1)–(U3) |
| 3.3 | (14) | `Paper/ReaderHistory` | `eq_history` | |
| 3.3 | Lemma 7 | `Paper/HistorySurvival` | `lemma7` | For the exact rule and for the record |
| 3.3 | Lemma 8 | `Paper/VertexPrices` | `lemma8` | The numbers H(w) are positive |
| 3.3 | Lemma 9 | `Paper/HistoryBound` | `lemma9` | (U1) and (U2) |
| 3.3 | (15) | `Paper/ReaderHistory` | `eq_potential` | (U1) and (U2) |
| 3.4 | (16) | `Paper/ForestReading` | `eq_node` | |
| 3.4 | (17) | `Paper/TreeSurvival` | `eq_treebound` | |
| 3.4 | Lemma 10 | `Paper/Survival` | `lemma10` | (U1) and (U3) |
| 3.4 | (18) | `Paper/TreeSurvival` | `eq_two` | (U1) and (U3) |
| 3.5 | Lemma 11 | `Paper/GapMaximum` | `lemma11` | |
| 3.6 | Lemma 12 | `Paper/AddedPairs` | `lemma12` | |
| 3.6 | Proposition 13 | `Paper/UpperData` | `proposition13` | |
| 4.1 | (23) | `Paper/PlanInequality` | `eq_plan` | (L1)–(L3) and L < 11.000001. Proved from Proposition 14 |
| 4.1 | Proposition 14 | `Paper/FirstHalf` | `proposition14` | (L1)–(L3) and L < 11.000001 |
| 4.1 | (25) | `Paper/Renewal` | `renewal_bound` | (L1)–(L3) |
| 4.2 | Lemma 15 | `Paper/Packing`, `Paper/PackingForests` | `packing`, `packing_forests` | `packing` is for cells that are stored as permutations, and `packing_forests` is for the plane forests of the page |
| 4.2 | (26) | `Paper/JoiningCell` | `J₂_sum` | The series converges, with the value of the library |
| 4.2 | (27) | `Paper/JoiningCell` | `𝒢_sum` | The series converges, with the value of the library |
| 4.2 | (28) | `Paper/MarkedSum` | `J₂_marks` | |
| 4.2 | (29) | `Paper/Blocks` | `J₂_blocks` | |
| 4.3 | (30) | `Paper/Draws` | `ν_step`, `ν_short` | `ν_short` is for the short blocks, for which the page gives the value directly |
| 4.3 | Lemma 16 | `Paper/BlockPrices` | `lemma16` | |
| 4.3 | Lemma 17 | `Paper/BlockPrices` | `lemma17` | (L2) |
| 4.3 | Lemma 18 | `Paper/DropSum` | `drop` | (L2) |
| 4.4 | (31) | `Paper/SmoothMaximum` | `eq_smooth` | |
| 4.4 | Lemma 19 with (33) | `Paper/JointGain` | `lemma19` | |
| 4.5 | Lemma 20 | `Paper/Credit` | `exists_site` | (L1)–(L3) |
| 4.5 | (34) | `Paper/Credit` | `eq_credit` | Numbers as in Lemma 20 |
| 4.6 | (35) | `Paper/Potential` | `eq_column` | L < 11.000001 and a number as in Lemma 18 |
| 4.6 | (36) | `Paper/Bundles` | `eq_credits` | |
| 4.6 | (37) | `Paper/StationaryMean`, `Paper/UnitMean` | `eq_stationarymean`, `eq_stationarymean_units` | With the constant of the error term, for any law of a unit and for the law of the page |
| 4.6 | (38) | `Paper/ExponentialMean` | `eq_indep` | (L1)–(L3) and L < 11.000001 |
| 5.1 | (39) | `Paper/SecondHalfDefinitions`, `Paper/VertexCharges` | `eq_charges`, `eq_charges_vertices` | In `eq_charges_vertices` the sum is over all vertices, with κ(w) as printed |
| 5.1 | (40) | `Paper/Statistic` | `eq_statistic` | |
| 5.1 | Proposition 21 | `Paper/PositiveSlope` | `proposition21` | (S1)–(S3), for the law of the data |
| 5.1 | (41) | `Paper/WeightRatio` | `eq_ratio` | |
| 5.2 | (42) | `Paper/KernelEquation` | `eq_kernel` | For the points of `Paper/EquationRange` |
| 5.3 | Lemma 22 with (43) | `Paper/TurningCurve` | `lemma22`, `lemma22_curve` | `lemma22_curve` is for the curve that the later files use |
| 5.4 | (44) | `Paper/ResponseEquation` | `eq_response` | |
| 5.4 | (45) | `Paper/RateEvents` | `eq_events` | |
| 5.4 | Lemma 23 | `Paper/FlatConstants` | `lemma23` | |
| 5.4 | Proposition 24 | `Paper/SecondHalf` | `proposition24` | |
| 5.4 | (46) | `Paper/SlopeFormula` | `eq_slope` | The derivatives are left derivatives at the end of the curve |
| C.2 | (47) | `Paper/JointChoice`, `Paper/RoundingLaw` | `eq_square`, `eq_square_rounding` | `eq_square_rounding` has Q(Y) with the law of Section 4.4. In `eq_square` a `Coin` of the library makes the random choice, and `rounding_law` shows that the law is the same |
| C.2 | (48) | `Paper/GridTest` | `eq_quad`, `eq_quad_table` | `eq_quad_table` has the intervals and the numbers c of Table 7 |
| C.3 | (49) | `Paper/Renewal` | `rightSide_step` | |
| D.1 | (50) | `Paper/VectorEquations`, `Paper/EmptyEquation` | `eq_red`, `eq_red_empty` | `eq_red` is for the points of `Paper/EquationRange`, and `eq_red_empty` is for the function that is 1 at the empty forest and 0 elsewhere, with 0 < s < 1 and 0 < t ≤ 1/5 |
| D.1 | (51) | `Paper/VectorEquations` | `eq_blue` | For the points of `Paper/EquationRange` |
| D.1 | (52) | `Paper/VectorEquations` | `eq_child` | For the same points |
| D.2 | (53) | `Paper/Determinant` | `eq_determinant` | For 0 ≤ t ≤ 9/50 |
| D.3 | (54) | `Paper/VectorEquations` | `eq_dot` | For the points before the end of the curve |
| E.1 | (55) | `Paper/LabelRules` | `eq_exact` | |
| E.1 | (56) | `Paper/LabelRules` | `eq_promoted` | |
| E.1 | (57) | `Paper/LabelEquations` | `eq_transfer` | For the points of `Paper/EquationRange` |
| E.1 | (58) | `Paper/LabelEquations` | `eq_divisor` | For the same points |

### Conditions and data

| Section | Paper | File | Theorem | Assumptions and remarks |
| --- | --- | --- | --- | --- |
| 2.3 | A(F,G) | `Paper/ReaderInterleavings` | `A_interleavings`, `A_empty` | The other files count with `A`. In the words of the page, it is the number of allowed interleavings of F in preorder with G in postorder that end with a vertex of F, and A(F,∅) = 1. The theorem counts the empty interleaving for F = G = ∅. The library has the type of plane forests twice, and `lower` with `lower_bijective` carries a forest from one to the other |
| 2.3, 4.2, 5.2 | B(T,U), B°(D,H) and the count in W | `Paper/AllowedInterleavings` | `B₂_interleavings`, `B₀_interleavings`, `Bₜ_interleavings` | The other files count with `B₂`, `B₀` and `Bₜ`. In the words of the page, `B₂` counts all allowed interleavings of T in preorder with U in postorder, those without a forbidden crossing. `B₀` counts those of D with H that begin with a vertex of H, for D ≠ ∅. `Bₜ` counts those of T with U that are empty or end with a vertex of T |
| 3.1 | (U3), the lines (6)–(9) | `Paper/SurvivalCondition` | `U3_iff` | The condition `U3` of the other files is equivalent to the four lines |
| 3.6 | (21) implies (19), for the norm (20) | `Paper/MatrixTest` | `dual_of_energy` | |
| 4.1 | (L2) with (24) | `Paper/PriceCondition` | `L2_iff` | The condition `L2` of the other files is equivalent to the printed one |
| 4.1 | (L1)–(L3) for the data | `Paper/Data` | `storedData` | |
| 5.1 | κ(w) and μ(F) | `Paper/VertexCharges` | `κᵥ_eq`, `μᵥ_eq` | `κᵥ` and `μᵥ` are the printed definitions, with the rates of the whole forest. The theorems identify them with `κ` and `μ` of the other files |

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
