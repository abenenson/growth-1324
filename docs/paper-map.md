# From the paper to Lean

This table points to the formal steps used for the main theorem. Some supply only the part of a paper result that the proof needs. Files are relative to `Growth1324/` unless the path starts with `Tests/`. A declaration is given without its namespace, or with the last part of it.

The main theorem `growth_rate_1324` has no premise. `Upper/Bound` and `Lower/Bound` supply the stored data and the proof that they pass the tests. The declarations in between keep their mathematical hypotheses, for example L < 11.000001 in `Finite80.mass`. The last column names only some of these hypotheses.

| Paper | File | Declaration | What Lean states differently, or assumes |
| --- | --- | --- | --- |
| Definition of a_n | `Statement` | `Avoids`, `a` | |
| The usual definition of a pattern | `Statement` | `Contains`, `avoids_iff_not_contains` | |
| The values a_0, ..., a_5 | `Statement` | `first_counts` | |
| The growth rate, the statement | `Statement` | `GrowthRate1324` | |
| The growth rate, the proof | `GrowthRate` | `growth_rate_1324` | |
| The limit and the radius, the limit | `Shared/Radius` | `exists_limit`, `root_le_limit` | |
| The limit and the radius, the series | `Shared/Radius` | `summable_of_lt`, `not_summable_of_gt` | |
| The crossing rule, for the upper bound | `Upper/Layers/MaskRecovery` | `pair_law` | one direction: a permutation without 1324 has no forbidden crossing |
| The crossing rule, for the lower bound | `Lower/Staircase/Staircase` | `safe_merge` | one direction: if both cells have the form that the staircase needs and there is no forbidden crossing, joining a cell keeps the permutation free of 1324 |
| **Upper bound** | | | |
| Indecomposable permutations | `Upper/Layers/IndecomposableSums` | `factors`, `factor_inj` | Lean chooses a factorization of each permutation and proves that the choice is injective. This gives the counting bound |
| The sum over lists of indecomposable summands | `Upper/Layers/LayerGrowth` | `words_le` | stated for finite sums over the codes of such lists. If x/α < 1, every such sum is at most 1/(1−x/α) |
| The layers determine the permutation | `Upper/Layers/MaskRecovery` | `coverage`, `encoding` | `encoding` gives an injective representation by layers. `Coverage` is defined in `Upper/Layers/Layout`, `LayerEncoding` in `Upper/Layers/LayerCodes` |
| The sum over chains of layers, as used | `Upper/Layers/MaskRecovery` | `weight_bound` | Lean states this sum and the next row in one step, for the function f of the upper bound: for every N the weighted sum of the indecomposable counts up to N is at most x/α |
| One inequality is enough | `Upper/Layers/LayerGrowth` | `count_weighted`, `growth` | stated for the function f of the upper bound only. `count_weighted` bounds all aₙxⁿ by 1/(1−x/α), and `growth` gives a limit of at most 1/x |
| The inequality 1 + T f ≤ f at every forest | `Upper/Layers/Supersolution` | `supersolution` | stated for every finite partial sum over G |
| Allowed interleavings survive | `Upper/Interleavings/Survival` | `exactRun` | |
| Prices | `Upper/Survival/RootStep` | `telescope`, `longFactor` | |
| Lower estimate for the reader, the tests | `Upper/Prices/Letters/LetterRows` | `rows` | rational tests of the letters and conditions on the prices give the inequalities for the next letter |
| Lower estimate for the reader, the estimate | `Upper/Prices/Letters/NextLetter` | `lower` | bounds the probability of the whole history of an allowed interleaving |
| Upper estimate for the reader | `Upper/Survival/RootStep` | `simultaneous`, `outer` | |
| Comparison for one gap | `Upper/Reader/StoppedPaths/MaximumPrinciple` | `comparison` | stated over the rational numbers |
| Comparison for one gap, the real value | `Upper/Reader/StoppedPaths/ReserveComparison` | `compareReal`, `dominates` | `compareReal` is the comparison over the real numbers. By `dominates` a rational supersolution for an upper input bounds the real value |
| Stored matrices and their error | `Upper/Rounding/Dual/ErrorLift` | `block` | |
| The finite data, for data that pass the tests | `Upper/Check/Packet/PacketBound` | `GlobalCheck.growth` | premise: all tests of the stored data pass. `GlobalCheck.input` assembles the data, and `GlobalCheck.growth` gives L ≤ 11999/1000. This number is stated here and in `GaugeMask.endpoint`, and not in the main theorem |
| L < 12 and L ≤ 11999/1000 together | `Upper/Check/Receipts/Receipts` | `GaugeMask.endpoint` | premise: `Evidence` for the stored data. The conclusion has two parts, and the main theorem uses the first |
| This premise for the stored data | `Upper/Check/Production/RealTables` | `real_evidence` | premise: the stored data pass their tests, `Checks` in `Upper/Check/Production/Premises/Evidence` |
| The tests of the stored data | `Upper/Check/Production/Join/PacketChecks` | `checks` | premise: six groups of tests, `Open` in the same file |
| The six groups | `Upper/Check/Production/Join/BoundFromWindows` | `open_of_windows` | premise: the 384 windows of rows |
| The windows of rows | `Upper/Data/Facts/Rows/Files/Table` | `upto384` | no premise. These are the tests of the 392,348 equations |
| L < 12 | `Upper/Bound` | `bound_applied` | no premise. It joins the five rows above |
| **Lower bound** | | | |
| Bounded weight per cell | `Lower/Staircase/BoundedWeight` | `uniform_bound` | the first cell is fixed and has no weight. This gives the extra factor Lᵐ, where m is its size |
| The identity `B(T,U) = B(U*,T*)` | `Lower/Staircase/HalfTurn` | `mirror_count` | for two cells of given sizes. `B_half_turn` in `Tests/Paper/PairSums` states it for B |
| Chains with marked jumps | `Lower/Finite/Jumps/WordMatching` | `match_joint` | the reversed matching equals the joint sum at a small root, for a whole left code and a normal right code |
| Cutting the chains into blocks | `Lower/Finite/Blocks/ReversedBlocks` | `full_blocks` | at a small root, for a whole left code and a normal right code |
| Finite cutoffs for the joining cell | `Lower/JoiningCell/TransferBound` | `joint_connector` | each strict lower bound for the joint sum also holds for the sums over all sufficiently large finite sets of joining sizes |
| Pairs of representatives | `Lower/Finite/Prices/AllRowsPaid` | `paid_rows_closed` | `RowsPaid` is defined in `Lower/Finite/Pages/CompleteRows` |
| Deleting one inner gap | `Lower/Finite/Copies/Gaps/OneInsertion` | `paired_step` | the factor of the inserted gap is 1/(2−χ) or χ, see `factor` in `Lower/Finite/Copies/Gaps/InsertedGapSeries` |
| Prices for all blocks, the paid labels | `Lower/Finite/Copies/Scaled/ProvedStep` | `prices_checked` | |
| Prices for all blocks, every block | `Lower/Finite/Blocks/RepresentativePrices` | `pays` | |
| Discarding marks | `Lower/Finite/Blocks/EmptyRepresentative` | `both_paid` | |
| The joint choice | `Lower/Finite/Matching/Transport/CentredPayoff` | `rounded_payoff` | |
| The renewal inequality, the finite tests | `Lower/Finite/Sites/Walks/AllSites` | `tests_of_supply` | premise: a supply of runs whose kept sums are those of the stored table. `Lower/Bound` supplies it |
| The renewal inequality, for every forest | `Lower/Finite/Sites/SharedNetwork` | `SiteProof.tests` | premise: the proofs for the sites. `Lower/FiniteHalf` supplies them for data that pass the tests |
| One centre for each gap of a forest | `Lower/Finite/Renewal/EightySites` | `renewal` | |
| The finite half, for data that pass the tests | `Lower/FiniteHalf` | `Finite80.mass` | premises: the record `Finite80` and L < 11.000001. Then every finite sum of final masses at fixed sizes with positive total size is at most four. `Lower/Bound` supplies the stored data |
| A positive slope is enough, the curve in (S1) | `Lower/MarkedPairs/OneSidedSeries` | `Curve` | a record with the function, its end and the points below the end. It asks only that no value at these points exceeds the value at the end |
| A positive slope is enough, for any such curve | `Lower/Analytic/Reference/ChildPriceSeries` | `Eight.heavy` | premises: a `Curve` whose values at the points are strictly below the value at the end, (S2) and (S3). Then not all finite sums of the M⁺ at sizes with positive total are at most 4 |
| A positive slope is enough, with its use at the turn | `Lower/Analytic/Slope/Test/SlopeTest` | `heavy_of_slope` | stated for the law at the first turn of the curve, with the conclusion that some finite sum of the M⁺ exceeds 4 |
| The curve and its first turn, the turn | `Lower/Analytic/Turn/Graph/FrozenCrossing` | `actual`, `Witness.facts` | |
| The curve and its first turn, the first turn | `Lower/Analytic/Turn/Graph/FirstCrossing` | `firstCrossing` | |
| The curve and its first turn, the series | `Lower/Analytic/Series/ForestSeries` | `Regular.physical`, `Regular.endpoint` | `Regular.physical` in the interior, `Regular.endpoint` at the turn |
| No first-order effect at the turn, with the convergence | `Lower/Analytic/Series/ZeroMarker`, `Lower/Analytic/Kernel/FlatTurn` | `observed_sum`, `flat_observed`, `Turn.flat_base`, `Turn.flat_roots` | in this order: the convergence, the derivative with marks, the derivative without marks, and the application at the turn |
| The analytic half, the positive slope | `Lower/AnalyticHalf` | `slope_rising` | premise: the law has the stored rates. With `heavy_of_slope` it gives all that the lower bound uses |
| The analytic half, from the slope | `Lower/FiniteHalf` | `crossing` | premise: the slope is positive. Then not all finite sums of the M⁺ at sizes with positive total are at most 4 |
| L ≥ 11000001/1000000 | `Lower/Bound` | `lower_end` | |

The [table in `Tests/README.md`](../Tests/README.md#statements-from-the-paper) leads from the numbers of the paper to the theorems in `Tests/Paper`.

## The number 11.999

The main theorem keeps only L < 12. The rows from `GaugeMask.endpoint` to `upto384` also give L ≤ 11999/1000, without a premise:

```lean
import Growth1324

example : StanleyWilf.Bound 12 ∧ (∃ L : ℝ, Filter.Tendsto StanleyWilf.root Filter.atTop (nhds L) ∧
    (∀ m : ℕ, 0 < m → StanleyWilf.root m ≤ L) ∧ L ≤ 11999/1000) :=
  GaugeMask.endpoint _ _ _ _ (PacketJoin.real_evidence (RealTables.checks
    (RealTables.open_of_windows Growth1324.Upper.Data.RowWindows.Facts.upto384)))
```

`StanleyWilf.root n` is a(n)^(1/n), by `roots_eq` in `Shared/Bridges`. `StanleyWilf.Bound 12` says that these numbers converge to a limit less than 12. A sequence has at most one limit, so both parts are about the same L.

[`Tests/Statement.lean`](../Tests/Statement.lean) proves both ends of the interval in the paper, 11000001/1000000 ≤ L ≤ 11999/1000, for the numbers a(n) and without a premise. The theorem is `growth_rate_ends`, and the full check compiles it.

Lean accepts this code. To try it, build the library, save the code in a file outside the clone, and in the clone run `lake env lean` with the path of that file.
