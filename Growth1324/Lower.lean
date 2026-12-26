module

public import Growth1324.Lower.Bound

/-! # The lower bound

Section 4 of the paper. **`Lower.Bound` proves `L ≥ 11000001/1000000` without a hypothesis,** from the two halves below
for one stored law. The main theorem in `Growth1324.GrowthRate` uses it. This file declares nothing.

## Long staircases have bounded weight per cell

* `Staircase`: for `z ≥ 0` and `L z < 1`, fix a starting shape of size `m` and a finite set of allowed sizes for the next `h` cells.
  Their total continuation weight is at most `Lᵐ (1 - L z)⁻ʰ`, uniformly in that set. Also the half turn that exchanges the two kinds of cells.

## One finite law

* `Law`: the weight `ρ(F)` of a forest as a product of rates, and the numbers `M(a,b)` that both halves are about.
  * `Law/Context`: what a label of a forest remembers when the forest is cut.
  * `Law/FixedSize`: pairs of forests with given sizes.

## The finite half

* `FiniteHalf`: if `L < 11000001/1000000`, then `M(a,b) ≤ 4` for all `(a,b) ≠ (0,0)`. `Finite80.mass` bounds every finite sum of pairs of the specified sizes under the finite certificate assumptions.
* `JoiningCell`: the weight of one further cell between two given cells.
  * `JoiningCell/Expansion`: the series for this weight, by cutting forests at their roots.
  * `JoiningCell/Integers`: integer bounds for its recurrence.
* `Finite`: fills a long staircase with blocks of equal pairs, joins the blocks, and compares with `Staircase`.
  * `Finite/Blocks`, `Finite/Units`: blocks with two equal sides, and long rows of them.
  * `Finite/Matching`, `Finite/Renewal`, `Finite/Prefixes`, `Finite/Jumps`: the two sides are correlated and grow along
    a forest.
  * `Finite/Labels`, `Finite/Rates`, `Finite/Sources`, `Finite/Copies`, `Finite/Bills`, `Finite/Runs`: the tests on one
    table each.
  * `Finite/Prices`, `Finite/Pages`: the pairs of representatives. `Finite/Prices/Chart` proves that
    every cell of one stored chart after row 0 agrees with the recursion for pairs. `Finite/Prices/Quotes` tests the
    2,881,200 stored prices with this chart. `Finite/Prices/AllRowsPaid` is the result for all 2,400 representatives.
  * `Finite/Sites`, `Finite/Walks`: the inequality at each of the 80 sites, by one walk over the tree of labels.

## The analytic half

* `MarkedPairs`: sums over pairs of forests with one marked vertex.
* `Analytic`: the generating function of the reference weight near its radius of convergence `τ`, and the sign
  that decides the divergence.
  * `Analytic/Reference`, `Analytic/Shuffles`, `Analytic/Equations`: the reference weight of one forest and of two
    shuffled forests, and the equations for their sums.
  * `Analytic/Kernel`, `Analytic/Branch`, `Analytic/Series`: the kernel method, the branch of the solution that is the
    actual sum, and positive series along this branch.
  * `Analytic/Crossing`, `Analytic/Turn`, `Analytic/Endpoint`: where the branch turns first, bounds for this point by
    interval arithmetic, and the derivative there.
  * `Analytic/Labels`: the share of each label in this derivative.
  * `Analytic/Slope`: if one finite sum of shares is positive, the law violates the bound of the finite half.
    `Analytic/Slope/Rows` and `Analytic/Slope/Packed` compute the share of one label with packed integers.
    `Analytic/Slope/Sum` adds the shares of the 59999 nonempty labels in 6860 chunks, on 687 pages.
* `AnalyticHalf`: for the stored rates this sum is positive. `Domino.Motif.Bind.slope_rising` supplies the sign used in `Lower/Bound`.
* `Markers`: a conditional route to the sign, through three rational values of the marker. In the order of the steps:
  `Markers/States`, `Markers/Divisors`, `Markers/Branch`, `Markers/Response`, `Markers/Cells`, `Markers/Join`.

## What the computer checks

* `Check`: the integer tests for both halves, and proofs that passing them is enough.
* `Data`: the tables.
  * `Data/Labels`, `Data/LabelTree`: the 60000 labels of the law and their tree.
  * `Data/Rates`: ten rates for each label.
  * `Data/Copies`, `Data/Bills`: the 59,649 nonempty copies, in addition to the empty seed, and what they pay.
  * `Data/Prices`: the constants for the pairs of representatives. `Data/Prices/Chart` is one chart with 3321 rows and
    2498 columns, `Data/Prices/Quotes` has the prices, and `Data/Prices/Packs` has packed numbers for their tests.
  * `Data/Runs`: kept weights and bounds along paths.
  * `Data/Slope`: constants for the shares of the labels in the analytic half.
  * `Data/Sites`: the numbers for the 80 values `s' = (i - 14)/20`, with `i` from 0 to 79. In this part a **site**
    is one of these values. In `Upper` it is a state of the reader.
  * `Data/Facts`: theorems about the stored numbers, cut into parts. `Data/Facts/Quotes` and `Data/Facts/Pages` are
    about the prices. -/
