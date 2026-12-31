# From the main theorem to its proof in Lean

This table leads from the main theorem to the steps of its proof. The files are relative to `Growth1324/`. A declaration is given without its namespace, or with the last part of it. `scripts/check.sh` tests that each file exists and that each declaration is in a file of its row.

The table follows the order of the proof. [`Upper.lean`](../Growth1324/Upper.lean) and [`Lower.lean`](../Growth1324/Lower.lean) explain the two bounds.

| Step | File | Declaration | What it says |
| --- | --- | --- | --- |
| **The statement** | | | |
| The number of permutations that avoid 1324 | `Statement` | `Avoids`, `a` | defined with Mathlib alone |
| The usual definition of a pattern | `Statement` | `Contains`, `avoids_iff_not_contains` | both definitions agree |
| The first six numbers | `Statement` | `first_counts` | 1, 1, 2, 6, 23, 103 |
| The main theorem, the statement | `Bounds` | `StrongGrowthRate1324` | the limit L exists, 100000000/8803089 < L < 1197/100, and the series has the radius 1/L |
| The main theorem | `GrowthRate` | `strong_growth_rate_1324` | without a hypothesis |
| The bounds 11 and 12 | `Statement`, `GrowthRate` | `GrowthRate1324`, `growth_rate_1324` | this follows from the main theorem |
| **The limit and the series** | | | |
| The limit exists | `Shared/Radius` | `exists_limit`, `root_le_limit` | each a(n)^(1/n) is at most the limit |
| The series | `Shared/Radius` | `summable_of_lt`, `not_summable_of_gt` | The series converges for $0 \lt t \lt 1/L$ and diverges for $t \gt 1/L$. |
| The number that both bounds are about | `Forest/Strip` | `L`, `root_limit` | the numbers a(n)^(1/n) converge to it |
| **The upper bound** | | | |
| The entropy formula, as used | `Forest/StationaryLower` | `exists_score_ge_log` | some matching law has a score of at least log L |
| The reader and its prices | `Upper/Reader` | `Reader`, `price`, `SurvivalBound` | the survival bound is about all first rows, also with unmatched signs |
| The backward test | `Upper/Reader` | `back`, `Passes` | with k gaps |
| From the backward test to survival | `Upper/Survival/Step` | `survivalStep` | |
| From survival to a number above L | `Upper/Entropy` | `entropyStep` | L ≤ 1 / (α s u t) |
| Long numbers | `Upper/LongNumbers/Fields` | `fields`, `PairProduct`, `Select` | one long number holds a value for each forest |
| The equations of first descents and survival | `Upper/Equations/Meaning/StartEquations` | `start_equations` | the stored numbers satisfy them |
| The equations of the seven gaps | `Upper/Equations/Gaps/Checks` | `gap_equations` | the stored numbers satisfy them |
| From the rounded equations to the backward test | `Upper/Equations/Gaps/BackwardSteps` | `passes_of_equations` | with a bound for each rounding error |
| The upper bound | `Upper/Bound` | `upper_bound` | L < 1197/100 |
| **The lower bound** | | | |
| The count of partial traces | `Forest/EdgeBound` | `card_le` | on $D \ge 1$ rows with $t$ signs there are at most $(t+1)^{3D-1} L^{t/2}$ partial traces |
| The two projections | `Lower/RoundedParents/Project`, `Lower/RoundedParents/Closes` | `projectX`, `projectX_spec`, `projectY` | the second projection uses the first on the reflected forest |
| Renewal | `Lower/BlockRenewal/Moments`, `Lower/BlockRenewal/Renewal`, `Lower/BlockRenewal` | `initial_state`, `flat_bound`, `terminal`, `next_state` | the bounds on the block and shape weights pass from $H$ forests to $H+1$ |
| Transfer between shapes | `Lower/AlignedTransfer/Moment`, `Lower/AlignedTransfer/Iteration` | `moment_update`, `full_iterates` | the step can be iterated using the shape weights alone |
| The fixed point at the endpoint | `Lower/EndpointTransfer`, `Lower/VectorSupport` | `finite_gap`, `endpoint`, `fixed`, `component` | if $1/4 \le p \lt 1/2$ and $L \le 1/p^2$, there is a fixed point with every coordinate at least $2^{-(8+5m)}$ |
| The sparse output and the map | `Lower/TreeCoefficients/ClaimOutputs`, `Lower/TreeCoefficients/SparsePacket` | `outputs_lower`, `quote_entry` | the coefficient and recursion tests give $0 \le G(v) \le \Phi(v)$ for $v \ge 0$ with $U(v) \lt 1$ |
| The tests of the rows give acceptance | `Lower/ProductRows/Acceptance` | `accepted` | |
| An accepted sheet excludes a supersolution satisfying the coordinate lower bound | `Lower/ProductRows/Exclusion` | `excludes_on` | with one injective list of coordinates, for the inputs and for the extension by zero |
| The coordinates | `Lower/ForestTable/Packet` | `table`, `list_injective` | the 411 shapes of the list are different |
| The claims | `Lower/ForestTable/Bound` | `claims_closed` | the same list names the inputs and the outputs |
| The rows and their loads | `Lower/ForestTable/Bound` | `rows_accepted` | |
| The lower bound | `Lower/ForestTable/Bound` | `forest_lower_bound` | 100000000/8803089 < L |
