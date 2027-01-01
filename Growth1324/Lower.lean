module

public import Growth1324.Lower.ForestTable.Bound
public import Growth1324.Lower.ForestTable.Exchange

/-! # The lower bound

`Growth1324.Lower.ForestTable.Bound` proves `100000000/8803089 < L`. This file declares nothing.

## The argument

Plane forests are stacked in rows, and a rule for the crossings of neighbouring rows keeps 1324 out. A stack may also have
unmatched brackets, inserted at a place where nothing is pending. A count of these stacks bounds a weighted sum over all
chains with a given number of forests. If `L` were too small, a system of 411 polynomial inequalities in 411 unknowns
would have a solution that is not too close to zero. A certificate in integers shows that it has none.

* `TreeGaps`, `MaskedJoins`: joins of two neighbouring forests, and the sums over them.
* `DecoratedStacks`, `BlockRenewal`: stacks of rows with unmatched brackets, and the renewal at blocks of single vertices.
* `RoundedParents`, `AlignedTransfer`, `EndpointTransfer`, `VectorSupport`: the finite step from row to row, and its limit.
* `PositiveCircuit`, `IntegerSplit`: polynomials with positive coefficients, and inequalities in integers about them.
* `TreeCoefficients`: the coefficients of the finite system, and what a certificate has to claim.
  `TreeCoefficients.SparsePacket`: For rational r with 1/4 ≤ r < 1/2, a valid packet at r gives `1 / r ^ 2 < L`.

## The certificate

* `ProductRows`: a certificate that consists of rows of products. `ProductRows.Acceptance` proves that the tests give
  acceptance, and `ProductRows.Exclusion` that an accepted certificate excludes a solution satisfying the
  coordinate lower bound.
* `ForestTable`: the stored table `data/lower-table.txt`, its tests, and the lower bound. The certificate has 411 forests as
  coordinates. One injective list names them, for the inputs and for the outputs, and at every other forest the map is
  zero. `ForestTable.Checks` has the tests that the kernel computes. `ForestTable.Exchange` shows that the claims fail for
  a list with two entries exchanged. -/
