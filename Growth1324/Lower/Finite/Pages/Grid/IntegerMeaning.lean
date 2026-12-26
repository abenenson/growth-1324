module

public import Growth1324.Lower.Finite.Pages.Grid.PositiveUnit
public import Growth1324.Lower.Finite.Pages.Grid.UnrolledTest
public import Growth1324.Lower.Finite.Pages.Grid.TwoInequalities
public import Growth1324.Lower.Finite.Pages.Grid.StoredLanes

/-! # Integer meaning of the shard check

The exponential in use equals the one of `Domino.Checker`, and a
passing check gives the test on every stored lane. Each fact has its own small
module. The loop proofs use a variable unit. `Steps.TwoProducts` evaluates products
at `10^16`, and none of this needs Mathlib.
-/
