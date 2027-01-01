module

public import Growth1324.Upper.Bound

/-! # The upper bound

`Growth1324.Upper.Bound` proves `L < 1197/100`. This file declares nothing.

## The argument

A reader goes through a word of brackets and keeps a word of openings. For each of 512 states the table gives the
probability `q` of an opening within a token, a positive number `h` and the price `r` of an opening.
The **survival bound** says: for every length and every first row, also with unmatched signs, the legal words of
this length with this first row have a total weight of at most a constant times the price of the row.
The entropy formula, survival bound and state inequalities give `L ≤ 1 / (α s u t)`.
The survival bound follows from a test with finitely many equations, and the kernel computes this test.

* `Reader`: the reader, its prices, the operator of the first descent, survival, and the backward test with k gaps.
* `Survival`: from the backward test to the survival bound. `Survival.Step` has the result `survivalStep`.
* `Entropy`: The entropy formula, survival bound and state inequalities give `L ≤ 1 / (α s u t)`.
  It uses the entropy formula in `Growth1324.Forest`.
* `Bound`: both steps together, and the theorem `upper_bound`.

## The computation

* `Order`: the order of the forests by size, in which the sums over cuts become short sums of columns.
* `LongNumbers`: one long number holds a value for each forest. These files prove what sums, products, selections and
  moves of long numbers do to the values.
* `Equations`: the finite equations for first descents, survival and the seven gaps, with a bound for each rounding error.
  `Equations.Meaning` proves that the program computes these equations, and `Equations.Gaps` proves the backward test.
* `Table`: the stored table `data/upper-table.json`, the program, and the tests that the kernel computes. -/
