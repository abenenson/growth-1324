import Growth1324.Upper.Bound
import Growth1324.Upper.Check.Contours.Close.MatrixPresence
import Growth1324.Upper.Check.Contours.Production.PricePresence
import Growth1324.Upper.Check.Payments.Columns.Features.WordsPresent
import Growth1324.Upper.Check.Payments.Columns.Gap.SiteWalks

/-! # The upper bound

Section 3 of the paper. **`Upper.Bound` proves `L < 12` without a hypothesis.** `Upper.Check.Production.RealTables`
proves it from `Checks`: that every integer test on the real tables passes. `Upper.Bound` supplies all these tests. This
file declares nothing.

## Distance layers, and why one inequality is enough

* `Layers`: cuts an avoiding permutation into distance layers. Each layer is a plane forest. For each size cutoff `N`,
  `Layers/Supersolution` defines the next-layer sum `T = Walk.op` and proves `1 + T f ≤ f` for `f = normPrice`. `Layers/Chains`
  iterates it. `Layers/LayerGrowth` translates the resulting count bound at `x = 1000/11999` into the growth bound.

## Why finitely many inequalities suffice

A random reader walks through a forest `F` and writes the next layer `G` into the gaps. It writes the **contour** of
`G`. This is the bracket word in which each vertex opens a bracket, then come its children, and then the bracket
closes. Two estimates of the probabilities give the inequality for `f` at every forest.

* `Reader`: the reader, its states and the rule by which it fails. The **reserve** is the number of open brackets
  that the reader may still close. While the stored reserve is below 7 it is exact. Once it reaches 7, a close leaves
  it at 7. The reader fails if it closes a bracket when the reserve is 0.
  * `Reader/StoppedPaths`: sums over paths that stop.
* `Gaps`: what happens in one gap and in several gaps in a row.
* `Interleavings`: the crossing rule for two layers, as a rule about frozen brackets.
* `Survival`: the upper estimate. The reader finishes `F` with probability at most `V(F)`, the product of prices.
* `Prices`: the prices of the vertices, and the two estimates together.
  * `Prices/Letters`: the lower estimate, letter by letter.

## What the computer checks

* `Keys`: the list of states is complete. A key is the number of one entry of the finite system.
  * `Keys/Words`, `Keys/Ranks`: the states as bracket words, and their numbering.
  * `Keys/Masks`, `Keys/Scan`: which entries are present, and one pass that finds none missing.
* `Rounding`: the error made by storing the survival functions as products of short integer matrices. They are
  stored at two precisions, the **tiers** `Fine` and `Coarse`.
  * `Rounding/Packed`: many small numbers in one large number.
  * `Rounding/Dual`: how an error in one entry reaches the final value.
  * `Rounding/Error`: rounding to the nearest integer.
  * `Rounding/Order`: the tree of states, parents first.
  * `Rounding/Dyadic`: integer matrices divided by powers of two.
* `Check`: the integer tests, and proofs that passing them gives the inequalities above. A long table is cut into
  **windows**, which are blocks of consecutive entries that are tested one at a time. A **receipt** is a proof that
  the test of one window passed for the given certificate.
  * `Check/Contours`: the inequalities for the next letter, in one pass over the tree of states. `Close` has the
    tests of closing brackets, and `Production` the tests on the real tables.
  * `Check/Guards`: single payments, coefficients, vectors and **gauges**. A gauge is a stored integer that bounds the
    norm of a vector. It pays for an error that is proportional to this norm.
  * `Check/Packet`: the whole certificate in one structure, and the bound that it gives.
  * `Check/Payments`, `Check/Walks`: the inequalities for the prices, computed along each word.
    `Check/Payments/Columns` proves that the packed columns hold the features and the free-gap rows of every site.
    `Check/Payments/Ranges` proves for every site of both tiers that the stored outputs are the rounded ones,
    that they are small, and that each row stays inside its budget.
    `Check/Payments/Ranges/PacketPremises` proves for the packet with the real tables three premises that these range
    tests have. `Check/Payments/Ranges/RangesField` puts both together and gives the field `ranges` of `Checks` for the
    one packet of the proof.
    `Check/Payments/Codes` tests the payment at each of the 23,714 codes. A code is the number of a forest with at
    most ten vertices. It gives the field `runs` of `Checks`, and that the entries of every code are present, for every
    packet that holds these tables.
    `Check/Payments/Sites` tests the stored walk and the features at every site. It gives the fields `walks` and `base`
    of `Checks`, and that no walk is missing, for every packet that holds these tables.
  * `Check/SiteWalk`: the values at the **sites**. In this part a site is the empty state or a state just after a
    closing bracket. The tables refer to it by its number. In `Lower` the word has another meaning.
    `Check/SiteWalk/Cells` tests the headers and all 35,200 matrix cells of both tiers. It gives the fields `header` and
    `cells` of `Checks` for every packet that holds these tables.
  * `Check/Numbering`: tables and proof number the states in the same way.
  * `Check/Basis`: the change of basis that shortens the matrices. `Check/Basis/WholeTier` proves its packed test for
    a whole tier from one test of the weights. `Check/Basis/Extra` tests the 48 extra columns at every site, once for
    both tiers.
  * `Check/Rows`: the rows of the survival recursion. `Check/Rows/Copies/Shared` tests the stored records of all
    copies, and that no label is marked. It gives the fields `sides` and `copy` of `Checks` for every packet with the
    stored coefficients, and `destinations` and `labels` for every packet that also holds the records that were read.
    `Check/Rows/Windows` has the test of one window of up to 1,024 rows, and `Data/Facts/Rows` runs it on all 384 windows.
    `Data/Facts/Rows/Files/Table` joins them: each of the 392,348 rows of the record files passes its test.
  * `Check/Receipts`: joins the receipts of all windows.
  * `Check/Keys`: the stored keys and rows are complete. `Check/Keys/Production` proves this for the stored tables, in
    128 pieces of the key list and six windows of codes. It gives the fields `keys` and `seed` of `Checks` for every
    packet that holds these tables. `Check/Keys/Production/Fields/OnePacket` gives them for the one packet of the proof.
  * `Check/Production`: the certificate with the real tables, and the tests put together.
    `Check/Production/Join/PacketTables` defines `Y`, the one packet of the proof. It names every table once.
    `Check/Production/Join` derives single fields of `Checks`. `Check/Production/Join/BasisField` derives `packed`, the
    packed test of the basis, from `cells`, `columns` and the thin column sizes. `Check/Production/Join/WalkField` derives `walks`
    from less than `Check/Payments/Sites` asks for.
    `Check/Production/Join/PacketChecks` proves `Checks` for the one packet from six inputs.
    `Check/Production/Join/BoundFromWindows` proves these inputs from the tests of the 384 windows of rows.
    `Check/Production/Join/PacketPresent` derives from three inputs that no stored record is missing. `Upper/Bound` discharges
    them via `present_of_windows`. A missing record reads as 0, which a test may accept, so this is a statement of its own. The bound does not use it.
* `Codec`: reads a long list of stored rows through a balanced tree.
* `Data`: the tables, grouped by the test that reads them.
  * `Data/Payments`, `Data/Ranges`, `Data/Labels`, `Data/Keys`, `Data/Rows`, `Data/Copies`, `Data/Sites`: the numbers
    themselves. `Data/Records` assembles the nine record trees and the coefficient tree, in the order that the packet uses.
  * `Data/Facts`: theorems about the stored numbers, cut into parts. -/
