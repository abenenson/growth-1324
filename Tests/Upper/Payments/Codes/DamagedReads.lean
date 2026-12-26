import Growth1324.Upper.Check.Payments.Codes.SharedReads

/-! Damaged reads of code 18850. All but the last are refused. `own_block` is the undamaged control. -/
namespace PayCodes.Refuse
open PayFold (chunk lists)
open PayOrig (columns)

/-- The graph that reads address `k` for every key. -/
noncomputable def at_ (k : ℕ) : Graph.Binding.Tables := ⟨fun _ => graph.blocks k,fun _ => none⟩

theorem not_stored : J7.one.get 0 19 (2^19-1) = 0 := by decide +kernel
theorem own_block : chunk lists columns (at_ (PayOrig.key (PayShard.code ⟨18850,by decide⟩)))
    book (.node (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6
    (.node (.node (.node .nil 7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = true := by
  decide +kernel
/-- Code 18850: the block of code 18852. -/
theorem block : chunk lists columns (at_ (PayOrig.key (PayShard.code ⟨18852,by decide⟩))) book
    (.node (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6
    (.node (.node (.node .nil 7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
/-- Code 18850: an address that the key table does not store. -/
theorem unstored : chunk lists columns (at_ (2^19-1)) book (.node (.node (.node (.node .nil 1
    .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil 7 .nil) 8
    .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
/-- Code 18850: no block at any address. -/
theorem empty : chunk lists columns ⟨fun _ => none,fun _ => none⟩ book (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
/-- Code 18850: no chunk of the start file, so the first output row. -/
theorem starts : chunk lists columns graph (bookOf {files with start := unread}) (.node (.node
    (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node
    (.node .nil 7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
/-- Code 18850: no chunk of the label file. -/
theorem labels : chunk lists columns graph (bookOf {files with label := unread}) (.node (.node
    (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node
    (.node .nil 7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
/-- Code 18850: no gauge. -/
theorem gauge : chunk lists columns graph {book with g := fun _ => 0} (.node (.node (.node (.node
    .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil 7
    .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
/-- Code 18850: no tags. -/
theorem tags : chunk lists columns graph {book with tags := fun _ => []} (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
/-- Code 18850: label 11 is not in the key list. -/
theorem label : chunk lists columns graph book (.node (.node (.node (.node .nil 1 .nil) 2 .nil) 3
    (.node .nil 4 .nil)) 5 (.node (.node (.node .nil 6 .nil) 7 .nil) 8 (.node .nil 9 .nil)))
    18850 1 = false := by
  decide +kernel
/-- Code 18850: price zero. -/
theorem price : chunk lists columns graph (PayOrig.priced book 0) (.node (.node (.node (.node
    .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil 7
    .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
/-- Code 18850: price minus one. -/
theorem negative : chunk lists columns graph (PayOrig.priced book (-1)) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node (.node (.node .nil
    7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
/-- Code 18850: the gauge 6722202366 is refused. -/
theorem gauge_below : chunk lists columns graph {book with g := fun _ => 6722202366} (.node
    (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node
    (.node (.node .nil 7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = false := by
  decide +kernel
/-- **Code 18850 passes with no output chunk at all,** since its row is then zero. So a run is no
evidence that the outputs are stored. That is `PacketJoin.Trees.here`, a statement of its own. -/
theorem outputs_unseen : chunk lists columns graph (bookOf {files with out := unread}) (.node
    (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5 .nil)) 6 (.node
    (.node (.node .nil 7 .nil) 8 .nil) 9 (.node .nil 11 .nil))) 18850 1 = true := by
  decide +kernel

end PayCodes.Refuse
