module

public import Growth1324.Lower.Check.RunSupply

/-! # What the tests refuse

Some controls share an accepted case. The numbers are those of the real tables, and the complete tables are
read, if not said otherwise. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.KeepStore.Controls
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Rule (rawKey)
open BillTest (Cut)

/-! ## Boxes -/

/-- The last interval. Its box is [653847032186305565, 653847032186305831]. -/
def last : Code := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

/-- The word of a record. -/
def wordOf (lo hi next : ℕ) : ℕ := lo+2^64*hi+2^128*next

/-- The record of `last` with other numbers. -/
noncomputable def lastBox (t : Bank) (lo hi next : ℕ) : Bool := rowQ t params (mark last) (wordOf lo hi next)

/-- **No end has room.** One unit inwards is refused at both ends. -/
theorem box_threshold : (lastBox boxes 653847032186305565 653847032186305831 (mark (suffix last 1)),
    lastBox boxes 653847032186305566 653847032186305831 (mark (suffix last 1)),
    lastBox boxes 653847032186305565 653847032186305830 (mark (suffix last 1))) = (true,false,false) := by
  decide +kernel

/-- `rowOK` itself, over `Shelf.read`, says the same. -/
theorem signed_threshold : (rowOK params shelf.read last ⟨653847032186305565,653847032186305831⟩,
    rowOK params shelf.read last ⟨653847032186305566,653847032186305831⟩,
    rowOK params shelf.read last ⟨653847032186305565,653847032186305830⟩) = (true,false,false) := by
  decide +kernel

/-- The box of another interval, and both ends exchanged. -/
theorem box_exchanged : (lastBox boxes 632155387271867248 632155387271867501 (mark (suffix last 1)),
    lastBox boxes 653847032186305831 653847032186305565 (mark (suffix last 1))) = (false,false) := by
  decide +kernel

/-- A wrong next key, also one that is itself a key of the table. -/
theorem next_wrong : (lastBox boxes 653847032186305565 653847032186305831 (mark (suffix last 1)+1),
    lastBox boxes 653847032186305565 653847032186305831 (mark (suffix last 2)),
    lastBox boxes 653847032186305565 653847032186305831 0) = (false,false,false) := by
  decide +kernel

/-- **A missing interval is refused**: the last page alone does not have the shorter ones. -/
theorem box_missing : (lastBox run078 653847032186305565 653847032186305831 (mark (suffix last 1)),
    run078.all (rowQ run078 params)) = (false,false) := by
  decide +kernel

/-- Key 32 would be the key of the code `[31]`, whose digit is too large. It is read back as another code and refused.
A code that is not normal is refused too. -/
theorem key_wrong : (Nat.beq (mark [31]) 32,good 32 0,good (mark [2]) 0,good (mark [1]) 0) =
    (true,false,false,true) := by
  decide +kernel

/-- Root boxes of two units, of no width at either end, and the one in use. -/
theorem root_wrong : (rootOK ⟨params.g,⟨2*unit,2*unit⟩⟩ 48,rootOK ⟨params.g,⟨params.root.hi,params.root.hi⟩⟩ 48,
    rootOK ⟨params.g,⟨params.root.lo,params.root.lo⟩⟩ 48,rootOK params 48) = (false,false,false,true) := by
  decide +kernel

/-! ## Kept sums -/

/-- **The three kept sums without room.** The next number is refused each time. -/
theorem keep_threshold : (
    [keepQ boxes kept params (mark []) 1125177934813463,keepQ boxes kept params (mark [1,2,3]) 232866977347084,
      keepQ boxes kept params (mark [1,2,3,0,5]) 341524244659992],
    [keepQ boxes kept params (mark []) 1125177934813464,keepQ boxes kept params (mark [1,2,3]) 232866977347085,
      keepQ boxes kept params (mark [1,2,3,0,5]) 341524244659993]) = ([true,true,true],[false,false,false]) := by
  decide +kernel

/-- `keepOK` itself. -/
theorem signed_keep : (keepOK params shelf.read rack.read [1,2,3,0,5] 341524244659992,
    keepOK params shelf.read rack.read [1,2,3,0,5] 341524244659993) = (true,false) := by
  decide +kernel

/-- The last label, over the complete tables, without its beginnings, and without its runs. -/
theorem keep_missing : (keepQ boxes kept params (mark (last++[18])) 31467207430710705,
    keepQ boxes keep157 params (mark (last++[18])) 31467207430710705,
    keepQ run078 kept params (mark (last++[18])) 31467207430710705) = (true,false,false) := by
  decide +kernel

/-- An incomplete code and a code that is not normal are refused, even with the number zero. -/
theorem keep_code : (keepQ boxes kept params (mark [0]) 0,keepQ boxes kept params (mark [1,0]) 0,
    keepQ boxes kept params (mark [1,3]) 0,keepQ boxes kept params (mark [1,2]) 0) = (false,false,false,true) := by
  decide +kernel

/-- **Codes off the menu read zero**: an incomplete one, one that is not normal, and one that is too long. -/
theorem off_zero : supply.keep [0] = 0 ∧ supply.keep [1,3] = 0 ∧ supply.keep (last++[18,19]) = 0 := by
  have h : (rack.read [0],rack.read [1,3],rack.read (last++[18,19])) = (none,none,none) := by decide +kernel
  simp only [Prod.mk.injEq] at h
  refine ⟨?_,?_,?_⟩
  · change keepZ rack.read _ = 0
    rw [keepZ,h.1]
    rfl
  · change keepZ rack.read _ = 0
    rw [keepZ,h.2.1]
    rfl
  · change keepZ rack.read _ = 0
    rw [keepZ,h.2.2]
    rfl

/-! ## Cuts -/

/-- **A cut must contain the box of its run.** The box behind the first position of the last label is that of `last`. -/
theorem cut_threshold :
    (cutRow boxes (last++[18]) [⟨0,0,653847032186305565,653847032186305831⟩],
      cutRow boxes (last++[18]) [⟨0,0,653847032186305566,653847032186305831⟩],
      cutRow boxes (last++[18]) [⟨0,0,653847032186305565,653847032186305830⟩],
      cutRow boxes (last++[18]) [⟨0,0,-1,653847032186305831⟩],
      cutRow boxes (last++[18]) [⟨0,0,-1,-1⟩]) = (true,false,false,true,false) := by
  decide +kernel

/-- Cuts out of order, and the box of another cut. -/
theorem cut_wrong :
    (cutRow boxes (last++[18]) [⟨2,0,0,2^64⟩,⟨1,0,0,2^64⟩],cutRow boxes (last++[18]) [⟨1,0,0,2^64⟩,⟨2,0,0,2^64⟩],
      cutRow boxes (last++[18]) [⟨1,0,653847032186305565,653847032186305831⟩,⟨9,0,653847032186305565,653847032186305831⟩]) =
      (false,true,false) := by
  decide +kernel

/-- **A cut needs the box of its run.** The last page alone has the intervals behind the first two positions, and lacks the
one behind the third. -/
theorem cut_missing : (cutRow boxes (last++[18]) [⟨3,0,0,2^64⟩],cutRow run078 (last++[18]) [⟨2,0,0,2^64⟩],
    cutRow run078 (last++[18]) [⟨3,0,0,2^64⟩]) = (true,true,false) := by
  decide +kernel

/-- A code that is too long and a digit that is too large. -/
theorem cut_code : (cutRow boxes (last++[18,19]) [],cutRow boxes [31] [],cutRow boxes [1] []) = (false,false,true) := by
  decide +kernel

/-- The rows end at 59,649. -/
theorem row_missing : (rowsFit boxes BillTest.Store.cell BillTest.Store.rows 1 59648,
    rowsFit boxes BillTest.Store.cell BillTest.Store.rows 1 59649,
    rowsFit boxes BillTest.Store.cell BillTest.Store.rows 2 59648) = (true,false,false) := by
  decide +kernel

/-! ## Places -/

/-- The last place, over the complete table and over one page of it. -/
theorem place_missing : (walkQ kept Rule.Real.nameAt positive 1 59999,walkQ keep000 Rule.Real.nameAt positive 1 59999) =
    (true,false) := by
  decide +kernel

/-- **The walk needs its range.** Past the last place the stored name is zero, and `keyOf` makes it the key of the empty
code, so the walk alone passes there. `Stored.walk` therefore asks for `a+n ≤ 60000`. The slower `placesQ` compares the
name with the code and refuses. -/
theorem place_past : (walkQ kept Rule.Real.nameAt positive 1 60000,placesQ kept Rule.Real.nameAt positive 1 59999,
    placesQ kept Rule.Real.nameAt positive 1 60000) = (true,true,false) := by
  decide +kernel

/-- The comparison with a table by places refuses a number that is one off, and the number of another place. -/
theorem place_wrong : (walkQ kept Rule.Real.nameAt (equals fun _ ↦ 1125177934813463) 1 0,
    walkQ kept Rule.Real.nameAt (equals fun _ ↦ 1125177934813462) 1 0,
    walkQ kept Rule.Real.nameAt (equals fun _ ↦ 1125177934813464) 1 0,
    walkQ kept Rule.Real.nameAt (equals fun _ ↦ 1125177934813463) 1 1) = (true,false,false,false) := by
  decide +kernel

/-- The key of the last interval from its stored name, the key of a code that the table lacks, and a key that is not that
of its code. -/
theorem place_key : (Nat.beq (keyOf (rawKey last)) (mark last),walkQ kept (fun _ ↦ rawKey [1,3]) positive 1 0,
    named (mark last) 0,named 32 0) = (true,false,true,false) := by
  decide +kernel

/-- A zero is not positive, and a code must have the key that it is asked for. -/
theorem place_zero : (positive 0 0,positive 0 1,codeQ kept (positive 0) (rawKey [1,2]) [1,2],
    codeQ kept (positive 0) (rawKey [1,2]) [1,2,3]) = (false,true,true,false) := by
  decide +kernel

end Domino.Motif.Bind.KeepStore.Controls
