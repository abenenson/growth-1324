module
prelude
public import Growth1324.Upper.Keys.Masks.KeySpecification

@[expose] public section
namespace Graph.Binding.Mask

/-- Raw byte candidates. A missing mask can be represented by zero.
The tier and label flags are total bits. -/
structure Plan where
  use : Nat → Nat
  coarse : Nat → Bool
  usc : Nat → Nat
  labc : Nat → Bool

abbrev Used (p : Plan) (b s : Nat) : Prop :=
  b < 392348 ∧ s < 8 ∧ p.use b < 256 ∧ (p.use b).testBit s = true

abbrev Required (p : Plan) (byCoarse : Bool) (b s : Nat) : Prop :=
  Used p b s ∧ (byCoarse = true → p.coarse b = false →
    p.usc b < 256 ∧ (p.usc b).testBit s = true)

abbrev Ended (p : Plan) (byCoarse : Bool) (l : Nat) : Prop :=
  l ≤ 6918 ∧ (byCoarse = true → p.labc l = true)

/-- Test the incoming demand. Only positive destinations are decoded as addresses. -/
def need (p : Plan) (byCoarse : Bool) (x : Int) : Bool :=
  if x ≤ 0 then decide (Ended p byCoarse (-x).toNat)
  else
    let i := x.toNat - 1
    decide (Required p byCoarse (i/8) (i%8))

variable {p : Plan} {b s l : Nat} {q : Bool} {x : Int}

theorem used_nonzero (h : Used p b s) : p.use b ≠ 0 := by
  intro e
  have ht := h.2.2.2
  rw [e,Nat.zero_testBit] at ht
  contradiction

theorem need_finish : need p q (finish l) = true ↔ Ended p q l := by
  unfold need finish
  rw [ite_eq_left (by omega),Int.neg_neg,Int.toNat_natCast,decide_eq_true_eq]

theorem need_jump (hs : s < 8) : need p q (jump b s) = true ↔ Required p q b s := by
  have div : (1+8*b+s-1)/8 = b := by omega
  have rem : (1+8*b+s-1)%8 = s := by omega
  unfold need jump
  simp only [ite_eq_right (show ¬(↑(1+8*b+s : Nat) : Int) ≤ 0 by omega),
    Int.toNat_natCast,div,rem,decide_eq_true_eq]

theorem decode (h : need p q x = true) :
    (∃ u, x = finish u ∧ Ended p q u) ∨
    (∃ a v, x = jump a v ∧ Required p q a v) := by
  unfold need at h
  split at h
  · exact .inl ⟨(-x).toNat,by unfold finish; omega,of_decide_eq_true h⟩
  · exact .inr ⟨(x.toNat-1)/8,(x.toNat-1)%8,by unfold jump; omega,of_decide_eq_true h⟩

/-- A strict scan additionally checks the reverse traversal order. -/
def slotOK (p : Plan) (strict : Bool) (b : Nat) (x : Int) : Bool :=
  need p (p.coarse b) x &&
    decide (strict = true → 0 < x → (x.toNat-1)/8 < b)

variable {d : Tables} {strict : Bool} {r : Fin 8} {a : Nat}

def blockOK (d : Tables) (p : Plan) (strict : Bool) (b : Nat) : Bool :=
  match fetchRow d b with
  | none => false
  | some row =>
    decide (0 < p.use b ∧ p.use b < 256 ∧ p.usc b < 256) &&
      row.all (slotOK p strict b)

theorem block_specification (h : blockOK d p strict b = true) :
    b < 392348 ∧ 0 < p.use b ∧ p.use b < 256 ∧ p.usc b < 256 ∧
      ∃ row, d.rows b = some row ∧ row.length = 8 ∧
        ∀ i : Fin 8, ∃ z, Tv d b i = some z ∧ slotOK p strict b z = true := by
  unfold blockOK at h
  cases e : fetchRow d b with
  | none => rw [e] at h; contradiction
  | some row =>
    rw [e] at h
    obtain ⟨hu,ha⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hp,hb,hc⟩ := of_decide_eq_true hu
    obtain ⟨lt,hr,hl⟩ := row_spec e
    refine ⟨lt,hp,hb,hc,row,hr,hl,?_⟩
    intro i
    have ok : i.val < row.length := hl.symm ▸ i.isLt
    refine ⟨row[i.val],?_,List.all_eq_true.mp ha _ (List.getElem_mem ok)⟩
    simp only [Tv,hr,Option.bind_some,List.getElem?_eq_getElem ok]

theorem slot_checked (h : blockOK d p strict b = true) (e : Tv d b r = some x) :
    need p (p.coarse b) x = true ∧ (strict = true → 0 < x → (x.toNat-1)/8 < b) := by
  obtain ⟨_,_,_,_,_,_,_,all⟩ := block_specification h
  obtain ⟨z,hz,ok⟩ := all r
  rw [e] at hz
  cases Option.some.inj hz
  exact ⟨(Bool.and_eq_true_iff.mp ok).1,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2⟩

theorem block_jump (h : blockOK d p strict b = true) (hs : s < 8)
    (e : Tv d b r = some (jump a s)) :
    Required p (p.coarse b) a s ∧ (strict = true → a < b) := by
  obtain ⟨hn,ho⟩ := slot_checked h e
  refine ⟨(need_jump hs).mp hn,?_⟩
  intro ht
  unfold jump at ho
  have := ho ht (by omega)
  omega

theorem block_finish (h : blockOK d p strict b = true) (e : Tv d b r = some (finish l)) :
    Ended p (p.coarse b) l := by
  exact need_finish.mp (slot_checked h e).1

end Graph.Binding.Mask
