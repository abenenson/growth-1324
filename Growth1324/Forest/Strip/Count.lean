module

public import Growth1324.Forest.Strip.Decode
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

/-! The finite code uses one start, one positive first size, one bounded
string, and the prescribed number of pieces. Padding the string on the
left with zeros followed by a single one costs one extra bit in the bound.
No lengths of individual joins are supplied. -/

namespace Growth1324.Forest.Strip
open Trace Plot Growth1324

variable {n D t k : ℕ}

theorem marker_inj {u v : Bits} {i j : ℕ}
    (e : List.replicate i false ++ true::u = List.replicate j false ++ true::v) : u = v := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ] at e; exact e
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at e
    | succ j =>
      simp only [List.replicate_succ,List.cons_append] at e
      exact ih (List.cons.inj e).2

theorem word_exists (u : Bits) (e : u.length = n) : ∃ f : Fin n → Bool, List.ofFn f = u := by
  subst n
  exact ⟨u.get, List.ofFn_get u⟩

abbrev Packet (n D t k : ℕ) :=
  Fin D × Fin n × (Fin (2*n/D+1) → Bool) × Pieces D t k

def Stores (c : Code n) (p : Packet n D t k) : Prop :=
  let s := p.1.val
  let cut := J D s c.profile c.projections (D-1)
  first c.profile = p.2.1.val + 1 ∧
    List.ofFn p.2.2.1 = List.replicate (2*n/D - cut.length) false ++ true::cut ∧
    ∀ i, assemble p.2.2.2 i = packed D s c.profile c.projections i ++
      sheet D (fill (k*t - 2*n)) i

theorem packet_exists (c : Code n) (hn : 0 < n) (hd : 0 < D) (l : 2*n ≤ k*t) :
    ∃ p : Packet n D t k, Stores c p := by
  obtain ⟨s,cheap⟩ := cheap_start c.complete hd
  rw [c.sum] at cheap
  have z : 0 < first c.profile := by
    have ne := c.nonempty hn
    have pos := c.positive
    cases e : c.profile with
    | nil => exact False.elim (ne e)
    | cons a p =>
      rw [e] at pos
      exact pos a (by simp)
  have b := (first_le c.profile).trans_eq c.sum
  let cut := J D s.val c.profile c.projections (D-1)
  change cut.length ≤ 2*n/D at cheap
  obtain ⟨f,hf⟩ := word_exists (n := 2*n/D+1)
    (List.replicate (2*n/D - cut.length) false ++ true::cut)
    (by rw [List.length_append,List.length_replicate,List.length_cons]; omega)
  have len := (folded_size c.complete s.isLt).trans (congrArg (2 * ·) c.sum)
  obtain ⟨q,hq⟩ := pieces_exist (k := k) (t := t) (folded_solid c.complete s.isLt) hd
    (len.le.trans l)
  rw [len] at hq
  exact ⟨(s,⟨first c.profile - 1,by omega⟩,f,q),(Nat.sub_add_cancel z).symm,hf,hq⟩

theorem packet_unique {c d : Code n} {p : Packet n D t k}
    (h : Stores c p) (g : Stores d p) : c = d := by
  refine packed_inj p.1.isLt (h.1.trans g.1.symm) ?_ (marker_inj (h.2.1.symm.trans g.2.1))
  funext i
  exact List.append_cancel_right ((h.2.2 i).symm.trans (g.2.2 i))

theorem count_of_capacity (hn : 0 < n) (hd : 0 < D) (l : 2*n ≤ k*t) :
    a n ≤ D*n * 2^(2*n/D+1) * (B D t).card ^ k := by
  classical
  choose f hf using fun c : Code n => packet_exists c hn hd l
  have inj : Function.Injective f := by
    intro c d e
    exact packet_unique (e ▸ hf c : Stores c (f d)) (hf d)
  apply (card_le_code n).trans
  apply (Nat.card_le_card_of_injective f inj).trans_eq
  simp only [Packet, Pieces, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.mul_assoc]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_coe]

/-- Finite strip estimate, also valid for a single place and unit pieces. -/
theorem finite_bound (hn : 0 < n) (hd : 0 < D) (ht : 0 < t) :
    a n ≤ D*n * 2^(2*n/D+1) * (B D t).card ^ ((2*n) ⌈/⌉ t) := by
  apply count_of_capacity hn hd
  rw [Nat.mul_comm _ t]
  exact (ceilDiv_le_iff_le_mul ht).mp le_rfl

theorem a_zero : a 0 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨Equiv.refl _,?_⟩,?_⟩
  · rintro ⟨i,_⟩
    exact Fin.elim0 i
  · intro x
    apply Subtype.ext
    ext i
    exact Fin.elim0 i

theorem a_pos (n : ℕ) : 0 < a n := by
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨Equiv.refl _,?_⟩⟩,inferInstance⟩
  rintro ⟨_,_,_,_,_,jk,_,_,kj,_⟩
  exact jk.not_ge (le_of_lt kj)

theorem B_pos (hd : 0 < D) (ht : 0 < t) : 0 < (B D t).card := by
  by_contra! h
  have b := (a_pos 1).trans_le (finite_bound Nat.one_pos hd ht)
  have ne : ((2*1) ⌈/⌉ t) ≠ 0 := by
    intro e
    have := (ceilDiv_le_iff_le_mul ht).mp e.le
    simp at this
  rw [Nat.eq_zero_of_le_zero h,zero_pow ne,mul_zero] at b
  exact (lt_irrefl _) b

end Growth1324.Forest.Strip
