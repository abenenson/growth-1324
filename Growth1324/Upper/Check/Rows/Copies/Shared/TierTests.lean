import Growth1324.Upper.Check.Rows.Copies.Shared.EntrySizes
import Growth1324.Upper.Check.Production.IntegerTables
import Growth1324.Upper.Check.Rows.Dense.FirstHalf

/-! Both tier tests hold for every packet over the shared coefficient file.

The packet forms its columns by rule, so nothing is compared. What is left of the numbers is one
size: the records that the two tiers read are below `2^50`. -/
namespace SharedRead
open Assembly Packed BlockZ PacketJoin
open Decode (colsOf rankOf)

theorem cap_val : ((Decode.valueCap : ℕ) : ℤ) = 2^58 := by decide +kernel
theorem room_val : ((Decode.squareRoom : ℕ) : ℤ) = 2^122 := by decide +kernel

theorem bound_le {J : Type} [Fintype J] {cap a : J → ℤ} {b : ℤ} {n : ℕ}
    (hc : ∀ j, cap j = ((Decode.valueCap : ℕ) : ℤ)) (b0 : 0 ≤ b) (hb : ∀ j, |a j| ≤ b)
    (hn : Fintype.card J ≤ n) : bound cap a ≤ n * (2^58*b) := by
  have k : (Fintype.card J : ℤ) ≤ n := by exact_mod_cast hn
  unfold bound
  calc ∑ j, cap j * |a j| ≤ ∑ _j : J, 2^58*b := Finset.sum_le_sum fun j _ => by
        rw [hc j, cap_val]
        exact mul_le_mul_of_nonneg_left (hb j) (by norm_num)
    _ = Fintype.card J * (2^58*b) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ n * (2^58*b) := mul_le_mul_of_nonneg_right k (mul_nonneg (by norm_num) b0)

theorem card_col : ∀ t, Fintype.card (Col (colsOf t)) ≤ 160 := by decide +kernel
theorem card_key : ∀ t, Fintype.card (Col (colsOf t) ⊕ Unit ⊕ Fin 48) ≤ 209 := by
  decide +kernel
theorem card_column : ∀ t, Fintype.card (Fin (colsOf t) ⊕ Fin 48) ≤ 68 := by decide +kernel

/-! ### Entries -/

variable {X : Tables}

section entries
variable (h : X.files.maps = mapsFile)
include h

theorem table_small (t : Bool) (a c : Col (colsOf t)) :
    |Decode.tableZ X.files t a c| < 2^50 := by
  obtain ⟨s, j⟩ := a
  obtain ⟨r, i⟩ := c
  have hs := s.isLt
  have hr := r.isLt
  cases t with
  | false =>
    have hj : j.val < 20 := j.isLt
    have hi : i.val < 20 := i.isLt
    exact mapZ_small h (a := 0 + (s.val*20+j.val)*160 + (r.val*20+i.val)) (by omega)
  | true =>
    have hj : j.val < 10 := j.isLt
    have hi : i.val < 10 := i.isLt
    exact mapZ_small h (a := 25600 + (s.val*10+j.val)*80 + (r.val*10+i.val)) (by omega)

theorem gauge_small (t : Bool) {i : ℕ} (hi : i < rankOf t) (c : Col (colsOf t)) :
    |Decode.gaugeH X.files t i (c.1.val*colsOf t+c.2.val)| < 2^50 := by
  obtain ⟨r, j⟩ := c
  have hr := r.isLt
  cases t with
  | false =>
    have hj : j.val < 20 := j.isLt
    have hi : i < 14 := hi
    exact mapZ_small h (a := 35256 + i*160 + (r.val*20+j.val)) (by omega)
  | true =>
    have hj : j.val < 10 := j.isLt
    have hi : i < 12 := hi
    exact mapZ_small h (a := 40056 + i*80 + (r.val*10+j.val)) (by omega)

theorem const_small (t : Bool) (s : Fin 8) (i : Fin 26) :
    |Decode.constZ X.files t s i| < 2^50 := by
  have hs := s.isLt
  cases t with
  | false => exact embed_small h (a := 32000 + 7*s.val) (by omega) i.isLt
  | true => exact embed_small h (a := 32056 + 7*s.val) (by omega) i.isLt

theorem extra_small (s : Fin 8) (l : Fin 48) (i : Fin 26) :
    |Decode.extraZ X.files s l i| < 2^50 := by
  have hs := s.isLt
  have hl := l.isLt
  exact embed_small h (a := 32119 + 7*(8*l.val+s.val)) (by omega) i.isLt

end entries

/-! ### Columns -/

theorem pick_val (t : Bool) (j : Fin (colsOf t)) : ((core X t).pick j).val = j.val := by
  change ((List.range (colsOf t))[j.val]?).getD 26 = j.val
  rw [List.getElem?_range j.isLt]
  rfl

theorem project_eq (t : Bool) (s : Fin 8) (c : Col (colsOf t)) :
    project (core X t).tier s c = fun i =>
      if h : i.val < colsOf t then Decode.tableZ X.files t (s,⟨i.val,h⟩) c else 0 := by
  funext i
  by_cases h : i.val < colsOf t
  · rw [dite_eq_left h]
    have e : i = (core X t).tier.pick ⟨i.val,h⟩ := Fin.ext (pick_val (X := X) t ⟨i.val,h⟩).symm
    exact (congrArg (project (core X t).tier s c) e).trans
      (projected (core X t).tier s c ⟨i.val,h⟩)
  · rw [dite_eq_right h]
    exact outside (core X t).tier s c i fun j e =>
      h (lt_of_eq_of_lt ((congrArg Fin.val e).trans (pick_val (X := X) t j)) j.isLt)

/-- A column written twice, as one sum over the rank. -/
theorem mirror_sum (s r : ℕ) (f : ℕ → ℤ) : pack s (2*r) (mirror r f) =
    ∑ i ∈ Finset.range r, f i * ((2^(s*i) + 2^(s*(2*r-1-i)) : ℕ) : ℤ) := by
  rw [RowLeaf.pack_sum, two_mul, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun i => base (s*(r+i)) * mirror r f (r+i)) r,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have l := Finset.mem_range.mp hi
  have a : mirror r f i = f i := ite_eq_left l
  have b : mirror r f (r+(r-1-i)) = f i := by
    unfold mirror
    rw [ite_eq_right (by omega), show 2*r-1-(r+(r-1-i)) = i by omega]
  rw [a, b, show r+(r-1-i) = r+r-1-i by omega]
  unfold base
  push_cast
  ring

theorem mirrorH_eq (F : Decode.Files) (t : Bool) (c : ℕ) : Decode.mirrorH F t c =
    pack 320 (2*rankOf t) (mirror (rankOf t) fun i => Decode.gaugeH F t i c) := by
  unfold Decode.mirrorH
  rw [P9Leaf.sumZ_eq, mirror_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- A vector with a single 1. -/
theorem word_unit (t k : ℕ) (hk : k < 26) (f : FreeRound.Vec)
    (hf : ∀ i : Fin 26, f i = if i.val = k then 1 else 0) :
    word t f = ((2^((t+1)*k) : ℕ) : ℤ) := by
  have e (j : ℕ) (hj : j < 26) : f (index j) = if j = k then 1 else 0 := by
    rw [show index j = ⟨j,hj⟩ from dite_eq_left hj, hf]
  rw [word, RowLeaf.pack_sum, Finset.sum_eq_single k]
  · rw [e k hk, ite_eq_left rfl, mul_one]
  · intro j hj ne
    rw [e j (Finset.mem_range.mp hj), ite_eq_right ne, mul_zero]
  · intro no
    exact absurd (Finset.mem_range.mpr hk) no

/-! ### The two tests -/

theorem lo_small : ∀ t, ∀ j : Fin 26, |lo (policy t) 39 j| ≤ 2^42 := by decide +kernel

theorem matrix_small (h : X.files.maps = mapsFile) (t : Bool) (s : Fin 8)
    (j : Key (core X t).tier) (i : Fin 26) :
    |matrix (core X t).tier ((side X t).data (basis X t)) s j i| ≤ 2^50 := by
  rcases j with c | _ | l
  · refine le_of_eq_of_le (congrArg abs (congrFun (project_eq (X := X) t s c) i)) ?_
    split
    · exact (table_small h t _ _).le
    · rw [abs_zero]
      norm_num
  · exact (const_small h t s i).le
  · exact (extra_small h s l i).le

theorem block_ready (h : X.files.maps = mapsFile) (t : Bool) :
    BlockZ.ready (core X t).tier ((side X t).data (basis X t)) (side X t).constants (policy t) =
      true := by
  unfold BlockZ.ready BlockZ.aligned BlockZ.normRoom
  rw [Bool.and_eq_true, Bool.and_eq_true, PayCheck.all_sites, decide_eq_true_eq,
    decide_eq_true_eq]
  refine ⟨⟨⟨rfl,rfl⟩, fun c => ?_, fun i => ?_⟩, fun s => ?_⟩
  · refine (mirrorH_eq X.files t (c.1.val*colsOf t+c.2.val)).trans (mirror_congr fun i hi => ?_)
    have e : hrow (core X t).tier i c = (core X t).tier.H ⟨i,hi⟩ c := dite_eq_left hi
    exact e.symm
  · refine (bound_le (b := 2^50) (n := 160) (fun _ => rfl) (by norm_num)
      (fun j => (gauge_small h t i.isLt j).le) (card_col t)).trans ?_
    change _ ≤ ((Decode.squareRoom : ℕ) : ℤ)
    rw [room_val]
    norm_num
  · unfold BlockZ.colOK BlockZ.rowRoom
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro j
      rcases j with c | _ | l
      · exact congrArg (word 127) (project_eq (X := X) t s c).symm
      · rfl
      · rfl
    · refine ⟨(by decide : 39+1 ≤ 127), fun i => ?_⟩
      have b := bound_le (b := 2^50) (n := 209) (cap := (side X t).constants.cap)
        (a := fun j => matrix (core X t).tier ((side X t).data (basis X t)) s j i)
        (fun _ => rfl) (by norm_num) (fun j => matrix_small h t s j i) (card_key t)
      have o := lo_small t i
      change _ + ((Decode.valueCap : ℕ) : ℤ) * base 40 + |lo (policy t) 39 i| < base 127
      rw [cap_val]
      refine lt_of_le_of_lt (add_le_add (add_le_add b le_rfl) o) ?_
      norm_num [base]

/-- The reads as the second test takes them. -/
abbrev layout (X : Tables) (t : Bool) : ReadZ.Layout (core X t).tier :=
  ⟨(side X t).h,(basis X t).σF,(basis X t).F,(side X t).inv⟩

theorem inverse_fact (t : Bool) (i : Fin 26) (j : Fin (colsOf t)) :
    (if l : i.val < colsOf t then some (⟨i.val,l⟩ : Fin (colsOf t)) else none) = some j ↔
      i = (core X t).pick j := by
  have p := pick_val (X := X) t j
  constructor
  · intro e
    by_cases l : i.val < colsOf t
    · rw [dite_eq_left l] at e
      exact Fin.ext ((congrArg Fin.val (Option.some.inj e)).trans p.symm)
    · rw [dite_eq_right l] at e
      cases e
  · intro e
    have v : i.val = j.val := (congrArg Fin.val e).trans p
    rw [dite_eq_left (lt_of_eq_of_lt v j.isLt)]
    exact congrArg some (Fin.ext v)

theorem unit_word (t : Bool) (r : ℕ) (j : Fin (colsOf t)) :
    Decode.readX r j.val = word 127 fun i => if i = (core X t).pick j then 1 else 0 := by
  have hj : j.val < 26 := lt_of_lt_of_le j.isLt (by cases t <;> decide)
  have p := pick_val (X := X) t j
  refine (word_unit 127 j.val hj _ fun i => ?_).symm
  by_cases e : i = (core X t).pick j
  · rw [ite_eq_left e, ite_eq_left ((congrArg Fin.val e).trans p)]
  · rw [ite_eq_right e, ite_eq_right fun v => e (Fin.ext (v.trans p.symm))]

theorem extra_word (r : Fin 8) (l : Fin 48) :
    Decode.readB r.val l.val = word 127 (Decode.extraF r l) := by
  have hl := l.isLt
  unfold Decode.readB
  by_cases e : l.val/6 = r.val
  · rw [show Nat.beq (Nat.div l.val 6) r.val = true from Nat.beq_eq.mpr e]
    refine (word_unit 127 (20+l.val%6) (by omega) _ fun i => ?_).symm
    change (if l.val/6 = r.val ∧ i.val = 20+l.val%6 then (1 : ℤ) else 0) = _
    simp only [e, true_and]
  · rw [show Nat.beq (Nat.div l.val 6) r.val = false from
      Bool.eq_false_iff.mpr fun z => e (Nat.beq_eq.mp z)]
    have z : Decode.extraF r l = fun _ => 0 := funext fun i => ite_eq_right fun a => e a.1
    rw [z]
    exact (pack_zero _ _).symm

theorem coeff_small (t : Bool) (r : Fin 8) (j : ReadZ.Column (core X t).tier) (i : Fin 26) :
    |ReadZ.coeff (core X t).tier (layout X t) r j i| ≤ 1 := by
  rcases j with j | l
  · change |if i = (core X t).pick j then (1 : ℤ) else 0| ≤ 1
    split <;> norm_num
  · change |if l.val/6 = r.val ∧ i.val = 20+l.val%6 then (1 : ℤ) else 0| ≤ 1
    split <;> norm_num

theorem read_constants (t : Bool) :
    ReadZ.constants (core X t).tier (layout X t) (side X t).constants (side X t).words = true := by
  unfold ReadZ.constants
  rw [PayCheck.all_sites]
  intro r
  unfold BlockZ.colOK ReadZ.room
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro j
    rcases j with j | l
    · exact unit_word (X := X) t r.val j
    · exact extra_word r l
  · intro i
    have b := bound_le (b := 1) (n := 68)
      (cap := ReadZ.caps (core X t).tier (side X t).constants r)
      (a := fun j => ReadZ.coeff (core X t).tier (layout X t) r j i)
      (fun j => by rcases j with _ | _ <;> rfl) (by norm_num)
      (fun j => coeff_small t r j i) (card_column t)
    change _ + ((Decode.valueCap : ℕ) : ℤ) * base 0 < base 128
    rw [cap_val]
    refine lt_of_le_of_lt (add_le_add b le_rfl) ?_
    norm_num [base]

theorem read_ready (t : Bool) :
    ReadZ.ready (core X t).tier ((side X t).data (basis X t)) (layout X t)
      (side X t).constants (side X t).words (side X t).mode = true := by
  unfold ReadZ.ready ReadZ.aligned ReadZ.inverse
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨⟨⟨rfl,rfl⟩, inverse_fact (X := X) t⟩, read_constants t⟩

/-- **The field `sides`** of `Checks X L c`. -/
theorem sides (h : X.files.maps = mapsFile) :
    ∀ t, (PacketJoin.side X t).check (basis X t) (policy t) = true := by
  intro t
  unfold RawJoin.Side.check
  rw [Bool.and_eq_true]
  exact ⟨block_ready h t, read_ready t⟩

end SharedRead
