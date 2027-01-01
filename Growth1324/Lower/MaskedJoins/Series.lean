module

public import Growth1324.Lower.MaskedJoins.Formula

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal TreeGaps
open scoped Classical ENNReal
noncomputable section
variable {B : Library} {h : ℝ}

def Represented (h : ℝ) (s : Series B) := Built h (fun v => total v s)

namespace Represented
variable {s t : Series B}

theorem zero : Represented (B := B) h 0 := by
  exact Built.zero.congr (by intros; simp [total])

theorem delta (H : Forest) :
    Represented (B := B) h (fun J => if H = [] ∧ J = [] then 1 else 0) := by
  by_cases e : H = []
  · exact Built.one.congr (by intros; simp [total,e,mul_ite,pay])
  · exact Built.zero.congr (by intros; simp [total,e])

theorem add (a : Represented h s) (b : Represented h t) (hh : PriceOK h) :
    Represented h (fun J => s J + t J) := by
  exact (Built.add a b hh).congr (by intros; simp only [total,mul_add,tsum_add])

theorem scale (a : Represented h s) (hh : PriceOK h) {x : ℝ} (ok : 0 ≤ x) :
    Represented h (fun J => ENNReal.ofReal x * s J) := by
  refine ((Built.const x ok).mul a hh).congr ?_
  intro v _
  simp only [total,← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

theorem guard (a : Represented h s) (P : Prop) [Decidable P] :
    Represented h (fun J => if P then s J else 0) := by
  by_cases e : P
  · simpa only [ite_eq_left e] using a
  · simp only [ite_eq_right e]
    exact zero

theorem sum {α : Type} [Finite α] (hh : PriceOK h) {f : α → Series B}
    (a : ∀ i, Represented h (f i)) :
    Represented h (fun J => ∑' i, f i J) := by
  refine (Built.sum (F := fun i v => total v (f i)) hh a).congr ?_
  intro v _
  simp only [total,← ENNReal.tsum_mul_left]
  exact tsum_comm

end Represented

namespace ReadingMap
variable (L : ReadingMap B) {A H : Forest}

def Smaller (h : ℝ) (A H : Forest) :=
  ∀ I K, size (I ++ K) < size (A ++ H) → ∀ S p, Represented h (L.remnant h I K S p)

theorem build_open (hh : PriceOK h) (ih : L.Smaller h A H) (S : Forest) (p : Bool) :
    Represented h (L.opening h A H S p) := by
  cases A with
  | nil =>
    cases H with
    | nil => rw [L.empty_open]; exact .zero
    | cons a H =>
      rw [L.enter hh.1]
      apply Represented.scale _ hh (inv_nonneg.mpr hh.1.le)
      apply ih
      rw [List.nil_append,← node_children a,children_node,size_cons,half_node,size_append]
      omega
  | cons a A =>
    cases p with
    | false => rw [L.no_open]; exact .zero
    | true =>
      rw [L.promote_entry hh.1]
      apply ih
      rw [size_append,size_append,← promote_size a A]
      omega

theorem build_base (hh : PriceOK h) (ih : L.Smaller h A H) (S : Forest) (p : Bool) :
    Represented h (L.base h A H S p) := by
  unfold base
  split
  · exact .delta H
  · exact L.build_open hh ih S p

theorem build_moves (hh : PriceOK h) (ih : L.Smaller h A H) (S D : Forest) :
    Represented h (L.moves h A H S D) := by
  unfold moves
  refine Represented.sum (f := fun d : {d : Segment A H // d ≠ Segment.skip A H} =>
    fun J => if d.val.child = D then L.remnant h d.val.active d.val.tail S true J else 0)
    hh ?_
  exact fun d => (ih _ _ (Segment.decreases d.property) S true).guard _

theorem build_peel (hh : PriceOK h) (ih : L.Smaller h A H) (S : Forest) :
    Represented h (L.peel h A H S) := by
  induction S with
  | nil => rw [peel]; exact .zero
  | cons a S rec =>
    rw [peel]
    have c := (L.build_base hh ih S true).add (rec.scale hh (permit_nn A S)) hh
    exact ((c.guard ([] = children a)).add (L.build_moves hh ih S (children a)) hh).scale hh
      (factor_nn hh.1 A)

end ReadingMap
end
end Growth1324.Lower.MaskedJoins
