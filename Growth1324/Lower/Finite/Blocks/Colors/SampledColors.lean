module

public import Growth1324.Lower.Finite.Blocks.EmptyRepresentative
public import Growth1324.Lower.Finite.Renewal.WordLaw

/-! # Coloring the partition by actual backward sampler records

Each color is drawn with its unnormalized block mass. The starting
gap is retained in the sampler record. It disappears after summing
over the block boundaries in the partition.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Motif.Context Transport.Gibbs
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] (M : Code → ι → ℝ)

def paint : List Code → (List ι → ℝ) → ℝ
  | [], F => F []
  | p :: xs, F => ∑ i, M p i * paint xs (fun w ↦ F (i::w))

variable {g : ℕ} {r : ℝ} {B : Prices ι} {M}

def sampler (hr : SmallRoot g r) (hm : ∀ p, B.Row (rate g) (den g r) p (M p))
    (p : Code) (Z : ℕ → ℝ) (hz : ∀ n, 0 < Z n)
    (X : ι → ℝ) (hx : ∀ i, X i ∈ Transport.scores) : Network p.length ι where
  Z j := Z j.val
  R j := run (rate g) (den g r) (p.take j.val)
  M j a := if a.1.val < j.val then M (suffix (p.take j.val) a.1.val) a.2 else 0
  X _ a := X a.2
  positive _ := hz _
  runs _ := Wider.paths_nn hr _ _
  marks _ a := by split; exact (hm _).nn hr a.2; exact le_rfl
  strict _ _ h := ite_eq_right (not_lt.mpr h)
  bounds _ a := hx a.2

theorem partition_all {κ : Type} [Fintype κ] (z d : ℝ) (n : ℕ) (p : Code)
    (c : κ → ℝ) (F : κ → Test) :
    partition z d n p (fun w ↦ ∑ i, c i * F i w) = ∑ i, c i * partition z d n p (F i) := by
  induction n generalizing p F with
  | zero => simp only [partition,mul_sum,mul_left_comm (run ..)]
  | succ n ih =>
    simp only [partition,mul_sum,mul_add,sum_add_distrib,mul_left_comm (run ..)]
    congr 1
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun i _ ↦ ih _ (fun a w ↦ F a (suffix p i :: w))

variable (hr : SmallRoot g r) (hm : ∀ p, B.Row (rate g) (den g r) p (M p))
  (p : Code) (Z : ℕ → ℝ) (hz : ∀ n, 0 < Z n)
  (X : ι → ℝ) (hx : ∀ i, X i ∈ Transport.scores)

local notation "D" => sampler hr hm p Z hz X hx

theorem gap_sum (j : Gap p.length) (F : Gap p.length → ι → ℝ) :
    (∑ i : Gap p.length, ∑ a, (D).M j (i,a) * F i a) =
    ∑ i ∈ range j.val, ∑ a, M (suffix (p.take j.val) i) a *
      F ⟨min i p.length, Nat.lt_succ_of_le (min_le_right ..)⟩ a := by
  let w (i : ℕ) := ∑ a, (if i < j.val then M (suffix (p.take j.val) i) a else 0) *
    F ⟨min i p.length, Nat.lt_succ_of_le (min_le_right ..)⟩ a
  have e : (∑ i : Gap p.length, ∑ a, (D).M j (i,a) * F i a) =
      ∑ i : Fin (p.length+1), w i.val := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp [w,sampler,min_eq_left (Nat.le_of_lt_succ i.isLt)]
  rw [e,Fin.sum_univ_eq_sum_range w]
  have k := sum_subset (f := w) (range_mono j.isLt.le) (by
    intro i _ h
    simp [w,mt mem_range.mpr h])
  rw [← k]
  exact sum_congr rfl fun i hi ↦ by simp [w,mem_range.mp hi]

theorem paint_words (n : ℕ) (j : Gap p.length) (F : List ι → ℝ) :
    (∑ w ∈ words (Transport.Gibbs.Mark p.length ι) n, (D).physical j w * F (w.map Prod.snd)) =
    partition (rate g) (den g r) n (p.take j.val) (fun xs ↦ paint M xs F) := by
  induction n generalizing j F with
  | zero => simp [words,Network.physical,partition,paint,sampler]
  | succ n ih =>
    rw [sum_words,partition,Network.physical,List.map_nil,paint,Fintype.sum_prod_type]
    have e : (D).R j = run (rate g) (den g r) (p.take j.val) := rfl
    rw [e,List.length_take,min_eq_left (Nat.le_of_lt_succ j.isLt)]
    congr 1
    simp only [Network.physical,List.map_cons,mul_assoc,← mul_sum]
    rw [gap_sum hr hm p Z hz X hx j (fun i a ↦
      ∑ w ∈ words (Transport.Gibbs.Mark p.length ι) n, (D).physical i w * F (a :: w.map Prod.snd))]
    refine sum_congr rfl fun i hi ↦ ?_
    have li := mem_range.mp hi
    have ip : i ≤ p.length := by omega
    simp only [paint,partition_all,List.take_take,min_eq_left li.le]
    exact sum_congr rfl fun a _ ↦ congrArg (_ * ·) (by
      simpa only [min_eq_left ip] using
        ih ⟨min i p.length,Nat.lt_succ_of_le (min_le_right ..)⟩ (fun w ↦ F (a::w)))

theorem reference_partition (F : List ι → ℝ) :
    (∑ w : Network.Path p.length ι, (D).reference (Fin.last _) w.val *
      F (w.val.map fun a ↦ a.1.2)) =
    partition (rate g) (den g r) p.length p (fun xs ↦ paint M xs F) := by
  rw [Network.path_sum (fun w ↦ (D).reference (Fin.last _) w * F (w.map fun a ↦ a.1.2))]
  have h := (D).forget p.length (Fin.last _) (fun w ↦ F (w.map Prod.snd))
  rw [paint_words hr hm p Z hz X hx] at h
  simpa only [List.map_map,Function.comp_def,Fin.val_last,List.take_length] using h

end
end Domino.Checker.Direct.Cuts.Jump
