module

public import Growth1324.Forest.Cuts.Finite

@[expose] public section

/-! # Counting traces by profile

For positive strip width, group strip traces by their row counts. Encoding profiles of fixed weight
bounds their number and gives a lower bound on the size of the largest fiber.
-/

namespace Growth1324.Forest.Cuts
open Trace

abbrev Profile (D : Nat) := Fin D → Counts
variable {D t : Nat} {T : Tracks D} {s r : Profile D}

noncomputable def profile (T : Tracks D) : Profile D :=
  fun i => counts (raw T (2*i.val))

def weight (s : Profile D) := ∑ i, (s i).weight

theorem weight_profile (T : Tracks D) : weight (profile T) = mass T := by
  apply Finset.sum_congr rfl
  intro i _
  exact (count_spec _).2.2.symm

noncomputable def fiber (t : Nat) (s : Profile D) : Finset (Tracks D) :=
  (B D t).filter fun T => profile T = s

theorem mem_fiber : T ∈ fiber t s ↔ T ∈ B D t ∧ profile T = s := Finset.mem_filter

theorem fiber_weight (h : T ∈ fiber t s) : weight s = t := by
  obtain ⟨a,rfl⟩ := mem_fiber.mp h
  exact (weight_profile T).trans (mem_B.mp a).1

abbrev Code (D t : Nat) :=
  (Fin D → Fin (t+1)) × (Fin D → Fin (t+1)) × (Fin (D-1) → Fin (t+1))

def digit (t n : Nat) : Fin (t+1) := ⟨min n t, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

def code (t : Nat) (s : Profile D) : Code D t :=
  ⟨fun i => digit t (2*(s i).f), fun i => digit t (s i).c,
    fun i => digit t (s ⟨i.val,by omega⟩).o⟩

theorem weight_le (h : weight s = t) (i : Fin D) :
    2*(s i).f + (s i).c + (s i).o ≤ t := by
  rw [← h]
  exact Finset.single_le_sum (f := fun j => (s j).weight)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem code_inj (hs : weight s = t) (hr : weight r = t) (e : code t s = code t r) :
    s = r := by
  have fc (i : Fin D) : (s i).f = (r i).f ∧ (s i).c = (r i).c := by
    have f := congrArg Fin.val (congrFun (congrArg Prod.fst e) i)
    have c := congrArg Fin.val (congrFun (congrArg (fun z => z.2.1) e) i)
    simp only [code, digit] at f c
    have := weight_le hs i
    have := weight_le hr i
    omega
  have early (i : Fin D) (a : i.val < D-1) : s i = r i := by
    have o := congrArg (fun z : Code D t => (z.2.2 ⟨i.val,a⟩).val) e
    change min (s i).o t = min (r i).o t at o
    have := weight_le hs i
    have := weight_le hr i
    have same : (s i).o = (r i).o := by omega
    exact congrArg₂ (fun f c => Counts.mk f c (s i).o) (fc i).1 (fc i).2 |>.trans
      (congrArg (Counts.mk (r i).f (r i).c) same)
  funext i
  by_cases a : i.val < D-1
  · exact early i a
  have h : (∑ j ∈ Finset.univ.erase i, (s j).weight) =
      ∑ j ∈ Finset.univ.erase i, (r j).weight := by
    apply Finset.sum_congr rfl
    intro j hj
    have ne : j.val ≠ i.val := fun z => (Finset.mem_erase.mp hj).1 (Fin.ext z)
    rw [early j (by omega)]
  have eq := hs.trans hr.symm
  rw [weight, weight, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (r j).weight) (Finset.mem_univ i), h] at eq
  have w := Nat.add_left_cancel eq
  unfold Counts.weight at w
  have := fc i
  have same : (s i).o = (r i).o := by omega
  exact congrArg₂ (fun f c => Counts.mk f c (s i).o) (fc i).1 (fc i).2 |>.trans
    (congrArg (Counts.mk (r i).f (r i).c) same)

theorem class_bound (hd : 1 ≤ D) (S : Finset (Profile D)) (h : ∀ s ∈ S, weight s = t) :
    S.card ≤ (t+1)^(3*D-1) := by
  have eq : Fintype.card (Code D t) = (t+1)^(3*D-1) := by
    simp only [Code, Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin,
      ← Nat.pow_add]
    congr 1
    omega
  rw [← eq, ← Finset.card_univ]
  exact Finset.card_le_card_of_injOn (code t) (fun _ _ => Finset.mem_univ _)
    (fun _ a _ b => code_inj (h _ a) (h _ b))

theorem largest (hd : 1 ≤ D) (t : Nat) :
    ∃ s : Profile D, weight s = t ∧ (fiber t s).Nonempty ∧
      (∀ r : Profile D, (fiber t r).card ≤ (fiber t s).card) ∧
      (B D t).card ≤ (t+1)^(3*D-1) * (fiber t s).card := by
  let S := (B D t).image profile
  have spec (r : Profile D) : r ∈ S ↔ (fiber t r).Nonempty := by
    simp only [S, Finset.mem_image, Finset.Nonempty, mem_fiber]
  have valid (r : Profile D) (hr : r ∈ S) : weight r = t := by
    obtain ⟨_, h⟩ := (spec r).mp hr
    exact fiber_weight h
  obtain ⟨s, hs, mx⟩ := S.exists_max_image (fun r => (fiber t r).card)
    ((B_nonempty hd t).image profile)
  refine ⟨s, valid s hs, (spec s).mp hs, ?_, ?_⟩
  · intro r
    by_cases h : r ∈ S
    · exact mx r h
    rw [spec] at h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _
  · have bound := Finset.card_le_mul_card_image (f := profile) (B D t) (fiber t s).card mx
    rw [Nat.mul_comm] at bound
    exact le_trans bound (Nat.mul_le_mul_right _ (class_bound hd S valid))

end Growth1324.Forest.Cuts
