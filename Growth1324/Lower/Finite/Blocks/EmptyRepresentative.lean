module

public import Growth1324.Lower.Finite.Blocks.SeparatePieces

/-! # Pricing a demotion against the empty representative

Use the paid inequalities on the empty axis to obtain a single
positive discount for every block length and every legal measure.
No independent bound on the number of unpaid propagations is needed.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Real Motif.Context
noncomputable section

variable {g : ℕ} {r t : ℝ} {ι : Type} [Fintype ι]

def factor0 (z d : ℝ) := 1 + direct z d [] []

def Prices.mass (M : Code → ι → ℝ) (p : Code) := ∑ i, M p i

theorem axis_cost (hr : SmallRoot g r) (a : Code) (t : ℝ) :
    t * paired (rate g) (den g r) a [] =
      factor0 (rate g) (den g r) * removal (rate g) (den g r) t a := by
  have e (F : Code → ℝ) : act (rate g) (den g r) [] F = F [] := by
    simp [act,width,paths]
  rw [paired,e,removal,action_eq hr,action_eq hr,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold penalty factor0 direct interaction
  ring

theorem Prices.discount {b : Prices ι} {e : ι}
    (hr : SmallRoot g r) (test : b.Checked (rate g) (den g r))
    (empty : b.code e = []) (pos : 0 < b.budget e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Code → ι → ℝ,
      (∀ p, b.Row (rate g) (den g r) p (M p)) →
      ∀ p t, 0 ≤ t → t * δ * mass M p ≤ removal (rate g) (den g r) t p := by
  classical
  let c (i : ι) := b.budget e * exp (b.score i e)
  obtain ⟨i,_,lo⟩ := exists_min_image univ c ⟨e,mem_univ e⟩
  have hf : 0 < factor0 (rate g) (den g r) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (Wider.retain_nn ..) (positive hr).2.le)
  refine ⟨c i / factor0 (rate g) (den g r), div_pos (mul_pos pos (exp_pos _)) hf, ?_⟩
  intro M hm p t ht
  have h := pays hr test (hm p) (Row.paid (p := []) (i := e) (Or.inl empty))
  have le : c i * mass M p ≤ b.charge (M p) (b.atom e) := by
    unfold mass charge
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    simp [atom, mul_ite, ite_mul]
    exact (mul_le_mul_of_nonneg_right (lo j (mem_univ j)) ((hm p).nn hr j)).trans_eq
      (by unfold c; ring)
  apply le_of_mul_le_mul_left _ hf
  rw [← axis_cost hr]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le.trans h) ht)
  field_simp

theorem parts_nn (hr : SmallRoot g r) (l : List Forest) {F : Test}
    (hf : ∀ w, 0 ≤ F w) : 0 ≤ parts (rate g) (den g r) l F := by
  have h (n : ℕ) (p : Code) {G : Test} (hg : ∀ w, 0 ≤ G w) :
      0 ≤ partition (rate g) (den g r) n p G := by
    induction n generalizing p G with
    | zero => exact mul_nonneg (Wider.paths_nn hr _ _) (hg [])
    | succ n ih =>
      rw [partition]
      exact add_nonneg (mul_nonneg (Wider.paths_nn hr _ _) (hg []))
        (sum_nonneg fun _ _ ↦ ih _ (fun _ ↦ hg _))
  induction l generalizing F with
  | nil => exact hf []
  | cons _ _ ih => exact h _ _ (fun _ ↦ ih (fun _ ↦ hf _))

theorem both_paid {b : Prices ι} {e : ι}
    (hr : SmallRoot g r) (test : b.Checked (rate g) (den g r))
    (empty : b.code e = []) (pos : 0 < b.budget e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M N : Code → ι → ℝ),
      (∀ p, b.Row (rate g) (den g r) p (M p)) →
      (∀ p, b.Row (rate g) (den g r) p (N p)) →
      ∀ t : ℝ, 0 ≤ t → ∀ l k : List Forest,
      thin (rate g) (den g r) (fun p ↦ t * δ * Prices.mass M p) l (fun xs ↦
        thin (rate g) (den g r) (fun q ↦ t * δ * Prices.mass N q) k
          (zipped (fun a c ↦ b.charge (M a) (N c)) 1 xs)) ≤
        (1+t)^(nodes (combine l)+nodes (combine k)) *
          joint (rate g) (code (combine l)) (code (combine k)) := by
  obtain ⟨δ,hd,h⟩ := Prices.discount hr test empty pos
  refine ⟨δ,hd,?_⟩
  intro M N hm hn t ht l k
  have le : 1 ≤ (rate g)⁻¹ / den g r := by
    rw [le_div_iff₀ (positive hr).2,one_mul,den_eq hr]
    exact sub_le_self _ (Wider.edge_nn _ _)
  have nn (a c : Code) : 0 ≤ b.charge (M a) (N c) :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg ((hm a).nn hr i) ((hn c).nn hr j)) (Real.exp_pos _).le
  have nz (q : Code) : 0 ≤ t * δ * Prices.mass N q :=
    mul_nonneg (mul_nonneg ht hd.le) (sum_nonneg fun i _ ↦ (hn q).nn hr i)
  refine le_trans ?_ (both_le hr ht l k)
  refine parts_mono hr l fun w ↦ erase_mono (fun a ↦ mul_nonneg (mul_nonneg ht hd.le)
    (sum_nonneg fun i _ ↦ (hm a).nn hr i)) (fun a ↦ h M hm a t ht) w ?_ ?_
  · exact fun xs ↦ parts_nn hr k fun v ↦ erase_pos nz v
      (fun ys ↦ along_nn nn zero_le_one xs.reverse ys)
  · exact fun xs ↦ parts_mono hr k fun v ↦ erase_mono nz (fun c ↦ h N hn c t ht) v
      (fun ys ↦ along_nn nn zero_le_one xs.reverse ys) fun ys ↦
      along_le nn (fun a c ↦ Prices.pays hr test (hm a) (hn c)) zero_le_one le xs.reverse ys

end
end Domino.Checker.Direct.Cuts.Jump
