module

public import Growth1324.Lower.JoiningCell.Integers.MixedDifference
public import Growth1324.Lower.JoiningCell.Integers.Recurrence

/-! # The short witness and its real inequalities

For any solution of the joint recurrence, compare the two exact endpoint
sums with the real exponential, including both intermediate floor divisions.
-/
@[expose] public section
namespace Domino.Checker.Direct
noncomputable section

def Values.ways (w : Values) (g : ℕ) (r : ℝ) : ℕ → Code → ℝ
  | 0, _ => unit
  | k+1, p => unit + ((List.range p.length).map fun i ↦
      w.alpha g r (part p (i+1-width p (i+1)) (i+1)) *
      w.ways g r k (part p (i+1) p.length)).sum / unit

def Values.action (w : Values) (g : ℕ) (r : ℝ) (p : Code) (F : Code → ℝ) :=
  (((List.range (p.length+1)).filter (fun j ↦ width p j == j)).map fun j ↦
    w.ways g r p.length (part p (max 1 j) p.length) * F (p.take j)).sum / unit

def Values.pairing (w : Values) (g : ℕ) (r : ℝ) (p q : Code) :=
  w.action g r q (fun b ↦ w.action g r p (fun a ↦ w.mixed g r a b)) / unit

private theorem mapped_sum {ι β : Type} {l : List ι} {b : List β} {v : ℕ}
    {f : ι → Option β} {op : ℕ → β → Option ℕ} {F : ι → ℝ}
    (hf : l.mapM f = some b) (ho : b.foldlM op 0 = some v)
    (step : ∀ i y s t, f i = some y → op s y = some t → (t:ℝ) ≤ s + F i) :
    (v:ℝ) ≤ (l.map F).sum := by
  suffices ∀ (a : ℕ), b.foldlM op a = some v → (v:ℝ) ≤ a + (l.map F).sum by
    simpa using this 0 ho
  clear ho
  induction l generalizing b with
  | nil =>
    simp at hf
    subst b
    simp
  | cons i l ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at hf
    obtain ⟨y,hy,z,hz,rfl⟩ := hf
    intro a ha
    simp [List.foldlM_cons,Option.bind_eq_some_iff] at ha
    obtain ⟨t,ht,ht'⟩ := ha
    simpa [add_assoc] using (ih hz t ht').trans (add_le_add_left (step i y a t hy ht) _)

private theorem div_unit {v : ℕ} {x : ℝ} (h : (v:ℝ) ≤ x) :
    (↑(v/unit:ℕ) : ℝ) ≤ x / unit :=
  Nat.cast_div_le.trans (div_le_div_of_nonneg_right h unit_pos.le)

private theorem add_prod {s a b : ℕ} {x y : ℝ} (ha : a ≤ x) (hb : b ≤ y) :
    (↑(s+a*b:ℕ) : ℝ) ≤ s + x*y := by
  rw [Nat.cast_add,Nat.cast_mul]
  exact add_le_add_right (mul_le_mul ha hb (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)) _

namespace Model
variable {h : Params} {db : Cache} {w : Values} {r : ℝ}
  {p q : Code} {v : ℕ} (m : Model h db w r)
include m

theorem ways_ok {k : ℕ} (he : ways h db k p = some v) :
    (v:ℝ) ≤ w.ways h.g r k p := by
  induction k generalizing p v with
  | zero =>
    rw [ways] at he
    split at he
    · cases he
      exact le_rfl
    · contradiction
  | succ k ih =>
    rw [ways] at he
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at he
    obtain ⟨u,hu,rfl⟩ := he
    rw [Values.ways,Nat.cast_add]
    refine add_le_add_right (div_unit (mapped_sum (f := some) ?_ hu ?_)) _
    · generalize List.range _ = l
      induction l with
      | nil => rfl
      | cons i l hl => simp [hl]
    intro i y s t hy ht
    cases hy
    simp [Option.bind_eq_some_iff] at ht
    obtain ⟨a,ha,b,hb,rfl⟩ := ht
    exact add_prod (m.alpha_ok ha).1 (ih hb)

theorem action_ok {b : List (Code × ℕ)} {op : ℕ → Code × ℕ → Option ℕ}
    {F : Code → ℝ} (hb : row h db p = some b) (ho : b.foldlM op 0 = some v)
    (H : ∀ a n s t, op s (a,n) = some t →
      ∃ u : ℕ, t = s+n*u ∧ (u:ℝ) ≤ F a) :
    (↑(v/unit:ℕ) : ℝ) ≤ w.action h.g r p F := by
  unfold row at hb
  refine div_unit (mapped_sum hb ho ?_)
  intro j y s t hy ht
  simp [Option.bind_eq_some_iff] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨u,rfl,hu⟩ := H _ _ _ _ ht
  exact add_prod (m.ways_ok hz) hu

theorem lhs_ok (he : lhs h db p q = some v) :
    (v:ℝ)/scale ≤ w.pairing h.g r p q := by
  simp only [lhs,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨a,ha,b,hb,s,hs,rfl⟩ := he
  have aux : (↑(s/unit:ℕ) : ℝ) ≤
      w.action h.g r q (fun j ↦ w.action h.g r p (fun i ↦ w.mixed h.g r i j)) := by
    refine m.action_ok hb hs ?_
    intro j n t u hu
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hu
    obtain ⟨k,hk,rfl⟩ := hu
    refine ⟨_,rfl,m.action_ok ha hk ?_⟩
    intro i a t u hv
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hv
    obtain ⟨e,he,rfl⟩ := hv
    exact ⟨_,rfl,m.mixed_ok he⟩
  refine le_trans (div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg _)) ?_
  rw [div_div,show (↑(unit/scale:ℕ):ℝ) * scale = unit by norm_num [scale,unit]]
  exact div_le_div_of_nonneg_right aux unit_pos.le

end Model

def Scores (w : Values) (g : ℕ) (r : ℝ) (xs : List (Code × Mark)) : Prop :=
  ∀ a ∈ xs.zipIdx, ∀ b ∈ xs.take (a.2+1),
    ((a.1.2.budget:ℝ)/scale) * ((b.2.budget:ℝ)/scale) *
      Real.exp ((dot a.1.2 b.2 : ℝ)/scale) ≤ w.pairing g r a.1.1 b.1

theorem checked_scores {w : Values} {r : ℝ} {goal : ℕ} {rs : List Band}
    {xs : List (Code × Mark)}
    (law : Recurrence w (goal*(unit/100000)) r)
    (root : SmallRoot (goal*(unit/100000)) r)
    (tables : rs.all (fun b ↦ match params goal with
      | none => false | some h => verify h (lookup h rs) b) = true)
    (pairs : (match params goal with
      | none => false
      | some h => xs.zipIdx.all fun (a,i) ↦ (xs.take (i+1)).all (test h (lookup h rs) a)) =
        true) : Scores w (goal*(unit/100000)) r xs := by
  cases he : params goal with
  | none => rw [he] at pairs; contradiction
  | some h =>
    rw [he] at pairs tables
    have hg : goal*(unit/100000) = h.g := by
      unfold params at he
      dsimp only at he
      split at he
      · cases he; rfl
      · contradiction
    rw [hg] at law root ⊢
    have hr := params_valid he root
    have m : Model h (lookup h rs) w r := ⟨law,hr,table_safe law hr tables⟩
    intro a ha b hb
    obtain ⟨v,hv,hs⟩ := test_sound (List.all_eq_true.mp (List.all_eq_true.mp pairs a ha) b hb)
    exact hs.trans (m.lhs_ok hv)

end
end Domino.Checker.Direct
