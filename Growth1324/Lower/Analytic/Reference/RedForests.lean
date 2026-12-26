module

public import Growth1324.Lower.Analytic.Reference.SmallRoot
public import Growth1324.Lower.JoiningCell.PreorderRanks

/-! # Pure red coefficients count actual weighted forests

The inverse to an insertion removes the final root and puts its
children back as the suffix of the previous forest.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Finset
open Checker.Direct.Cuts (layer nodes nodes_join mem_layer)
noncomputable section

def degree (n : ℕ) := (layer (n+1)).filter (fun p ↦ nodes p = n)

def mass : Forest → ℝ
  | nil => 1
  | node c f => chosen.price c * mass c * mass f

def grow (a b : Forest) := a.join (node b nil)

def choices (n : ℕ) := (degree n).sigma fun a ↦ (splits a).toFinset

theorem degree_iff (f : Forest) (n : ℕ) : f ∈ degree n ↔ nodes f = n := by
  simp only [degree,mem_filter,mem_layer]
  omega

theorem zero_degree : degree 0 = {nil} := by
  ext f
  cases f <;> simp [degree_iff,nodes]

theorem choices_iff (p a b : Forest) (n : ℕ) :
    ⟨p,(a,b)⟩ ∈ choices n ↔ nodes p = n ∧ a.join b = p := by
  simp [choices,degree_iff,split_iff]

theorem grow_mirror (a b : Forest) : (grow a b).mirror = node b.mirror a.mirror := by
  rw [grow,mirror_join]
  rfl

theorem grow_nodes (a b : Forest) : nodes (grow a b) = nodes (a.join b)+1 := by
  simp only [grow,nodes_join,nodes]
  omega

theorem grow_inj {a b c d : Forest} (e : grow a b = grow c d) : a = c ∧ b = d := by
  have h := congrArg Forest.mirror e
  rw [grow_mirror,grow_mirror] at h
  exact ⟨by simpa using congrArg Forest.mirror (node.inj h).2,
    by simpa using congrArg Forest.mirror (node.inj h).1⟩

theorem enumerate (n : ℕ) (G : Obs) :
    (∑ x ∈ choices n, G (grow x.2.1 x.2.2)) = ∑ p ∈ degree (n+1), G p := by
  refine sum_bij (fun x _ ↦ grow x.2.1 x.2.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨p,a,b⟩ h
    obtain ⟨hp,rfl⟩ := (choices_iff _ _ _ _).mp h
    exact (degree_iff _ _).mpr ((grow_nodes a b).trans (congrArg Nat.succ hp))
  · rintro ⟨p,a,b⟩ h ⟨q,c,d⟩ j e
    obtain ⟨rfl,rfl⟩ := grow_inj (a := a) (b := b) (c := c) (d := d) e
    obtain ⟨_,rfl⟩ := (choices_iff _ _ _ _).mp h
    obtain ⟨_,rfl⟩ := (choices_iff _ _ _ _).mp j
    rfl
  intro p hp
  rw [degree_iff] at hp
  cases e : p.mirror with
  | nil =>
    have he : p = nil := by simpa [Forest.mirror] using congrArg Forest.mirror e
    simp [he,nodes] at hp
  | node b a =>
    have he : grow a.mirror b.mirror = p := by
      have h : (grow a.mirror b.mirror).mirror = p.mirror := by simp [grow_mirror,e]
      simpa using congrArg Forest.mirror h
    refine ⟨⟨a.mirror.join b.mirror,(a.mirror,b.mirror)⟩,?_,he⟩
    rw [← he,grow_nodes] at hp
    exact (choices_iff _ _ _ _).mpr ⟨Nat.succ.inj hp,rfl⟩

theorem mass_join (a b : Forest) : mass (a.join b) = mass a * mass b := by
  induction a <;> simp_all [join,mass,mul_assoc]

theorem mass_grow (a b : Forest) :
    mass (grow a b) = mass (a.join b) * chosen.price b := by
  simp only [grow,mass_join,mass]
  ring

theorem coefficient (t : ℝ) (n : ℕ) (M : Obs) :
    chosen.level t (start nil) n M = ∑ p ∈ degree n, t^n * mass p * M p := by
  induction n generalizing M with
  | zero => simp [level,start,zero_degree,mass]
  | succ n ih =>
    rw [level,LinearMap.comp_apply,ih,← enumerate]
    unfold choices
    rw [sum_sigma]
    refine sum_congr rfl fun p _ ↦ ?_
    change t^n * mass p * (t * chosen.insert p M) = _
    rw [Weights.insert,cuts_sum,← List.sum_toFinset _ (split_nodup p),mul_sum,mul_sum]
    apply sum_congr rfl
    rintro ⟨a,b⟩ hab
    have h := (split_iff p a b).mp (List.mem_toFinset.mp hab)
    subst p
    simp only [mass_grow,pow_succ]
    unfold grow
    ring

def coeff (s : ℝ) (n : ℕ) := ∑ f ∈ degree n, mass f * chosen.marker s f

theorem coeff_eq (t s : ℝ) (n : ℕ) :
    chosen.level t (start nil) n (chosen.marker s) = t^n * coeff s n := by
  simp only [coefficient,coeff,mul_sum,mul_assoc]

theorem coeff_nn {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) : 0 ≤ coeff s n := by
  have h := levels zero_le_one (start_pos nil) n _ (fun p ↦ (marker_bounds hs hs' p).1)
  simpa only [coeff_eq,one_pow,one_mul] using h

theorem physical {s t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    HasSum (fun n ↦ t^n * coeff s n) (u t / (1-k t*s)) := by
  rw [← pure_red ht ht' hs hs']
  simp_rw [← coeff_eq]
  exact (converges ht.le ht' (start_pos nil) hs hs').hasSum

end
end Domino.Motif.Eight
