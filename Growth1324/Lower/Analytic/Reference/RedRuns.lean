module

public import Growth1324.Lower.Analytic.Reference.MarkedRedRun

/-! # Sum all lengths of a red run

A level is obtained by one further red insertion. The initial linear
functional can in particular be evaluation on any starting forest.
-/
@[expose] public section
namespace Domino.Motif.Eight.Weights
open Forest
noncomputable section

abbrev Obs := Forest → ℝ
abbrev Input := Obs →ₗ[ℝ] ℝ

variable (w : Weights) (s t : ℝ) (F : Input)

def step : Obs →ₗ[ℝ] Obs where
  toFun M p := t * w.insert p M
  map_add' M N := by
    funext p
    simp [insert,cuts_sum,mul_add]
  map_smul' k M := by
    funext p
    simp [insert,cuts_sum,mul_left_comm,← List.sum_map_mul_left]

def level : ℕ → Input
  | 0 => F
  | n+1 => (level n).comp (w.step t)

def series (M : Obs) := ∑' n, w.level t F n M

def initial (B : Obs → ℝ) : Six :=
  ⟨B (iso nil),B (iso leaf),B (w.marker s),B (w.strip s leaf),
    B (w.strip s twig),B (w.strip s two)⟩

def run := w.initial s (w.series t F)

def Converges (M : Obs) := Summable fun n ↦ w.level t F n M

theorem shift (M : Obs) (h : w.Converges t F M) :
    w.series t F M = F M + w.series t F (w.step t M) :=
  h.tsum_eq_zero_add

theorem peel (M N : Obs) (k : ℝ) (eq : w.step t M = k • N)
    (hs : w.Converges t F N) :
    w.Converges t F M ∧ w.series t F M = F M + k * w.series t F N := by
  have h : w.Converges t F M := by
    apply (summable_nat_add_iff 1).mp
    simpa only [level,LinearMap.comp_apply,eq,map_smul,smul_eq_mul] using
      (show Summable (fun n ↦ k * w.level t F n N) from hs.mul_left k)
  refine ⟨h,?_⟩
  rw [w.shift t F M h,eq]
  simp only [series,map_smul,smul_eq_mul,tsum_mul_left]

theorem empty :
    w.Converges t F (iso nil) ∧ w.series t F (iso nil) = F (iso nil) := by
  have eq : w.step t (iso nil) = (0:ℝ) • (0:Obs) := by
    funext p
    change t * w.insert p (iso nil) = _
    simp [insert_empty]
  simpa using w.peel t F _ _ _ eq (by simp [Converges])

theorem single : (w.run s t F).single = (w.initial s F).single + t*(w.initial s F).empty := by
  have eq : w.step t (iso leaf) = t • iso nil := by
    funext p
    exact congrArg (t * ·) (w.insert_single p)
  exact (w.peel t F _ _ _ eq (w.empty t F).1).2.trans (by rw [(w.empty t F).2]; rfl)

theorem last (h : w.Converges t F (w.marker s)) :
    w.Converges t F (w.strip s leaf) ∧
    w.series t F (w.strip s leaf) = F (w.strip s leaf) + t * w.series t F (w.marker s) :=
  w.peel t F _ _ _ (funext fun p ↦ congrArg (t * ·) (w.insert_l s p)) h

theorem double (h : w.Converges t F (w.marker s)) :
    w.Converges t F (w.strip s two) ∧
    w.series t F (w.strip s two) = F (w.strip s two) + t * w.series t F (w.strip s leaf) :=
  w.peel t F _ _ _ (funext fun p ↦ congrArg (t * ·) (w.insert_ll s p)) (w.last s t F h).1

theorem tree (h : w.Converges t F (w.marker s)) :
    w.Converges t F (w.strip s twig) ∧
    w.series t F (w.strip s twig) = F (w.strip s twig) + t*w.y*w.series t F (w.strip s leaf) := by
  have eq : w.step t (w.strip s twig) = (t*w.y) • w.strip s leaf := by
    funext p
    change t * w.insert p (w.strip s twig) = t*w.y*w.strip s leaf p
    rw [insert_tree,mul_assoc]
  exact w.peel t F _ _ _ eq (w.last s t F h).1

theorem step_eq (hx : w.x ≠ 0) (hs : s ≠ 0) :
    w.step t (w.marker s) = (t*(1+w.ell*s)+w.cs s t) • w.marker s +
      (t*w.leafExtra s) • w.strip s leaf + w.dt s t • w.strip s twig +
      w.dll s t • w.strip s two - w.cs s t • w.marker 0 := by
  funext p
  simpa only [step,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,marker_zero,mul_one] using w.insert_value s t hx hs p

theorem value_rec (hx : w.x ≠ 0) (hs : s ≠ 0)
    (h : w.Converges t F (w.marker s)) (h0 : w.Converges t F (w.marker 0)) :
    w.series t F (w.marker s) = F (w.marker s) +
      ((t*(1+w.ell*s)+w.cs s t) * w.series t F (w.marker s) +
        t*w.leafExtra s * w.series t F (w.strip s leaf) +
        w.dt s t * w.series t F (w.strip s twig) +
        w.dll s t * w.series t F (w.strip s two) -
        w.cs s t * w.series t F (w.marker 0)) := by
  have hl := (w.last s t F h).1
  have ht := (w.tree s t F h).1
  have hd := (w.double s t F h).1
  refine (w.shift t F _ h).trans ?_
  rw [w.step_eq s t hx hs]
  congr 1
  simp only [series,map_add,map_sub,map_smul,smul_eq_mul]
  exact (((((h.hasSum.mul_left _).add (hl.hasSum.mul_left _)).add
    (ht.hasSum.mul_left _)).add (hd.hasSum.mul_left _)).sub (h0.hasSum.mul_left _)).tsum_eq

/-- All run lengths, with intermediate coordinate convergence deduced
from convergence of the two marker series. -/
theorem red_run (hx : w.x ≠ 0) (hs : s ≠ 0)
    (h : w.Converges t F (w.marker s)) (h0 : w.Converges t F (w.marker 0)) :
    (w.H s t - w.cs s t) * (w.run s t F).val =
      w.J s t (w.initial s F) - w.cs s t * (w.run 0 t F).val := by
  have eqn := w.value_rec s t F hx hs h h0
  rw [(w.tree s t F h).2,(w.double s t F h).2,(w.last s t F h).2] at eqn
  simp only [H,run,J,initial,dl]
  linear_combination eqn

end
end Domino.Motif.Eight.Weights
