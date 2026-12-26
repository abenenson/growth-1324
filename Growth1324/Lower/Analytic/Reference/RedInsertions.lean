module

public import Growth1324.Lower.Analytic.Reference.RedCoordinates

/-! # One red insertion at each root gap

Split into the roots retained on the left and the suffix taken as
children. Include both end gaps. The summation is over actual cuts
and the argument of the observable is the resulting forest.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest
noncomputable section

def cuts : Forest → (Forest → Forest → ℝ) → ℝ
  | nil, F => F nil nil
  | node u f, F => F nil (node u f) + cuts f (fun p q ↦ F (node u p) q)

def splits : Forest → List (Forest × Forest)
  | nil => [(nil,nil)]
  | node u f => (nil,node u f) :: (splits f).map (fun a ↦ (node u a.1,a.2))

theorem split_iff (p a b : Forest) : (a,b) ∈ splits p ↔ a.join b = p := by
  induction p generalizing a with
  | nil =>
    cases a <;> simp [splits,join]
  | node u f _ ih =>
    cases a <;> simp [splits,join,ih,eq_comm,and_comm]

theorem split_nodup (p : Forest) : (splits p).Nodup := by
  induction p with
  | nil => simp [splits]
  | node u f _ ih =>
    rw [splits,List.nodup_cons]
    refine ⟨by simp,ih.map ?_⟩
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp

theorem cuts_sum (p : Forest) (F : Forest → Forest → ℝ) :
    cuts p F = ((splits p).map fun a ↦ F a.1 a.2).sum := by
  induction p generalizing F with
  | nil => simp [splits,cuts]
  | node u f _ ih => simp [cuts,ih,splits,Function.comp_def]

namespace Weights
variable (w : Weights) (s : ℝ)

def insert (p : Forest) (F : Forest → ℝ) :=
  cuts p fun a b ↦ w.price b * F (a.join (node b nil))

theorem cuts_scale (p : Forest) (F : Forest → Forest → ℝ) (k : ℝ) :
    cuts p (fun a b ↦ k * F a b) = k * cuts p F := by
  induction p generalizing F with
  | nil => rfl
  | node u f _ ih =>
    rw [cuts,cuts,mul_add,ih (fun a b ↦ F (node u a) b)]

theorem right_empty (p : Forest) (F : Forest → ℝ) :
    cuts p (fun a b ↦ F a * iso nil b) = F p := by
  induction p generalizing F with
  | nil => simp [cuts,iso]
  | node u f _ ih =>
    rw [cuts,ih (fun a ↦ F (node u a))]
    simp [iso]

theorem right_leaf (p : Forest) :
    cuts p (fun a b ↦ w.marker s a * iso leaf b) = w.strip s leaf p := by
  induction p with
  | nil => simp [cuts,iso,leaf,strip]
  | node u f _ ih =>
    simp only [cuts,marker,strip,one_mul,mul_assoc]
    rw [cuts_scale f (fun a b ↦ w.marker s a * iso leaf b),ih]

theorem insert_empty (p : Forest) : w.insert p (iso nil) = 0 := by
  have h : (fun a b ↦ w.price b * iso nil (a.join (node b nil))) =
      (fun (_ b : Forest) ↦ (0:ℝ) * iso nil b) := by
    funext a b
    cases a <;> simp [iso,join]
  rw [insert,h,right_empty]

theorem insert_single (p : Forest) : w.insert p (iso leaf) = iso nil p := by
  have h : (fun a b ↦ w.price b * iso leaf (a.join (node b nil))) =
      (fun a b ↦ iso nil a * iso nil b) := by
    funext a b
    cases a with
    | nil => cases b <;> simp [iso,join,price,leaf]
    | node u f => cases f <;> simp [iso,join,leaf]
  rw [insert,h,right_empty]

theorem insert_l (p : Forest) : w.insert p (w.strip s leaf) = w.marker s p := by
  have h : (fun a b ↦ w.price b * w.strip s leaf (a.join (node b nil))) =
      (fun a b ↦ w.marker s a * iso nil b) := by
    funext a b
    have eq := congrArg Six.l (w.basis_join s a (node b nil))
    simp only [basis,Six.cat] at eq
    rw [eq]
    cases b <;> simp [iso,strip,leaf,price]
  rw [insert,h,right_empty]

theorem insert_ll (p : Forest) : w.insert p (w.strip s two) = w.strip s leaf p := by
  have h : (fun a b ↦ w.price b * w.strip s two (a.join (node b nil))) =
      (fun a b ↦ w.strip s leaf a * iso nil b) := by
    funext a b
    have eq := congrArg Six.ll (w.basis_join s a (node b nil))
    simp only [basis,Six.cat] at eq
    rw [eq]
    cases b <;> simp [iso,strip,two,leaf,price]
  rw [insert,h,right_empty]

theorem insert_tree (p : Forest) :
    w.insert p (w.strip s twig) = w.y * w.strip s leaf p := by
  have h : (fun a b ↦ w.price b * w.strip s twig (a.join (node b nil))) =
      (fun a b ↦ w.y * (w.marker s a * iso leaf b)) := by
    funext a b
    have eq := congrArg Six.tree (w.basis_join s a (node b nil))
    simp only [basis,Six.cat] at eq
    rw [eq]
    by_cases eb : b = leaf
    · subst b
      simp [iso,strip,twig,price,basic,bonus,leaf,y]
    simp [iso,strip,twig,eb]
  rw [insert,h,cuts_scale p (fun a b ↦ w.marker s a * iso leaf b),right_leaf]

theorem insert_marker (u f : Forest) :
    w.insert (node u f) (w.marker s) =
      w.price (node u f) * w.factor s (node u f) + w.factor s u * w.insert f (w.marker s) := by
  unfold insert
  rw [cuts,← cuts_scale]
  simp only [join,marker,mul_one,mul_left_comm]

end Weights
end
end Domino.Motif.Eight
