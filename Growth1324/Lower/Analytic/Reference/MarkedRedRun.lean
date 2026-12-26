module

public import Growth1324.Lower.Analytic.Reference.RedInsertions

/-! # Marker correction for a red run with eight child weights

The three exceptional new parents see the entire suffix, including
its own child bonus. Clearing the marker denominator retains the
identity at marker zero.
-/
@[expose] public section
namespace Domino.Motif.Eight.Weights
open Forest
noncomputable section
variable (w : Weights) (s t : ℝ)

def ell := 1+w.j/w.x
def m := w.a+w.e*w.y/w.x
def leafExtra := w.a+s*w.m
def treeExtra := w.i*(1+s)+s*w.h*w.c/w.x
def twoExtra := w.o*(1+s)+s*w.b*w.d/w.x

def dt := t*w.treeExtra s
def dll := t*w.twoExtra s
def dl := t*w.leafExtra s + t*(w.y*w.dt s t+w.dll s t)
def cs := w.x*t*(1+1/s)
def H := 1-t*(1+w.ell*s)-t*w.dl s t
def J (f : Six) := f.val + w.dl s t*f.l + w.dt s t*f.tree + w.dll s t*f.ll

theorem new_parent (hx : w.x ≠ 0) (u f : Forest) :
    w.price (node u f) * w.factor s (node u f) = w.basic u * (1+s) +
      w.leafExtra s * iso leaf (node u f) + w.treeExtra s * iso twig (node u f) +
      w.twoExtra s * iso two (node u f) := by
  by_cases h : node u f = leaf
  · obtain ⟨rfl,rfl⟩ := node.inj h
    simp [price,bonus,basic,factor,leafExtra,m,y,iso,two,twig,leaf]
    field_simp
    ring
  by_cases j : node u f = twig
  · obtain ⟨rfl,rfl⟩ := node.inj j
    simp [price,bonus,basic,factor,treeExtra,c,iso,two,twig,leaf]
    field_simp
    ring
  by_cases k : node u f = two
  · obtain ⟨rfl,rfl⟩ := node.inj k
    simp [price,bonus,basic,factor,twoExtra,d,iso,two,twig,leaf]
    field_simp
    ring
  have reg : w.basic (node u f) = w.x := by simp [basic,h,j,k]
  simp [price,bonus,factor,iso,h,j,k,reg,hx]

theorem insert_cleared (hx : w.x ≠ 0) (p : Forest) :
    s * w.insert p (w.marker s) =
      (s*(1+w.ell*s)+w.x*(1+s))*w.marker s p +
      s*(w.leafExtra s*w.strip s leaf p + w.treeExtra s*w.strip s twig p +
        w.twoExtra s*w.strip s two p) - w.x*(1+s) := by
  induction p with
  | nil =>
    simp [insert,cuts,join,marker,strip,price,factor,basic,ell]
    field_simp
    exact Or.inl trivial
  | node u f _ ih =>
    have h : s*w.basic u = w.x*(w.factor s u-1) := by
      rw [factor,add_sub_cancel_left,← mul_assoc,mul_div_cancel₀ _ hx,mul_comm]
    rw [insert_marker,new_parent w s hx,marker,strip,strip,strip]
    linear_combination w.factor s u * ih + (1+s) * h

theorem insert_value (hx : w.x ≠ 0) (hs : s ≠ 0) (p : Forest) :
    t * w.insert p (w.marker s) =
      (t*(1+w.ell*s)+w.cs s t)*w.marker s p +
      t*w.leafExtra s*w.strip s leaf p + w.dt s t*w.strip s twig p +
      w.dll s t*w.strip s two p - w.cs s t := by
  apply mul_left_cancel₀ hs
  rw [mul_left_comm s t,w.insert_cleared s hx,cs,dt,dll]
  field_simp
  ring

def L := w.ell+t*w.m+t^2*(w.i*w.y+w.o+(w.h*w.c*w.y+w.b*w.d)/w.x)
def U := 1-t*(1+w.x+t*w.a+t^2*(w.i*w.y+w.o))

theorem denominator (hs : s ≠ 0) :
    s * (w.H s t - w.cs s t) = s * w.U t - t * w.L t * s^2 - w.x*t := by
  unfold H cs dl dt dll leafExtra treeExtra twoExtra U L
  rw [div_eq_mul_inv (1:ℝ) s]
  simp only [div_eq_mul_inv]
  field_simp
  ring

end
end Domino.Motif.Eight.Weights
