module

public import Growth1324.Lower.Law.FixedSize.ChildWeights

/-! # Concatenation of the six red coordinates

A suffix equal to two leaves can cross a concatenation boundary,
in which case the entire right forest must be one leaf.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest
noncomputable section

structure Six where
  empty : ℝ
  single : ℝ
  val : ℝ
  l : ℝ
  tree : ℝ
  ll : ℝ

def Six.cat (f g : Six) : Six :=
  ⟨f.empty*g.empty,
   f.empty*g.single + f.single*g.empty,
   f.val*g.val,
   f.l*g.empty + f.val*g.l,
   f.tree*g.empty + f.val*g.tree,
   f.ll*g.empty + f.l*g.single + f.val*g.ll⟩

def iso (r f : Forest) : ℝ := if f = r then 1 else 0

namespace Weights
variable (w : Weights) (s : ℝ)

def factor (u : Forest) := 1 + w.basic u / w.x * s

def marker : Forest → ℝ
  | nil => 1
  | node u f => w.factor s u * marker f

def strip (r : Forest) : Forest → ℝ
  | nil => 0
  | node u f => iso r (node u f) + w.factor s u * strip r f

def basis (p : Forest) : Six :=
  ⟨iso nil p,iso leaf p,w.marker s p,w.strip s leaf p,w.strip s twig p,w.strip s two p⟩

private theorem match_node (u v f g : Forest) :
    iso (node u f) (node v g) = iso u v * iso f g := by
  simp only [iso,node.injEq]
  split_ifs <;> simp_all

def prepend (u : Forest) (v : Six) : Six :=
  ⟨0,iso nil u * v.empty,w.factor s u * v.val,
   iso nil u * v.empty + w.factor s u * v.l,
   iso leaf u * v.empty + w.factor s u * v.tree,
   iso nil u * v.single + w.factor s u * v.ll⟩

theorem basis_node (u f : Forest) :
    w.basis s (node u f) = w.prepend s u (w.basis s f) := by
  simp only [basis,prepend,marker,strip,leaf,twig,two,match_node,
    show iso nil (node u f) = 0 from rfl]

theorem prepend_cat (u : Forest) (f g : Six) :
    w.prepend s u (f.cat g) = (w.prepend s u f).cat g := by
  simp only [prepend,Six.cat,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem basis_join (f g : Forest) :
    w.basis s (f.join g) = (w.basis s f).cat (w.basis s g) := by
  induction f with
  | nil =>
    simp [basis,iso,marker,strip,leaf,Six.cat,join]
    exact ⟨rfl,rfl⟩
  | node u f _ ih => rw [join,basis_node,basis_node,ih,prepend_cat]

theorem marker_zero (p : Forest) : w.marker 0 p = 1 := by
  induction p <;> simp_all [marker,factor]

theorem slopes (hx : 0 < w.x) (hp : ∀ k, 0 < w.weight k) (p : Forest) :
    0 < w.basic p / w.x := by
  apply div_pos _ hx
  unfold basic
  split_ifs
  · exact hp 2
  · exact hp 3
  · exact hp 4
  · exact hp 5
  · exact hp 0

end Weights
end
end Domino.Motif.Eight
