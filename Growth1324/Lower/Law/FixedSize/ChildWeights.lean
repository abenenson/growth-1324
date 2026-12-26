module

public import Growth1324.Lower.Law.FixedSize.WeightChange

/-! # Eight disjoint weights on ordered child forests

Read the first root in red order. In blue order the same inspection
uses the last root. Three bonuses depend on the entire child list.
In particular the two leaves must be the only two roots.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Real Finset
noncomputable section

structure Weights where
  x : ℝ
  j : ℝ
  a : ℝ
  e : ℝ
  h : ℝ
  b : ℝ
  i : ℝ
  o : ℝ

def chosen : Weights :=
  ⟨7265/10000,-2104/10000,2490/10000,-1581/10000,
    -794/10000,-726/10000,1805/10000,1063/10000⟩

def leaf := node nil nil
def twig := node leaf nil
def two := node nil leaf

def kind (c f : Forest) : Fin 8 :=
  if c = nil then (if f = nil then 1 else if f = leaf then 7 else 2)
  else if c = leaf then (if f = nil then 6 else 3)
  else if c = twig then 4 else if c = two then 5 else 0

namespace Weights
variable (w : Weights)

def y := w.x+w.j+w.a
def c := w.x+w.e+w.i
def d := w.x+w.j+w.o

def weight : Fin 8 → ℝ :=
  ![w.x,w.y,w.x+w.j,w.x+w.e,w.x+w.h,w.x+w.b,w.c,w.d]

def basic (u : Forest) :=
  if u = nil then w.x+w.j else if u = leaf then w.x+w.e else
  if u = twig then w.x+w.h else if u = two then w.x+w.b else w.x

def bonus (f : Forest) :=
  if f = leaf then w.a else if f = twig then w.i else if f = two then w.o else 0

def price : Forest → ℝ
  | nil => 1
  | node u f => w.basic u + w.bonus (node u f)

def blue (p : Forest) := w.price p.mirror

def cost (k : Fin 8) := log (1 / w.weight k)

def tag (p : Forest) (k : Fin 8) : ℝ :=
  match p.mirror with
  | nil => 0
  | node u f => if kind u f = k then 1 else 0

theorem classify (u f : Forest) : w.price (node u f) = w.weight (kind u f) := by
  by_cases hu : u = nil
  · subst u
    by_cases hf : f = nil
    · subst f
      simp [price,basic,bonus,kind,weight,y,leaf]
    by_cases fl : f = leaf
    · subst f
      simp [price,basic,bonus,kind,weight,d,two,twig,leaf]
    simp [price,basic,bonus,kind,weight,two,twig,leaf,hf,show f ≠ node nil nil from fl]
  by_cases hl : u = leaf
  · subst u
    by_cases hf : f = nil <;> simp [price,basic,bonus,kind,weight,c,two,twig,leaf,hf]
  simp only [price,basic,bonus,kind,hu,hl,ite_false]
  have n : node u f ≠ leaf := by simp [leaf,hu]
  have t : node u f ≠ twig := by simp [twig,hl]
  have z : node u f ≠ two := by simp [two,hu]
  simp only [n,t,z,ite_false,add_zero]
  split_ifs <;> simp [weight]

theorem internal_cost (p : Forest) :
    (∑ k, w.cost k * tag p k) = - log (w.blue p) := by
  unfold tag blue
  cases p.mirror with
  | nil => simp [price]
  | node u f =>
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,classify]
    simp [cost]

private theorem mirror_eq {f g : Forest} (h : g.mirror = g) : f.mirror = g ↔ f = g := by
  constructor
  · intro e
    simpa only [Forest.mirror_mirror,h] using congrArg Forest.mirror e
  · rintro rfl
    exact h

theorem blue_snoc (f u : Forest) :
    w.blue (f.join (node u nil)) = w.weight (kind u f) := by
  rw [blue,mirror_join]
  change w.price (node u.mirror f.mirror) = _
  have en : nil.mirror = nil := rfl
  have el : leaf.mirror = leaf := rfl
  have et : twig.mirror = twig := rfl
  have ez : two.mirror = two := rfl
  simp only [classify,kind,mirror_eq en,mirror_eq el,mirror_eq et,mirror_eq ez]

end Weights

theorem prices :
    chosen.weight = ![7265/10000,7651/10000,5161/10000,5684/10000,
      6471/10000,6539/10000,7489/10000,6224/10000] := by
  funext k
  fin_cases k <;> norm_num [Weights.weight,Weights.y,Weights.c,Weights.d,chosen]

theorem positive (p : Forest) : 0 < chosen.price p := by
  cases p with
  | nil => exact zero_lt_one
  | node u f =>
    rw [Weights.classify,prices]
    generalize kind u f = k
    fin_cases k <;> norm_num

end
end Domino.Motif.Eight
