module

public import Growth1324.Lower.Analytic.Turn.Grid.FreeValueSources

/-! # Recover the compact real kernel without imposing either stationary equation -/
@[expose] public section
namespace Domino.Motif.Eight.Short
open Station Filter Topology
noncomputable section
set_option maxHeartbeats 500000

def P (t y : ℝ) := 1-t*chosen.x*y
def q (t : ℝ) := (1+t*(u t*ze t+ce t))/P t (u t)
def D (t y : ℝ) := 1-t*q t-t*(chosen.x+t*ze t)*y
def single (t : ℝ) :=
  t*((1-t*q t)*(u t*zs t+cs t)+t*u t*(chosen.x*q t+ze t))/D t (u t)

def f (t z R W : ℝ) := (1+t*(chosen.j*z+value t z R W))/P t z
def ellRow (t z R W : ℝ) := t*z/D t z*(P t z+t*t*last t z R W)

def dTree (s t : ℝ) :=
  t*(chosen.i+s*(chosen.i+chosen.h*chosen.c/chosen.x))
def dPair (s t : ℝ) :=
  t*(chosen.o+s*(chosen.o+chosen.b*chosen.d/chosen.x))

def top (s t z R W : ℝ) :=
  let a := dTree s t
  let b := dPair s t
  ellRow t z R W*(P t z*(chosen.y*a+b)+b*(single t+t*z*zs t)) +
    t*z*t*t*(chosen.y*a*tree t z R W+b*pair t z R W)

def evaluate (s t z R W : ℝ) :=
  1+t*z*f t z R W+t*(chosen.a+s*chosen.m)*ellRow t z R W+
    t*top s t z R W/D t z-(1-t*(1+chosen.ell*s))*z

def shortK (x : Point) :=
  evaluate (S x) (T x) (Y x) (pureValue (S x) (T x)) (cutValue (S x) (T x))

theorem simple (t y : ℝ) : simpleDen t y = P t y := by
  unfold simpleDen P
  ring

variable {t z R W : ℝ} {Z C : Six}

theorem Rows.empty (r : Rows t z R W Z C) : q0 t (u t) Z C = q t := by
  rw [q0,simpleQ,r.emptyZ,r.emptyC,simple,q]

theorem Rows.den (r : Rows t z R W Z C) (y : ℝ) :
    coupledDen t y (q0 t (u t) Z C) Z.empty = D t y := by
  rw [coupled_eq,r.empty,r.emptyZ,D]
  ring

theorem Rows.singleton (r : Rows t z R W Z C) :
    q1 t (u t) Z C = single t := by
  rw [q1,solveQ,r.den,r.empty,r.singleZ,r.singleC,r.emptyZ,single]
  ring

theorem Rows.free (r : Rows t z R W Z C) :
    simpleQ t z Z.val C.val = f t z R W := by
  rw [simpleQ,r.val,simple,f]

theorem Rows.leaf (r : Rows t z R W Z C) :
    aL t (u t) z Z C = ellRow t z R W := by
  rw [aL,solveA,r.den,r.l,simple,ellRow]
  ring

/-- Use the same determinant in both rows. The singleton has already been
solved at u, and the coefficient of its product with the leaf reduces to one. -/
theorem Rows.tail (r : Rows t z R W Z C) (s : ℝ) :
    chosen.dt s t*aTree t (u t) z Z C + chosen.dll s t*aTwo t (u t) z Z C =
      t*top s t z R W/D t z := by
  have a : chosen.dt s t = dTree s t := by
    unfold Weights.dt Weights.treeExtra dTree
    ring
  have b : chosen.dll s t = dPair s t := by
    unfold Weights.dll Weights.twoExtra dPair
    ring
  dsimp only [aTree,aTwo,solveA]
  rw [a,b,r.den,r.leaf,r.singleton,r.branch,add_assoc _ (z*Z.ll) C.ll,r.ll,r.singleZ,simple]
  unfold top P
  ring

/-- Algebraic recovery is global, even with total real division. -/
theorem kernel_eq (x : Point) : kernel8 x = shortK x := by
  rcases x with ⟨s,t,z⟩
  have r := sources t z s
  rw [decompose]
  dsimp only [remainder,shortK,S,T,Y]
  rw [add_assoc _ (chosen.dt s t * _) (chosen.dll s t * _),r.tail,r.free,r.leaf]
  unfold evaluate Weights.leafExtra
  ring

theorem shortGerm (x : Point) : kernel8 =ᶠ[𝓝 x] shortK := by
  exact Filter.Eventually.of_forall kernel_eq

/-- The actual divisors of the compact expression are positive on the rectangle. -/
theorem pivots {x : Point} (h : x ∈ rect) :
    0 < P (T x) (u (T x)) ∧ 0 < P (T x) (Y x) ∧ 0 < 1-T x*q (T x) ∧
    0 < D (T x) (u (T x)) ∧ 0 < D (T x) (Y x) := by
  have r := sources (T x) (Y x) (S x)
  rw [← simple,← simple,← r.den,← r.den,← r.empty]
  exact ⟨safe_rect.e x h,safe_rect.v x h,safe_rect.a x h,safe_rect.de x h,safe_rect.dv x h⟩

end
end Domino.Motif.Eight.Short
