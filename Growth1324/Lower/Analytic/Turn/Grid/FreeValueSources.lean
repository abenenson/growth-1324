module

public import Growth1324.Lower.Analytic.Turn.Station.OrderedPoints
public import Growth1324.Lower.Analytic.Turn.Grid.DirectionalSlots

/-! # Six-coordinate sources at an independent free value -/
@[expose] public section
namespace Domino.Motif.Eight.Short
open Station Filter Topology
noncomputable section
set_option maxHeartbeats 500000

variable (t z R W : ℝ)

def b0 := t*chosen.y*chosen.i
def c0 := t*chosen.o
def a1 := t*chosen.e*chosen.y
def b1 := t*t*chosen.y*chosen.h*chosen.c
def c1 := t*t*chosen.b*chosen.d

def ce := chosen.a + b0 t + c0 t
def ze := chosen.j + a1 t + b1 t + c1 t
def cs := t*(chosen.a + 2*(b0 t + c0 t))
def zs := t*(a1 t + 2*(b1 t + c1 t))

def alpha := chosen.a + a1 t*z
def lam := b0 t + b1 t*z
def mu := c0 t + c1 t*z
def value := (alpha t z + lam t z*R)*R + mu t z*W
def last := value t z R W + (lam t z + mu t z)*R
def tree := last t z R W + mu t z*R
def pair := last t z R W + (lam t z + mu t z)*R

/-- The empty and singleton equations use the two sources separately.
The final four coordinates use their combination at the free value. -/
structure Rows (Z C : Six) : Prop where
  emptyZ : Z.empty = ze t
  emptyC : C.empty = ce t
  singleZ : Z.single = zs t
  singleC : C.single = cs t
  val : z*Z.val + C.val = chosen.j*z + value t z R W
  l : z*Z.l + C.l = t*last t z R W
  branch : z*Z.tree + C.tree = t*t*chosen.y*tree t z R W
  ll : z*Z.ll + C.ll = t*t*pair t z R W

/-- No cancellation of the time parameter. In particular the crossing
term in concatenation contributes to the final coordinate. -/
theorem sources (s : ℝ) :
    Rows t z (pureValue s t) (cutValue s t) (lastSix s t) (wholeSix s t) := by
  constructor <;>
    simp only [lastSix,wholeSix,twigSix,twoSix,oneSix,leafSix,pureSix,restore,unitSix,
      Six.plus,Six.scale,Six.withStart,Six.cat,pair,tree,last,value,alpha,lam,mu,
      ze,ce,zs,cs,a1,b1,c1,b0,c0] <;> ring

/-- Dropping the singleton cross term would fail even at unit inputs. -/
theorem crossingControl :
    let r := restore 1 1 unitSix
    (r.cat r).ll ≠ r.ll*r.empty + r.val*r.ll := by
  norm_num [Six.cat,restore,unitSix]

end
end Domino.Motif.Eight.Short
