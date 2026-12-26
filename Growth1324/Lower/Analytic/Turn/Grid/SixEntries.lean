module

public import Growth1324.Lower.Analytic.Turn.Grid.DerivativeRules

/-! # Six spatial entries with one shared mixed enclosure -/
@[expose] public section
namespace Domino.Motif.Eight.Spatial
open Station Compact Filter Topology
set_option maxHeartbeats 500000

variable {p : ℕ} {a b : Compact.Cell p} {r s : ℝ}

/-- `Bound a r` requires both a true validity bit and containment of `r` at the cell's scale. -/
structure Bound (a : Compact.Cell p) (r : ℝ) : Prop where
  ok : a.ok = true
  mem : a.Holds r

theorem Bound.add (h : Bound a r) (k : Bound b s) : Bound (a+b) (r+s) := by
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h.ok,k.ok⟩,h.mem.add k.mem⟩

theorem Bound.neg (h : Bound a r) : Bound (-a) (-r) := by
  exact ⟨h.ok,h.mem.neg⟩

theorem Bound.sub (h : Bound a r) (k : Bound b s) : Bound (a-b) (r-s) := by
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h.ok,k.ok⟩,h.mem.sub k.mem⟩

theorem Bound.mul (h : Bound a r) (k : Bound b s) : Bound (a*b) (r*s) := by
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h.ok,k.ok⟩,h.mem.mul k.mem⟩

theorem Bound.div (h : Bound a r) (k : Bound b s) (d : 0 < b.lo) : Bound (a/b) (r/s) := by
  exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h.ok,k.ok⟩,
    decide_eq_true d⟩,h.mem.divPositive k.mem d⟩

theorem zeroBound : Bound (Compact.Cell.zero (p := p)) 0 := by
  exact ⟨rfl,by simp [Compact.Cell.Holds,Compact.Cell.zero,Compact.Cell.constant]⟩

theorem oneBound : Bound (Compact.Cell.one (p := p)) 1 := by
  exact ⟨rfl,by simp [Compact.Cell.Holds,Compact.Cell.one,Compact.Cell.constant]⟩

structure Jet (p : ℕ) where
  v : Compact.Cell p
  s : Compact.Cell p
  z : Compact.Cell p
  ss : Compact.Cell p
  sz : Compact.Cell p
  zz : Compact.Cell p
  deriving DecidableEq

def Jet.d (a : Jet p) (i : Bool) := if i then a.s else a.z
def Jet.dd (a : Jet p) (i j : Bool) :=
  if i then (if j then a.ss else a.sz) else (if j then a.sz else a.zz)

def pack (v : Compact.Cell p) (d : Bool → Compact.Cell p) (e : Bool → Bool → Compact.Cell p) : Jet p :=
  ⟨v,d true,d false,e true true,e true false,e false false⟩

instance : Add (Jet p) := ⟨fun x y ↦ pack (x.v+y.v)
  (fun i ↦ x.d i+y.d i) (fun i j ↦ x.dd i j+y.dd i j)⟩
instance : Neg (Jet p) := ⟨fun x ↦ pack (-x.v)
  (fun i ↦ -x.d i) (fun i j ↦ -x.dd i j)⟩
instance : Sub (Jet p) := ⟨fun x y ↦ x + -y⟩

instance : Mul (Jet p) := ⟨fun x y ↦ pack (x.v*y.v)
  (fun i ↦ x.d i*y.v+x.v*y.d i)
  (fun i j ↦ (x.dd i j*y.v+x.v*y.dd i j)+(x.d i*y.d j+x.d j*y.d i))⟩

instance : Div (Jet p) := ⟨fun x y ↦
  let q := x.v/y.v
  let d := fun i ↦ (x.d i-q*y.d i)/y.v
  pack q d (fun i j ↦ (x.dd i j-q*y.dd i j-(d i*y.d j+d j*y.d i))/y.v)⟩

/-- One physical mixed slot must enclose both ordered derivatives. -/
structure Tracks (x : Point) (u : Jet p) (f : Pilot.Fn) : Prop where
  an : AnalyticAt ℝ f x
  val : Bound u.v (f x)
  first : ∀ i, Bound (u.d i) (part i f x)
  second : ∀ i j, Bound (u.dd i j) (part j (part i f) x)

variable {x : Point} {f g : Pilot.Fn} {u v : Jet p}

theorem Tracks.transfer (h : Tracks x u f) (e : f =ᶠ[𝓝 x] g) : Tracks x u g := by
  refine ⟨h.an.congr e,?_,?_,?_⟩
  · rw [← e.eq_of_nhds]
    exact h.val
  · intro i
    rw [← (Pilot.part_congr i e).eq_of_nhds]
    exact h.first i
  intro i j
  rw [← (Pilot.part_congr j (Pilot.part_congr i e)).eq_of_nhds]
  exact h.second i j

theorem pack_tracks {d : Bool → Compact.Cell p} {e : Bool → Bool → Compact.Cell p}
    (hf : AnalyticAt ℝ f x) (hv : Bound a (f x))
    (hd : ∀ i, Bound (d i) (part i f x))
    (he : ∀ i j, Bound (e i j) (part j (part i f) x))
    (swap : e true false = e false true) : Tracks x (pack a d e) f := by
  refine ⟨hf,hv,fun i ↦ ?_,fun i j ↦ ?_⟩
  · cases i <;> exact hd _
  have same : (pack a d e).dd i j = e i j := by
    cases i <;> cases j <;> first | rfl | exact swap
  rw [same]
  exact he i j

theorem cellComm (a b : Compact.Cell p) : a+b = b+a := by
  change Compact.Cell.plus a b = Compact.Cell.plus b a
  simp only [Compact.Cell.plus,add_comm, Bool.and_comm]

theorem Tracks.add (h : Tracks x u f) (k : Tracks x v g) :
    Tracks x (u+v) (fun y ↦ f y+g y) := by
  apply pack_tracks (h.an.add k.an) (h.val.add k.val)
  · intro i
    erw [addOne h.an k.an]
    exact (h.first i).add (k.first i)
  · intro i j
    erw [addTwo h.an k.an]
    exact (h.second i j).add (k.second i j)
  rfl

theorem Tracks.neg (h : Tracks x u f) : Tracks x (-u) (fun y ↦ -f y) := by
  apply pack_tracks h.an.neg h.val.neg
  · intro i
    erw [negOne]
    exact (h.first i).neg
  · intro i j
    erw [negTwo]
    exact (h.second i j).neg
  rfl

theorem Tracks.sub (h : Tracks x u f) (k : Tracks x v g) :
    Tracks x (u-v) (fun y ↦ f y-g y) := by
  exact (h.add k.neg).transfer (Eventually.of_forall fun _ ↦ (sub_eq_add_neg _ _).symm)
/-- Multiplying two tracking jets encloses the product and its first and second spatial partials, with both mixed orders in one cell. -/
theorem Tracks.mul (h : Tracks x u f) (k : Tracks x v g) :
    Tracks x (u*v) (fun y ↦ f y*g y) := by
  apply pack_tracks (h.an.mul k.an) (h.val.mul k.val)
  · intro i
    erw [mulOne h.an k.an]
    exact ((h.first i).mul k.val).add (h.val.mul (k.first i))
  · intro i j
    erw [mulTwo h.an k.an]
    exact (((h.second i j).mul k.val).add (h.val.mul (k.second i j))).add
      (((h.first i).mul (k.first j)).add ((h.first j).mul (k.first i)))
  rw [cellComm (u.d true * v.d false)]
  rfl
/-- With a strictly positive lower bound in the denominator's value cell, the quotient jet tracks the quotient and its first and second spatial derivatives. -/
theorem Tracks.div (h : Tracks x u f) (k : Tracks x v g) (d : 0 < v.v.lo) :
    Tracks x (u/v) (fun y ↦ f y/g y) := by
  have pos := k.val.mem.pos d
  have q := h.val.div k.val d
  have first (i : Bool) :
      Bound ((u.d i-u.v/v.v*v.d i)/v.v) (part i (fun y ↦ f y/g y) x) := by
    rw [divOne h.an k.an pos]
    exact ((h.first i).sub (q.mul (k.first i))).div k.val d
  apply pack_tracks (h.an.div k.an pos.ne') q first
  · intro i j
    erw [divTwo h.an k.an pos]
    exact (((h.second i j).sub (q.mul (k.second i j))).sub
      (((first i).mul (k.first j)).add ((first j).mul (k.first i)))).div k.val d
  rw [cellComm (((u.d true-u.v/v.v*v.d true)/v.v)*v.d false)]
  rfl

theorem noZeroDen (u v : Jet p) (bad : v.v.lo ≤ 0) : (u/v).v.ok = false := by
  change (u.v.ok && v.v.ok && decide (0 < v.v.lo)) = false
  simp [not_lt.mpr bad]

theorem sticky (u v : Jet p) (bad : v.v.ok = false) : (u*v).v.ok = false := by
  change (u.v.ok && v.v.ok) = false
  simp [bad]

end Domino.Motif.Eight.Spatial
