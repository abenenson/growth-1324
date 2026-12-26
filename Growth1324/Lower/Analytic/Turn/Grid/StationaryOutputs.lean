module

public import Growth1324.Lower.Analytic.Turn.Grid.SixEntries

/-! # Spatial input semantics and actual stationary outputs -/
@[expose] public section
namespace Domino.Motif.Eight.Spatial
open Station Compact Filter Topology
set_option maxHeartbeats 500000

variable {p : ℕ} {x : Point} {u : Spatial.Jet p} {c : Compact.Cell p} {r : ℝ}

def flat (v : Compact.Cell p) : Spatial.Jet p :=
  pack v (fun _ ↦ Compact.Cell.zero) (fun _ _ ↦ Compact.Cell.zero)

def coordinate (v : Compact.Cell p) (i : Bool) : Spatial.Jet p :=
  pack v (fun j ↦ if i = j then Compact.Cell.one else Compact.Cell.zero) (fun _ _ ↦ Compact.Cell.zero)

theorem fixed (h : Bound c r) : Tracks x (flat c) (fun _ ↦ r) := by
  apply pack_tracks analyticAt_const h
  · intro i
    simpa [part] using (zeroBound (p := p))
  · intro i j
    rw [show part i (fun _ ↦ r) = fun _ ↦ 0 by funext y; simp [part]]
    simp [part]
    exact zeroBound
  rfl

theorem time {g : ℝ → ℝ} (a : AnalyticAt ℝ g (T x)) (h : Bound c (g (T x))) :
    Tracks x (flat c) (fun y ↦ g (T y)) := by
  have ht : AnalyticAt ℝ T x := dt'.analyticAt _
  apply pack_tracks (f := fun y ↦ g (T y)) (a.comp ht) h
  · intro i
    rw [(Short.spatialZero a i).eq_of_nhds]
    exact zeroBound
  · intro i j
    rw [(Short.spatialSlots a i j).2.eq_of_nhds]
    exact zeroBound
  rfl

theorem size (h : Bound c (T x)) : Tracks x (flat c) T := by
  exact time (g := fun y ↦ y) analyticAt_id h

theorem marker (h : Bound c (S x)) : Tracks x (coordinate c true) S := by
  have d : ∀ i y, part i S y = if i then 1 else 0 := by
    intro i y
    change fderiv ℝ ds y _ = _
    rw [ds.hasFDerivAt.fderiv]
    cases i <;> rfl
  apply pack_tracks (f := S) (ds.analyticAt _) h
  · intro i
    rw [d]
    cases i
    · exact zeroBound
    exact oneBound
  · intro i j
    rw [funext (d i)]
    simp [part]
    exact zeroBound
  rfl

theorem free (h : Bound c (Y x)) : Tracks x (coordinate c false) Y := by
  have d : ∀ i y, part i Y y = if i then 0 else 1 := by
    intro i y
    change fderiv ℝ dy y _ = _
    rw [dy.hasFDerivAt.fderiv]
    cases i <;> rfl
  apply pack_tracks (f := Y) (dy.analyticAt _) h
  · intro i
    rw [d]
    cases i
    · exact oneBound
    exact zeroBound
  · intro i j
    rw [funext (d i)]
    simp [part]
    exact zeroBound
  rfl

structure Output (p : ℕ) where
  fs : Compact.Cell p
  fz : Compact.Cell p
  gs : Compact.Cell p
  gz : Compact.Cell p

def read (s t a : Compact.Cell p) (v : Spatial.Jet p) : Output p :=
  let b := Compact.Cell.one+s
  let m := s*b
  ⟨a*t+v.z+s*v.sz,s*v.zz,(b+b)*v.s+m*v.ss,v.z+m*v.sz⟩

structure Encloses (x : Point) (d : Output p) : Prop where
  fs : Bound d.fs (part true F x)
  fz : Bound d.fz (part false F x)
  gs : Bound d.gs (part true G x)
  gz : Bound d.gz (part false G x)
/-- In `Short.region`, bounds for the marker, time and weight `chosen.x` and a jet tracking `Short.explicitK` enclose both spatial partials of each stationary equation. -/
theorem outputs {s t a : Compact.Cell p} (hx : x ∈ Short.region)
    (hs : Bound s (S x)) (ht : Bound t (T x)) (ha : Bound a chosen.x)
    (h : Tracks x u Short.explicitK) : Encloses x (read s t a u) := by
  have b := oneBound.add hs
  have m := hs.mul b
  obtain ⟨fs,fz⟩ := Short.firstPartials hx
  obtain ⟨gs,gz⟩ := Short.secondPartials hx
  constructor
  · rw [fs]
    exact ((ha.mul ht).add (h.first false)).add (hs.mul (h.second false true))
  · rw [fz]
    exact hs.mul (h.second false false)
  · rw [gs,two_mul]
    exact ((b.add b).mul (h.first true)).add (m.mul (h.second true true))
  rw [gz]
  exact (h.first false).add (m.mul (h.second true false))

theorem kernelOutputs {s t a : Compact.Cell p} (hx : x ∈ Short.region)
    (hs : Bound s (S x)) (ht : Bound t (T x)) (ha : Bound a chosen.x)
    (h : Tracks x u kernel8) : Encloses x (read s t a u) := by
  exact outputs hx hs ht ha (h.transfer (Short.explicitGerm hx))

/-- A conditional invariant of expressions built from the certified inputs.
The primal validity bit includes every division guard along its dependencies. -/
def Checked (x : Point) (a : Spatial.Jet p) (f : Pilot.Fn) :=
  a.v.ok = true → Tracks x a f

variable {v : Spatial.Jet p} {f g : Pilot.Fn}

theorem Tracks.checked (h : Tracks x u f) : Checked x u f := by
  exact fun _ ↦ h

theorem Checked.add (a : Checked x u f) (b : Checked x v g) :
    Checked x (u+v) (fun y ↦ f y+g y) := by
  intro ok
  have h : u.v.ok = true ∧ v.v.ok = true := Bool.and_eq_true_iff.mp ok
  exact (a h.1).add (b h.2)

theorem Checked.sub (a : Checked x u f) (b : Checked x v g) :
    Checked x (u-v) (fun y ↦ f y-g y) := by
  intro ok
  have h : u.v.ok = true ∧ v.v.ok = true := Bool.and_eq_true_iff.mp ok
  exact (a h.1).sub (b h.2)

theorem Checked.mul (a : Checked x u f) (b : Checked x v g) :
    Checked x (u*v) (fun y ↦ f y*g y) := by
  intro ok
  have h : u.v.ok = true ∧ v.v.ok = true := Bool.and_eq_true_iff.mp ok
  exact (a h.1).mul (b h.2)

theorem Checked.div (a : Checked x u f) (b : Checked x v g) :
    Checked x (u/v) (fun y ↦ f y/g y) := by
  intro ok
  change (u.v.ok && v.v.ok && decide (0 < v.v.lo)) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (a ok.1.1).div (b ok.1.2) ok.2

end Domino.Motif.Eight.Spatial
