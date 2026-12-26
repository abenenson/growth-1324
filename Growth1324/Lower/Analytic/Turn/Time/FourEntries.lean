module

public import Growth1324.Lower.Analytic.Turn.Time.MarkerDerivatives

/-! # Four interval entries for the marker and clock -/
@[expose] public section
namespace Domino.Motif.Eight.WideTime
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial Filter Topology

abbrev Cell := Compact.Cell 12

/-- The mixed entry is the time derivative of the marker entry. -/
structure Box where
  v : Cell
  s : Cell
  t : Cell
  m : Cell
  deriving DecidableEq

instance : Add Box := ⟨fun a b ↦ ⟨a.v+b.v, a.s+b.s, a.t+b.t, a.m+b.m⟩⟩
instance : Neg Box := ⟨fun a ↦ ⟨-a.v, -a.s, -a.t, -a.m⟩⟩
instance : Sub Box := ⟨fun a b ↦ a + -b⟩
instance : Mul Box := ⟨fun a b ↦
  ⟨a.v*b.v, a.s*b.v+a.v*b.s, a.t*b.v+a.v*b.t, a.m*b.v+a.v*b.m+(a.s*b.t+a.t*b.s)⟩⟩
instance : Div Box := ⟨fun a b ↦
  let q := a.v/b.v
  let s := (a.s-q*b.s)/b.v
  let t := (a.t-q*b.t)/b.v
  ⟨q, s, t, (a.m-q*b.m-(s*b.t+t*b.s))/b.v⟩⟩

/-- Semantic certificate for all four cells, including their validity bits. -/
structure Cert (x : Point) (a : Box) (f : Point → ℝ) : Prop where
  an : AnalyticAt ℝ f x
  val : Bound a.v (f x)
  marker : Bound a.s (part true f x)
  clock : Bound a.t (timeD f x)
  mixed : Bound a.m (timeD (part true f) x)

variable {x : Point} {a b : Box} {f g : Point → ℝ}

theorem Cert.reverse (h : Cert x a f) : Bound a.m (part true (timeD f) x) := by
  rw [← exchange h.an]
  exact h.mixed

theorem Cert.transfer (h : Cert x a f) (e : f =ᶠ[𝓝 x] g) : Cert x a g := by
  have d := Pilot.part_congr true e
  refine ⟨h.an.congr e, ?_, ?_, ?_, ?_⟩
  · rw [← e.eq_of_nhds]
    exact h.val
  · rw [← d.eq_of_nhds]
    exact h.marker
  · rw [← timeCongr e]
    exact h.clock
  rw [← timeCongr d]
  exact h.mixed

theorem Cert.add (h : Cert x a f) (k : Cert x b g) :
    Cert x (a+b) (fun y ↦ f y + g y) := by
  refine ⟨h.an.add k.an, h.val.add k.val, ?_, ?_, ?_⟩
  · rw [addOne h.an k.an]
    exact h.marker.add k.marker
  · rw [timeAdd h.an.differentiableAt k.an.differentiableAt]
    exact h.clock.add k.clock
  rw [mixedAdd h.an k.an]
  exact h.mixed.add k.mixed

theorem Cert.neg (h : Cert x a f) : Cert x (-a) (fun y ↦ -f y) := by
  refine ⟨h.an.neg, h.val.neg, ?_, ?_, ?_⟩
  · rw [negOne]
    exact h.marker.neg
  · rw [timeNeg]
    exact h.clock.neg
  rw [show part true (fun y ↦ -f y) = fun y ↦ -part true f y from
    funext fun y ↦ negOne f y true, timeNeg]
  exact h.mixed.neg

theorem Cert.sub (h : Cert x a f) (k : Cert x b g) :
    Cert x (a-b) (fun y ↦ f y - g y) := by
  rw [show (fun y ↦ f y - g y) = (fun y ↦ f y + -g y) by
    funext y; exact sub_eq_add_neg _ _]
  exact h.add k.neg

theorem Cert.mul (h : Cert x a f) (k : Cert x b g) :
    Cert x (a*b) (fun y ↦ f y * g y) := by
  refine ⟨h.an.mul k.an, h.val.mul k.val, ?_, ?_, ?_⟩
  · rw [mulOne h.an k.an]
    exact (h.marker.mul k.val).add (h.val.mul k.marker)
  · rw [timeMul h.an.differentiableAt k.an.differentiableAt]
    exact (h.clock.mul k.val).add (h.val.mul k.clock)
  rw [mixedMul h.an k.an]
  exact ((h.mixed.mul k.val).add (h.val.mul k.mixed)).add
    ((h.marker.mul k.clock).add (h.clock.mul k.marker))

theorem Cert.div (h : Cert x a f) (k : Cert x b g) (d : 0 < b.v.lo) :
    Cert x (a/b) (fun y ↦ f y / g y) := by
  have p := k.val.mem.pos d
  have v := h.val.div k.val d
  have s : Bound (a/b).s (part true (fun y ↦ f y / g y) x) := by
    rw [divOne h.an k.an p]
    exact (h.marker.sub (v.mul k.marker)).div k.val d
  have t : Bound (a/b).t (timeD (fun y ↦ f y / g y) x) := by
    rw [timeDiv h.an k.an p]
    exact (h.clock.sub (v.mul k.clock)).div k.val d
  refine ⟨h.an.div k.an p.ne', v, s, t, ?_⟩
  rw [mixedDiv h.an k.an p]
  exact ((h.mixed.sub (v.mul k.mixed)).sub
    ((s.mul k.clock).add (t.mul k.marker))).div k.val d

theorem badDivisor (a b : Box) (h : b.v.lo ≤ 0) : (a/b).m.ok = false := by
  change ((a.m-(a/b).v*b.m-((a/b).s*b.t+(a/b).t*b.s)).ok && b.v.ok &&
    decide (0 < b.v.lo)) = false
  simp [not_lt.mpr h]

end Domino.Motif.Eight.WideTime
