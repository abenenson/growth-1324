module

public import Growth1324.Lower.Analytic.Turn.Sources.TwoPrecisions
public import Growth1324.Lower.Analytic.Turn.Grid.StationaryOutputs

/-! # Two typed source inputs for the four stationary corners -/
@[expose] public section
namespace Domino.Motif.Eight.SourceBox
open Station Spatial Filter Topology
set_option maxHeartbeats 500000

structure Site (p : ℕ) where
  s : Compact.Cell p
  t : Compact.Cell p
  z : Compact.Cell p
  red : SharedRed.Values p

variable {p : ℕ} {r : Site p} {x : Point}

structure Fits (r : Site p) (x : Point) : Prop where
  digits : 4 ≤ p
  region : x ∈ Short.region
  s : Bound r.s (S x)
  t : Bound r.t (T x)
  z : Bound r.z (Y x)
  red : SharedRed.Covers r.red (T x)

def row12 : Site 12 :=
  ⟨⟨487488133223,487488133224,true⟩,
   ⟨177079160328,177079160329,true⟩,
   ⟨2547460542245,2547460542246,true⟩,SharedRed.coarse⟩

def row31 : Site 31 :=
  ⟨⟨4874881332238150116321239889590,4874881332238150116321239889591,true⟩,
   ⟨1770791603280875542797196142767,1770791603280875542797196142768,true⟩,
   ⟨25474605422456207210116747611900,25474605422456207210116747611901,true⟩,SharedRed.fine⟩

theorem between {a b z : ℝ} {c : Compact.Cell p} (l : Bound c a) (h : Bound c b)
    (u : a ≤ z) (v : z ≤ b) : Bound c z := by
  have d := (Compact.Cell.pos p).le
  exact ⟨l.ok,l.mem.1.trans (mul_le_mul_of_nonneg_right u d),
    (mul_le_mul_of_nonneg_right v d).trans h.mem.2⟩
/-- The 12-place input encloses the coordinates and red data throughout `wide`. -/
theorem fits12 (h : x ∈ wide) : Fits row12 x := by
  have ht : T x ∈ Set.Icc tlo thi := ⟨h.1.2.1,h.2.2.1⟩
  have s : Bound row12.s (S wideLo) ∧ Bound row12.s (S wideHi) := by
    constructor <;> refine ⟨rfl,?_⟩ <;>
      norm_num [Compact.Cell.Holds,Compact.scale,row12,S,wideLo,wideHi,left,finish,Station.center]
  have z : Bound row12.z (Y wideLo) ∧ Bound row12.z (Y wideHi) := by
    constructor <;> refine ⟨rfl,?_⟩ <;>
      norm_num [Compact.Cell.Holds,Compact.scale,row12,Y,wideLo,wideHi,zlo,zhi,Station.center]
  have t : Bound row12.t (T x) := by
    apply between (a := tlo) (b := thi) _ _ ht.1 ht.2 <;> refine ⟨rfl,?_⟩ <;>
      norm_num [Compact.Cell.Holds,Compact.scale,row12,tlo,thi,Station.center]
  exact ⟨by decide,Short.wide_region h,between s.1 s.2 h.1.1 h.2.1,t,
    between z.1 z.2 h.1.2.2 h.2.2.2,(SharedRed.shared ht).2.1⟩
/-- The 31-place input encloses the coordinates and red data throughout `seed`. -/
theorem fits31 (h : x ∈ seed) : Fits row31 x := by
  have ht : T x ∈ Set.Icc tlo thi := ⟨h.1.2.1,h.2.2.1⟩
  have s : Bound row31.s (S seedLo) ∧ Bound row31.s (S seedHi) := by
    constructor <;> refine ⟨rfl,?_⟩ <;>
      norm_num [Compact.Cell.Holds,Compact.scale,row31,S,seedLo,seedHi,Station.center]
  have z : Bound row31.z (Y seedLo) ∧ Bound row31.z (Y seedHi) := by
    constructor <;> refine ⟨rfl,?_⟩ <;>
      norm_num [Compact.Cell.Holds,Compact.scale,row31,Y,seedLo,seedHi,Station.center]
  have t : Bound row31.t (T x) := by
    exact SharedRed.common ht
  exact ⟨by decide,Short.wide_region (seed_wide h),between s.1 s.2 h.1.1 h.2.1,t,
    between z.1 z.2 h.1.2.2 h.2.2.2,(SharedRed.shared ht).1⟩
/-- Both wide corners fit `row12`, and both seed corners fit `row31`. -/
theorem corners : Fits row12 wideLo ∧ Fits row12 wideHi ∧
    Fits row31 seedLo ∧ Fits row31 seedHi := by
  exact ⟨fits12 wideEnds.1,fits12 wideEnds.2,fits31 seedEnds.1,fits31 seedEnds.2⟩

def wt (p : ℕ) (n : ℤ) : Compact.Cell p := Compact.Cell.constant (n*10^(p-4))

theorem weight (d : 4 ≤ p) (n : ℤ) : Bound (wt p n) ((n:ℝ)/10000) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le d
  refine ⟨rfl,?_⟩
  simp only [Compact.Cell.Holds,wt,Compact.Cell.constant,Compact.scale,Nat.add_sub_cancel_left,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add]
  constructor <;> apply le_of_eq <;> ring

abbrev J := Spatial.Jet
def O : Compact.Cell p := Compact.Cell.zero
def one : J p := flat Compact.Cell.one
def two : J p := one+one
def wtJ (p : ℕ) (n : ℤ) : J p := flat (wt p n)
def Site.marker (r : Site p) := coordinate r.s true
def Site.time (r : Site p) := flat r.t
def Site.free (r : Site p) := coordinate r.z false

theorem oneTracks : Spatial.Tracks x (one (p := p)) (fun _ ↦ 1) := by
  exact fixed oneBound

theorem twoTracks : Spatial.Tracks x (two (p := p)) (fun _ ↦ 2) := by
  exact (oneTracks.add oneTracks).transfer (Filter.Eventually.of_forall fun _ ↦ by norm_num)

theorem xTracks (d : 4 ≤ p) : Spatial.Tracks x (wtJ p (7265)) (fun _ ↦ chosen.x) := by
  apply fixed
  simpa only [chosen,Int.cast_neg,Int.cast_ofNat] using weight d (7265)

theorem jTracks (d : 4 ≤ p) : Spatial.Tracks x (wtJ p (-2104)) (fun _ ↦ chosen.j) := by
  apply fixed
  simpa only [chosen,Int.cast_neg,Int.cast_ofNat] using weight d (-2104)

theorem aTracks (d : 4 ≤ p) : Spatial.Tracks x (wtJ p (2490)) (fun _ ↦ chosen.a) := by
  apply fixed
  simpa only [chosen,Int.cast_neg,Int.cast_ofNat] using weight d (2490)

theorem eTracks (d : 4 ≤ p) : Spatial.Tracks x (wtJ p (-1581)) (fun _ ↦ chosen.e) := by
  apply fixed
  simpa only [chosen,Int.cast_neg,Int.cast_ofNat] using weight d (-1581)

theorem hTracks (d : 4 ≤ p) : Spatial.Tracks x (wtJ p (-794)) (fun _ ↦ chosen.h) := by
  apply fixed
  simpa only [chosen,Int.cast_neg,Int.cast_ofNat] using weight d (-794)

theorem bTracks (d : 4 ≤ p) : Spatial.Tracks x (wtJ p (-726)) (fun _ ↦ chosen.b) := by
  apply fixed
  simpa only [chosen,Int.cast_neg,Int.cast_ofNat] using weight d (-726)

theorem iTracks (d : 4 ≤ p) : Spatial.Tracks x (wtJ p (1805)) (fun _ ↦ chosen.i) := by
  apply fixed
  simpa only [chosen,Int.cast_neg,Int.cast_ofNat] using weight d (1805)

theorem oTracks (d : 4 ≤ p) : Spatial.Tracks x (wtJ p (1063)) (fun _ ↦ chosen.o) := by
  apply fixed
  simpa only [chosen,Int.cast_neg,Int.cast_ofNat] using weight d (1063)

end Domino.Motif.Eight.SourceBox
