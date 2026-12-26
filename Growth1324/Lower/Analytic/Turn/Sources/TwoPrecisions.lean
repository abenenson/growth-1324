module

public import Growth1324.Lower.Analytic.Turn.Sources.RedScalars

/-! # Transport the shared red certificate to both precision levels -/
@[expose] public section
namespace Domino.Motif.Eight.SharedRed
open Station Spatial Filter Topology
set_option maxHeartbeats 500000

/-- Exact containment by integer scaling, including both validity bits. -/
def nests (a : Fine) (b : Compact.Cell 12) :=
  a.ok && b.ok && decide (a.lo ≤ a.hi ∧ b.lo*10^19 ≤ a.lo ∧ a.hi ≤ b.hi*10^19)

theorem widen {a : Fine} {b : Compact.Cell 12} {r : ℝ}
    (m : Bound a r) (d : nests a b = true) : Bound b r := by
  simp only [nests,Bool.and_eq_true,decide_eq_true_eq] at d
  obtain ⟨⟨_,ok⟩,_,l,h⟩ := d
  have low : (b.lo:ℝ)*10^19 ≤ a.lo := by exact_mod_cast l
  have high : (a.hi:ℝ) ≤ b.hi*10^19 := by exact_mod_cast h
  refine ⟨ok,?_⟩
  obtain ⟨u,v⟩ := m.mem
  norm_num [Compact.Cell.Holds,Compact.scale] at u v ⊢
  constructor
  · linarith only [low,u]
  linarith only [high,v]

def contains (a : Values 31) (b : Values 12) :=
  nests a.u b.u && nests a.k b.k && nests a.du b.du && nests a.dk b.dk

theorem Covers.transport {a : Values 31} {b : Values 12} {t : ℝ}
    (h : Covers a t) (ok : contains a b = true) : Covers b t := by
  simp only [contains,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨i,j⟩,k⟩,l⟩ := ok
  exact ⟨widen h.valU i,widen h.valK j,widen h.slopeU k,widen h.slopeK l⟩

def coarse : Values 12 :=
  ⟨⟨1268069818685,1268069818711,true⟩,
   ⟨195539372258,195539372265,true⟩,
   ⟨2386045721322,2386045721547,true⟩,
   ⟨1792662750549,1792662750613,true⟩⟩

/-- Also certify the smaller outward decimal hulls directly. -/
def tight : Values 12 :=
  ⟨⟨1268069818697,1268069818698,true⟩,
   ⟨195539372260,195539372261,true⟩,
   ⟨2386045721431,2386045721432,true⟩,
   ⟨1792662750574,1792662750575,true⟩⟩

theorem accepted : contains fine coarse = true ∧ contains fine tight = true := by
  decide +kernel

theorem rejected :
    nests fine.u {tight.u with lo := tight.u.lo+1} = false ∧
    nests fine.k {tight.k with hi := tight.k.hi-1} = false ∧
    nests {fine.du with ok := false} coarse.du = false ∧
    nests fine.dk {coarse.dk with ok := false} = false ∧
    contains fine {coarse with du := coarse.dk} = false ∧
    nests {fine.u with lo := fine.u.hi+1} coarse.u = false := by
  decide +kernel

/-- A single red calculation suffices across the entire time interval. -/
theorem shared {t : ℝ} (h : t ∈ Set.Icc tlo thi) :
    Covers fine t ∧ Covers coarse t ∧ Covers tight t := by
  have a := fineBound (common h)
  exact ⟨a,a.transport accepted.1,a.transport accepted.2⟩

def Actual {p : ℕ} (q : Values p) (t : ℝ) : Prop :=
  Bound q.u (u t) ∧ Bound q.k (k t) ∧ Bound q.du (deriv u t) ∧ Bound q.dk (deriv k t)

theorem both {t : ℝ} (h : t ∈ Set.Icc tlo thi) :
    Actual fine t ∧ Actual coarse t := by
  have ht := timeDomain (common h)
  exact ⟨(shared h).1.actual ht,(shared h).2.1.actual ht⟩

theorem endpoints : (Actual fine tlo ∧ Actual coarse tlo) ∧
    (Actual fine thi ∧ Actual coarse thi) := by
  have le : tlo ≤ thi := by unfold tlo thi; linarith
  exact ⟨both ⟨le_rfl,le⟩,both ⟨le,le_rfl⟩⟩

theorem wideTimes {x : Point} (h : x ∈ wide) :
    Actual fine (T x) ∧ Actual coarse (T x) := by
  exact both ⟨h.1.2.1,h.2.2.1⟩

theorem cornerTimes :
    Actual coarse (T wideLo) ∧ Actual coarse (T wideHi) ∧
    Actual fine (T seedLo) ∧ Actual fine (T seedHi) := by
  exact ⟨endpoints.1.2,endpoints.2.2,endpoints.1.1,endpoints.2.1⟩

end Domino.Motif.Eight.SharedRed
