import Growth1324.Upper.Check.Guards.CoarseCopies
import Growth1324.Upper.Check.Packet.BlockPacket

open Assembly Graph.Binding Graph.Binding.Mask RootBinding ExactGap StanleyWilf
namespace Coefficient

variable {n : ℕ} (e : Contour.Site ≃ Fin n) (q : Weights) (b : PayCheck.Book n)
  (d : Tables) (p : Plan) (u : CopiesInt)
  (B : Folded.Order.Book) (tree : Folded.Order.Tree) (tiers : Bool → Tier n)
  (rows : (c : Fin 392348) → Block (tiers (p.coarse c.val)))
  (P : Bool → Policy) (E : (t : Bool) → Expansion (tiers t)) (M : Transfer n)

def smallAll :=
  PayCheck.every fun c : Fin 392348 => decide (p.use c.val ≠ 0 →
    smallBlock b p u c.val P (tiers (p.coarse c.val)) (rows c) (E (p.coarse c.val)) d = true)

def shared :=
  decide (∀ t : Bool, sites b (P t) = true ∧ basis b (tiers t) (E t) = true)

def check :=
  commonOK e q b B tree && shared b tiers P E &&
    factor b (P true) M && smallCopies b (P true) M p u &&
    decide (∀ t : Bool, packedOK e B tree (tiers t) = true ∧ extraOK e q (tiers t) = true) &&
    smallAll b d p u tiers rows P E

/-- Replacing the site data leaves both repeated scans definitionally unchanged. -/
theorem independent (φ : Fin n → FreeRound.Vec) (z : Fin n → Fin M.m → ℚ) :
    smallAll {b with φ := φ} d p u tiers rows P E = smallAll b d p u tiers rows P E ∧
    smallCopies {b with φ := φ} (P true) {M with z := z} p u = smallCopies b (P true) M p u := by
  exact ⟨rfl,rfl⟩

theorem all_of_small (hs : shared b tiers P E = true)
    (ha : smallAll b d p u tiers rows P E = true) : allBlocks b d p u tiers rows = true := by
  unfold shared at hs
  apply PayCheck.all_sites.mpr
  intro c
  apply decide_eq_true
  intro active
  obtain ⟨sitesOK,expansion⟩ := of_decide_eq_true hs (p.coarse c.val)
  exact original b p u c.val P _ (rows c) (E (p.coarse c.val)) d sitesOK expansion
    (of_decide_eq_true (PayCheck.all_sites.mp ha c) active)

variable (ok : check e q b d p u B tree tiers rows P E M = true)
include ok

theorem implies : assemblyOK e q b d p u B tree tiers rows = true := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨common,sh⟩,fc⟩,copiesOK⟩,both⟩,all⟩ := ok
  have blocks := all_of_small b d p u tiers rows P E sh all
  unfold shared at sh
  have copies := copyGuard b (P true) M p u (of_decide_eq_true sh true).1 fc copiesOK
  simp only [assemblyOK,Bool.and_eq_true]
  exact ⟨⟨⟨common,copies⟩,both⟩,blocks⟩

theorem localRows :
    Copies p (decodedData b u) ∧ Local e (bias q) alpha d p (decodedData b u) := by
  exact assembled e q b d p u B tree tiers rows
    (implies e q b d p u B tree tiers rows P E M ok)

variable {strict : Bool} {g : Contour.Stack → ℚ}
  (pay : PayCheck.check e q d b = true)
  (tests : Charge.Tests (bias q) (PayCheck.heightQ b) g y)
  (keys : ∀ j, j < 128 → checkRange (keyOK d) 12 (lo j) (len j) = true)
  (starts : seeds d p = true)
  (spans : ∀ j, j < 96 → checkRange (blockOK d p strict) 12
    (Graph.Binding.Mask.start j) (Graph.Binding.Mask.count j) = true)

include pay tests keys starts spans

theorem finite (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), (Walk.I i : ℝ) * (1000/11999 : ℝ) ^ i) ≤
      (1000/11999 : ℝ) / alpha := by
  exact Assembly.finite e q b d p u B tree tiers rows
    (implies e q b d p u B tree tiers rows P E M ok) pay tests keys starts spans N

theorem conditional : Bound 12 := by
  exact Assembly.conditional e q b d p u B tree tiers rows
    (implies e q b d p u B tree tiers rows P E M ok) pay tests keys starts spans

end Coefficient
