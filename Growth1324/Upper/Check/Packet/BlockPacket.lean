import Growth1324.Upper.Check.Guards.BlockTest
import Growth1324.Upper.Check.Packet.PaymentPacket

open StanleyWilf RootBinding Graph.Binding Graph.Binding.Mask ExactGap
namespace Assembly

variable {n : ℕ} (e : Contour.Site ≃ Fin n) (q : Weights) (b : PayCheck.Book n)
  (d : Tables) (p : Plan) (u : CopiesInt)
  (B : Folded.Order.Book) (tree : Folded.Order.Tree) (tiers : Bool → Tier n)
  (rows : (c : Fin 392348) → Block (tiers (p.coarse c.val)))

def allBlocks :=
  PayCheck.every fun c : Fin 392348 => decide (p.use c.val ≠ 0 →
    blockGuard b (tiers (p.coarse c.val)) (rows c) d p u c.val = true)

def assemblyOK :=
  commonOK e q b B tree && copyOK b p u &&
    decide (∀ t : Bool, packedOK e B tree (tiers t) = true ∧ extraOK e q (tiers t) = true) &&
    allBlocks b d p u tiers rows

variable (ok : assemblyOK e q b d p u B tree tiers rows = true)
include ok

theorem assembled :
    Copies p (decodedData b u) ∧ Local e (bias q) alpha d p (decodedData b u) := by
  unfold assemblyOK at ok
  have blocks := (Bool.and_eq_true_iff.mp ok).2
  have fst := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1)
  have hc := (Bool.and_eq_true_iff.mp fst.1).1
  have cp := (Bool.and_eq_true_iff.mp fst.1).2
  have both := fst.2
  refine ⟨copies b p u cp,?_⟩
  intro c lt active
  have tier := of_decide_eq_true both (p.coarse c)
  have row := PayCheck.all_sites.mp blocks ⟨c,lt⟩
  exact checked_block e q b B tree (tiers (p.coarse c)) (rows ⟨c,lt⟩) d p u c
    hc tier.1 tier.2 (of_decide_eq_true row active)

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
  obtain ⟨cp,loc⟩ := assembled e q b d p u B tree tiers rows ok
  exact PaymentClient.finite (p := p) (copy := (decodedData b u).copy)
    (coarse := (decodedData b u).coarseTag) e q b pay tests cp loc keys starts spans N

theorem conditional : Bound 12 := by
  obtain ⟨cp,loc⟩ := assembled e q b d p u B tree tiers rows ok
  exact PaymentClient.conditional (p := p) (copy := (decodedData b u).copy)
    (coarse := (decodedData b u).coarseTag) e q b pay tests cp loc keys starts spans

end Assembly
