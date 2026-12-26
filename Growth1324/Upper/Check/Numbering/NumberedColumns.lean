import Growth1324.Upper.Check.Numbering.NumberedPacket
import Growth1324.Upper.Check.Numbering.AdjacentIntervals

namespace SiteClient
open Contour SiteIndex SitePacket GlobalCheck Sharded ContourParts PayPack

variable (x : Data) {C : Columns} {d : Directory} {cap : ℕ} {ns : List ℕ}

/-- Ordered columns are certified against the actual site features. -/
theorem features (ok : Checked (input x) C) (j : Fin 26) :
    let f : Fin 16796 → FreeRound.Vec := fun i k =>
      ((x.features (unrank i))[k.val]?.getD 0 : ℤ) - 2^42
    C.phiWide j = tree 480 offset 16796 16796 (fun i => extend f i j) ∧
    C.phiThin j = tree 152 offset 16796 16796 (fun i => extend f i j) ∧
    C.psi j = tree 480 gapOffset 16796 16796
      (fun i => extend (psiAt numbering x.q (payBook (packet x))) i j) := by
  exact ⟨(of_decide_eq_true (ok.2.1 j)).1,(of_decide_eq_true (ok.2.2.1 j)).1,
    (of_decide_eq_true (ok.2.2.2.1 j)).1⟩

theorem windows :
    Complete (input x) PayShard.foundation 5 ↔
    ∀ i : Site, PayCheck.base (payBook (packet x)) (rank i) = true := by
  rw [← (layout x).2,PayShard.baseIff,PayCheck.all_sites]
  refine ⟨fun h i => h (rank i),?_⟩
  change (∀ i : Site, PayCheck.base (payBook (packet x)) (rank i) = true) →
    ∀ j : Fin 16796, PayCheck.base (payBook (packet x)) j = true
  intro h j
  have e := h (unrank j)
  rw [rankUnrank] at e
  exact e

theorem lastWindow : Graph.Binding.Mask.start 4 = 16384 ∧ width 16796 4 = 412 ∧
    ∀ i : Fin 16796, i.val / 4096 = 4 ↔ 16384 ≤ i.val := by
  refine ⟨by decide,by decide,fun i => ?_⟩
  omega

/-- Supply only the predecessor's individual checks, with fixed site indices.
The directory and chunk plan still belong to the state traversal. -/
theorem typed (source : Certified numbering x.q (payBook (packet x)) C)
    (base : ∀ j, j < 5 → PayShard.foundation (input x) j = true)
    (codes : Joint.Span (input x) C 0 23714)
    (seeds : ∀ j, j < 6 → PayShard.starts (input x) j = true)
    (first : header (book (packet x)) d = true)
    (chain : Batch (input x) d cap 0 (beginTree x.tree) ns)
    (policies : Coefficient.shared (payBook (packet x)) x.tiers x.policy x.expansion = true)
    (transfer : Coefficient.factor (payBook (packet x)) (x.policy true) x.transfer = true)
    (packed : ∀ t, Fused.packed numbering (book (packet x)) x.tree (x.tiers t) = true)
    (extra : ∀ t, Assembly.extraOK numbering x.q (x.tiers t) = true)
    (keys : Complete (input x) key 128) (masks : Complete (input x) mask 96)
    (blocks : Complete (input x) block 96) (copies : Complete (input x) dest 96)
    (labels : Complete (input x) label 2) :
    StanleyWilf.Bound 12 ∧ (∃ L : ℝ, Filter.Tendsto StanleyWilf.root Filter.atTop (nhds L) ∧
      (∀ m : ℕ, 0 < m → StanleyWilf.root m ≤ L) ∧ L ≤ 11999/1000) := by
  apply Joint.typed (x := input x) (C := C) (d := d) (cap := cap) (ns := ns) source _
    codes seeds first chain policies transfer packed extra keys masks blocks copies labels
  rw [(layout x).2]
  exact base

end SiteClient
