import Tests.Paper.HistorySurvival
import Tests.Paper.ReaderEstimate

/-! # Section 3.3, Lemma 9, the history of an interleaving is likely enough -/

namespace PaperUpper
open RootCut
open Tests.Paper.ReaderEstimate (α_pos α_lt_one prices price_empty brackets)

/-- Lemma 9. Suppose that (U1) and (U2) hold. Then every history that comes from a forest G and an
interleaving counted by A(F,G) has probability at least α^|F| (x/α)^|G| V(G). The reader starts in
the state ∅. -/
theorem lemma9 (h₁ : U1) (h₂ : U2) {F G : StanleyWilf.Forest} (z : Interleaving F G) :
    (α : ℝ)^vertices F * ((x : ℝ)/α)^vertices G * V H G ≤
      (Scan.probability pkt.e b α (historyOf z) (pkt.e Contour.start) : ℝ) := by
  have law := Charge.rows (prices h₁) (price_empty h₁) (brackets h₁ h₂)
  have bound := Charge.lower pkt.e law α_pos.le α_lt_one.le F.mirror z.val
  rw [z.property,Charge.reflected F,Charge.reflected G,
    StanleyWilf.Forest.mirror_mirror G] at bound
  have rational : (1 - α) * y = x / α := by norm_num [y,x,α]
  have real : (1 - (α : ℝ)) * (y : ℝ) = (x : ℝ) / α := by exact_mod_cast rational
  have weight : (1 - (α : ℝ)) * ((y : ℝ) / Charge.c b * Charge.c b) = (x : ℝ) / α := by
    rw [div_mul_cancel₀ _ (Charge.cPos b).ne',real]
  rw [weight] at bound
  rw [mul_assoc]
  exact bound

/-- info: 'PaperUpper.lemma9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma9

end PaperUpper
