import Tests.Paper.ReaderEstimate

/-! # The probability of a history and the potential

Section 3.3, (14) and (15). -/

namespace PaperUpper
open RootCut
noncomputable section

/-- The word of a forest G has 2|G| brackets. -/
theorem word_length (G : StanleyWilf.Forest) : G.path.length = 2 * vertices G := by
  induction G with
  | nil => rfl
  | node c d hc hd =>
    rw [StanleyWilf.Forest.path,List.length_cons,List.length_append,List.length_cons,hc,hd,countNode]
    ring

/-- (14), (eq:history): if a history for F consists of the tokens of the word of G, its probability is α^|F| (1-α)^|G|
times the product of the probabilities of the 2|G| brackets. The history does not have to survive.

`Charge.letters` is this product. It reads the word from the state ∅, and in the state s an opening bracket has the
probability q(s) and a closing bracket 1 - q(s). -/
theorem eq_history (es : Placement.History) (F G : StanleyWilf.Forest)
    (stops : (Placement.input es).count true = vertices F) (tokens : Placement.output es = G.path) :
    Scan.probability pkt.e b α es (pkt.e Contour.start) =
      α^vertices F * (1-α)^vertices G * Charge.letters b (Contour.enter Contour.start) G.path := by
  rw [Charge.historyWeight,stops,tokens,Charge.closes,Scan.init,Equiv.symm_apply_apply]

/-- (15), (eq:potential): under (U1) and (U2), for every state s,
(y/c₀) θ Ψ(s⁺) ≤ q(s) Ψ(s) and c₀ θ' Ψ(s⁻) ≤ (1 - q(s)) Ψ(s).

`Charge.potential b H wt` is Ψ, `Charge.toll` with `true` and `false` is the price θ and θ' that is paid at an opening
and at a closing bracket, and `Charge.nextState s true` and `Charge.nextState s false` are s⁺ and s⁻. -/
theorem eq_potential (h₁ : U1) (h₂ : U2) (s : Contour.State) :
    (y : ℝ) / Charge.c b * Charge.toll (RootBinding.rate (RootBinding.height H)) s.val true *
        Charge.potential b H wt (Charge.nextState s true).val ≤ (b.q s : ℝ) * Charge.potential b H wt s.val ∧
      (Charge.c b : ℝ) * Charge.toll (RootBinding.rate (RootBinding.height H)) s.val false *
        Charge.potential b H wt (Charge.nextState s false).val ≤
          ((1 - b.q s : ℚ) : ℝ) * Charge.potential b H wt s.val := by
  have law := Charge.rows (Tests.Paper.ReaderEstimate.prices h₁) (Tests.Paper.ReaderEstimate.price_empty h₁)
    (Tests.Paper.ReaderEstimate.brackets h₁ h₂)
  exact ⟨law.row s true,law.row s false⟩

/-- info: 'PaperUpper.eq_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_history
/-- info: 'PaperUpper.eq_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_potential

end
end PaperUpper
