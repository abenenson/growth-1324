import Tests.Paper.Definitions

/-! # Section 3.4, Lemma 10, the probability of survival is at most the price -/
open PaperUpper

/-- Lemma 10. Suppose that (U1) and (U3) hold. Then S_F(r,i) ≤ V(F) for every plane forest F,
every record r and every site i. Here `ReturnLaw.survive` is S_F, and `pkt.e` numbers the sites. -/
theorem PaperUpper.lemma10 : U1 → U3 →
    ∀ (F : StanleyWilf.Forest) (r : Fin 8) (i : Fin pkt.n),
      ReturnLaw.survive pkt.e b α F r i ≤ V H F := by
  intro h1 h3 F r i
  have ha : 0 < α := by norm_num [α]
  have hb : α ≤ 1 := by norm_num [α]
  have hp : Charge.Prices (RootBinding.height H) :=
    fun _ hw => Rat.cast_pos.mpr (h1.2.1 _ hw)
  have keyPos := Charge.goodKey hp
  have free (G : StanleyWilf.Forest) :=
    (RootStep.simultaneous _ _ pkt.e b ha hb D X
      (RootBinding.ratePos _ keyPos) keyPos
      (RootBinding.priceShort _ keyPos) (RootBinding.priceLong _ keyPos)
      h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 G).2
  exact RootStep.outer _ pkt.e b ha hb (RootBinding.ratePos _ keyPos) free F (r,i)

/-- info: 'PaperUpper.lemma10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma10
