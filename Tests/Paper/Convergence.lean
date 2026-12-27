import Tests.Paper.Vectors
import Tests.Paper.FlatConstants

/-! # Appendix D.1, convergence of the sums A_𝐗(M) and W_𝐗(M)

Here M is one of the six functions 𝟏_{U=∅}, 𝟏_{U=•}, m_s, S₁, S₂, S₃, the list `observables s`. The
three theorems are the three cases of the paragraph "Convergence": s ≥ 0 fixed and |t| small, the
curve t = θ(y) with 0 < s ≤ y < y₀, and the end of the curve t = τ with 0 < s ≤ y₀. The functions
`θ` and `y₀` and the number `τ` are those of `lemma22_curve`. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Domino.Motif.Eight.Trajectory (actual)
open Set
noncomputable section

/-- |𝐗(T)| ≤ 𝖼(1+|T|) for some constant 𝖼. -/
def Grows (X : Forest → ℝ) : Prop := ∃ C : ℝ, ∀ T, |X T| ≤ C * (1 + nodes T)

/-- |𝐗(T)| ≤ 𝖼(1+k(T)) for some constant 𝖼, where k(T) is the number of roots of T. -/
def RootBounded (X : Forest → ℝ) : Prop :=
  ∃ C : ℝ, ∀ T, |X T| ≤ C * (1 + (rootForests T).length)

/-- The sums A_𝐗(M) and W_𝐗(M) converge absolutely for all six functions M. -/
def Converges (s t : ℝ) (X : Forest → ℝ) : Prop :=
  ∀ M ∈ observables s, Summable (fun p ↦ |pairTerm t X M p|) ∧ Summable (fun p ↦ |lastTerm t X M p|)

/-! ### The interleavings in W_𝐗(M) -/

/-- The interleaving x is empty, or it ends with a vertex of T. The number `Eight.gap x i` says how
many vertices of T stand before the vertex number i of U. So the end is a vertex of T if T is not
empty and none of these numbers is |T|. -/
def EndsInT {T U : Forest} (x : Motif.Context.Layout T U) : Prop :=
  (T = .nil ∧ U = .nil) ∨ (T ≠ .nil ∧ ∀ i < nodes U, Eight.gap x i < nodes T)

private theorem ends_iff {T U : Forest} (x : Motif.Context.Layout T U) :
    (∀ i < nodes U, Eight.gap x i < nodes T) ↔ EndsInT x := by
  cases T with
  | nil =>
    constructor
    · intro h
      cases U with
      | nil => exact .inl ⟨rfl,rfl⟩
      | node H G => exact absurd (h 0 (Nat.succ_pos _)) (Nat.not_lt_zero _)
    · rintro (⟨_,e⟩|⟨e,_⟩)
      · subst e
        exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      · exact absurd rfl e
  | node H G =>
    constructor
    · exact fun h ↦ .inr ⟨fun e ↦ (nomatch e),h⟩
    · rintro (⟨e,_⟩|⟨_,h⟩)
      · exact nomatch e
      · exact h

/-- The factor `Bₜ` in W_𝐗(M) is the number of allowed interleavings of T and U that are empty or
end with a vertex of T. -/
theorem Bₜ_count (T U : Forest) :
    Bₜ T U = Nat.card {x : Motif.Context.Layout T U // EndsInT x} := by
  have h : Eight.blueCount T U = Nat.card {x : Motif.Context.Layout T U // EndsInT x} :=
    Nat.card_congr (Equiv.subtypeEquivRight ends_iff)
  rw [Bₜ,h]

/-! ### W_𝐗(M) converges with A_𝐗(M) -/

private theorem σ_nonneg (F : Forest) : 0 ≤ σ F := by
  rw [σ_eq]
  exact (Eight.mass_pos F).le

/-- Each term of W_𝐗(M) is at most the term of A_𝐗(M) in absolute value. -/
theorem last_le (t : ℝ) (X M : Forest → ℝ) (p : Forest × Forest) :
    |lastTerm t X M p| ≤ |pairTerm t X M p| := by
  have l : lastTerm t X M p =
      Bₜ p.1 p.2 * (t^(nodes p.1 + nodes p.2) * (σ p.1.mirror * σ p.2) * X p.1 * M p.2) := by
    unfold lastTerm
    ring
  have r : pairTerm t X M p =
      B₂ p.1 p.2 * (t^(nodes p.1 + nodes p.2) * (σ p.1.mirror * σ p.2) * X p.1 * M p.2) := by
    unfold pairTerm ω
    ring
  have b : 0 ≤ Bₜ p.1 p.2 := Nat.cast_nonneg _
  rw [l,r,abs_mul,abs_mul (B₂ p.1 p.2),abs_of_nonneg b,abs_of_nonneg (b.trans (Bₜ_le _ _))]
  exact mul_le_mul_of_nonneg_right (Bₜ_le _ _) (abs_nonneg _)

theorem pairTerm_abs (t : ℝ) (X M : Forest → ℝ) (p : Forest × Forest) :
    |pairTerm t X M p| =
      |t|^(nodes p.1 + nodes p.2) * ω p.1 p.2 * |X p.1| * |M p.2| := by
  rw [pairTerm,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg (ω_nonneg _ _)]

private theorem converges_of {s t : ℝ} {X : Forest → ℝ}
    (h : ∀ M ∈ observables s, Summable (fun p ↦ |pairTerm t X M p|)) : Converges s t X :=
  fun M hM ↦ ⟨h M hM,Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (last_le t X M) (h M hM)⟩

/-! ### Small t -/

private theorem price_le (H : Forest) : ϖₒ H ≤ priceX := by
  unfold ϖₒ
  split_ifs <;> norm_num [priceX]

private theorem marker_nonneg {s : ℝ} (hs : 0 ≤ s) (U : Forest) : 0 ≤ mₛ s U := by
  rw [mₛ_eq]
  exact zero_le_one.trans (Eight.marker_mono hs le_rfl U).1

/-- m_s(U) ≤ (1+s)^|U|. -/
theorem marker_power {s : ℝ} (hs : 0 ≤ s) (U : Forest) : mₛ s U ≤ (1+s)^nodes U := by
  induction U with
  | nil => simp [mₛ,rootForests,nodes]
  | node H G _ ih =>
    have x : 0 < priceX := by norm_num [priceX]
    have e : mₛ s (.node H G) = (1 + ϖₒ H * (s / priceX)) * mₛ s G := by
      simp only [mₛ,rootForests,List.map_cons,List.prod_cons]
    have f : ϖₒ H * (s / priceX) ≤ s := by
      exact (mul_le_mul_of_nonneg_right (price_le H) (div_nonneg hs x.le)).trans_eq
        (mul_div_cancel₀ s x.ne')
    have one : 1 ≤ 1 + s := by linarith
    rw [e,show nodes (.node H G) = nodes H + nodes G + 1 from rfl]
    calc
      _ ≤ (1+s) * (1+s)^nodes G :=
        mul_le_mul (by linarith) ih (marker_nonneg hs G) (zero_le_one.trans one)
      _ = (1+s)^(nodes G + 1) := (pow_succ' _ _).symm
      _ ≤ (1+s)^(nodes H + nodes G + 1) := pow_le_pow_right₀ one (by omega)

private theorem small_power (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (le : q ≤ 1/10) :
    (1 + n : ℝ) * q^n ≤ (1/5)^n := by
  have h : ((n+1 : ℕ) : ℝ) ≤ ((2^n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.succ_le_of_lt n.lt_two_pow_self)
  have a : (1 + n : ℝ) ≤ 2^n := by
    push_cast at h
    linarith
  calc
    _ ≤ (2:ℝ)^n * (1/10)^n :=
      mul_le_mul a (pow_le_pow_left₀ hq le n) (pow_nonneg hq n) (by positivity)
    _ = (1/5)^n := by
      rw [← mul_pow]
      norm_num

/-- The estimate of one term, with numbers in place of the functions. -/
private theorem term_small {n : ℕ} {s t w c x m C : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (ht : |t| ≤ 1 / (20*(1+s))) (h₁ : w ≤ 2^n * c) (hx : 0 ≤ x) (h₂ : x ≤ C * (1+n))
    (hm : 0 ≤ m) (h₃ : m ≤ (1+s)^n) : |t|^n * w * x * m ≤ C * ((1/5)^n * c) := by
  have one : 0 < 1 + s := by linarith
  have q : 2 * |t| * (1+s) ≤ 1/10 := by
    have h := (le_div_iff₀ (show 0 < 20*(1+s) by linarith)).mp ht
    linarith
  calc
    _ ≤ |t|^n * (2^n * c) * (C * (1+n)) * (1+s)^n := by
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ ?_) h₂ hx ?_) h₃ hm ?_ <;>
        positivity
    _ = C * c * ((1+n) * (2 * |t| * (1+s))^n) := by
      rw [mul_pow,mul_pow]
      ring
    _ ≤ C * c * (1/5)^n :=
      mul_le_mul_of_nonneg_left (small_power n (by positivity) q) (mul_nonneg hC hc)
    _ = _ := by ring

private theorem side_eq (R : Forest) : Eight.oneSide 0 (1/5) R = (1/5)^nodes R * σ R := by
  rw [Eight.oneSide,Eight.chosen.marker_zero,mul_one,σ_eq]

/-- For fixed s ≥ 0 the sums converge absolutely if |t| ≤ 1/(20(1+s)). In particular they converge
near the origin. As on the page, this uses B(T,U) ≤ 2ⁿ and m_s(U) ≤ (1+s)^|U|. -/
theorem convergence_small {s t : ℝ} (hs : 0 ≤ s) (ht : |t| ≤ 1 / (20*(1+s)))
    {X : Forest → ℝ} (hX : Grows X) : Converges s t X := by
  obtain ⟨C,hX⟩ := hX
  have hC : 0 ≤ C := by simpa [nodes] using (abs_nonneg _).trans (hX .nil)
  have fifth : (0:ℝ) ≤ 1/5 := by norm_num
  have sides : Summable fun p : Forest × Forest ↦
      Eight.oneSide 0 (1/5) p.1.mirror * Eight.oneSide 0 (1/5) p.2 :=
    (Eight.reflected_pure le_rfl zero_le_one fifth le_rfl).mul_of_nonneg
      (Eight.pure_forest le_rfl zero_le_one fifth le_rfl)
      (fun _ ↦ Eight.oneSide_nn le_rfl fifth _) (fun _ ↦ Eight.oneSide_nn le_rfl fifth _)
  refine converges_of fun M hM ↦ ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) (sides.mul_left C)
  have b : B₂ p.1 p.2 ≤ 2^(nodes p.1 + nodes p.2) := by
    have h := Eight.shuffles_bound (p.1,p.2.mirror)
    simp only [Motif.size,nodes_mirror] at h
    exact h
  have c := mul_nonneg (σ_nonneg p.1.mirror) (σ_nonneg p.2)
  have w : ω p.1 p.2 ≤ 2^(nodes p.1 + nodes p.2) * (σ p.1.mirror * σ p.2) := by
    rw [ω,mul_assoc]
    exact mul_le_mul_of_nonneg_right b c
  have x : |X p.1| ≤ C * (1 + ((nodes p.1 + nodes p.2 : ℕ) : ℝ)) := by
    refine (hX p.1).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have : (nodes p.1 : ℝ) ≤ ((nodes p.1 + nodes p.2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_add_right _ _)
    linarith
  have m : |M p.2| ≤ (1+s)^(nodes p.1 + nodes p.2) := by
    have h := observable_le hs le_rfl hM p.2
    rw [← mₛ_eq] at h
    exact h.trans ((marker_power hs p.2).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)))
  rw [pairTerm_abs]
  refine (term_small hs c hC ht w (abs_nonneg _) x (abs_nonneg _) m).trans_eq ?_
  rw [side_eq,side_eq,nodes_mirror]
  ring

/-! ### The curve and its end -/

/-- On the curve, for t = θ(y) and 0 < s ≤ y < y₀, the sums converge absolutely. -/
theorem convergence_curve {s y : ℝ} (hs : 0 < s) (le : s ≤ y) (hy : y < y₀)
    {X : Forest → ℝ} (hX : Grows X) : Converges s (θ y) X := by
  obtain ⟨C,hX⟩ := hX
  refine converges_of fun M hM ↦ ?_
  have h := curve_convergence 0 (y := y) ⟨hs.trans_le le,hy⟩ hX (M := M) fun U ↦ by
    rw [mₛ_eq]
    exact observable_le hs.le le hM U
  simpa only [pow_zero,one_mul] using h

private theorem weighed_eq (X M : Forest → ℝ) (p : Forest × Forest) :
    pairTerm τ X M p = Eight.raw Eight.allCount τ p * X p.1 * M p.2 := by
  simp only [pairTerm,Eight.raw,ω,B₂_eq,σ_eq,Motif.size]
  ring

/-- At the end of the curve, for t = τ and 0 < s ≤ y₀, the sums converge absolutely if 𝐗 is bounded
by a constant times 1 + k(T). -/
theorem convergence_end {s : ℝ} (hs : 0 < s) (le : s ≤ y₀)
    {X : Forest → ℝ} (hX : RootBounded X) : Converges s τ X := by
  obtain ⟨C,hX⟩ := hX
  refine converges_of fun M hM ↦ ?_
  have cut (T : Forest) : |Eight.cutCount T| ≤ Eight.cutCount T :=
    (abs_of_nonneg (Eight.cut_range T).1).le
  have h : Summable (Eight.weighed Eight.allCount Eight.cutCount M τ) :=
    turn.endpoint_raw actual.cert.off le_rfl cut (observable_le hs.le le hM)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) (h.abs.mul_left C)
  have r := hX p.1
  rw [← cutCount_eq] at r
  calc
    |pairTerm τ X M p| = |Eight.raw Eight.allCount τ p| * |X p.1| * |M p.2| := by
      rw [weighed_eq,abs_mul,abs_mul]
    _ ≤ |Eight.raw Eight.allCount τ p| * (C * Eight.cutCount p.1) * |M p.2| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (abs_nonneg _)) (abs_nonneg _)
    _ = C * |Eight.weighed Eight.allCount Eight.cutCount M τ p| := by
      rw [Eight.weighed,abs_mul,abs_mul,abs_of_nonneg (Eight.cut_range p.1).1]
      ring

/-- info: 'PaperLower.Bₜ_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bₜ_count
/-- info: 'PaperLower.convergence_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms convergence_small
/-- info: 'PaperLower.convergence_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms convergence_curve
/-- info: 'PaperLower.convergence_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms convergence_end

end
end PaperLower
