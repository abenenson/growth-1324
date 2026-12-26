import Growth1324.Upper.Rounding.Order.OrderedLift

/-! Finite packing checks. No interior word is supplied to the checker. -/
noncomputable section
namespace Folded.Order
open Contour Error Signed Packed

variable {B : Book} {T : Tree} {b : Scan.Bias} (P : Plan)

def goodWord (n w : ℕ) : Bool :=
  decide ((w : ℤ) = pack (30+P.a) n (fun j => digit P w j + P.bias) ∧
    ∀ j : Fin n, 0 ≤ digit P w j.val + P.bias ∧ digit P w j.val + P.bias < base P.a)

theorem good_iff (n w : ℕ) : goodWord P n w = true ↔ Good P n w := by
  rw [goodWord, decide_eq_true_eq]
  constructor
  · rintro ⟨he,hf⟩
    exact ⟨digit P w,he,fun j hj => hf ⟨j,hj⟩⟩
  rintro ⟨v,he,hf⟩
  have eq (j : ℕ) (hj : j < n) : digit P w j = v j := read he (widen hf) hj
  refine ⟨he.trans (pack_eq fun j hj => congrArg (· + P.bias) (eq j hj).symm),?_⟩
  intro j
  rw [eq _ j.isLt]
  exact hf _ j.isLt

def offsetsOK (n : ℕ) : Bool :=
  decide (0 < P.a ∧
    (P.offsets : ℤ) = pack (30+P.a) n (fun j => delta 30 (P.modes j)) ∧
    P.mask = low (30+P.a) n 30)

def inputs8OK (B : Book) (T : Tree) : Bool :=
  decide (offsetsOK P (width P) = true ∧
    (P.zero : ℤ) = pack (30+P.a) P.w (fun _ => 0 + P.bias) ∧
    (0 ≤ P.bias ∧ P.bias < base P.a) ∧ goodWord P (width P) P.root = true ∧
    ∀ s ∈ order T, goodWord P (P.w*7) (P.close s (expected B s)) = true)

def inputs1OK (B : Book) (T : Tree) : Bool :=
  decide (offsetsOK P P.w = true ∧ goodWord P P.w P.root = true ∧
    ∀ s ∈ order T, goodWord P P.w (P.close s (expected B s)) = true)

theorem room8_iff (h : check B T = true) : inputs8OK P B T = true ↔ Room8 P B := by
  rw [inputs8OK, decide_eq_true_eq, offsetsOK, decide_eq_true_eq]
  simp only [good_iff]
  constructor
  · rintro ⟨ho,hz,hb,hr,hc⟩
    exact ⟨ho,hz,hb,hr,fun s => hc s (cover h s)⟩
  rintro ⟨ho,hz,hb,hr,hc⟩
  exact ⟨ho,hz,hb,hr,fun s _ => hc s⟩

theorem room1_iff (h : check B T = true) : inputs1OK P B T = true ↔ Room1 P B := by
  rw [inputs1OK, decide_eq_true_eq, offsetsOK, decide_eq_true_eq]
  simp only [good_iff]
  constructor
  · rintro ⟨ho,hr,hc⟩
    exact ⟨ho,hr,fun s => hc s (cover h s)⟩
  rintro ⟨ho,hr,hc⟩
  exact ⟨ho,hr,fun s _ => hc s⟩

def alignedBook (B : Book) (T : Tree) (b : Scan.Bias) : Bool :=
  decide (check B T = true ∧ format B T = true ∧
    ∀ s ∈ order T, b.q s = (B.q s : ℚ) / 2^30)

variable {n : ℕ} (e : Site ≃ Fin n) {l v : ℕ}

/-- Only Boolean tests of book, tree, root and local inputs precede the two Token guards. -/
theorem guards8 (ok : alignedBook B T b = true) (pk : inputs8OK P B T = true)
    {F Y : Reserve n → ℤ} (x : channel8 P e B T l .nearest F = true)
    (y : channel8 P e B T v .up Y = true) :
    ∃ h : check B T = true, Parsed b B.q ∧ Eight e B.q F (out8 P h l) ∧
      Upper (Scan.reserveMachine e b) Y (fun z => out8 P h v z.1 z.2) (fun z => B.q z.2) := by
  unfold alignedBook at ok
  obtain ⟨h,hf,hq⟩ := of_decide_eq_true ok
  have hw := parsed h hf hq
  have room := (room8_iff P h).mp pk
  exact ⟨h,hw,eight P e h hw room x,upper8 P e h hw room y⟩

theorem guards1 (ok : alignedBook B T b = true) (pk : inputs1OK P B T = true)
    {F Y : Fin n → ℤ} (x : channel1 P e B T l .nearest F = true)
    (y : channel1 P e B T v .up Y = true) :
    ∃ h : check B T = true, Parsed b B.q ∧ Free e B.q F (out1 P h l) ∧
      Upper (Scan.freeMachine e b) Y (out1 P h v) B.q := by
  unfold alignedBook at ok
  obtain ⟨h,hf,hq⟩ := of_decide_eq_true ok
  have hw := parsed h hf hq
  have room := (room1_iff P h).mp pk
  exact ⟨h,hw,single P e h hw room x,upper1 P e h hw room y⟩

theorem reject_carry {w j n : ℕ} (hj : j < n) (bad : base P.a ≤ digit P w j + P.bias) :
    goodWord P n w ≠ true := by
  intro ok
  unfold goodWord at ok
  exact (not_lt_of_ge bad) ((of_decide_eq_true ok).2 ⟨j,hj⟩).2

/-- A product client for the strict post-offset readback interface. -/
theorem packed_product {K : Type} [Fintype K] {s count offsets mask j : ℕ}
    {input inputBias bias : ℤ} {x : Packed.Vec} {m : ℕ → Mode} {phi coeff : Folded.Vec K}
    (c : K → ℤ) (hc : ∀ k, Coefficient (coeff k) (c k))
    (raw : (x j : ℝ) = 2^40 * ∑ k, phi k * c k)
    (hs : 60 < s) (hx : input = pack s count x)
    (hb : inputBias = pack s count (fun _ => bias))
    (ho : (offsets : ℤ) = pack s count (fun k => delta 60 (m k)))
    (hl : mask = low s count 60)
    (pre : Fits s count (fun k => x k + base 60 * bias))
    (post : Fits s count (adjusted 60 bias m x)) (hj : j < count) (mode : m j = .nearest) :
    Product phi coeff (valueAt s j bias (roundInt 60 input inputBias offsets mask)) := by
  exact ⟨c,x j,hc,raw,nearest_read hs hx hb ho hl pre post hj mode⟩

end Folded.Order
