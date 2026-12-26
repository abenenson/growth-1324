import Growth1324.Upper.Prices.ResumedForests

open Filter Topology Signed.Gap.RealGap Scan Graph.Binding Graph.Binding.Mask
open Signed (Reserve)
open Contour (Site)
noncomputable section
namespace RootBinding

variable {I : Type} [Finite I] {α : ℚ} {K : Signed.Kernel I}

/-- A continuation is real even if every stored entry is rational. -/
theorem realEquation (h : Signed.Gap.Law α K) (X : I → ℝ) (i : I) :
    value α K X i = update α K X (value α K X) i := by
  have conv (j : I) : Tendsto (fun m ↦ partialPay α K X m j) atTop (𝓝 (value α K X j)) := by
    have t := (GapHistory.series h X j).tendsto_sum_nat
    simp only [GapHistory.increment,Finset.sum_range_sub (fun m ↦ partialPay α K X m j),
      show partialPay α K X 0 j = 0 from rfl,sub_zero] at t
    exact t
  have shifted := (conv i).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,GapHistory.stepPay,GapHistory.stop] at shifted
  have r := rowLimit (Y := partialPay α K X) conv (K i)
  exact tendsto_nhds_unique shifted (tendsto_const_nhds.add (r.const_mul _))

theorem upper (h : Signed.Gap.Law α K) {X U Y : I → ℝ}
    (hle : ∀ i, X i ≤ U i) (hy : ∀ i, update α K U Y i ≤ Y i) (i : I) :
    value α K X i ≤ Y i := by
  refine compareReal h (X := X) (fun j ↦ (realEquation h X j).le) ?_ i
  intro j
  apply le_trans _ (hy j)
  unfold update
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hle j) (Rat.cast_nonneg.mpr h.pos.le)) _

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) (α : ℚ)

/-- Local arithmetic only. Supersolutions need all eight reserve components,
whereas storing an upper bound is required only at demanded entrances. -/
structure Rows (d : Tables) (p : Plan) (P : ℕ → Fin n → ℝ) where
  out : ℕ → ℕ → Fin n → ℚ
  read : ℕ → ℤ → Fin n → ℚ
  terminal : ∀ c, c < 392348 → ∀ u, Ended p (p.coarse c) u →
    ∀ i, P u i ≤ (read c (finish u) i : ℝ)
  link : ∀ c, c < 392348 → ∀ t r, Required p (p.coarse c) t r →
    ∀ i, out t r i ≤ read c (jump t r) i
  localRow : ∀ c, c < 392348 → p.use c ≠ 0 → ∀ z : Fin 8 → ℤ,
    (∀ a, Tv d c a = some (z a)) →
    ∃ y : Reserve n → ℚ, Signed.Super α (B e b) (fun j ↦ read c (z j.1) j.2) y ∧
      ∀ r, Used p c r → ∀ i, y (Floor.cap r,i) ≤ out c r i

def stops (f : Fin 8 → Fin n → ℝ) (j : Reserve n) := f j.1 j.2
def vector (y : ℕ → Fin n → ℝ) (j : Reserve n) := y j.1.val j.2

def Exact (f : Fin 8 → Fin n → ℝ) (y : ℕ → Fin n → ℝ) :=
  ∀ j, vector y j = value α (B e b) (stops f) j

def Above (f : Fin 8 → Fin n → ℝ) (y : ℕ → Fin n → ℝ) :=
  ∀ j, update α (B e b) (stops f) (vector y) j ≤ vector y j

variable {α} {d : Tables} {p : Plan} {P : ℕ → Fin n → ℝ}
    (ha : 0 < α) (hb : α ≤ 1) (R : Rows e b α d p P)

theorem castAbove (f : Fin 8 → Fin n → ℚ) (y : Reserve n → ℚ)
    (h : Signed.Super α (B e b) (fun j ↦ f j.1 j.2) y) :
    Above e b α (fun a ↦ liftPay (f a)) (fun r i ↦ (y (Floor.cap r,i) : ℝ)) := by
  have eq : vector (fun r i ↦ (y (Floor.cap r,i) : ℝ)) = liftPay y := by
    funext j
    rw [vector,clipped]
    rfl
  intro j
  rw [eq]
  have t := (Rat.cast_le (K := ℝ)).mpr (h j)
  rw [castStep] at t
  exact t

include ha hb in
theorem compareRows {f g : Fin 8 → Fin n → ℝ} {y z : ℕ → Fin n → ℝ}
    (hy : Exact e b α f y) (hz : Above e b α g z) (h : ∀ a, f a ≤ g a)
    (r : ℕ) (hr : r < 8) : y r ≤ z r := by
  intro i
  let j : Reserve n := (⟨r,hr⟩,i)
  change vector y j ≤ vector z j
  rw [hy j]
  exact upper (reserveLaw e b ha hb) (fun k ↦ h k.1 k.2) hz j

def analysis (ha : 0 < α) (hb : α ≤ 1) (R : Rows e b α d p P) :
    Analysis (Fin n → ℝ) d p where
  sol := sol e b α P
  pay := P
  row c r := liftPay (R.out c r)
  input c x := liftPay (R.read c x)
  Solution := Exact e b α
  Super := Above e b α
  trans := le_trans
  equation := by
    intro k hk j
    exact equation e b P ha hb k hk j.1 j.2
  compare := compareRows e b ha hb
  terminalInput := R.terminal
  linkInput := by
    intro c hc t s req i
    exact Rat.cast_le.mpr (R.link c hc t s req i)
  block := by
    intro c hc hn z hz
    obtain ⟨y,hy,ho⟩ := R.localRow c hc hn z hz
    exact ⟨_,castAbove e b (fun a ↦ R.read c (z a)) y hy,
      fun r hr i ↦ Rat.cast_le.mpr (ho r hr i)⟩

end RootBinding
