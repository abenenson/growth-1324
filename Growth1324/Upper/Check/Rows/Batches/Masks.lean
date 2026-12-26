import Growth1324.Upper.Check.Rows.Batches.DigitWords

open Packed Assembly Coefficient BlockZ
namespace BatchZ

variable {k n : ℕ} (sel : Fin k → Bool) (w : Fin k → FreeRound.Vec)

def selectAt (i : ℕ) := if h : i < k then sel ⟨i,h⟩ else false
def takeW (b : Fin k) : FreeRound.Vec := if sel b then w b else fun _ => 0

def maskedTest (t width : ℕ) (p : ℤ) :=
  test p (bias t k) (mask t k (selectAt sel) (fun _ => width)) (target t k (selectAt sel))

theorem maskSpec {t width : ℕ} {p : ℤ} (e : Fin k → ℤ)
    (hp : p = pack (t+1) k (extend e))
    (fit : ∀ b, |e b| < base t) (hw : width ≤ t) :
    maskedTest sel t width p = true ↔ ∀ b, sel b → inside width (e b) := by
  have h := (BlockZ.range (selectAt sel) (fun _ => width) hp
    (fun i hi => by simpa only [extend,dite_eq_left hi] using fit ⟨i,hi⟩)
    (fun _ _ _ => hw)).2
  rw [maskedTest,h]
  constructor
  · intro a b
    simpa only [extend,selectAt,dite_eq_left b.isLt] using a b.val b.isLt
  intro a i hi
  simpa only [extend,selectAt,dite_eq_left hi] using a ⟨i,hi⟩

variable (D : Tier n) (d : Data D) (S : ReadZ.Layout D) (L : TablesZ D)
    (P : Policy) (r : Fin 8) (i : Field) (x : Fin k → Key D → ℤ)

/-- Shift by λ = d.r+1 regardless of the selected field width. -/
def residual (v : Key D → ℤ) (ones : ℤ) :=
  product D d S r i v + (-base (d.r+1)) *
    gather (L.t+1) (fun b => takeW sel w b i) + lo P d.r i * ones

theorem residualEq (hi : ReadZ.inverse D S = true) :
    residual sel w D d S L P r i (atKey D (columns D (L.t+1) x)) (gather (L.t+1) (fun _ : Fin k => 1)) =
    pack (L.t+1) k (extend fun b =>
      error P d.r (lin (x b) (matrix D d r)) (takeW sel w b) i) := by
  rw [residual,productPack D _ x d S r i hi,gather,gather,treeEq,treeEq,
    ← pack_mul,← pack_mul,← pack_add,← pack_add]
  apply pack_eq
  intro j hj
  simp only [extend,dite_eq_left hj,error]
  ring

theorem margin {J : Type} [Fintype J] {A : J → FreeRound.Vec} {cap v : J → ℤ}
    {t u : ℕ} {wc : ℤ} {q : Policy} {z : FreeRound.Vec} {j : Field}
    (room : rowRoom q t u cap wc A = true) (hx : ∀ l, |v l| ≤ cap l) (hw : |z j| ≤ wc) :
    |error q u (lin v A) z j| < base t := by
  obtain ⟨_,fit⟩ := of_decide_eq_true room
  apply lt_of_le_of_lt _ (fit j)
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_sub _ _).trans (add_le_add (dotBound hx (fun l => A l j)) ?_)) le_rfl
  rw [abs_mul,abs_of_pos (base_pos _)]
  exact mul_le_mul_of_nonneg_right hw (base_pos _).le

theorem takeBound (wc : ℤ) (hw : ∀ b, sel b → ∀ j, |w b j| ≤ wc)
    (live : ∃ b, sel b = true) (b : Fin k) :
    |takeW sel w b i| ≤ wc := by
  unfold takeW
  split
  next hs => exact hw b hs i
  next =>
    obtain ⟨a,ha⟩ := live
    rw [abs_zero]
    exact (abs_nonneg _).trans (hw a ha i)

theorem uncap (z : FreeRound.Vec) (h : outputOK D L z = true) :
    ∀ j, |z j| ≤ L.wc := by
  unfold outputOK at h
  rw [decide_eq_true_eq] at h
  exact h

theorem envelope (room : rowRoom P L.t d.r L.cap L.wc (matrix D d r) = true)
    (hx : ∀ b j, |x b j| ≤ L.cap j)
    (hw : ∀ b, sel b → outputOK D L (w b) = true)
    (live : ∃ b, sel b = true) (b : Fin k) :
    |error P d.r (lin (x b) (matrix D d r)) (takeW sel w b) i| < base L.t :=
  margin (J := Key D) (A := matrix D d r) (cap := L.cap) (v := x b)
    (t := L.t) (u := d.r) (wc := L.wc) (q := P) (z := takeW sel w b) (j := i) room (hx b)
    (takeBound sel w i L.wc (fun a ha => uncap D L (w a) (hw a ha)) live b)

end BatchZ
