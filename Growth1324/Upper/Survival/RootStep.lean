import Growth1324.Upper.Survival.RootCut

open StanleyWilf Placement Floor ReturnLaw Bounds RootCut Signed.Gap.RealGap Scan
open Contour (Site Word)
open Signed (Reserve)
noncomputable section
namespace RootStep

variable (v H : Word → ℝ)

def price : Forest → ℝ
  | .nil => 1
  | .node c d => (v (key c) * price c) * price d

def roots : Forest → ℝ
  | .nil => 1
  | .node c d => H (key c) * roots d

def cost (f : Forest) := v (key f) * price v f

theorem factor (p f : Forest) : price v (p.join f) = price v p * price v f := by
  induction p with
  | nil => simp [Forest.join,price]
  | node c d _ ih => rw [Forest.join,price,price,ih,← mul_assoc]

theorem nonneg (hv : ∀ f, 0 ≤ v (key f)) (f : Forest) : 0 ≤ price v f := by
  induction f with
  | nil => exact zero_le_one
  | node c d a b => exact mul_nonneg (mul_nonneg (hv c) a) b

def ShortPrice := ∀ f, vertices f < 10 → v (key f) * roots H f = H (key f)

theorem telescope (hs : ShortPrice v H) (f : Forest) (h : vertices f < 10) :
    price v f = roots H f := by
  induction f with
  | nil => rfl
  | node c d a b =>
    rw [countNode] at h
    rw [price,a (by omega),hs c (by omega),b (by omega),roots]

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) {α : ℚ} (ha : 0 < α) (hb : α ≤ 1)
  (D X : Word → Fin n → ℝ)

/-- The empty word is the label for a crossing with no visible child open.
Both the prefix and the block assertions include their empty cases. -/
def Matches (f : Forest) (u : Word) :=
  u <+: key f ∧ Ends u ∧ Contour.size u < 10

def LongPrice := ∀ (p c d : Forest) (u : Word), 10 ≤ vertices (p.join (.node c d)) →
  key (p.join (.node c d)) = p.path ++ true::u → Matches c u →
  v (key (p.join (.node c d))) * roots H p = H (key (p.join (.node c d)))

def ShortBlock (α : ℚ) := ∀ f, vertices f < 10 → ∀ i,
  survive e b α f 0 i ≤ D (key f) i

def LongBlock (α : ℚ) := ∀ (p c d : Forest) (u : Word), 10 ≤ vertices (p.join (.node c d)) →
  key (p.join (.node c d)) = p.path ++ true::u → Matches c u → ∀ i,
  eval e b α (p.join (.node .nil .nil)) (fun j ↦ X u j.2) (0,i) ≤ D (key (p.join (.node c d))) i

def PrefixPay := ∀ f u, Matches f u → ∀ i, D (key f) i ≤ H (key f) * X u i
def FreePay (α : ℚ) := ∀ f i, value α (G e b) (D (key f)) i ≤ H (key f)

theorem longFactor (hs : ShortPrice v H) (hl : LongPrice v H)
    (hp : ∀ f, 0 < H (key f)) (p c d : Forest) (u : Word)
    (h : 10 ≤ vertices (p.join (.node c d)))
    (w : key (p.join (.node c d)) = p.path ++ true::u) (m : Matches c u) :
    cost v (p.join (.node c d)) / H (key (p.join (.node c d))) = price v d * cost v c := by
  have sp : vertices p < 10 := by
    have len : Contour.size (key (p.join (.node c d))) = 10 :=
      (Ledger.sizeCode _).trans (min_eq_right h)
    rw [w] at len
    simp only [Contour.size,List.count_append,List.count_cons_self] at len
    unfold vertices
    omega
  apply (div_eq_iff (hp _).ne').mpr
  rw [cost,factor,price,telescope v H hs p sp,← hl p c d u h w m,cost]
  ac_rfl

include ha hb

/-- Only bounds on child lists strictly below the actual budget are used. -/
theorem siblings (hv : ∀ f, 0 ≤ v (key f)) (k : ℕ)
    (ih : ∀ g, vertices g < k → ∀ i, prepended e b α g i ≤ cost v g)
    (f : Forest) (h : vertices f ≤ k) (j : Reserve n) :
    survive e b α f j.1 j.2 ≤ price v f := by
  induction f generalizing j with
  | nil => exact le_rfl
  | node c d _ t =>
    rw [countNode] at h
    refine (later e b ha hb c d (nonneg v hv d) (t (by omega)) j).trans ?_
    rw [price,mul_comm (price v d)]
    exact mul_le_mul_of_nonneg_right (ih c (by omega) _) (nonneg v hv d)

/-- Induct on actual vertices. The free estimate at a given size uses the
reserve estimate just established at that size, even for a repeated code. -/
theorem simultaneous (hv : ∀ f, 0 ≤ v (key f)) (hp : ∀ f, 0 < H (key f))
    (hs : ShortPrice v H) (hl : LongPrice v H)
    (bs : ShortBlock e b D α) (bl : LongBlock e b D X α)
    (pay : PrefixPay H D X) (fp : FreePay H e b D α) (f : Forest) :
    (∀ i, survive e b α f 0 i ≤ cost v f / H (key f) * D (key f) i) ∧
    (∀ i, prepended e b α f i ≤ cost v f) := by
  have pos (g : Forest) : 0 ≤ cost v g / H (key g) :=
    div_nonneg (mul_nonneg (hv _) (nonneg v hv _)) (hp _).le
  generalize sz : vertices f = k
  induction k using Nat.strongRecOn generalizing f with
  | ind k ih =>
    have first (i : Fin n) : survive e b α f 0 i ≤ cost v f / H (key f) * D (key f) i := by
      by_cases s : vertices f < 10
      · rw [cost,telescope v H hs f s,hs f s,div_self (hp _).ne',one_mul]
        exact bs f s i
      have big := Nat.le_of_not_lt s
      obtain ⟨p,c,d,u,rfl,w,pm,en,len⟩ := RootCut.long f big
      have m : Matches c u := ⟨pm,en,len⟩
      rw [countJoin,countNode] at sz
      have child (j : Fin n) : survive e b α c 0 j ≤ cost v c * X u j := by
        refine ((ih _ (show vertices c < k by omega) c rfl).1 j).trans ?_
        have z := mul_le_mul_of_nonneg_left (pay c u m j) (pos c)
        rw [← mul_assoc,div_mul_cancel₀ _ (hp c).ne'] at z
        exact z
      have tail := siblings v e b ha hb hv k
        (fun g hg ↦ (ih _ hg g rfl).2) d (by omega)
      rw [longFactor v H hs hl hp p c d u big w m]
      refine (crossing e b ha hb p c d (nonneg v hv d) (X u) tail child (0,i)).trans ?_
      exact mul_le_mul_of_nonneg_left (bl p c d u big w m i)
        (mul_nonneg (nonneg v hv d) (mul_nonneg (hv c) (nonneg v hv c)))
    refine ⟨first,fun i ↦ (prepend e b ha hb first i).trans ?_⟩
    have z := mul_le_mul_of_nonneg_left (fp f i) (pos f)
    rw [div_mul_cancel₀ _ (hp f).ne'] at z
    exact z
/-- For 0 < α ≤ 1 and nonnegative key prices, a free bound for every forest gives the product price bound at every reserve and site. -/
theorem outer (hv : ∀ f, 0 ≤ v (key f))
    (freeBound : ∀ g i, prepended e b α g i ≤ cost v g)
    (f : Forest) (j : Reserve n) : survive e b α f j.1 j.2 ≤ price v f :=
  siblings v e b ha hb hv (vertices f) (fun g _ ↦ freeBound g) f le_rfl j

end RootStep
