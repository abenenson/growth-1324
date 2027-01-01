module

public import Growth1324.Lower.AlignedTransfer.Moment

@[expose] public section

/-! Entrywise lowerings and the budget for pairs of aligned words. -/
namespace Growth1324.Lower.AlignedTransfer
open BlockRenewal DecoratedStacks
noncomputable section
variable {D : Library} {S : Type} {K L : S → S → ℝ}

def Lowering (K L : S → S → ℝ) : Prop := ∀ d a, 0 ≤ K d a ∧ K d a ≤ L d a

theorem exact_lower (D : Library) {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    Lowering (T D r) (T D r) := by
  intro d a
  exact ⟨tsum_nonneg fun t => mul_nonneg (mul_nonneg
    (B_pos hr hs [t.val]).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _), le_rfl⟩

/-- An independent cut on combined child degree, with degree supplied by the statistic. -/
def degreeCut (deg : S → ℕ) (n : ℕ) (K : S → S → ℝ) (d a : S) : ℝ :=
  if deg d + deg a ≤ n then K d a else 0

theorem Lowering.degree (h : Lowering K L) (deg : S → ℕ) (n : ℕ) :
    Lowering (degreeCut deg n K) L := by
  intro d a
  unfold degreeCut
  split
  · exact h d a
  · exact ⟨le_rfl, (h d a).1.trans (h d a).2⟩

theorem Lowering.product (h : Lowering K L) : Lowering (tensor K) (tensor L) := by
  intro J I
  induction J generalizing I with
  | nil => cases I <;> simp [tensor]
  | cons d J ih =>
    cases I with
    | nil => simp [tensor]
    | cons a I =>
      obtain ⟨hk,hl⟩ := h d a
      obtain ⟨hp,hq⟩ := ih I
      exact ⟨mul_nonneg hk hp, mul_le_mul hl hq hp (hk.trans hl)⟩

/-- Sum of the pairwise maxima. Unmatched words already have product zero. -/
def cost (w : S → ℕ) (J I : List S) : ℕ :=
  (List.zipWith (fun d a => max (w d) (w a)) J I).sum

def restricted (w : S → ℕ) (K : S → S → ℝ) (m : ℕ) (J I : List S) : ℝ :=
  if cost w J I ≤ m then tensor K J I else 0

theorem Lowering.cut (h : Lowering K L) (w : S → ℕ) (m : ℕ) :
    Lowering (restricted w K m) (tensor L) := by
  intro J I
  unfold restricted
  split
  · exact h.product J I
  · exact ⟨le_rfl, (h.product J I).1.trans (h.product J I).2⟩

theorem cost_bounds (w : S → ℕ) {J I : List S} (e : J.length = I.length) :
    (J.map w).sum ≤ cost w J I ∧ (I.map w).sum ≤ cost w J I := by
  induction J generalizing I with
  | nil => cases I <;> simp_all [cost]
  | cons d J ih =>
    cases I with
    | nil => simp at e
    | cons a I =>
      obtain ⟨u,v⟩ := ih (I := I) (by simpa using e)
      exact ⟨Nat.add_le_add (le_max_left _ _) u, Nat.add_le_add (le_max_right _ _) v⟩

theorem restricted_cons (w : S → ℕ) (K : S → S → ℝ) (m : ℕ)
    (d a : S) (J I : List S) :
    restricted w K m (d :: J) (a :: I) =
      if max (w d) (w a) ≤ m then
        K d a * restricted w K (m - max (w d) (w a)) J I else 0 := by
  have e : cost w (d :: J) (a :: I) = max (w d) (w a) + cost w J I := rfl
  rw [restricted, e, tensor, restricted]
  split_ifs <;> first | rfl | omega | exact (mul_zero _).symm

/-- Includes simultaneous lowering of the kernel and of the primitive input.
The full moment supplies summability even on infinite index types. -/
theorem lower_moment {r : ℝ} {P : List D.shape → List D.shape → ℝ}
    {α β : Index D → ℝ} (h : Lowering P (tensor (T D r)))
    (hb : ∀ I, 0 ≤ β I) (hle : β ≤ α) (J : Index D) :
    0 ≤ applyKernel P β J ∧ applyKernel P β J ≤ moment (update r α) J := by
  have hn (I : Index D) := mul_nonneg (h J.val I.val).1 (hb I)
  have he (I : Index D) := mul_le_mul (h J.val I.val).2 (hle I) (hb I)
    ((h J.val I.val).1.trans (h J.val I.val).2)
  have hs := moment_hasSum r α J
  have ht := Summable.of_nonneg_of_le hn he hs.summable
  exact ⟨tsum_nonneg hn, (ht.tsum_le_tsum he hs.summable).trans_eq hs.tsum_eq⟩

end
end Growth1324.Lower.AlignedTransfer
