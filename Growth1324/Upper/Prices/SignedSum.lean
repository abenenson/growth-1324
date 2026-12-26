import Growth1324.Upper.Prices.PriceReads

open StanleyWilf RootCut ReturnLaw Scan Graph.Binding Graph.Binding.Mask
open Contour (Site Word)
noncomputable section
namespace RootBinding

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) {α : ℚ} (ha : 0 < α) (hb : α ≤ 1)
    {d : Tables} {p : Plan} {strict : Bool} (V : verify d p strict = true)
    {T : Data n} (copies : Copies p T) (ok : Local e b α d p T)

include ha hb V

/-- The exact signed sum over scheduled child histories pays the same
continuation as the stop whose address and demand the checker reads. -/
theorem checkedChild (P : ℕ → Fin n → ℝ) (l : ℕ) (x y : Graph.Forest)
    (st : Graph.Stack) (hk : Graph.Valid ⟨l,.n x y,st⟩) (a : Fin 8) (i : Fin n) :
    Covered d p strict ⟨l,.n x y,st⟩ a ∧
    HasSum (fun r : Partition.Run (unpack x) ↦ Payment.pay e b α r.val
      (lift (fun j ↦ eval e b α (unpack y) (frames e b α P l st)
        (Floor.join a j.1,j.2))) [0] i)
      (payoff (sol e b α P) P (Graph.stop ⟨l,.n x y,st⟩ a.val) i) := by
  refine ⟨all_eight V hk a,?_⟩
  rw [transition]
  exact Nested.all e b ha hb (unpack x) _ [0] i

include copies ok

theorem visited {k : Graph.Key} {r : ℕ} (v : Visit k r) (i : Fin n) :
    sol e b α (terminal T.tag) k r i ≤ (T.out (Bv d (Graph.rank k)) r i : ℝ) := by
  exact visit_bound V (analysis e b ha hb (rows e b α d p T copies ok)) v i

theorem blocks :
    RootStep.ShortBlock e b (D d T.out) α ∧
    RootStep.LongBlock e b (D d T.out) (label T.tag) α := by
  let R := rows e b α d p T copies ok
  exact ⟨shortBlock e b T.tag ha hb V R,longBlock e b T.tag ha hb V R⟩

theorem crossingGap (q c t : Forest) (u : Word) (h : 10 ≤ vertices (q.join (.node c t)))
    (w : key (q.join (.node c t)) = q.path ++ true::u) (m : RootStep.Matches c u)
    (i : Fin n) :
    eval e b α q (Signed.Gap.RealGap.value α (B e b) (fun j ↦ label T.tag u j.2)) (0,i)
      ≤ D d T.out (key (q.join (.node c t))) i := by
  have t' := (blocks e b ha hb V copies ok).2 q c t u h w m i
  rw [bare e b ha hb] at t'
  exact t'

omit V in
/-- For 0 < α ≤ 1, the key, seed and block checks with the copy, local and payment hypotheses bound the source sum at any initial site by the mirrored input price. -/ theorem fromShards
    (keys : ∀ j, j < 128 → checkRange (keyOK d) 12 (lo j) (len j) = true)
    (starts : seeds d p = true)
    (spans : ∀ j, j < 96 → checkRange (blockOK d p strict) 12 (start j) (Graph.Binding.Mask.count j) = true)
    {H : Graph.Word → ℚ} (pay : Payments e b α d T.out T.tag H) (f : Forest) (i : Fin n) :
    (∑' x : Bounds.Inputs f, (probability e b α (SourceOrder.run x.val) i : ℝ)) ≤
      RootStep.price (rate (height H)) f.mirror := by
  exact sourceBound e b ha hb (assemble_checks keys starts spans)
    (rows e b α d p T copies ok) pay f i

end RootBinding
