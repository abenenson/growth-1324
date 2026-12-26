module

public import Growth1324.Lower.Finite.Matching.Transport.LogarithmicPrices
public import Growth1324.Lower.Finite.Matching.Transport.ElevenIntervals

/-! # Verified transport on the full grid of rounded classes -/
@[expose] public section
namespace Domino.Transport.Grid
noncomputable section

def factor : ℝ := 64*10000000000*(M:ℝ)*M

def form (l x : ℕ) (ps : Prices) :=
  entry value (intercept (low ps) (high ps)) (gradient (low ps) (high ps))
    (fun i ↦ (x:ℝ)/1000 - coeff (value i)) ((l:ℝ)/10000*((x:ℝ)/1000)^2) γ

/-- Identity before any comparison, including signed mixed terms. -/
theorem scale_form (l x : ℕ) (ps : Prices) (i j : Fin 65) :
    (D l x ps i j:ℝ) = factor * form l x ps i j := by
  unfold D gap factor form entry intercept gradient low high value coeff M K γ
  push_cast
  ring

private theorem pairs {d : ℕ → ℕ → ℤ} (h : endpoint d = true) :
    Pairs (fun i j : Fin 65 ↦ (d i j:ℝ)) := by
  simp only [endpoint,List.all_eq_true,List.mem_range,Bool.and_eq_true,comparePair,
    Bool.or_eq_true,decide_eq_true_eq] at h
  have diag (i : Fin 65) : (0:ℝ) ≤ d i i := by exact_mod_cast (h i i.isLt).1
  have lower (i j : Fin 65) (hlt : j < i) :
      0 ≤ (d i j:ℝ) + d j i ∨ ((d i j:ℝ) + d j i)^2 ≤ 4*d i i*d j j := by
    rw [sq]
    exact_mod_cast (h i i.isLt).2 j hlt
  refine ⟨diag,fun i j ↦ ?_⟩
  rcases lt_trichotomy j i with a|a|a
  · exact lower i j a
  · subst j
    exact Or.inl (add_nonneg (diag i) (diag i))
  · rw [add_comm, mul_right_comm (4:ℝ)]
    exact lower j i a

private theorem descaled {d : Fin 65 → Fin 65 → ℝ} {r : ℝ} (hr : 0 < r)
    (h : Pairs (fun i j ↦ r*d i j)) : Pairs d := by
  constructor
  · intro i
    exact nonneg_of_mul_nonneg_right (h.1 i) hr
  intro i j
  have e := h.2 i j
  rw [← mul_add,mul_pow,show 4*(r*d i i)*(r*d j j) = r^2*(4*d i i*d j j) by ring] at e
  exact e.imp (fun a ↦ nonneg_of_mul_nonneg_right a hr)
    (fun a ↦ le_of_mul_le_mul_left a (sq_pos_of_pos hr))

theorem endpoint_sound {l x : ℕ} {ps : Prices} (h : endpoint (D l x ps) = true) :
    corners value (low ps) (high ps) ((l:ℝ)/10000) ((x:ℝ)/1000) := by
  have g := pairs h
  simp only [scale_form] at g
  exact descaled (by norm_num [factor,M] : 0 < factor) g

private theorem apply_band {l x y : ℕ} {ps : Prices} (h : check l x y ps = true)
    {z : ℝ} (hx : (x:ℝ)/1000 ≤ z) (hy : z ≤ (y:ℝ)/1000) :
    ∃ (c a b : ℝ) (L H : Fin 65 → ℝ), 0 ≤ c ∧ c < 16/15 ∧ a ≤ z ∧ z ≤ b ∧
      (∀ i, kernel c (value i) (-(3/4)) ≤ L i) ∧ (∀ i, kernel c (value i) (5/4) ≤ H i) ∧
      corners value L H c a ∧ corners value L H c b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨_,hmax⟩,hp⟩,ha⟩,hb⟩ := h
  refine ⟨(l:ℝ)/10000,_,_,low ps,high ps,by positivity,?_,hx,hy,?_,?_,
    endpoint_sound ha,endpoint_sound hb⟩
  · have g : 15*(l:ℝ) < 160000 := by exact_mod_cast hmax
    linarith
  · intro i
    apply guard_sound _ (hp i i.isLt).1
    unfold value
    push_cast
    ring
  · intro i
    apply guard_sound _ (hp i i.isLt).2
    unfold value
    push_cast
    ring

/-- The eleven certified bands have adjacent endpoints and include both extremes. -/
theorem cover : Cover value := by
  intro z hz hz'
  have lower : ((370:ℕ):ℝ)/1000 ≤ z := by norm_num; linarith
  have upper : z ≤ ((5270:ℕ):ℝ)/1000 := by norm_num; linarith
  rcases le_total z (610/1000) with upper|next0
  · exact apply_band checked370 lower upper
  rcases le_total z (729/1000) with upper|next1
  · exact apply_band checked610 next0 upper
  rcases le_total z (772/1000) with upper|next2
  · exact apply_band checked729 next1 upper
  rcases le_total z (798/1000) with upper|next3
  · exact apply_band checked772 next2 upper
  rcases le_total z (818/1000) with upper|next4
  · exact apply_band checked798 next3 upper
  rcases le_total z (835/1000) with upper|next5
  · exact apply_band checked818 next4 upper
  rcases le_total z (845/1000) with upper|next6
  · exact apply_band checked835 next5 upper
  rcases le_total z (858/1000) with upper|next7
  · exact apply_band checked845 next6 upper
  rcases le_total z (907/1000) with upper|next8
  · exact apply_band checked858 next7 upper
  rcases le_total z (1186/1000) with upper|next9
  · exact apply_band checked907 next8 upper
  exact apply_band checked1186 next9 upper

/-- The linear payoff bound with no arithmetic hypotheses on the grid. -/
theorem guaranteed {ι : Type} [Fintype ι] (p x y : ι → ℝ) (map : ι → Fin 65)
    (nn : ∀ i, 0 ≤ p i) (center : avg p (value ∘ map) = 0)
    (ratio : corr p (value ∘ map) x y ≤ 527/100*second p (value ∘ map)) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 16/15 ∧
      2*price*(corr p (value ∘ map) x y - debit p (value ∘ map)) - price^2/γ ≤
        payoff p (value ∘ map) x y c :=
  transport p x y value map bounds cover nn center ratio

end
end Domino.Transport.Grid
