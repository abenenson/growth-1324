import Tests.Paper.JoiningCell
import Growth1324.Lower.Finite.Jumps.WordMatching

/-! # The weight of the joining cell as a sum over marks, Section 4.2, equation (28)

The sum runs over all trails in F and in F' with l marked jumps each. The s-th marked jump of F is
matched with the (l+1-s)-th marked jump of F'. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

/-! ### The weights of a trail with marks -/

/-- The forests of the marked jumps of a trail in F, in the order of F. -/
def markedForests (F : Forest) (L : List (GapInterval × Bool)) : List Forest :=
  (marked L).map (between F)

/-- D_s, the forest of the s-th marked jump, equation (28). The first one has s = 1. -/
def markedForest (F : Forest) (L : List (GapInterval × Bool)) (s : ℕ) : Forest :=
  (markedForests F L).getD (s-1) .nil

/-- The product of η(D) over the unmarked jumps of a trail in F, equation (28). -/
def unmarkedWeight (F : Forest) (L : List (GapInterval × Bool)) : ℝ :=
  ((L.filter (fun x ↦ !x.2)).map (fun x ↦ η (between F x.1))).prod

private theorem weight_nil (F : Forest) : unmarkedWeight F [] = 1 := by simp [unmarkedWeight]

private theorem weight_false (F : Forest) (K : GapInterval) (L : List (GapInterval × Bool)) :
    unmarkedWeight F ((K,false) :: L) = η (between F K) * unmarkedWeight F L := by
  simp [unmarkedWeight]

private theorem weight_true (F : Forest) (K : GapInterval) (L : List (GapInterval × Bool)) :
    unmarkedWeight F ((K,true) :: L) = unmarkedWeight F L := by
  simp [unmarkedWeight]

private theorem weight_reverse (F : Forest) (L : List (GapInterval × Bool)) :
    unmarkedWeight F L.reverse = unmarkedWeight F L := by
  rw [unmarkedWeight,List.filter_reverse,List.map_reverse]
  exact (List.reverse_perm _).prod_eq

private theorem forests_reverse (F : Forest) (L : List (GapInterval × Bool)) :
    markedForests F L.reverse = (markedForests F L).reverse := by
  rw [markedForests,marked,List.filter_reverse,List.map_reverse,List.map_reverse]
  rfl

/-! ### The sum of the library over marked words is a sum over trails -/

private theorem top_bound {F : Forest} {l : List GapInterval} (h : RightTrail F l) :
    topGap l ≤ nodes F := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons K l => exact h.1.2.1

/-- The trails with last gap at most k, listed from the last jump to the first. -/
private theorem read_prefix (F : Forest) (k : ℕ) (hk : k ≤ nodes F) :
    ∃ T : Finset (List (GapInterval × Bool)),
      (∀ L, L ∈ T ↔ RightTrail F (L.map Prod.fst) ∧ topGap (L.map Prod.fst) ≤ k) ∧
      ∀ Φ : List Code → ℝ, Jump.read z g₀ ((Context.code F).take k) Φ =
        ∑ L ∈ T, unmarkedWeight F L * Φ ((markedForests F L).map Context.code) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have all (m : ℕ) : ∃ T : Finset (List (GapInterval × Bool)), m < k →
        (∀ L, L ∈ T ↔ RightTrail F (L.map Prod.fst) ∧ topGap (L.map Prod.fst) ≤ m) ∧
        ∀ Φ : List Code → ℝ, Jump.read z g₀ ((Context.code F).take m) Φ =
          ∑ L ∈ T, unmarkedWeight F L * Φ ((markedForests F L).map Context.code) := by
      by_cases h : m < k
      · obtain ⟨T,hT⟩ := ih m h (h.le.trans hk)
        exact ⟨T,fun _ ↦ hT⟩
      · exact ⟨∅,fun a ↦ absurd a h⟩
    choose U hU using all
    have low (t : Jump.Index) (ht : t ∈ Jump.through (Context.code F) k) : Jump.fromGap t < k :=
      (Jump.from_lt (mem_filter.mp ht).1).trans_le (mem_filter.mp ht).2
    let put (x : Σ _ : Jump.Index × Bool, List (GapInterval × Bool)) :
        List (GapInterval × Bool) := (⟨x.1.1.2,x.1.1.1⟩,x.1.2) :: x.2
    let S := (Jump.through (Context.code F) k ×ˢ (univ : Finset Bool)).sigma
      (fun x ↦ U (Jump.fromGap x.1))
    refine ⟨insert [] (S.image put),fun L ↦ ?_,fun Φ ↦ ?_⟩
    · cases L with
      | nil => exact ⟨fun _ ↦ ⟨trivial,Nat.zero_le _⟩,fun _ ↦ mem_insert_self _ _⟩
      | cons x L =>
        obtain ⟨K,b⟩ := x
        constructor
        · intro h
          obtain ⟨⟨⟨t,c⟩,M⟩,hy,e⟩ :=
            mem_image.mp ((mem_insert.mp h).resolve_left (List.cons_ne_nil _ _))
          obtain ⟨hx,hM⟩ := mem_sigma.mp hy
          have ht : t ∈ Jump.through (Context.code F) k := (mem_product.mp hx).1
          have e' : ((⟨t.2,t.1⟩ : GapInterval),c) :: M = (K,b) :: L := e
          cases e'
          obtain ⟨closed,pos⟩ := (closed_iff F ⟨t.2,t.1⟩).mpr (mem_filter.mp ht).1
          have pos' : 0 < t.1 := pos
          obtain ⟨r,last⟩ := ((hU _ (low t ht)).1 L).mp hM
          have last' : topGap (L.map Prod.fst) ≤ min t.2 (t.1-1) := last
          have a : topGap (L.map Prod.fst) ≤ t.2 := by omega
          have b : topGap (L.map Prod.fst) < t.1 := by omega
          exact ⟨⟨closed,a,b,r⟩,(mem_filter.mp ht).2⟩
        · intro h
          obtain ⟨c,lo,hi,r⟩ : Closed F K ∧ topGap (L.map Prod.fst) ≤ K.lo ∧
            topGap (L.map Prod.fst) < K.hi ∧ RightTrail F (L.map Prod.fst) := h.1
          have t : (⟨K.hi,K.lo⟩ : Jump.Index) ∈ Jump.through (Context.code F) k :=
            mem_filter.mpr ⟨(closed_iff F K).mp ⟨c,(Nat.zero_le _).trans_lt hi⟩,h.2⟩
          have last : topGap (L.map Prod.fst) ≤ min K.lo (K.hi-1) := by omega
          exact mem_insert_of_mem (mem_image.mpr ⟨⟨(⟨K.hi,K.lo⟩,b),L⟩,
            mem_sigma.mpr ⟨mem_product.mpr ⟨t,mem_univ _⟩,((hU _ (low _ t)).1 L).mpr ⟨r,last⟩⟩,
            rfl⟩)
    · have sums (f : List (GapInterval × Bool) → ℝ) : ∑ L ∈ insert [] (S.image put), f L =
          f [] + ∑ t ∈ Jump.through (Context.code F) k,
            (∑ L ∈ U (Jump.fromGap t), f ((⟨t.2,t.1⟩,false) :: L) +
              ∑ L ∈ U (Jump.fromGap t), f ((⟨t.2,t.1⟩,true) :: L)) := by
        rw [sum_insert,sum_image,sum_sigma,sum_product]
        · exact congrArg (_ + ·) (sum_congr rfl fun t _ ↦
            (Fintype.sum_bool _).trans (add_comm _ _))
        · rintro ⟨⟨⟨i,j⟩,b⟩,L⟩ _ ⟨⟨⟨i',j'⟩,b'⟩,L'⟩ _ e
          have e' : ((⟨j,i⟩ : GapInterval),b) :: L = (⟨j',i'⟩,b') :: L' := e
          cases e'
          rfl
        · intro h
          obtain ⟨x,_,e⟩ := mem_image.mp h
          exact List.cons_ne_nil _ _ e
      rw [sums,Jump.arrive,Jump.jumps_take,add_assoc,← sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun t ht ↦ congrArg₂ (· + ·) ?_ ?_)
      · rw [weight_nil,one_mul]
        rfl
      all_goals
        have c : Closed F ⟨t.2,t.1⟩ := ((closed_iff F ⟨t.2,t.1⟩).mpr (mem_filter.mp ht).1).1
        have l : Jump.label (Context.code F) t = Context.code (between F ⟨t.2,t.1⟩) :=
          (interval_label F c).symm
      · have e : Jump.single z g₀ ((Context.code F).take k) t = η (between F ⟨t.2,t.1⟩) := by
          rw [Jump.single,Jump.label_take ht,l,η_eq]
        rw [e,Jump.before_take ht,Jump.before,(hU _ (low t ht)).2,mul_sum]
        exact sum_congr rfl fun L _ ↦ (mul_assoc _ _ _).symm.trans
          (congrArg (· * _) (weight_false F ⟨t.2,t.1⟩ L)).symm
      · rw [Jump.before_take ht,Jump.label_take ht,l,Jump.before,(hU _ (low t ht)).2]
        exact sum_congr rfl fun L _ ↦ (congrArg (· * _) (weight_true F ⟨t.2,t.1⟩ L)).symm

/-- All trails with marks, in the order of the page. -/
theorem read_trails (F : Forest) :
    ∃ T : Finset (List (GapInterval × Bool)), (∀ L, L ∈ T ↔ Trail F (L.map Prod.fst)) ∧
      ∀ Φ : List Code → ℝ, Jump.read z g₀ (Context.code F) Φ =
        ∑ L ∈ T, unmarkedWeight F L * Φ ((markedForests F L).map Context.code).reverse := by
  classical
  obtain ⟨T,mem,sum⟩ := read_prefix F (nodes F) le_rfl
  refine ⟨T.image List.reverse,fun L ↦ ?_,fun Φ ↦ ?_⟩
  · have turn : L ∈ T.image List.reverse ↔ L.reverse ∈ T := by
      rw [mem_image]
      exact ⟨fun ⟨M,h,e⟩ ↦ by rwa [← e,List.reverse_reverse],
        fun h ↦ ⟨_,h,List.reverse_reverse L⟩⟩
    have trail : Trail F (L.map Prod.fst) ↔ RightTrail F (L.map Prod.fst).reverse := by
      rw [← trail_right,List.reverse_reverse]
    rw [turn,mem,List.map_reverse,trail]
    exact ⟨And.left,fun h ↦ ⟨h,top_bound h⟩⟩
  · have full : (Context.code F).take (nodes F) = Context.code F :=
      List.take_of_length_le (Context.code_length F).le
    have s := sum Φ
    rw [full] at s
    rw [s,sum_image (fun _ _ _ _ e ↦ List.reverse_injective e)]
    refine sum_congr rfl fun L _ ↦ ?_
    rw [weight_reverse,forests_reverse,List.map_reverse,List.reverse_reverse]

theorem finite_trails (F : Forest) :
    {L : List (GapInterval × Bool) | Trail F (L.map Prod.fst)}.Finite := by
  obtain ⟨T,mem,_⟩ := read_trails F
  exact T.finite_toSet.subset fun L h ↦ (mem L).mpr h

/-- The trails in F with l marked jumps. -/
def markedTrails (F : Forest) (l : ℕ) : Finset (List (GapInterval × Bool)) :=
  (finite_trails F).toFinset.filter (fun L ↦ (marked L).length = l)

theorem mem_markedTrails {F : Forest} {l : ℕ} {L : List (GapInterval × Bool)} :
    L ∈ markedTrails F l ↔ Trail F (L.map Prod.fst) ∧ (marked L).length = l :=
  mem_filter.trans (and_congr_left' (Set.Finite.mem_toFinset _))

/-! ### Matching in the opposite order -/

private theorem along_prod (c : ℝ) (xs ys : List Forest) (h : xs.length = ys.length) :
    Jump.along (interaction z g₀) c (xs.map Context.code) (ys.map Context.code) =
      c * ∏ s ∈ range xs.length, I₂ (xs.getD s .nil) (ys.getD s .nil) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact (mul_one c).symm
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [List.length_cons,prod_range_succ']
      change interaction z g₀ (Context.code x) (Context.code y) *
          Jump.along (interaction z g₀) c (xs.map Context.code) (ys.map Context.code) =
        c * ((∏ s ∈ range xs.length, I₂ (xs.getD s .nil) (ys.getD s .nil)) * I₂ x y)
      rw [ih ys (Nat.succ.inj h),← I₂_eq]
      ring

theorem align_marks (F F' : Forest) (L R : List (GapInterval × Bool)) :
    Jump.align z g₀ ((markedForests F L).map Context.code).reverse
        ((markedForests F' R).map Context.code).reverse =
      if (marked R).length = (marked L).length then
        g / g₀ * ∏ s ∈ Icc 1 (marked L).length,
          I₂ (markedForest F L s) (markedForest F' R ((marked L).length+1-s))
      else 0 := by
  have a : (markedForests F L).length = (marked L).length := List.length_map _
  have b : (markedForests F' R).length = (marked R).length := List.length_map _
  have inv : z⁻¹ = g := by rw [z,one_div,inv_inv]
  rw [Jump.align,List.reverse_reverse,← List.map_reverse]
  split_ifs with h
  · rw [along_prod _ _ _ (by rw [List.length_reverse,a,b,h]),a,inv]
    refine congrArg (g / g₀ * ·) (prod_nbij' (fun s ↦ s+1) (fun s ↦ s-1) (fun s hs ↦ ?_)
      (fun s hs ↦ ?_) (fun s _ ↦ Nat.add_sub_cancel s 1)
      (fun s hs ↦ Nat.sub_add_cancel (mem_Icc.mp hs).1) (fun s hs ↦ ?_))
    · have := mem_range.mp hs
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · have := mem_Icc.mp hs
      exact mem_range.mpr (by omega)
    · have lt := mem_range.mp hs
      have lt' : s < (markedForests F' R).length := by omega
      have e : (markedForests F' R).reverse.getD s .nil =
          (markedForests F' R).getD ((marked L).length+1-(s+1)-1) .nil := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_reverse lt',
          show (markedForests F' R).length-1-s = (marked L).length+1-(s+1)-1 by omega]
      exact congrArg (I₂ ((markedForests F L).getD s .nil)) e
  · refine Jump.unmatched fun e ↦ h ?_
    rw [List.length_map,List.length_map,List.length_reverse,a,b] at e
    exact e.symm

/-! ### Equation (28) -/

/-- The inner sum of equation (28), over all trails in F and in F' with l marked jumps each. -/
def markedSum (F F' : Forest) (l : ℕ) : ℝ :=
  ∑ L ∈ markedTrails F l, ∑ R ∈ markedTrails F' l,
    unmarkedWeight F L * unmarkedWeight F' R *
      ∏ s ∈ Icc 1 l, I₂ (markedForest F L s) (markedForest F' R (l+1-s))

/-- **Equation (28)**: the total weight of the joining cell is g/g₀ times the sum over all trails in
F and in F' with equally many marked jumps, where the s-th marked jump of F is matched with the
(l+1-s)-th marked jump of F'. The series (26) of J(F,F') and the sum over l converge. -/
theorem J₂_marks (F F' : Forest) :
    Summable (fun S : Forest ↦ z^nodes S * B₂ F S * B₂ F' S.mirror) ∧
    Summable (markedSum F F') ∧ J₂ F F' = g / g₀ * ∑' l : ℕ, markedSum F F' l := by
  obtain ⟨T,mem,sum⟩ := read_trails F
  obtain ⟨T',mem',sum'⟩ := read_trails F'
  have cut (l : ℕ) : markedTrails F l = T.filter (fun L ↦ (marked L).length = l) := by
    ext L
    rw [mem_markedTrails,mem_filter,mem]
  have cut' (l : ℕ) : markedTrails F' l = T'.filter (fun L ↦ (marked L).length = l) := by
    ext L
    rw [mem_markedTrails,mem_filter,mem']
  have value : J₂ F F' = ∑ L ∈ T, ∑ R ∈ T'.filter (fun R ↦ (marked R).length = (marked L).length),
      g / g₀ * (unmarkedWeight F L * unmarkedWeight F' R * ∏ s ∈ Icc 1 (marked L).length,
        I₂ (markedForest F L s) (markedForest F' R ((marked L).length+1-s))) := by
    have m := Jump.match_joint Bind.root_ok (Context.code_whole F) (Context.code_whole F').1
    rw [den_eq Bind.root_ok,rate_z,show z⁻¹ - joint z [] [] = g₀ by
      rw [g₀,χ,z,one_div,inv_inv]] at m
    rw [J₂_eq,← m,Jump.matched,sum]
    refine sum_congr rfl fun L _ ↦ ?_
    rw [sum',mul_sum,sum_filter]
    refine sum_congr rfl fun R _ ↦ ?_
    rw [align_marks]
    split_ifs <;> ring
  let N := T.sup (fun L ↦ (marked L).length) + 1
  have maps : ∀ L ∈ T, (marked L).length ∈ range N := fun L h ↦
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun L ↦ (marked L).length) h))
  have zero : ∀ l ∉ range N, markedSum F F' l = 0 := by
    intro l hl
    have e : markedTrails F l = ∅ := by
      rw [cut]
      exact filter_eq_empty_iff.mpr fun L h e ↦ hl (e ▸ maps L h)
    rw [markedSum,e,sum_empty]
  have s : HasSum (markedSum F F') (∑ l ∈ range N, markedSum F F' l) :=
    hasSum_sum_of_ne_finset_zero zero
  refine ⟨(J₂_sum F F').summable,s.summable,?_⟩
  rw [s.tsum_eq,value,← sum_fiberwise_of_maps_to maps,mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [markedSum,cut,cut',mul_sum]
  refine sum_congr rfl fun L hL ↦ ?_
  have e : (marked L).length = l := (mem_filter.mp hL).2
  rw [mul_sum,e]

/-- info: 'PaperLower.mem_markedTrails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_markedTrails
/-- info: 'PaperLower.J₂_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms J₂_marks

end
end PaperLower
