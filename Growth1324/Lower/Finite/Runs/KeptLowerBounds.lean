module

public import Growth1324.Lower.Finite.Prefixes.IntervalCosts
public import Growth1324.Lower.Finite.Runs.TwoSidedBounds

/-! # Lower bounds on the retained coefficient from the table of runs

For a small root, the retained coefficient of a nonempty complete profile is `turn r` times the drop of the run
when position zero is removed. Expand both runs at every gap. A gap that does not reach
position zero contributes equally to both, so only complete prefixes remain, and each of them
contributes its own retained coefficient times the run of the rest.

A stored lower bound is accepted when one integer comparison passes. It reads the bounds of the
shorter complete prefixes and the lower ends of the runs that the path law reads anyway.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
open Motif (coefficient)
noncomputable section

variable {g : ℕ} {r : ℝ} {p : Code}

/-! ## The coefficient is a difference of runs -/

theorem coefficient_nn (hr : SmallRoot g r) (p : Code) : 0 ≤ coefficient g r p :=
  div_nonneg (Wider.retain_nn ..) (positive hr).2.le

theorem run_nn (hr : SmallRoot g r) (p : Code) : 0 ≤ run (rate g) (den g r) p :=
  Wider.paths_nn hr _ _

theorem retained_sum_suffix (hr : SmallRoot g r) (hp : Whole p) :
    ∑ i ∈ range (p.length+1), retained (rate g) (suffix p i) [] = joint (rate g) p [] := by
  have e := collect hr (le_refl p.length)
  rw [available,hp.2,Nat.sub_self,hp.1.full,Nat.Ico_zero_eq_range] at e
  exact e

theorem suffix_length (p : Code) (j : ℕ) : (suffix p j).length = p.length-j := by
  rw [suffix,length_part,min_self]

theorem suffix_suffix {j : ℕ} (hj : j+1 ≤ p.length) :
    suffix (suffix p 1) j = suffix p (j+1) := by
  rw [suffix,suffix_length]
  exact Motif.Context.part_part (l := 1) (i := j+1) (j := p.length) (by omega) hj le_rfl

theorem retained_drop (hr : SmallRoot g r) (hp : Whole p) (hn : 0 < p.length) :
    retained (rate g) p [] = joint (rate g) p [] - joint (rate g) (suffix p 1) [] := by
  have a := retained_sum_suffix hr hp
  have b := retained_sum_suffix hr (show Whole (suffix p 1) from hp.drop hn)
  rw [suffix_length,Nat.sub_add_cancel hn] at b
  rw [sum_range_succ',show suffix p 0 = p from hp.1.full] at a
  have c : ∑ i ∈ range p.length, retained (rate g) (suffix p (i+1)) [] =
      joint (rate g) (suffix p 1) [] :=
    (sum_congr rfl fun i hi ↦ by rw [suffix_suffix (mem_range.mp hi)]).trans b
  linarith only [a,c]

theorem coefficient_nil (hr : SmallRoot g r) : coefficient g r [] = turn r := by
  have a := retained_sum_suffix hr whole_nil
  rw [List.length_nil,sum_range_one,show suffix [] 0 = [] from rfl,axis_run hr whole_nil.1,
    run_nil,mul_one] at a
  rw [coefficient,a,(turn_eq hr).2]

/-- The identity behind the lower bounds: remove position zero and take the drop of the run. -/
theorem coefficient_run (hr : SmallRoot g r) (hp : Whole p) (hn : 0 < p.length) :
    coefficient g r p = turn r *
      (run (rate g) (den g r) p - run (rate g) (den g r) (suffix p 1)) := by
  rw [coefficient,retained_drop hr hp hn,axis_run hr hp.1,
    axis_run hr (show Normal (suffix p 1) from normal_part ..),← (turn_eq hr).2]
  ring

/-! ## Only complete prefixes contribute -/

theorem width_le (hp : Normal p) {j : ℕ} (hj : j ≤ p.length) : width p j ≤ j := by
  have e := width_part p 0 p.length j (by omega)
  rw [hp.full,Nat.zero_add] at e
  omega

theorem tail_available {j : ℕ} (hj : j+1 ≤ p.length) :
    available (suffix p 1) j = part p (max 1 (j+1-width p (j+1))) (j+1) := by
  have w (i : ℕ) (hi : i ≤ j) : width (suffix p 1) i = min (width p (i+1)) i := by
    rw [suffix,width_part _ _ _ _ (by omega),Nat.add_comm 1 i]
  have wj := w j le_rfl
  refine Motif.Context.ext_width ?_ fun i hi ↦ ?_
  · rw [available,length_part,length_part,suffix_length,wj]
    omega
  rw [available,length_part,suffix_length,wj] at hi
  rw [available,width_part _ _ _ _ (by omega),width_part _ _ _ _ (by omega),wj,w _ (by omega),
    show j-min (width p (j+1)) j+i+1 = max 1 (j+1-width p (j+1))+i by omega]
  omega

theorem available_complete (hp : Normal p) {j : ℕ} (h : width p j = j) :
    available p j = p.take j := by
  rw [available,h,Nat.sub_self]
  simpa [part,Normal] using hp.take j

/-- What a run loses when position zero is removed. -/
def drop (g : ℕ) (r : ℝ) (p : Code) :=
  run (rate g) (den g r) p - run (rate g) (den g r) (suffix p 1)

theorem drop_rec (hr : SmallRoot g r) (hp : Normal p) (hn : 0 < p.length) :
    drop g r p = turn r * (run (rate g) (den g r) (suffix p 1) + ∑ j ∈ range p.length,
      if width p (j+1) = j+1 then
        drop g r (p.take (j+1)) * run (rate g) (den g r) (suffix p (j+1)) else 0) := by
  obtain ⟨n,len⟩ : ∃ n, p.length = n+1 := ⟨p.length-1,by omega⟩
  have a := run_rec hr hp
  have b := run_rec hr (show Normal (suffix p 1) from normal_part ..)
  rw [len,sum_range_succ'] at a
  rw [suffix_length,len,Nat.add_sub_cancel] at b
  have tail (j : ℕ) (hj : j ≤ p.length) (h : 1 ≤ j) :
      suffix (p.take j) 1 = part p 1 j := Motif.Assignment.block p hj 1
  have step : ∑ j ∈ range n, (if width p (j+1+1) = j+1+1 then
        drop g r (p.take (j+1+1)) * run (rate g) (den g r) (suffix p (j+1+1)) else 0) =
      (∑ j ∈ range n, run (rate g) (den g r) (available p (j+1+1)) *
        run (rate g) (den g r) (suffix p (j+1+1))) -
      ∑ j ∈ range n, run (rate g) (den g r) (available (suffix p 1) (j+1)) *
        run (rate g) (den g r) (suffix (suffix p 1) (j+1)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j+1+1 ≤ p.length := by have := mem_range.mp hj; omega
    rw [suffix_suffix hj',tail_available hj',← sub_mul]
    split
    · rename_i h
      rw [available_complete hp h,h,Nat.sub_self,max_eq_left (Nat.zero_le 1),drop,
        tail _ hj' (by omega)]
    rename_i h
    have le := width_le hp hj'
    rw [available,max_eq_right (by omega),sub_self,zero_mul]
  have first : (if width p (0+1) = 0+1 then
        drop g r (p.take (0+1)) * run (rate g) (den g r) (suffix p (0+1)) else 0) =
      (run (rate g) (den g r) (available p (0+1)) - 1) *
        run (rate g) (den g r) (suffix p (0+1)) := by
    have one : (0+1 : ℕ) ≤ p.length := by omega
    have none' : part p 1 (0+1) = [] := List.length_eq_zero_iff.mp (by simp [length_part])
    split
    · rename_i h
      rw [available_complete hp h,drop,tail _ one le_rfl,none',run_nil]
    rename_i h
    have le := width_le hp one
    rw [available,show 0+1-width p (0+1) = 1 by omega,none',run_nil,sub_self,zero_mul]
  rw [drop,len,sum_range_succ',step,first]
  linear_combination a-b

/-- The closed recurrence. The last summand is the complete profile itself. -/
theorem coefficient_rec (hr : SmallRoot g r) (hp : Whole p) (hn : 0 < p.length) :
    coefficient g r p = turn r * ((∑ k ∈ range p.length, if width p k = k then
      coefficient g r (p.take k) * run (rate g) (den g r) (suffix p (max 1 k)) else 0) +
        coefficient g r p) := by
  obtain ⟨n,len⟩ : ∃ n, p.length = n+1 := ⟨p.length-1,by omega⟩
  have e := drop_rec hr hp.1 hn
  have c := coefficient_run hr hp hn
  have full : p.take (n+1) = p := by rw [← len,List.take_length]
  have last : suffix p (n+1) = [] := len ▸ suffix_last
  have wide : width p (n+1) = n+1 := by have h := hp.2; rwa [len] at h
  change coefficient g r p = turn r * drop g r p at c
  rw [len,sum_range_succ,ite_eq_left wide,full,last,run_nil,mul_one] at e
  have inner : ∑ k ∈ range n, (if width p (k+1) = k+1 then
        coefficient g r (p.take (k+1)) * run (rate g) (den g r) (suffix p (max 1 (k+1))) else 0) =
      turn r * ∑ k ∈ range n, (if width p (k+1) = k+1 then
        drop g r (p.take (k+1)) * run (rate g) (den g r) (suffix p (k+1)) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k+1 ≤ p.length := by have := mem_range.mp hk; omega
    split
    · rename_i h
      have t := coefficient_run hr (prefix_whole hp (k+1) (Nat.lt_succ_of_le hk') h)
        (by rw [List.length_take]; omega)
      change _ = turn r * drop g r _ at t
      rw [t,max_eq_right (Nat.le_add_left 1 k),mul_assoc]
    rw [mul_zero]
  rw [len,sum_range_succ',inner,ite_eq_left (show width p 0 = 0 from rfl),List.take_zero,
    coefficient_nil hr,max_eq_left (Nat.zero_le 1),c]
  linear_combination turn r * e

/-! ## One row -/

/-- The products of one row, over position zero and every shorter complete prefix. -/
def keepSum (v : Code → Option Box) (w : Code → Option ℕ) (p : Code) : Option ℕ :=
  (List.range p.length).foldlM (fun s k ↦
    if width p k == k then do
      return s+(← w (p.take k))*(← v (suffix p (max 1 k))).lo
    else some s) 0

/-- One integer comparison. A missing prefix, a missing run or an incomplete profile fails. -/
def keepOK (h : Params) (v : Code → Option Box) (w : Code → Option ℕ) (p : Code) (c : ℕ) : Bool :=
  if p.isEmpty then decide (c*unit ≤ (h.root.lo-unit)*grain)
  else clip p 1 == p && width p p.length == p.length &&
    match keepSum v w p with
    | none => false
    | some s => decide (c*(grain*unit) ≤ (h.root.lo-unit)*(s+c*grain))

private theorem fold_low {f : ℕ → ℕ → Option ℕ} {F : ℕ → ℝ} {m s : ℕ}
    (hf : ∀ k < m, ∀ a b, f a k = some b → (b:ℝ) ≤ a+F k)
    (h : (List.range m).foldlM f 0 = some s) : (s:ℝ) ≤ ∑ k ∈ range m, F k := by
  induction m generalizing s with
  | zero =>
    cases h
    simp
  | succ m ih =>
    rw [List.range_succ,List.foldlM_append] at h
    simp only [bind,Option.bind_eq_some_iff,List.foldlM_cons,List.foldlM_nil,pure,
      Option.some.injEq] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    rw [sum_range_succ]
    exact (hf m m.lt_succ_self a b hb).trans
      (add_le_add (ih (fun k hk ↦ hf k (hk.trans m.lt_succ_self)) ha) le_rfl)

private theorem fold_reads {f : ℕ → ℕ → Option ℕ} {m s k : ℕ} (hk : k < m)
    (h : (List.range m).foldlM f 0 = some s) : ∃ a b, f a k = some b := by
  induction m generalizing s with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ,List.foldlM_append] at h
    simp only [bind,Option.bind_eq_some_iff,List.foldlM_cons,List.foldlM_nil,pure,
      Option.some.injEq] at h
    obtain ⟨a,ha,b,hb,_⟩ := h
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|lt
    · exact ⟨a,b,hb⟩
    exact ih lt ha

private theorem root_bounds (hr : SmallRoot g r) : (unit:ℝ) ≤ r ∧ r-unit < unit := by
  have e := hr.eqn
  have pos : (0:ℝ) < g := by linarith only [hr.pos,hr.small]
  have n : 0 ≤ r*r/g := div_nonneg (mul_self_nonneg r) pos.le
  have t : r*r/g < r/2 := by
    rw [div_lt_iff₀ pos]
    nlinarith only [mul_lt_mul_of_pos_left hr.small hr.pos]
  constructor <;> linarith only [e,n,t]

private theorem weight_low {h : Params} (hr : SmallRoot h.g r) (valid : h.Valid r) :
    ((h.root.lo-unit:ℕ):ℝ) ≤ r-unit := by
  by_cases le : unit ≤ h.root.lo
  · rw [Nat.cast_sub le]
    exact sub_le_sub_right valid.holds.1 _
  rw [Nat.sub_eq_zero_of_le (not_le.mp le).le,Nat.cast_zero]
  exact sub_nonneg.mpr (root_bounds hr).1

private theorem unit_turn (r : ℝ) : (unit:ℝ)*turn r = r-unit := by
  have hu := unit_pos
  rw [turn]
  field_simp

/-- For a small root, valid parameters and enclosing boxes, passing rows give `c ≤ grain * coefficient`. The run table enters
only through its boxes, and no premise mentions the coefficient. -/
theorem keep_low {h : Params} {v : Code → Option Box} {w : Code → Option ℕ}
    (hr : SmallRoot h.g r) (valid : h.Valid r)
    (box : ∀ q e, Normal q → v q = some e → e.Holds (grain*run (rate h.g) (den h.g r) q))
    (rows : ∀ q c, w q = some c → keepOK h v w q c = true) {p : Code} {c : ℕ}
    (hc : w p = some c) : (c:ℝ) ≤ grain*coefficient h.g r p := by
  induction len : p.length using Nat.strong_induction_on generalizing p c with
  | ind n ih =>
    subst len
    have hG : (0:ℝ) < grain := by norm_num [grain]
    have hu : (0:ℝ) < unit := unit_pos
    obtain ⟨one,two⟩ := root_bounds hr
    have wl := weight_low hr valid
    have ut := unit_turn r
    have row := rows p c hc
    unfold keepOK at row
    split at row
    · rename_i nil
      obtain rfl := List.isEmpty_iff.mp nil
      have row' : (c:ℝ)*unit ≤ ((h.root.lo-unit:ℕ):ℝ)*grain := by
        exact_mod_cast of_decide_eq_true row
      rw [coefficient_nil hr]
      refine le_of_mul_le_mul_right (row'.trans ((mul_le_mul_of_nonneg_right wl hG.le).trans_eq ?_)) hu
      rw [← ut]
      ring
    rename_i nil
    have hn : 0 < p.length := List.length_pos_iff.mpr (by simpa using nil)
    simp only [Bool.and_eq_true,beq_iff_eq] at row
    obtain ⟨⟨normal,wide⟩,test⟩ := row
    have hp : Whole p := ⟨normal,wide⟩
    split at test
    · contradiction
    rename_i s hs
    have row' : (c:ℝ)*(grain*unit) ≤ ((h.root.lo-unit:ℕ):ℝ)*(s+c*grain) := by
      exact_mod_cast of_decide_eq_true test
    have sums : (s:ℝ) ≤ ∑ k ∈ range p.length, if width p k = k then
        grain*coefficient h.g r (p.take k)*(grain*run (rate h.g) (den h.g r) (suffix p (max 1 k)))
        else 0 := by
      refine fold_low (fun k hk a b e ↦ ?_) hs
      by_cases hw : width p k = k
      · simp only [hw,beq_self_eq_true,ite_true,bind,pure,Option.bind_eq_some_iff,
          Option.some.injEq] at e ⊢
        obtain ⟨x,hx,y,hy,rfl⟩ := e
        have lx := ih (p.take k).length (by rw [List.length_take]; omega) hx rfl
        have ly := (box _ _ (normal_part ..) hy).1
        rw [Nat.cast_add,Nat.cast_mul]
        exact add_le_add le_rfl (mul_le_mul lx ly (Nat.cast_nonneg _)
          (mul_nonneg hG.le (coefficient_nn hr _)))
      simp only [beq_iff_eq,ite_eq_right hw,Option.some.injEq] at e ⊢
      rw [← e,add_zero]
    have rec' := coefficient_rec hr hp hn
    have pull : (∑ k ∈ range p.length, if width p k = k then
        grain*coefficient h.g r (p.take k)*(grain*run (rate h.g) (den h.g r) (suffix p (max 1 k)))
        else 0) = (grain:ℝ)*grain*∑ k ∈ range p.length, if width p k = k then
          coefficient h.g r (p.take k)*run (rate h.g) (den h.g r) (suffix p (max 1 k)) else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      split
      · ring
      rw [mul_zero]
    rw [pull] at sums
    generalize (∑ k ∈ range p.length, if width p k = k then
      coefficient h.g r (p.take k)*run (rate h.g) (den h.g r) (suffix p (max 1 k)) else 0) = X
      at sums rec'
    generalize coefficient h.g r p = C at rec' ⊢
    have eq : (unit:ℝ)*C = (r-unit)*(X+C) := by
      rw [← ut]
      linear_combination (unit:ℝ)*rec'
    have pos : (0:ℝ) < grain*(unit-(r-unit)) := mul_pos hG (sub_pos.mpr two)
    have t := mul_le_mul wl (add_le_add sums (le_refl ((c:ℝ)*grain)))
      (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hG.le)) (sub_nonneg.mpr one)
    refine le_of_mul_le_mul_right ?_ pos
    have e : (grain:ℝ)*C*(grain*(unit-(r-unit))) = (r-unit)*(grain*grain*X) := by
      linear_combination (grain:ℝ)*grain*eq
    rw [e]
    linarith only [row',t]

/-! ## A passing row has read what the path law needs -/

theorem row_reads {h : Params} {v : Code → Option Box} {q : Code} {e : Box}
    (ok : rowOK h v q e = true) {j : ℕ} (hj : j < q.length) :
    (v (suffix q (j+1))).isSome = true := by
  unfold rowOK at ok
  split at ok
  · contradiction
  rename_i s hs
  have aux (f : ℕ → Option Box) (m : ℕ) (s : Box) (h : foldBox m f = some s) (j : ℕ)
      (hj : j < m) : ∃ t, f j = some t := by
    induction m generalizing s with
    | zero => omega
    | succ m ih =>
      unfold foldBox at h ih
      rw [List.range_succ,List.foldlM_append] at h
      simp only [bind,pure,Option.bind_eq_some_iff,List.foldlM_cons,List.foldlM_nil,
        Option.some.injEq] at h
      obtain ⟨a,ha,_,⟨t,ht,_⟩,_⟩ := h
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
      · exact ⟨t,ht⟩
      exact ih a ha lt
  obtain ⟨t,ht⟩ := aux _ _ s hs j hj
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ht
  obtain ⟨_,_,b,hb,_⟩ := ht
  rw [hb]
  rfl

theorem keep_reads {h : Params} {v : Code → Option Box} {w : Code → Option ℕ} {q : Code} {c : ℕ}
    (ok : keepOK h v w q c = true) (hq : 0 < q.length) : (v (suffix q 1)).isSome = true := by
  have ne : ¬ q.isEmpty = true := by simpa using List.length_pos_iff.mp hq
  rw [keepOK,ite_eq_right ne] at ok
  simp only [Bool.and_eq_true] at ok
  have test := ok.2
  split at test
  · contradiction
  rename_i s hs
  obtain ⟨a,b,e⟩ := fold_reads hq hs
  simp only [show width q 0 = 0 from rfl,beq_self_eq_true,ite_true,bind,pure,
    Option.bind_eq_some_iff,Option.some.injEq,max_eq_left (Nat.zero_le 1)] at e
  obtain ⟨_,_,y,hy,_⟩ := e
  rw [hy]
  rfl

/-! ## A stored column of lower bounds -/

/-- The same search tree as `Shelf`, with one number at each leaf. -/
inductive Rack
  | tip (p : Code) (c : ℕ)
  | fork (pivot : ℕ) (left right : Rack)

namespace Rack

def find (p : Code) (k : ℕ) : Rack → Option ℕ
  | .tip q c => if q == p then some c else none
  | .fork j a b => if k < j then a.find p k else b.find p k

def read (T : Rack) (p : Code) : Option ℕ := T.find p (mark p)

def all (f : Code → ℕ → Bool) : Rack → Bool
  | .tip p c => f p c
  | .fork _ a b => a.all f && b.all f

/-- As for runs, each part can be checked in its own module against the complete tables. -/
def ok (T : Rack) (h : Params) (v : Code → Option Box) : Bool := T.all (keepOK h v T.read)

theorem found {T : Rack} {f : Code → ℕ → Bool} (ok : T.all f = true) {p : Code} {k c : ℕ}
    (hc : T.find p k = some c) : f p c = true := by
  induction T with
  | tip q x =>
    simp only [find,beq_iff_eq,Option.ite_none_right_eq_some,Option.some.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact ok
  | fork j a b ha hb =>
    rw [all,Bool.and_eq_true] at ok
    rw [find] at hc
    split at hc
    · exact ha ok.1 hc
    exact hb ok.2 hc

end Rack
end
end Domino.Checker.Direct.Cuts.Jump
