module

public import Growth1324.Lower.Finite.Prefixes.GapRates

/-! # Unpaid ordinary extensions

For length at least two and final width zero, the sole strict terminal jump has empty
label. Its weight adds to the unit step. The gap driver subtracts
both contributions when forming a signed bill.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

variable {p : Code} {ι : Type} {z d : ℝ}

/-- At length at least two and final width zero, the terminal set consists of the diagonal jump.
A block of length one has no earlier nonempty marked prefix. -/
theorem terminal_zero (len : 2 ≤ p.length) (w : width p p.length = 0) :
    terminal p = {⟨p.length,p.length⟩} := by
  ext ⟨j,k⟩
  rw [terminal,mem_filter,behind,mem_filter,Jump.mem_iff,mem_singleton]
  constructor
  · rintro ⟨⟨⟨_,_,lo,hi⟩,_⟩,e⟩
    change j = p.length at e
    subst j
    change p.length - width p p.length ≤ k at lo
    rw [w,Nat.sub_zero] at lo
    rw [le_antisymm (show k ≤ p.length from hi) lo]
  · intro h
    cases h
    simp only [fromGap,w,and_true]
    omega

/-- The entire row is multiplied by the empty coefficient plus one. -/
theorem Prices.step_zero (len : 2 ≤ p.length) (w : width p p.length = 0)
    (W : Code → ι → ℝ) (x : ι) :
    step z d p W x = (1 + retained z [] [] / d) * W (p.take (p.length-1)) x := by
  rw [step,terminal_zero len w,sum_singleton]
  simp [single,label,part,clip,before,fromGap,add_mul]

/-- The row certificate itself admits the empty extension. -/
theorem Prices.Row.zero_extension {b : Prices ι} {M : ι → ℝ}
    (len : 2 ≤ p.length) (w : width p p.length = 0)
    (prev : b.Row z d (p.take (p.length-1)) M) :
    b.Row z d p (fun x ↦ (1 + retained z [] [] / d) * M x) := by
  have eq := funext (Prices.step_zero (z := z) (d := d) len w (fun _ ↦ M))
  rw [← eq]
  apply Prices.Row.of_step b prev
  intro t ht
  rw [terminal_zero len w,mem_singleton] at ht
  subst t
  simpa [before,fromGap] using prev

/-- The empty representative seeds a one-gap block. -/
theorem Prices.Row.zero_seed {b : Prices ι} {u : ι} (h : b.code u = []) :
    b.Row z d [0] (b.atom u) :=
  .paid (.inl h)

/-- One unpaid extension keeps the seed and adds the empty jump. -/
theorem Prices.Row.two_zero {b : Prices ι} {u : ι} (h : b.code u = []) :
    b.Row z d [0,0] (fun x ↦ (1 + retained z [] [] / d) * b.atom u x) :=
  zero_extension (by decide) rfl (zero_seed h)

/-- The second extension cannot count the jump ending at gap two again. -/
theorem Prices.Row.three_zero {b : Prices ι} {u : ι} (h : b.code u = []) :
    b.Row z d [0,0,0] (fun x ↦ (1 + retained z [] [] / d)^2 * b.atom u x) := by
  simp only [pow_two,mul_assoc]
  exact zero_extension (by decide) rfl (two_zero h)

/-- A nonempty terminal label contributes alongside the diagonal and unit. -/
theorem Prices.step_one (W : Code → ι → ℝ) (x : ι) :
    step z d [0,1] W x =
      (1 + retained z [] [] / d + retained z [1] [] / d) * W [0] x := by
  have e : terminal [0,1] = {⟨2,1⟩,⟨2,2⟩} := by decide +kernel
  rw [step,e,sum_insert (by decide),sum_singleton]
  change W [0] x + (retained z [1] [] / d * W [0] x +
    retained z [] [] / d * W [0] x) = _
  ring

/-- Jumps ending at gap j that start strictly after gap i. -/
def incoming (p : Code) (i j : ℕ) :=
  (jumps p).filter (fun u ↦ u.1 = j ∧ i < fromGap u)

private theorem terminal_image (p : Code) (i : ℕ) :
    (terminal (suffix p i)).image (offset i) = incoming p i p.length := by
  ext t
  rw [incoming,mem_filter]
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb⟩ := mem_filter.mp hu
    obtain ⟨hj,hk⟩ := mem_filter.mp ha
    refine ⟨(mem_filter.mp (mem_offset.mpr hj)).1,?_,?_⟩
    · have := (bounds hj).1
      rw [suffix,length_part] at hb
      change i + u.1 = p.length
      omega
    rw [offset_from (bounds hj).1]
    omega
  · rintro ⟨ht,he,hk⟩
    have h : t ∈ behind p i := mem_filter.mpr ⟨ht,hk.le⟩
    rw [← map_behind] at h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    rw [offset_from (bounds hu).1] at hk
    change i + u.1 = p.length at he
    refine mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨hu,by omega⟩,?_⟩,rfl⟩
    rw [suffix,length_part]
    omega

private theorem suffix_prev {i : ℕ} (hi : i < p.length) :
    (suffix p i).take ((suffix p i).length-1) = suffix (p.take (p.length-1)) i := by
  let n := (suffix p i).length
  have len : n = p.length-i := by unfold n; rw [suffix,length_part,min_self]
  let u : Index := ⟨n,n⟩
  have h : u ∈ jumps (suffix p i) := by
    rw [Jump.mem_iff]
    exact ⟨show 0 < n by omega,le_rfl,Nat.sub_le _ _,le_rfl⟩
  have eq := offset_before h
  rw [before,offset_from (bounds h).1,before] at eq
  have a : fromGap u = n-1 := min_eq_right (Nat.sub_le _ _)
  rw [a,show i+(n-1) = p.length-1 by omega] at eq
  exact eq.symm

/-- Rewrite the local extension using the ambient coordinates of the block. -/
theorem Prices.step_block {i n : ℕ} (hn : n < p.length) (hi : i < n)
    (W : Code → ι → ℝ) (x : ι) :
    step z d (suffix (p.take (n+1)) i) W x =
      W (suffix (p.take n) i) x +
      ∑ u ∈ incoming p i (n+1), single z d p u * W (suffix (before p u) i) x := by
  have len : (p.take (n+1)).length = n+1 := by rw [List.length_take]; omega
  have e : incoming (p.take (n+1)) i (p.take (n+1)).length = incoming p i (n+1) := by
    ext u
    simp only [incoming,jumps_take,through,mem_filter,len]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1.le⟩,h.2⟩⟩
  rw [step,suffix_prev (show i < (p.take (n+1)).length by omega),len,
    Nat.add_sub_cancel,List.take_take,min_eq_left (Nat.le_succ n),← e,
    ← terminal_image,sum_image (offset_inj i).injOn]
  congr 1
  refine sum_congr rfl fun u hu ↦ ?_
  have h := (mem_filter.mp (mem_filter.mp hu).1).1
  have h' := (mem_filter.mp (mem_offset.mpr h)).1
  rw [jumps_take] at h'
  rw [single,single,← label_take h',← before_take h',offset_label h,offset_before h]

end
end Domino.Checker.Direct.Cuts.Jump

namespace Domino.Motif.Frozen
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

/-- A row vanishing through gap i receives the predecessor once, then
exactly the incoming jumps whose source is later than i. -/
theorem ordinary_incoming (p : Code) (z d : ℝ) (i n : ℕ) (A : ℕ → ℝ)
    (zero : ∀ k ≤ i, A k = 0) :
    (∑ k ∈ range (n+1), A k * ordinary p z d k (n+1)) =
      A n + ∑ u ∈ incoming p i (n+1), single z d p u * A (fromGap u) := by
  simp only [ordinary,mul_add,mul_sum,sum_add_distrib,Nat.succ.injEq,mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq' _ n,ite_eq_left (mem_range.mpr (Nat.lt_succ_self _)),sum_comm,
    incoming,sum_filter]
  congr 1
  refine sum_congr rfl fun u hu ↦ ?_
  by_cases e : u.1 = n+1
  · have lt := (from_lt hu).trans_eq e
    by_cases h : i < fromGap u
    · simp [e,sum_ite_eq,mem_range,lt,h,mul_comm]
    · simp [e,sum_ite_eq,mem_range,lt,h,zero _ (not_lt.mp h)]
  simp [e]

variable {m : Menu} (t : Frozen m) (f : Forest)
variable {κ : Type} [Fintype κ] {g : ℕ} {r : ℝ} {M : Code → κ → ℝ}
variable (hr : SmallRoot g r) (discount : κ → ℝ)

/-- The convolution subtracted from a marked interval by the driver
is precisely the discounted value of the ordinary extension. -/
theorem step_discount {i n : ℕ} (hi : i < n) (hn : n < nodes f) :
    let p := Context.code f
    let D := t.driver f (M := M) hr discount
    (∑ k ∈ range (n+1), D.M i k * D.Q k (n+1)) =
      ∑ x, Prices.step (Cuts.rate g) (den g r) (Jump.suffix (p.take (n+1)) i) M x *
        discount x := by
  intro p D
  have bound : n < p.length := by simpa [p,Context.code_length] using hn
  have mass (k : ℕ) (hk : i < k) :
      D.M i k = ∑ x, M (Jump.suffix (p.take k) i) x * discount x := by
    simp only [D,p,driver,ite_eq_left hk]
  change (∑ k ∈ range (n+1), D.M i k * ordinary p (Cuts.rate g) (den g r) k (n+1)) = _
  rw [ordinary_incoming p _ _ i n (D.M i) (fun k h ↦ D.strict i k h),mass n hi]
  simp only [Prices.step_block bound hi,add_mul,sum_add_distrib,sum_mul]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [mass _ (mem_filter.mp hu).2.2,mul_sum]
  simp only [Jump.before,mul_assoc]

/-- For a block of at least two positions the signed bill charges the difference from the ordinary row. -/
theorem bill_step {i n : ℕ} (hi : i < n) (hn : n < nodes f) :
    let q := Jump.suffix ((Context.code f).take (n+1)) i
    (t.driver f (M := M) hr discount).bill i (n+1) =
      ∑ x, (M q x - Prices.step (Cuts.rate g) (den g r) q M x) * discount x := by
  intro q
  have e := step_discount t f (M := M) hr discount hi hn
  dsimp only at e
  rw [Driver.bill,e]
  simp only [sub_mul,sum_sub_distrib]
  congr 1
  simp only [driver,ite_eq_left (show i < n+1 by omega),q]

/-- Choosing the ordinary extension of the same table makes the bill
vanish, for every discount vector. -/
theorem unpaid_bill {i n : ℕ} (hi : i < n) (hn : n < nodes f)
    (unpaid : let q := Jump.suffix ((Context.code f).take (n+1)) i
              M q = Prices.step (Cuts.rate g) (den g r) q M) :
    (t.driver f (M := M) hr discount).bill i (n+1) = 0 := by
  have e := bill_step t f (M := M) hr discount hi hn
  dsimp only at e unpaid
  rw [e,unpaid]
  simp

end
end Domino.Motif.Frozen
