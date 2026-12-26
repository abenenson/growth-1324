module

public import Growth1324.Lower.Finite.Jumps.OrdinaryIntervals

/-! # Shift a strict jump into a suffix of the ambient profile

Clipping keeps exactly the jumps starting at or after the cut.
The last-step weight is unchanged. The earlier prefix is itself clipped at the cut.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Motif.Context
noncomputable section

variable {p : Code} {g : ℕ} {r : ℝ} {m : ℕ} {t : Index}

def offset (m : ℕ) (t : Index) : Index := ⟨m+t.1,m+t.2⟩
def behind (p : Code) (m : ℕ) := (jumps p).filter (fun t ↦ m ≤ fromGap t)

theorem mem_iff : t ∈ jumps p ↔
    0 < t.1 ∧ t.1 ≤ p.length ∧ t.1-width p t.1 ≤ t.2 ∧ t.2 ≤ t.1 := by
  refine ⟨bounds,fun h ↦ mem_sigma.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  rw [starts,ite_eq_right h.1.ne',mem_Ico]
  omega

theorem from_lt (h : t ∈ jumps p) : fromGap t < t.1 := by
  have := (bounds h).1
  unfold fromGap
  omega

theorem mem_offset : offset m t ∈ behind p m ↔ t ∈ jumps (suffix p m) := by
  rw [behind,Finset.mem_filter,mem_iff,mem_iff]
  simp only [offset,fromGap,suffix,length_part]
  by_cases h : t.1 ≤ p.length-m
  · rw [width_part _ _ _ _ h]
    omega
  omega

theorem offset_from (h : 0 < t.1) : fromGap (offset m t) = m+fromGap t := by
  simp only [fromGap,offset]
  omega

theorem map_behind (p : Code) (m : ℕ) :
    (jumps (suffix p m)).image (offset m) = behind p m := by
  ext t
  rw [mem_image]
  refine ⟨fun ⟨u,h,e⟩ ↦ e ▸ mem_offset.mpr h,fun h ↦ ?_⟩
  have hi := (mem_filter.mp h).2
  have hj := (bounds (mem_filter.mp h).1).1
  unfold fromGap at hi
  let u : Index := ⟨t.1-m,t.2-m⟩
  have e : offset m u = t := by
    simp only [offset,u,Nat.add_sub_of_le (show m ≤ t.1 by omega),
      Nat.add_sub_of_le (show m ≤ t.2 by omega)]
  exact ⟨u,mem_offset.mp (e.symm ▸ h),e⟩

theorem offset_inj (m : ℕ) : Function.Injective (offset m) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have e := congrArg Sigma.fst h
  have d := congrArg (fun x : Index ↦ x.2) h
  simp only [offset,Nat.add_right_inj] at e d
  rw [e,d]

theorem nested {i j : ℕ} (h : i ≤ j) (hj : j ≤ p.length-m) :
    part (suffix p m) i j = part p (m+i) (m+j) := by
  have len : (part (suffix p m) i j).length = j-i := by
    rw [length_part,suffix,length_part]
    omega
  refine ext_width (by rw [len,length_part]; omega) fun k hk ↦ ?_
  rw [len] at hk
  rw [width_part _ _ _ _ hk,suffix,width_part _ _ _ _ (by omega),
    width_part p (m+i) (m+j) k (by omega),Nat.add_assoc]
  omega

theorem offset_label (h : t ∈ jumps (suffix p m)) :
    label p (offset m t) = label (suffix p m) t := by
  have hi := (bounds h).2.1
  rw [suffix,length_part] at hi
  exact (nested (bounds h).2.2.2 (by omega)).symm

theorem offset_before (h : t ∈ jumps (suffix p m)) :
    suffix (before p (offset m t)) m = before (suffix p m) t := by
  have hi := (bounds h).2.1
  have ht := from_lt h
  rw [suffix,length_part] at hi
  rw [before,offset_from (bounds h).1,suffix,List.length_take,min_eq_left (by omega),
    before,suffix]
  have aux (p : Code) (k : ℕ) : (part p m p.length).take k =
      part (part p m p.length) 0 k := by
    simpa [Normal,part] using ((normal_part p m p.length).take k).symm
  rw [aux,← suffix,nested (Nat.zero_le _) (by omega),Nat.add_zero]
  simp only [part,List.drop_take,List.take_take,min_self]

theorem suffix_run (hr : SmallRoot g r) (p : Code) (m : ℕ) :
    run (rate g) (den g r) (suffix p m) =
      1 + ∑ t ∈ behind p m, single (rate g) (den g r) p t *
        run (rate g) (den g r) (suffix (before p t) m) := by
  rw [last_run hr (show Normal (suffix p m) from normal_part ..),← map_behind,
    sum_image (offset_inj m).injOn]
  congr 1
  refine sum_congr rfl fun x hx ↦ ?_
  rw [offset_before hx,single,single,offset_label hx]

end
end Domino.Checker.Direct.Cuts.Jump
