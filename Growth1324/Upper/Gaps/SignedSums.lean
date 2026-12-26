import Growth1324.Upper.Gaps.Survivors

open Filter Topology Function Signed Signed.Gap Signed.Gap.RealGap ScanToken
noncomputable section
namespace GapHistory

/-- Flatten a signed sum only after checking absolute summability inside
each fiber and summability of the resulting absolute totals. -/
theorem flatten {A C : Type} {D : A → Type} (e : (Σ a, D a) ≃ C)
    (f : C → ℝ) {g u : A → ℝ} {v : ℝ}
    (inner : ∀ a, HasSum (fun d ↦ f (e ⟨a,d⟩)) (g a))
    (absolute : ∀ a, HasSum (fun d ↦ |f (e ⟨a,d⟩)|) (u a))
    (major : Summable u) (outer : HasSum g v) : HasSum f v := by
  apply e.hasSum_iff.mp
  refine outer.sigma_of_hasSum inner (Summable.of_abs ?_)
  apply (summable_sigma_of_nonneg (fun _ ↦ abs_nonneg _)).mpr
  exact ⟨fun a ↦ (absolute a).summable,
    major.congr (fun a ↦ (absolute a).tsum_eq.symm)⟩

abbrev Words (k : ℕ) := {w : List ℕ // w.length = k}

def splitHead (k : ℕ) : (Σ _ : ℕ, Words k) ≃ Words (k+1) where
  toFun p := ⟨p.1 :: p.2.val, by simp [p.2.property]⟩
  invFun
    | ⟨t::w,h⟩ => ⟨t,w,Nat.succ.inj h⟩
  left_inv := by rintro ⟨t, w, h⟩; rfl
  right_inv := by
    rintro ⟨_|⟨t,w⟩,h⟩
    · simp at h
    rfl

theorem emptySum (f : Words 0 → ℝ) : HasSum f (f ⟨[],rfl⟩) := by
  apply hasSum_single
  rintro ⟨w,h⟩ ne
  exact (ne (Subtype.ext (List.length_eq_zero_iff.mp h))).elim

variable {S I : Type} (M : Machine S I)

/-- A row slot is named by its open count, capped at the final slot.
A killed close leaves a hole in this numbering. -/
abbrev Marked (I : Type) := List (ℕ × (I × ℚ))

def slot (d : Option I) (a : ℚ) (r : Marked I) : Marked I :=
  d.elim r fun i ↦ (0,i,a) :: r

def shift (q : ℚ) (e : ℕ × (I × ℚ)) := (e.1+1,e.2.1,q*e.2.2)

def marked : ℕ → S → Marked I
  | 0,s => slot (M.dest s) 1 []
  | n+1,s => slot (M.dest s) (1-M.q s)
      ((marked n (M.up s)).map (shift (M.q s)))

theorem erase (s : S) (n : ℕ) : (marked M n s).map Prod.snd = edges M n s := by
  induction n generalizing s with
  | zero => cases h : M.dest s <;> simp [marked,edges,slot,put,h]
  | succ n ih =>
    rw [marked,edges,← ih]
    cases M.dest s <;> simp [slot,put,scale,List.map_map,Function.comp_def,shift]

theorem distinct (s : S) (n : ℕ) : ((marked M n s).map Prod.fst).Nodup := by
  induction n generalizing s with
  | zero => cases h : M.dest s <;> simp [marked,slot,h]
  | succ n ih =>
    have d := (ih (M.up s)).map Nat.succ_injective
    rw [List.map_map] at d
    rw [marked]
    cases M.dest s with
    | none => rw [slot,Option.elim_none,List.map_map]; exact d
    | some j =>
      rw [slot,Option.elim_some,List.map_cons,List.nodup_cons]
      exact ⟨by simp [shift], by rw [List.map_map]; exact d⟩

def applyMarks (Y : ℕ → I → ℝ) (r : Marked I) : ℝ :=
  (r.map fun p ↦ (p.2.2 : ℝ) * Y p.1 p.2.1).sum

theorem slotApply (Y : ℕ → I → ℝ) (d : Option I) (a : ℚ) (r : Marked I) :
    applyMarks Y (slot d a r) = (a : ℝ) * pay (Y 0) d + applyMarks Y r := by
  cases d <;> simp [applyMarks,slot,pay]

theorem shiftApply (Y : ℕ → I → ℝ) (q : ℚ) (r : Marked I) :
    applyMarks Y (r.map (shift q)) = (q : ℝ) * applyMarks (fun t ↦ Y (t+1)) r := by
  induction r with
  | nil => simp [applyMarks]
  | cons p r ih =>
    simp only [applyMarks,List.map_cons,List.sum_cons,shift,Rat.cast_mul] at ih ⊢
    rw [ih,mul_add,mul_assoc]

/-- Tests can distinguish two slots even if both destination and weight coincide. -/
theorem slotSum (Y : ℕ → I → ℝ) (s : S) {n : ℕ} (h : Stable M n s) :
    HasSum (fun t ↦ term M (Y (min t n)) s t) (applyMarks Y (marked M n s)) := by
  induction n generalizing s Y with
  | zero =>
    simp only [Nat.min_zero]
    have a := histories M (Y 0) s h
    rw [edges,putRow] at a
    rw [marked,slotApply]
    exact a
  | succ n ih =>
    rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,marked,slotApply,shiftApply]
    have z : term M (Y (min 0 (n+1))) s 0 = ((1-M.q s : ℚ) : ℝ) * pay (Y 0) (M.dest s) := by
      simp [term,first,live]
    rw [z,add_sub_cancel_left]
    simpa only [term, first, live, iterate_succ_apply, Rat.cast_mul, mul_assoc,
      Nat.succ_min_succ] using (ih (fun t ↦ Y (t+1)) (M.up s) h).mul_left (M.q s : ℝ)

end GapHistory
