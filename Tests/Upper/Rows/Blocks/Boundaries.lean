import Growth1324.Upper.Check.Rows.Blocks.BlockRowTest

open Coefficient ExactGap Packed
namespace BlockZ

theorem nearestEdges (r : ℕ) (w : ℤ) :
    nearestOK (scaled (r+1) (w*base (r+1) - base r)) (price w) = true ∧
    nearestOK (scaled (r+1) (w*base (r+1) + base r - 1)) (price w) = true ∧
    nearestOK (scaled (r+1) (w*base (r+1) + base r)) (price w) ≠ true := by
  have := twice r
  have h := base_pos r
  simp only [nearest,inside,Ne]
  omega

theorem ceilingEdges (r : ℕ) (w : ℤ) :
    ceilingOK (scaled r (w*base r)) (price w) = true ∧
    ceilingOK (scaled r (w*base r + 1 - base r)) (price w) = true ∧
    ceilingOK (scaled r (w*base r - base r)) (price w) ≠ true ∧
    ceilingOK (scaled r (w*base r + 1)) (price w) ≠ true := by
  have := base_pos r
  simp only [ceiling,inside,Ne]
  omega

theorem offsetEdges (r : ℕ) (w off : ℤ) :
    ceilingOK (scaled r (w*base r - off*base r) + price off) (price w) = true ∧
    ceilingOK (scaled r (w*base r - off*base r + 1) + price off) (price w) ≠ true := by
  have := base_pos r
  simp only [offsetCeiling,inside,Ne]
  omega

theorem wrongOffset (r : ℕ) (w off : ℤ) (h : off < 0) :
    ceilingOK (scaled r (w*base r + off*base r) + price off) (price w) ≠ true := by
  have z := mul_le_mul_of_nonneg_right (show off ≤ -1 by omega) (base_pos r).le
  rw [neg_one_mul] at z
  rw [Ne,offsetCeiling,inside]
  omega

theorem padding (P : Policy) (r : ℕ) (n w : FreeRound.Vec) (i : Field) (h : pad P i)
    (wrong : n i ≠ 0 ∨ w i ≠ 0) :
    roundedOK P (fun j => scaled (r+1) (n j)) w ≠ true := by
  intro ok
  obtain ⟨a,b⟩ := (field P r n w i).mp (PayCheck.all_sites.mp ok i)
  have hz := a h
  obtain ⟨z,l,u⟩ := of_decide_eq_true h
  simp [bits,h,lo,z,not_lt.mpr l,u,hz,inside,base] at b
  omega

theorem mixed (r : ℕ) (o : ℤ) (i : Field) (hi : 10 ≤ i.val) (lt : i.val < 20) :
    bits ⟨10,o⟩ r i = 0 ∧ bits ⟨20,o⟩ r i = r+1 ∧
    lo ⟨10,o⟩ r i = 0 ∧ lo ⟨20,o⟩ r i = base r := by
  have z : i ≠ 0 := by intro e; subst i; simp at hi
  simp [bits,pad,lo,hi,lt,z,not_lt.mpr hi,not_le.mpr lt]

theorem outerFields (r : ℕ) (P : Policy) (h : P.width ≤ 20) (i : Field) (hi : 20 ≤ i.val) :
    bits P r i = r+1 ∧ lo P r i = base (r+1) - 1 := by
  have z : i ≠ 0 := by intro e; subst i; simp at hi
  simp [bits,pad,lo,z,not_lt.mpr hi,not_lt.mpr (h.trans hi)]

/-- A carry from an unselected field can erase the selected error without a guard. -/
theorem aliasCarry (t : ℕ) :
    let f : Packed.Vec := fun i => if i = 0 then base (t+1) else -1
    let sel := fun i : ℕ => decide (i = 1)
    test (pack (t+1) 2 f) (bias t 2) (mask t 2 sel (fun _ => 0)) (target t 2 sel) = true ∧
      ¬ inside 0 (f 1) ∧ ¬ |f 0| < base t := by
  intro f sel
  have eq : pack (t+1) 2 f = pack (t+1) 2 (fun _ => 0) := by
    simp [f,pack]
  have h := base_pos t
  refine ⟨(range sel (fun _ => 0) eq (by simp) (by simp)).2.mpr ?_,?_,?_⟩
  · intro _ _ _
    exact ⟨le_rfl,base_pos _⟩
  · simp [inside,f]
  change ¬ |base (t+1)| < base t
  rw [abs_of_pos (base_pos _),twice]
  omega

theorem borrow (t : ℕ) (u : ℤ) :
    -1 + base (t+1)*u = base (t+1)-1 + base (t+1)*(u-1) := by ring

theorem rejectSelected {t n : ℕ} {f : Packed.Vec} (sel : ℕ → Bool) (w : ℕ → ℕ)
    (fit : ∀ i, i < n → |f i| < base t)
    (width : ∀ i, i < n → sel i → w i ≤ t)
    (i : ℕ) (hi : i < n) (hs : sel i) (bad : f i < 0 ∨ base (w i) ≤ f i) :
    test (pack (t+1) n f) (bias t n) (mask t n sel w) (target t n sel) ≠ true := by
  intro pass
  have h := (range sel w rfl fit width).2.mp pass i hi hs
  unfold inside at h
  omega

theorem strictRoom (t m b : ℕ) (q : ℤ)
    (over : 2^t ≤ 3*m*(b*b) ∨ 2^t ≤ 2*q.natAbs + 2*m*(b*b)) : room t m b q ≠ true := by
  simp only [room,decide_eq_true_eq,Ne]
  omega

theorem squareEdges {t m b : ℕ} (x : Packed.Vec) (y : ℤ)
    (hy : y = pack (t+1) (2*m) (mirror m x))
    (hx : ∀ i, i < m → (x i).natAbs ≤ b)
    (a : room t m b (squares m x)) (c : room t m b (squares m x - 1)) :
    squareTest t m y (squares m x) = true ∧ squareTest t m y (squares m x - 1) ≠ true := by
  rw [Ne,ms hy hx a,ms hy hx c]
  omega

end BlockZ
