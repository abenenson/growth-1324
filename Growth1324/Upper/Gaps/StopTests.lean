import Growth1324.Upper.Gaps.Histories

open Filter Topology Signed Signed.Gap Signed.Gap.RealGap ScanToken
noncomputable section
namespace GapHistory
variable {S I : Type} (E : Engine S I) {α δ : ℚ}

def tagged (α δ : ℚ) (X : List ℕ → I → ℝ) (i : I) (w : List ℕ) :=
  walk E α (fun j ↦ (δ : ℝ) * X (labels E w) j) w i

theorem absTagged (hb : α ≤ 1) (hd : 0 ≤ δ) (X : List ℕ → I → ℝ) (i : I) (w : List ℕ) :
    |tagged E α δ X i w| = tagged E α δ (fun l j ↦ |X l j|) i w := by
  have d : (0 : ℝ) ≤ δ := Rat.cast_nonneg.mpr hd
  simp only [tagged,absoluteWalk E hb,abs_mul,abs_of_nonneg d]

def inner (α δ : ℚ) (X : List ℕ → I → ℝ) (k : ℕ) (i : I) (t : ℕ) :=
  (1-(α : ℝ)) * term E.M
    (fun j ↦ tally (fun ls ↦ X (min t E.fuel :: ls)) (items E α δ k j)) (E.start i) t

theorem innerSum (α δ : ℚ) (X : List ℕ → I → ℝ) (k : ℕ) (i : I) :
    HasSum (inner E α δ X k i) (tally X (items E α δ (k+1) i)) := by
  rw [items,tallyStep]
  exact (slotSum E.M (fun l j ↦ tally (fun ls ↦ X (l::ls)) (items E α δ k j))
    _ (E.fixed i)).mul_left _

/-- Signed regrouping at any fixed length. A test may select one entire sequence
of row occurrences, a terminal boundary, or both. -/
theorem occurrences (hb : α ≤ 1) (hd : 0 ≤ δ) (X : List ℕ → I → ℝ) (k : ℕ) (i : I) :
    HasSum (fun w : Words k ↦ tagged E α δ X i w.val) (tally X (items E α δ k i)) := by
  induction k generalizing i X with
  | zero =>
    simpa only [items,tally,score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,tagged,labels,walk] using
      emptySum (fun w ↦ tagged E α δ X i w.val)
  | succ k ih =>
    have child (Y : List ℕ → I → ℝ) (t : ℕ) :
        HasSum (fun w : Words k ↦ tagged E α δ Y i (t::w.val)) (inner E α δ Y k i t) := by
      unfold inner tagged
      simp only [labels,List.map_cons,walk,term,pay]
      cases E.M.dest (E.M.up^[t] (E.start i)) with
      | none => simp
      | some j =>
        exact ((ih (fun ls ↦ Y (min t E.fuel :: ls)) j).mul_left _).mul_left _
    let A := fun l j ↦ |X l j|
    refine flatten (splitHead k) _ (g := inner E α δ X k i) (u := inner E α δ A k i)
      (child X) ?_ (innerSum E α δ A k i).summable (innerSum E α δ X k i)
    intro t
    exact (child A t).congr_fun fun w ↦ absTagged E hb hd X i (t::w.val)

theorem activeSum (hb : α ≤ 1) (X : I → ℝ) (k : ℕ) (i : I) :
    HasSum (fun w : Words k ↦ walk E α X w.val i) (front α (kernel E) X k i) := by
  have a := occurrences E hb (δ := 1) zero_le_one (fun _ ↦ X) k i
  rw [tallyPlain, activeList, survivors] at a
  simpa only [tagged,Rat.cast_one,one_mul] using a

theorem stoppedSum (ha : 0 < α) (hb : α ≤ 1) (X : I → ℝ) (k : ℕ) (i : I) :
    HasSum (fun w : Words k ↦ stopped E α X i w.val)
      (collect X (later α (kernel E) 1 k i)) := by
  have a := occurrences E hb ha.le (fun _ ↦ X) k i
  rw [tallyPlain, stopList] at a
  exact a

theorem absStopped (ha : 0 < α) (hb : α ≤ 1) (X : I → ℝ) (i : I) (w : List ℕ) :
    |stopped E α X i w| = stopped E α (fun j ↦ |X j|) i w :=
  absTagged E hb ha.le (fun _ ↦ X) i w

theorem all [Finite I] (ha : 0 < α) (hb : α ≤ 1) (X : I → ℝ) (i : I) :
    HasSum (stopped E α X i) (value α (kernel E) X i) := by
  have block (Y : I → ℝ) (k : ℕ) : HasSum (fun w : Words k ↦ stopped E α Y i w.val)
      (front α (kernel E) (stop α Y) k i) := activeSum E hb _ _ _
  let A := fun j ↦ |X j|
  have h := valid E ha hb
  refine flatten (Equiv.sigmaFiberEquiv (List.length (α := ℕ))) _
    (g := fun k ↦ front α (kernel E) (stop α X) k i)
    (u := fun k ↦ front α (kernel E) (stop α A) k i) (block X) ?_
    (series h A i).summable (series h X i)
  exact fun k ↦ (block A k).congr_fun fun w ↦ absStopped E ha hb X i w.val

theorem allAbs [Finite I] (ha : 0 < α) (hb : α ≤ 1) (X : I → ℝ) (i : I) :
    HasSum (fun w ↦ |stopped E α X i w|) (value α (kernel E) (fun j ↦ |X j|) i) :=
  (all E ha hb _ i).congr_fun fun w ↦ absStopped E ha hb X i w

/-- Any grouping of complete histories is legitimate, including by endpoint. -/
theorem regroup [Finite I] (ha : 0 < α) (hb : α ≤ 1) (X : I → ℝ) (i : I)
    {J : Type} (f : List ℕ → J) :
    HasSum (fun j ↦ ∑' w : f ⁻¹' {j}, stopped E α X i w.val) (value α (kernel E) X i) :=
  (all E ha hb X i).tsum_fiberwise f

def select (l : List ℕ) (X : I → ℝ) (u : List ℕ) (j : I) :=
  if u = l then X j else 0

theorem miss (l : List ℕ) (X : I → ℝ) (ps : List (Item I))
    (h : l ∉ ps.map Prod.fst) : tally (select l X) ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    change score (select l X) p + tally (select l X) ps = _
    rw [ih h.2]
    simp [score,select,Ne.symm h.1]

theorem hit (X : I → ℝ) (ps : List (Item I)) (p : Item I)
    (d : (ps.map Prod.fst).Nodup) (h : p ∈ ps) :
    tally (select p.1 X) ps = (p.2.weight : ℝ) * X p.2.last := by
  induction ps with
  | nil => cases h
  | cons a ps ih =>
    rw [List.map_cons,List.nodup_cons] at d
    change score (select p.1 X) a + tally (select p.1 X) ps = _
    rcases List.mem_cons.mp h with rfl | h
    · rw [miss _ _ _ d.1]
      simp [score,select]
    have ne : a.1 ≠ p.1 := fun eq ↦ d.1 (eq.symm ▸ List.mem_map_of_mem h)
    rw [ih d.2 h]
    simp [score,select,ne]

theorem oneOccurrence (ha : 0 < α) (hb : α ≤ 1) (X : I → ℝ) (k : ℕ)
    (i : I) (p : Item I) (hp : p ∈ items E α α k i) :
    HasSum (fun w : Words k ↦ if labels E w.val = p.1 then stopped E α X i w.val else 0)
      ((p.2.weight : ℝ) * X p.2.last) := by
  have a := occurrences E hb ha.le (select p.1 X) k i
  rw [hit X _ p (uniqueLabels E α α k i) hp] at a
  refine a.congr_fun ?_
  intro w
  change _ = stopped E α (select p.1 X (labels E w.val)) i w.val
  by_cases h : labels E w.val = p.1
  · rw [ite_eq_left h,show select p.1 X (labels E w.val) = X by funext j; simp [select,h]]
  rw [ite_eq_right h,exactWeight]
  cases endpoint E w.val i <;> simp [pay,select,h]

end GapHistory
