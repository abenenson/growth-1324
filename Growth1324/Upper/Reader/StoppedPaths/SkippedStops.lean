import Growth1324.Upper.Reader.StoppedPaths.StoppedRows

namespace Signed.Gap

variable {ι : Type} {α K : Rat} {B : Kernel ι} {L : Pay ι}

/-- Take n continuations, then stop at one of the next m opportunities. -/
def later (α : Rat) (B : Kernel ι) (m : Nat) : Nat → ι → List (Path ι)
  | 0, i => paths α B m i
  | n+1, i => (B i).flatMap fun e => (later α B m n e.1).map (extend α e)

theorem actCombine {x y z : Pay ι} (eq : ∀ j, x j + y j = z j) (r : Row ι) :
    act x r + act y r = act z r := by
  induction r with
  | nil => rw [act, act, act, Rat.zero_add]
  | cons e r ih =>
    obtain ⟨j, w⟩ := e
    rw [act, act, act, Rat.add_assoc, Rat.add_left_comm (act x r), ih,
      ← Rat.add_assoc, ← Rat.mul_add, eq]

theorem partition (n m : Nat) (i : ι) :
    total L (later α B m n i) = trunc α B L (n+m) i - trunc α B L n i := by
  apply Rat.add_right_cancel (trunc α B L n i)
  rw [Rat.sub_add_cancel]
  induction n generalizing i with
  | zero => rw [empty, Rat.add_zero, Nat.zero_add]; rfl
  | succ n ih =>
    have a := actCombine (x := fun j => total L (later α B m n j)) (y := trunc α B L n)
      (z := trunc α B L (n+m)) ih (B i)
    rw [later, branches, Nat.succ_add, succ n, succ (n+m), step, step,
      Rat.add_left_comm, ← Rat.mul_add, a]

theorem laterWeights (h : Law α B) (n m : Nat) (i : ι) :
    ∀ p ∈ later α B m n i, 0 ≤ p.weight := by
  induction n generalizing i with
  | zero => exact weights h m i
  | succ n ih =>
    intro p hp
    rw [later] at hp
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
    exact Rat.mul_nonneg (Rat.mul_nonneg (cont h) (h.weights i e he)) (ih e.1 q hq)

theorem absProduct {w a : Rat} (hw : 0 ≤ w) : (w * a).abs = w * a.abs := by
  rcases Rat.le_total (a := 0) (b := a) with ha | ha
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg hw ha), Rat.abs_of_nonneg ha]
  · have e := Rat.mul_le_mul_of_nonneg_left ha hw
    rw [Rat.mul_zero] at e
    rw [Rat.abs_of_nonpos e, Rat.abs_of_nonpos ha, Rat.mul_neg]

theorem absSum (ps : List (Path ι)) (hw : ∀ p ∈ ps, 0 ≤ p.weight) :
    (ps.map fun p => (p.weight * L p.last).abs).sum = total (fun j => (L j).abs) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, absProduct (hw p List.mem_cons_self), total,
      ih (fun q hq => hw q (List.mem_cons_of_mem p hq))]

theorem omitted (h : Law α B) (b : ∀ i, (L i).abs ≤ K) (n m : Nat) (i : ι) :
    ((later α B m n i).map fun p => (p.weight * L p.last).abs).sum ≤ K * (1-α)^n := by
  rw [absSum _ (laterWeights h n m i), partition]
  exact (absIff.mp (absoluteTail h b n m i)).1

end Signed.Gap
