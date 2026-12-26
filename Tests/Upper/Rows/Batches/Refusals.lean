import Growth1324.Upper.Check.Rows.Batches.BatchReceipt
import Tests.Upper.Rows.Blocks.Boundaries

open Packed Assembly Coefficient BlockZ
namespace BatchZ

/-- An unchecked lower position can wipe out the selected error above it. -/
theorem carry (t : ℕ) :
    let e := fun b : Fin 2 => if b.val = 0 then base (t+1) else -1
    let sel := fun b : Fin 2 => decide (b.val = 1)
    maskedTest sel t 0 (gather (t+1) e) = true ∧ sel 0 = false ∧
      sel 1 = true ∧ ¬ inside 0 (e 1) ∧ ¬ |e 0| < base t := by
  intro e sel
  have eq : gather (t+1) e = pack (t+1) 2 (extend (fun _ : Fin 2 => 0)) := by
    rw [gather,treeEq]
    change base (t+1) + base (t+1)*(-1 + base (t+1)*0) =
      0 + base (t+1)*(0 + base (t+1)*0)
    ring
  have p := base_pos t
  refine ⟨(maskSpec sel _ eq (by simp) (Nat.zero_le _)).mpr ?_,rfl,rfl,?_,?_⟩
  · exact fun _ _ => ⟨le_rfl,base_pos _⟩
  · change ¬ inside 0 (-1)
    simp [inside]
  change ¬ |base (t+1)| < base t
  rw [abs_of_pos (base_pos _),twice]
  omega

theorem badShift (r : ℕ) :
    inside (r+1) (base (r+1) - base (r+1) + (base (r+1)-1)) ∧
    ¬ inside (r+1) (base (r+1) - base r + (base (r+1)-1)) := by
  have := base_pos r
  rw [twice]
  unfold inside
  rw [twice]
  omega

variable {k n : ℕ} (sel : Fin k → Bool) (w w' : Fin k → FreeRound.Vec)
    (D : Tier n) (d : Data D) (S : ReadZ.Layout D) (L : TablesZ D)
    (P : Policy) (r : Fin 8) (x : Fin k → Key D → ℤ)

theorem garbage (agree : ∀ b, sel b → w b = w' b) :
    takeW sel w = takeW sel w' := by
  funext b
  by_cases h : sel b
  · simp [takeW,h,agree b h]
  simp [takeW,h]

theorem emptyUnion (none : ∀ b, sel b = false) (v : Key D → ℤ) (ones : ℤ) :
    slot sel w D d S L P r v ones = true := by simp [slot,none]

theorem rejectCap (b : Fin k) (hb : sel b) (i : Field) (over : L.wc < |w b i|) :
    protect sel w D L P ≠ true := by
  intro pass
  exact over.not_ge (uncap D L (w b) (((protectSpec sel w D L P).mp pass b hb).1) i)

theorem rejectPad (b : Fin k) (hb : sel b) (i : Field) (hp : pad P i) (bad : w b i ≠ 0) :
    protect sel w D L P ≠ true := by
  intro pass
  exact bad (((protectSpec sel w D L P).mp pass b hb).2 i hp)

theorem uncheckedNeighbor (room : rowRoom P L.t d.r L.cap L.wc (matrix D d r) = true)
    (hx : ∀ b j, |x b j| ≤ L.cap j) (g : protect sel w D L P = true)
    (a b : Fin k) (ha : sel a) (hb : sel b = false) (i : Field) :
    |lin (x b) (matrix D d r) i + lo P d.r i| < base L.t := by
  have h := envelope sel w D d L P r i x room hx
    (fun j hj => ((protectSpec sel w D L P).mp g j hj).1) ⟨a,ha⟩ b
  simpa [error,takeW,hb] using h

theorem rejectField (hi : ReadZ.inverse D S = true)
    (hc : colOK L.t (L.C r) (matrix D d r) = true)
    (hr : rowRoom P L.t d.r L.cap L.wc (matrix D d r) = true)
    (hx : ∀ b j, |x b j| ≤ L.cap j) (b : Fin k) (hb : sel b)
    (i : Field) (bad : fieldOK P (fun j => scaled (d.r+1)
      (lin (x b) (matrix D d r) j)) (w b) i ≠ true) :
    slot sel w D d S L P r (atKey D (columns D (L.t+1) x)) (gather (L.t+1) (fun _ : Fin k => 1)) ≠ true := by
  intro pass
  obtain ⟨bound,check⟩ := (slotSpec sel w D d S L P r x hi hc hr hx).mp pass b hb
  exact bad (PayCheck.all_sites.mp ((rowLin (x := x b) (w := w b) hc hr (hx b)
    (uncap D L (w b) bound)).mp check) i)

end BatchZ
