import Growth1324.Upper.Check.Walks.WalkPacket

namespace WalkHostile
open Contour ExactGap PayWalk Sharded

variable {n : ℕ} (e : Site ≃ Fin n) (q : Weights) (i : Fin n) (w : Walk n)

theorem no_alias (j : Fin n) (hne : i ≠ j)
    (hi : walkOK e q i w = true) : walkOK e q j w ≠ true := by
  intro hj
  exact hne ((of_decide_eq_true (Bool.and_eq_true_iff.mp hi).1).symm.trans
    (of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1))

theorem wrong_destination (t : Fin 11)
    (bad : w.cells[t.val].1 ≠ e (finish (advance^[t.val] (Scan.init e i)))) :
    walkOK e q i w ≠ true := by
  intro ok
  exact bad (congrArg Prod.fst (cell_eq e q w ok t))

theorem wrong_weight (t : Fin 11)
    (bad : w.cells[t.val].2 ≠ num q (advance^[t.val] (Scan.init e i))) :
    walkOK e q i w ≠ true := by
  intro ok
  exact bad (congrArg Prod.snd (cell_eq e q w ok t))

theorem wrong_site (j : Fin n) (t : Fin 11)
    (atJ : w.cells[t.val].1 = j)
    (bad : e.symm j ≠ finish (advance^[t.val] (Scan.init e i))) :
    walkOK e q i w ≠ true :=
  wrong_destination e q i w t fun eq => bad (e.symm_apply_eq.mpr (atJ.symm.trans eq))

theorem signed_range (ok : walkOK e q i w = true) (t : Fin 11) :
    0 ≤ w.cells[t.val].2 ∧ w.cells[t.val].2 < 805306368 := by
  rw [cell_eq e q w ok t]
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (q _).isLt⟩

theorem wrong_q (q' : Weights) (ok : walkOK e q i w = true) (t : Fin 11)
    (diff : num q (advance^[t.val] (Scan.init e i)) ≠ num q' (advance^[t.val] (Scan.init e i))) :
    walkOK e q' i w ≠ true := by
  apply wrong_weight e q' i w t
  rw [cell_eq e q w ok t]
  exact diff

theorem terminal (f : Fin n → ℤ) :
    accumFrom w f 0 10 (by decide) = f w.cells[10].1 := rfl

theorem penultimate (f : Fin n → ℤ) :
    accumFrom w f 1 9 (by decide) = (Q-w.cells[9].2)*f w.cells[9].1 +
      w.cells[9].2*f w.cells[10].1 := by
  rw [accumFrom,power_eq,pow_zero,mul_one]
  rfl

/-- These two sites use the same first destination. -/
def nested : Site := after (O (O [])) (.up (.up .nil))

theorem first_alias :
    e nested ≠ e start ∧ finish (enter nested) = finish (enter start) ∧
    finish (enter nested) = start := by
  refine ⟨fun eq => ?_,rfl,rfl⟩
  have h := congrArg Subtype.val (e.injective eq)
  contradiction

theorem origin_mismatch (ok : walkOK e q (e nested) w = true) :
    w.cells[0].1 = e start ∧ w.cells[0].1 ≠ e nested := by
  have h : w.cells[0].1 = e start := by
    have z := cell_eq e q w ok 0
    rw [Scan.init,Equiv.symm_apply_apply] at z
    exact congrArg Prod.fst z
  exact ⟨h,h.symm ▸ (first_alias e).1.symm⟩

theorem wrong_lead (ok : walkOK e q (e nested) w = true)
    (φ : Fin n → FreeRound.Vec) (j : Fin 26) (diff : φ (e nested) j ≠ φ (e start) j) :
    psiFrom φ (e nested) w j ≠ psiFrom φ w.cells[0].1 w j := by
  rw [(origin_mismatch e q w ok).1]
  unfold psiFrom
  rw [power_eq]
  intro eq
  exact diff (mul_left_cancel₀ (by decide : Q*Q^10 ≠ 0) (sub_left_inj.mp eq))

/-- Alter just the unused weight. No transformed feature can see this corruption. -/
def forged : Walk n :=
  ⟨w.origin,Vector.ofFn fun t =>
    (w.cells[t.val].1,if t.val = 10 then -1 else w.cells[t.val].2)⟩

theorem unchanged (f : Fin n → ℤ) (k t : ℕ) (h : t+k < 11) :
    accumFrom (forged w) f k t h = accumFrom w f k t h := by
  induction k generalizing t with
  | zero => simp only [accumFrom,forged,Vector.getElem_ofFn]
  | succ k ih =>
    have same : (forged w).cells[t] = w.cells[t] := by
      simp only [forged,Vector.getElem_ofFn,ite_eq_right (by omega : t ≠ 10)]
    conv_rhs => rw [accumFrom]
    rw [accumFrom,same,ih]

theorem invisible (φ : Fin n → FreeRound.Vec) :
    psiFrom φ i (forged w) = psiFrom φ i w := by
  funext j
  rw [psiFrom,psiFrom,unchanged]

theorem rejected : walkOK e q i (forged w) ≠ true := by
  intro h
  have bad := (signed_range e q i (forged w) h 10).1
  change 0 ≤ (forged w).cells[10].2 at bad
  simp [forged] at bad

variable (x : Input)

def poisoned : Table x.data.n :=
  Vector.ofFn fun a =>
    let v := canonical x.data.e x.data.q a
    if a.val = 16795 then forged v else v

theorem first_four (j : ℕ) (hj : j < 4) : PayWalk.Ticket x (poisoned x) j := by
  refine ⟨(window_iff _).mpr ⟨(live x j).mpr (by omega),?_⟩⟩
  intro a ha
  have ne : a.val ≠ 16795 := by omega
  simp only [point,poisoned,Vector.getElem_ofFn,ne,ite_false,walk_iff]

theorem fifth : ¬ PayWalk.Ticket x (poisoned x) 4 := by
  intro ok
  have hn := SiteIndex.exactWidth x.data.e
  let a : Fin x.data.n := ⟨16795,by omega⟩
  have bad := ((window_iff _).mp ok.success).2 a (by change 16795 / 4096 = 4; decide)
  simp only [point,poisoned,Vector.getElem_ofFn,show a.val = 16795 from rfl,ite_true] at bad
  exact rejected x.data.e x.data.q a _ bad

theorem poison_psi (c : Hoist.Cache x) : psi x c (poisoned x) = psi x c (model x) := by
  funext a
  simp only [psi,poisoned,model,Vector.getElem_ofFn]
  split
  · exact invisible _ _ _
  rfl

theorem poison_pre (c : Hoist.Cache x) (C : PayPack.Columns) :
    pre x c (poisoned x) C = pre x c (model x) C ∧ ¬ Source x c (poisoned x) C := by
  refine ⟨?_,fun h => fifth x (h.walks 4)⟩
  unfold pre column
  rw [poison_psi]

theorem no_sixth (W : Table x.data.n) (j : ℕ) (hj : 5 ≤ j) : ¬ PayWalk.Ticket x W j :=
  fun h => hj.not_gt ((live x j).mp ((window_iff _).mp h.success).1)

theorem tail :
    width x.data.n 4 ≠ 452 ∧ width x.data.n 4 ≠ 411 ∧
      ¬ (Graph.Binding.Mask.start 4 ≤ x.data.n ∧
        x.data.n < Graph.Binding.Mask.start 4 + width x.data.n 4) := by
  rw [SiteIndex.exactWidth x.data.e]
  decide

end WalkHostile
