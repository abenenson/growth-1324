import Tests.Upper.Payments.Erasure
import Growth1324.Upper.Check.Walks.BranchPayments
import Tests.Upper.Payments.Walks

namespace ShareHostile
open Sharded GlobalCheck PayShift PayShare PayTab

theorem negative (s : ℕ) (z : ℤ) (h : z < 0) :
    scale s z < 0 ∧ scale s z ≠ (Nat.shiftLeft z.toNat s : ℤ) := by
  have lt : scale s z < 0 := by
    rw [scale_eq]
    exact mul_neg_of_pos_of_neg (Packed.base_pos _) h
  exact ⟨lt,ne_of_lt (lt_of_lt_of_le lt (Int.natCast_nonneg _))⟩

theorem zero (s : ℕ) (z : ℤ) :
    scale s 0 = 0 ∧ scale 0 z = z ∧ balanced s z 0 (fun _ => -1) = (0,0) := by
  rw [scale_eq,scale_eq,mul_zero]
  exact ⟨rfl,one_mul _,rfl⟩

theorem signed_block :
    balanced 3 0 3 (fun i => if i = 0 then 1 else -1) = (-71,1) ∧
    source 3 3 0 (fun i => if i = 0 then 1 else -1) (-71,1) = false := by
  decide +kernel

theorem bias_edges :
    source 3 2 3 (fun i => if i = 0 then -3 else 3) (48,3) = true ∧
    source 3 2 3 (fun i => if i = 0 then -3 else 3) (48,2) = false ∧
    source 3 1 4 (fun _ => 4) (8,4) = false ∧
    source 3 1 3 (fun _ => -4) (-1,4) = false ∧
    source 0 1 0 (fun _ => 0) (0,0) = true := by
  decide +kernel

theorem wrong_shift (s k t : ℕ) (l r : PayPack.Cell) (nz : r.1 ≠ 0)
    (bad : Packed.base t ≠ Packed.base (s*k)) :
    (l.1 + scale t r.1, max l.2 r.2) ≠ combine s k l r := by
  intro eq
  have same := congrArg Prod.fst eq
  simp only [combine,scale_eq,add_right_inj] at same
  exact bad (mul_right_cancel₀ nz same)

theorem odd_split :
    source 3 3 2 (fun _ => -1) (73,1) = true ∧
    source 3 3 2 (fun _ => -1) (577,1) = false ∧
    source 3 3 2 (fun _ => -1) (37,1) = false := by
  decide +kernel

theorem tab_edges {α : Type} (a b d : α) :
    (Tab.node (.leaf a) (.leaf b)).get d 1 0 = a ∧
    (Tab.node (.leaf a) (.leaf b)).get d 1 1 = b ∧
    (Tab.node (.leaf a) (.leaf b)).get d 1 2 = d ∧
    (Tab.node (.leaf a) (.leaf b)).get d 0 0 = d := by
  exact ⟨rfl,rfl,rfl,rfl⟩

variable (x : Input) (C : Columns) (T : TreeCache x) (c : Hoist.Cache x)
  (W : PayWalk.Table x.data.n)

theorem bad_label (b : PayCheck.Book x.data.n) (l : ℕ) (lo : 0 < l) (hi : l ≤ 6918)
    (bad : C.lab b l ≠ C.lab (payBook x.data) l) :
    ¬ PayPack.Checked x (C.view b) :=
  fun h => bad (of_decide_eq_true (h.2.2.2.2.2 l lo hi))

theorem last_label (bad : C.lab (payBook x.data) 6917 ≠ C.lab (payBook x.data) 6918) :
    (C.view (payBook x.data)).lab 6918 ≠ C.lab (payBook x.data) 6917 := bad.symm

theorem stale (hc : Hoist.Receipts x c) (j : Fin 26)
    (bad : C.psi j ≠ PayPack.tree 480 PayPack.gapOffset x.data.n x.data.n
      (fun k => PayPack.extend (PayPack.psiAt x.data.e x.data.q (payBook x.data)) k j)) :
    ¬ Payment x c W C := fun h => WalkTests.stale x c W _ hc j bad
      (((bridge x c W C hc).mp h).source)

theorem missing_room (hc : Hoist.Receipts x c) (i : Fin 23714)
    (bad : roomAt x C i ≠ true) : ¬ Payment x c W C :=
  fun h => bad (((PayShare.scalar_iff x c W C hc).mp h).2.2.1 i)

theorem tail :
    width x.data.n 4 = 412 ∧ (∀ j, j < 4 → PayWalk.Ticket x (WalkHostile.poisoned x) j) ∧
    pre x c (WalkHostile.poisoned x) C = pre x c (PayWalk.model x) C ∧
    ¬ Payment x c (WalkHostile.poisoned x) C := by
  refine ⟨(PayWalk.sizes x).2.2.2.1,WalkHostile.first_four x,?_,
    fun h => WalkHostile.fifth x (h.walks 4)⟩
  unfold pre
  rw [WalkHostile.poison_psi]

theorem stale_row (i : Fin x.data.n) (bad : rowAt x T i ≠ x.data.features (x.data.e.symm i)) :
    ¬ Ready x T := fun h => bad (of_decide_eq_true ((five_iff x _).mp h.rows i))

theorem stale_mat (t : Bool) (p : Fin (Hoist.count (x.data.tiers t)))
    (bad : matOK (x.data.tiers t) (T.mats t) p ≠ true) :
    ¬ Ready x T := fun h => bad (SliceGuard.runs_iff.mp (h.cells t) p)

theorem wrong_origin (i : Fin x.data.n) (bad : (walkAt x T i).origin ≠ i) :
    ¬ PaySite.Paid x T C := fun h =>
  bad (of_decide_eq_true (Bool.and_eq_true_iff.mp ((five_iff x _).mp h.walks i)).1)

theorem wrong_walk (i : Fin x.data.n)
    (bad : walkAt x T i ≠ PayWalk.canonical x.data.e x.data.q i) :
    ¬ PaySite.Paid x T C := fun h =>
  bad ((PayWalk.walk_iff _ _ _ _).mp ((five_iff x _).mp h.walks i))

end ShareHostile
