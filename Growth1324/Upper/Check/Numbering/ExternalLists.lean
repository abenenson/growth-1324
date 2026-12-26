import Growth1324.Upper.Check.Packet.PacketFeatures
import Growth1324.Upper.Check.Numbering.Numbering

/-! The column embedding uses `columns`, and the lane equivalence uses `lanes`.
`valid` combines those checks. The dimension `l` is compared by `shapeOK`. -/
namespace Intake
open Assembly

structure Shape where
  k : ℕ
  r : ℕ
  m : ℕ
  l : ℕ
  picks : List ℕ
  order : List ℕ
  back : List ℕ
  deriving DecidableEq

namespace Shape
variable (s : Shape)

/-- Flat order uses the r scalar lanes followed by channel-major columns. -/
def flat : Lane s.r s.k ≃ Fin (s.r + 8 * s.k) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def atCol (i : Fin s.k) := s.picks[i.val]?.getD 26
def atLane (i : Fin s.m) := s.order[i.val]?.getD (s.r + 8*s.k)
def atBack (i : Fin (s.r + 8*s.k)) := s.back[i.val]?.getD s.m

def columns : Bool :=
  decide (s.picks.length = s.k ∧ (∀ i, s.atCol i < 26) ∧
    ∀ i j, s.atCol i = s.atCol j → i = j)

def lanes : Bool :=
  decide (s.m = s.r + 8*s.k ∧ s.order.length = s.m ∧ s.back.length = s.r + 8*s.k ∧
    (∀ i, s.atLane i < s.r + 8*s.k) ∧ (∀ j, s.atBack j < s.m) ∧
    (∀ i, s.back[s.atLane i]? = some i.val) ∧
    (∀ j, s.order[s.atBack j]? = some j.val))

def valid : Bool := s.columns && s.lanes

def pick (ok : s.columns = true) : Fin s.k ↪ Fin 26 where
  toFun i := ⟨s.atCol i,(of_decide_eq_true ok).2.1 i⟩
  inj' := fun i j e => (of_decide_eq_true ok).2.2 i j (congrArg Fin.val e)

def perm (ok : s.lanes = true) : Fin s.m ≃ Fin (s.r + 8*s.k) where
  toFun i := ⟨s.atLane i,(of_decide_eq_true ok).2.2.2.1 i⟩
  invFun j := ⟨s.atBack j,(of_decide_eq_true ok).2.2.2.2.1 j⟩
  left_inv := by
    intro i
    apply Fin.ext
    change s.back[s.atLane i]?.getD s.m = i.val
    rw [(of_decide_eq_true ok).2.2.2.2.2.1 i]
    rfl
  right_inv := by
    intro j
    apply Fin.ext
    change s.order[s.atBack j]?.getD (s.r+8*s.k) = j.val
    rw [(of_decide_eq_true ok).2.2.2.2.2.2 j]
    rfl

def idx (ok : s.lanes = true) : Fin s.m ≃ Lane s.r s.k :=
  (s.perm ok).trans s.flat.symm

theorem readPick (ok : s.columns = true) (i : Fin s.k) :
    (s.pick ok i).val = s.atCol i := rfl

theorem readLane (ok : s.lanes = true) (i : Fin s.m) :
    (s.flat (s.idx ok i)).val = s.atLane i := by
  change (s.flat (s.flat.symm (s.perm ok i))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem readBack (ok : s.lanes = true) (j : Lane s.r s.k) :
    ((s.idx ok).symm j).val = s.atBack (s.flat j) := rfl

theorem duplicate (i j : Fin s.k) (diff : i ≠ j) (same : s.atCol i = s.atCol j) :
    s.columns = false := by
  apply Bool.eq_false_of_not_eq_true
  intro ok
  exact diff ((of_decide_eq_true ok).2.2 i j same)

theorem skipped (j : Fin (s.r+8*s.k))
    (bad : s.order[s.atBack j]? ≠ some j.val) : s.lanes = false := by
  apply Bool.eq_false_of_not_eq_true
  intro ok
  exact bad ((of_decide_eq_true ok).2.2.2.2.2.2 j)

theorem badRoundTrip (i : Fin s.m) (bad : s.back[s.atLane i]? ≠ some i.val) :
    s.lanes = false := by
  apply Bool.eq_false_of_not_eq_true
  intro ok
  exact bad ((of_decide_eq_true ok).2.2.2.2.2.1 i)

end Shape

/-- Strengthen layout validation with an independently specified order.
A consistent renumbering can pass both inverse tests. -/
def shapeOK (expected received : Shape) :=
  decide (expected = received) && received.valid

theorem shapeExact (a b : Shape) :
    shapeOK a b = true ↔ a = b ∧ b.valid = true := by
  simp [shapeOK]

def siteOK (n : ℕ) (i : Contour.Site) (address : ℕ) :=
  decide (n = 16796 ∧ address = (SiteIndex.rank i).val)

theorem siteExact (n : ℕ) (i : Contour.Site) (j : Fin 16796) :
    siteOK n i j.val = true ↔ n = 16796 ∧ SiteIndex.unrank j = i := by
  rw [siteOK,decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun h => ?_⟩
  · rw [Fin.ext h,SiteIndex.unrankRank]
  · rw [← h,SiteIndex.rankUnrank]

end Intake
