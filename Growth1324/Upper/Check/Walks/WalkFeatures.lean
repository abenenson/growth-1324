import Growth1324.Upper.Check.Walks.WalkWindows
import Growth1324.Upper.Check.Contours.Tiers.FeatureTier

/-! All three column families use the already checked signed feature array.
The walk vector is common to every transformed column. -/
namespace PayWalk
open Sharded GlobalCheck PayCheck PayPack

variable (x : Input) (c : Hoist.Cache x) (W : Table x.data.n) (C : Columns)

def psi (i : Fin x.data.n) : FreeRound.Vec :=
  psiFrom (Hoist.signed c.values) i W[i.val]

theorem phi_eq (hc : Hoist.Receipts x c) :
    Hoist.signed c.values = (payBook x.data).φ := by
  funext i j
  rw [Hoist.signed,((Hoist.receipts_iff x c).mp hc).1]
  rfl

theorem psi_eq (hc : Hoist.Receipts x c) (hw : Full x W) :
    psi x c W = psiAt x.data.e x.data.q (payBook x.data) := by
  funext i j
  rw [psi,phi_eq x c hc]
  exact psiFrom_eq _ _ _ _ ((all_iff x W).mp hw i) j

def column (j : Fin 26) := columnOK 480 gapOffset (psi x c W) C.psi j

theorem source_eq (hc : Hoist.Receipts x c) (hw : Full x W) (j : Fin 26) :
    column x c W C j = source 480 x.data.n gapOffset
      (fun k => extend (psiAt x.data.e x.data.q (payBook x.data)) k j) (C.psi j) := by
  rw [column,psi_eq x c W hc hw]
  rfl

def pre (a : Columns) :=
  let f := Hoist.signed c.values
  (onesOK 480 x.data.n a.wide && onesOK 152 x.data.n a.thin) &&
  (every (columnOK 480 offset f a.phiWide) &&
  (every (columnOK 152 offset f a.phiThin) &&
  (every (column x c W a) &&
  (countOK && Graph.Binding.checkRange (cacheOK (payBook x.data) a) 13 1 6918))))

theorem pre_eq (hc : Hoist.Receipts x c) (hw : Full x W) :
    pre x c W C = precheck x C := by
  unfold pre column
  rw [phi_eq x c hc,psi_eq x c W hc hw]
  rfl

structure Source (x : Input) (c : Hoist.Cache x) (W : Table x.data.n) (C : Columns) : Prop where
  walks : Full x W
  ones : onesOK 480 x.data.n C.wide = true ∧ onesOK 152 x.data.n C.thin = true
  wide : ∀ j, columnOK 480 offset (Hoist.signed c.values) C.phiWide j = true
  thin : ∀ j, columnOK 152 offset (Hoist.signed c.values) C.phiThin j = true
  gap : ∀ j, column x c W C j = true
  count : countOK = true
  labels : ∀ l, 0 < l → l ≤ 6918 → cacheOK (payBook x.data) C l = true

theorem source_iff (hc : Hoist.Receipts x c) :
    Source x c W C ↔ Full x W ∧ Checked x C := by
  constructor
  · rintro ⟨h,a,b,d,g,k,l⟩
    rw [phi_eq x c hc] at b d
    unfold column at g
    rw [psi_eq x c W hc h] at g
    exact ⟨h,a,b,d,g,k,l⟩
  rintro ⟨h,a,b,d,g,k,l⟩
  refine ⟨h,a,?_,?_,?_,k,l⟩
  · rw [phi_eq x c hc]
    exact b
  · rw [phi_eq x c hc]
    exact d
  unfold column
  rw [psi_eq x c W hc h]
  exact g

theorem pre_iff (hc : Hoist.Receipts x c) :
    Source x c W C ↔ Full x W ∧ pre x c W C = true := by
  rw [source_iff x c W C hc]
  exact and_congr_right fun hw => by rw [pre_eq x c W C hc hw,precheckIff]

theorem exact_source (hc : Hoist.Receipts x c) :
    (∃ V, Source x c V C) ↔ Checked x C := by
  exact ⟨fun ⟨V,h⟩ => ((source_iff x c V C hc).mp h).2,
    fun h => ⟨model x,(source_iff x c _ C hc).mpr ⟨(full_iff x _).mpr rfl,h⟩⟩⟩

end PayWalk
