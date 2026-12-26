import Growth1324.Upper.Check.Walks.ShiftedFields
import Growth1324.Upper.Check.Walks.WalkPacket

namespace PayShare
open Sharded GlobalCheck PayCheck
open PayPack hiding Columns

structure Columns where
  wide : ℤ
  thin : ℤ
  phiWide : Row
  phiThin : Row
  psi : Row

def Columns.lab {n : ℕ} (C : Columns) (b : Book n) (l : ℕ) : Cell :=
  mix C.thin offset C.phiThin (b.label l)

/-- Only the proof bridge and the existing code checker need the legacy view. -/
def Columns.view {n : ℕ} (C : Columns) (b : Book n) : PayPack.Columns :=
  ⟨C.wide,C.thin,C.phiWide,C.phiThin,C.psi,C.lab b⟩

theorem derived {n : ℕ} (C : Columns) (b : Book n) (l : ℕ) :
    cacheOK b (C.view b) l = true := by
  exact decide_eq_true (show (C.view b).lab l = mix C.thin offset C.phiThin (b.label l) from rfl)

theorem labels {n : ℕ} (C : Columns) (b : Book n) :
    Graph.Binding.checkRange (cacheOK b (C.view b)) 13 1 6918 = true :=
  Graph.Binding.checkRange_iff.mpr ⟨by decide,fun l _ _ => derived C b l⟩

def group {n : ℕ} (C : Columns) (f g : Fin n → FreeRound.Vec) :=
  (PayShift.ones 480 n C.wide && PayShift.ones 152 n C.thin) &&
  (every (PayShift.column 480 offset f C.phiWide) &&
  (every (PayShift.column 152 offset f C.phiThin) &&
  (every (PayShift.column 480 gapOffset g C.psi) && countOK)))

def multiply {n : ℕ} (C : Columns) (f g : Fin n → FreeRound.Vec) :=
  (onesOK 480 n C.wide && onesOK 152 n C.thin) &&
  (every (columnOK 480 offset f C.phiWide) &&
  (every (columnOK 152 offset f C.phiThin) &&
  (every (columnOK 480 gapOffset g C.psi) && countOK)))

theorem fallback {n : ℕ} (C : Columns) (f g : Fin n → FreeRound.Vec) :
    group C f g = multiply C f g := by
  simp only [group,multiply,PayShift.ones_eq,PayShift.column_eq]

variable (x : Input) (c : Hoist.Cache x) (W : PayWalk.Table x.data.n) (C : Columns)

def pre := group C (Hoist.signed c.values) (PayWalk.psi x c W)
def preMul := multiply C (Hoist.signed c.values) (PayWalk.psi x c W)

theorem pre_eq : pre x c W C = PayWalk.pre x c W (C.view (payBook x.data)) := by
  rw [pre,fallback]
  unfold PayWalk.pre
  dsimp only
  rw [labels,Bool.and_true]
  rfl

theorem fallback_eq : preMul x c W C = pre x c W C := (fallback _ _ _).symm

def code (i : Fin 23714) := checkAt (C.view (payBook x.data)) x i
def roomAt (i : Fin 23714) := spaceAt (C.view (payBook x.data)) x i

structure Payment (x : Input) (c : Hoist.Cache x) (W : PayWalk.Table x.data.n)
    (C : Columns) : Prop where
  walks : PayWalk.Full x W
  columns : pre x c W C = true
  base : Complete x PayShard.foundation 5
  codes : ∀ i, code x C i = true
/-- Given the cache receipts, the shared payment checks are equivalent to the walk checks with derived labels. -/
theorem bridge (hc : Hoist.Receipts x c) :
    Payment x c W C ↔ PayWalk.Payment x c W (C.view (payBook x.data)) := by
  have eq := PayWalk.pre_iff x c W (C.view (payBook x.data)) hc
  rw [← pre_eq] at eq
  constructor
  · exact fun h => ⟨eq.mpr ⟨h.walks,h.columns⟩,h.base,h.codes⟩
  intro h
  obtain ⟨hw,hp⟩ := eq.mp h.source
  exact ⟨hw,hp,h.base,h.codes⟩

theorem scalar_iff (hc : Hoist.Receipts x c) :
    Payment x c W C ↔ PayWalk.Full x W ∧ pre x c W C = true ∧
      (∀ i, roomAt x C i = true) ∧
      PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true := by
  rw [bridge x c W C hc,PayWalk.payment_iff _ _ _ _ hc]
  apply and_congr_right
  intro hw
  rw [pre_eq,PayWalk.pre_eq _ _ _ _ hc hw,precheckIff]
  rfl

theorem exact_payment (hc : Hoist.Receipts x c) :
    (∃ V, Payment x c V C) ↔ Pass x (C.view (payBook x.data)) := by
  simp only [bridge x c _ C hc, PayWalk.exact_payment x c _ hc]

open RowSource StanleyWilf Filter Topology

theorem endpoint (b : Bundle) (v : Hoist.Cache (input b)) (T : PayWalk.Table b.n)
    {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}
    (r : ContourParts.PacketReceipts (input b) d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts (input b) v) (tiers : Receipts b v d cap)
    (pay : Payment (input b) v T C) (seed : Complete (input b) PayShard.starts 6)
    (keys : Complete (input b) key 128) (masks : Complete (input b) mask 96)
    (rows : Complete (input b) block 96) (copies : Complete (input b) dest 96)
    (tags : Complete (input b) label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  PayWalk.endpoint _ b v T r pos h tiers ((bridge (input b) v T C h).mp pay)
    seed keys masks rows copies tags

end PayShare
