import Growth1324.Upper.Check.Numbering.Numbering
import Growth1324.Upper.Check.Numbering.JointPacket

/-! Fixed-width packet interface. No site permutation or proof of coverage
is supplied by a client. Both tier layouts use these same coordinates. -/
namespace SitePacket
open Contour SiteIndex GlobalCheck Graph.Binding Graph.Binding.Mask

structure Data where
  q : ExactGap.Weights
  gauge : State → ℕ
  features : Site → List ℕ
  tree : Folded.Order.Tree
  h : Graph.Word → ℤ
  out : ℕ → ℕ → FreeRound.Vec
  label : ℕ → FreeRound.Vec
  tags : Graph.Word → List ℕ
  freeGauge : Graph.Word → ℤ
  free : FreeRound.MapF
  d : Tables
  p : Plan
  strict : Bool
  u : Assembly.CopiesInt
  tiers : Bool → Assembly.Tier 16796
  rows : (c : Fin 392348) → Assembly.Block (tiers (p.coarse c.val))
  policy : Bool → Coefficient.Policy
  expansion : (t : Bool) → Coefficient.Expansion (tiers t)
  transfer : Coefficient.Transfer 16796

variable (x : Data)

def packet : Packet :=
  ⟨16796,numbering,x.q,x.gauge,x.features,x.tree,x.h,x.out,x.label,x.tags,x.freeGauge,
    x.free,x.d,x.p,x.strict,x.u,x.tiers,x.rows⟩

def input : Sharded.Input := ⟨packet x,x.policy,x.expansion,x.transfer⟩

theorem layout : (input x).data.e = numbering ∧ PayShard.pieces (input x).data.n = 5 :=
  ⟨rfl,show PayShard.pieces 16796 = 5 by decide⟩

theorem row (i : Site) : Scan.init (input x).data.e (rank i) = enter i := by
  change enter (unrank (rank i)) = _
  rw [unrankRank]

theorem column (i : Fin 16796) (j : Fin 26) :
    (payBook (input x).data).φ i j =
      ((x.features (unrank i))[j.val]?.getD 0 : ℤ) - 2^42 := rfl

theorem feature (i : Site) (j : Fin 26) :
    (payBook (input x).data).φ (rank i) j =
      ((x.features i)[j.val]?.getD 0 : ℤ) - 2^42 := by
  rw [column,unrankRank]

theorem literal (t : Bool) (i : Site) (j : Fin (x.tiers t).k) :
    Folded.Order.Arithmetic.literal (input x).data.e (x.tiers t).pick (book (input x).data)
      (rank i) j = (x.features i)[((x.tiers t).pick j).val]?.getD 0 := by
  change (x.features (unrank (rank i)))[_]?.getD 0 = _
  rw [unrankRank]

/-- Optional adapter for features already stored by site number. -/
def fromRows (f : Fin 16796 → List ℕ) : Data :=
  { x with features := fun i => f (rank i) }

theorem fromRowsRead (f : Fin 16796 → List ℕ) (i : Fin 16796) (j : Fin 26) :
    (payBook (input (fromRows x f)).data).φ i j =
      ((f i)[j.val]?.getD 0 : ℤ) - 2^42 := by
  rw [column]
  change ((f (rank (unrank i)))[j.val]?.getD 0 : ℤ) - 2^42 = _
  rw [rankUnrank]

theorem channel (F : Signed.Reserve 16796 → ℤ) (s : State) (r : Fin 8) :
    Folded.Order.Y8 (input x).data.e F s r = F (r,rank (finish s)) := rfl

theorem destination (r : Floor.R) (s : State) (t : ℕ) :
    let M := Scan.reserveMachine (input x).data.e (ExactGap.bias x.q)
    M.dest (M.up^[t] (r,s)) =
      (Floor.token r t).map (fun k => (k,rank (finish (advance^[t] s)))) :=
  Scan.endToken _ _ r s t

theorem transformed (i : Site) (j : Fin 26) :
    let b := payBook (input x).data
    PayPack.psiAt (input x).data.e x.q b (rank i) j =
      ExactGap.Q * ExactGap.Q^10 * b.φ (rank i) j -
        (ExactGap.Q-ExactGap.A)*ExactGap.accum numbering x.q (fun k => b.φ k j) 10 (enter i) := by
  simp only [PayPack.psiAt,row]
  rfl

theorem bottom (f : Fin 16796 → ℤ) (s : State) :
    ExactGap.accum (input x).data.e x.q f 0 s = f (rank (finish s)) := rfl

theorem recurse (f : Fin 16796 → ℤ) (s : State) (k : ℕ) :
    ExactGap.accum (input x).data.e x.q f (k+1) s =
      (ExactGap.Q-ExactGap.num x.q s)*f (rank (finish s))*ExactGap.Q^k +
        ExactGap.num x.q s * ExactGap.accum numbering x.q f k (advance s) := rfl

variable {C : PayPack.Columns} {d : ContourParts.Directory} {cap : ℕ} {ns : List ℕ}

theorem checkpoint (h : Joint.Shared (input x) C d cap ns) (t : Bool) (i : Site) :
    let D := x.tiers t
    let l := Folded.Order.trace x.tree (fun _ => D.pack.root) (Folded.Order.next8 D.pack)
    ∃! j : Fin l.length, (l.get j).1 = enter i ∧ (l.get j).2 = D.word (rank i) := by
  have e := Fused.packet_sites (input x) h.path h.tiers t (rank i)
  simp only [row] at e
  exact e

open StanleyWilf Filter Topology

theorem endpoint (h : Joint.Bundle (input x) C d cap ns) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  Joint.endpoint h

end SitePacket
