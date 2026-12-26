import Tests.Upper.Payments.Columns.SharedColumnRefusals
import Growth1324.Upper.Check.Walks.HeaderPayments
import Tests.Support.Shared.Refuses

namespace ShareTests
open PayShare PayTab Sharded GlobalCheck

theorem no_lab (C : Columns) (_lab : ℕ → PayPack.Cell) (_old : PayPack.Columns) :
    ∃ D : Columns, D = C := by
  refine ⟨?_,?_⟩
  refuses exact _old
  refuses "is not an inductive type" exact ⟨C.wide,C.thin,C.phiWide,C.phiThin,C.psi,_lab⟩
  refuses "is not a field of structure" exact { C with lab := _lab }
  exact ⟨C.wide,C.thin,C.phiWide,C.phiThin,C.psi⟩
  rfl

variable (x y : Input) (c v : Hoist.Cache x) (C D : Columns)
  (W V : PayWalk.Table x.data.n) (T U : TreeCache x)

theorem payment (own : Payment x c W C) (_cache : Payment x v W C)
    (_table : Payment x c V C) (_pack : Payment x c W D) (_pre : pre x c W C = true)
    (_old : PayWalk.Payment x c W (C.view (payBook x.data)))
    (_codes : ∀ i, code x D i = true) (_base : Complete x PayShard.foundation 4) :
    Payment x c W C := by
  refuses exact _table
  refuses exact _cache
  refuses exact _pack
  refuses exact _pre
  refuses exact _old
  refine ⟨own.walks,own.columns,?_,?_⟩
  · refuses exact _base
    exact own.base
  refuses exact _codes
  exact own.codes

theorem packet (Z : TreeCache y) (own : PaySite.Paid x T C)
    (_cache : PaySite.Paid x U C) (_pack : PaySite.Paid x T D) (_foreign : PaySite.Paid y Z C)
    (_ready : Ready x T) (_old : Payment x (cache x T) (table x T) C) :
    PaySite.Paid x T C := by
  refuses exact _cache
  refuses exact _pack
  refuses exact _foreign
  refuses exact _ready
  refuses exact _old
  exact own

theorem tabs (own : Ready x T) (_swapped : Ready x U)
    (_old : Hoist.Receipts x (cache x T)) (_walks : Five x (walkOK x T)) :
    Ready x T := by
  refuses exact _swapped
  refuses exact _old
  refuses exact _walks
  exact own

theorem via_mul (ws : Five x (walkOK x T)) (src : PaySite.fallback x T C = true)
    (base : Complete x PayShard.foundation 5) (codes : ∀ i, code x C i = true) :
    PaySite.Paid x T C :=
  ⟨ws,(PaySite.fallback_eq x T C).symm.trans src,base,codes⟩

theorem via_site (h : Ready x T) (ws : Five x (walkOK x T)) (src : PaySite.direct x T C = true)
    (base : Complete x PayShard.foundation 5) (codes : ∀ i, code x C i = true) :
    PaySite.Paid x T C :=
  ⟨ws,(PaySite.direct_eq x T C h ws).symm.trans src,base,codes⟩

open RowSource StanleyWilf Filter Topology

theorem consumer (b : Bundle) (A : TreeCache (input b))
    {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}
    (r : ContourParts.PacketReceipts (input b) d cc ns) (pos : 0 < cap)
    (rows : Five (input b) (rowOK (input b) A))
    (cells : ∀ t, SliceGuard.Runs (matOK ((input b).data.tiers t) (A.mats t)))
    (hdr : PayHeader.fixed (input b)) (sites : Five (input b) (PayBranch.treeSite (input b) A))
    (ranges : ∀ t a, PayBranch.Full b A t a)
    (chains : ∀ t, TierWalk.Chain (input b) t d.size cap 0 (TierWalk.startStack (input b) t))
    (ws : Five (input b) (walkOK (input b) A))
    (src : PaySite.pre (input b) A C = true)
    (base : Complete (input b) PayShard.foundation 5)
    (codes : ∀ i, code (input b) C i = true)
    (seed : Complete (input b) PayShard.starts 6)
    (keys : Complete (input b) key 128) (masks : Complete (input b) mask 96)
    (blocks : Complete (input b) block 96) (copies : Complete (input b) dest 96)
    (tags : Complete (input b) label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  PayBranch.endpoint b A C r pos ⟨rows,cells⟩ ⟨(PayHeader.once_iff (input b) A).mpr ⟨hdr,sites⟩,ranges,chains⟩
    ⟨ws,src,base,codes⟩ seed keys masks blocks copies tags

end ShareTests
