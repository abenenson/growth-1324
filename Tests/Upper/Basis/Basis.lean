import Growth1324.Upper.Check.Basis.BasisPacket
import Tests.Upper.Basis.BasisRefusals
import Tests.Upper.Basis.ReserveRefusals
import Tests.Support.Shared.Refuses

namespace BasisTests
open BasisHeader PayTab RowSource Sharded GlobalCheck

variable (x y : Input) (T U : TreeCache x) (C D : PayShare.Columns)
  (a b : Data x) (δ ε : Bool → ℕ)

theorem cannot_swap (v : TreeCache y) (c : Data y)
    (h : Checked x T C a δ) (_foreign : Checked y v C c δ)
    (_cache : Checked x U C a δ) (_pack : Checked x T D a δ)
    (_data : Checked x T C b δ) (_exp : Checked x T C a ε)
    (_fallback : PayBranch.once x T = true)
    (_room : Guard x C a δ) (_bind : Binds x a) :
    Checked x T C a δ := by
  refuses with_reducible exact _foreign
  refuses with_reducible exact _cache
  refuses with_reducible exact _pack
  refuses with_reducible exact _data
  refuses with_reducible exact _exp
  refuses with_reducible exact _fallback
  refuses with_reducible exact _room
  refuses with_reducible exact _bind
  with_reducible exact h

theorem components (h : Checked x T C a δ)
    (_sites : Five x (residual x U))
    (_mix : ∀ t, BasisZ.check (a t) D = true)
    (_guard : ∀ t, decide ((a t).σF + ε t = (a t).σR) = true)
    (_extra : ∀ t, Five x (ExtraZ.siteOK x.data.e x.data.q (b t) (δ t)))
    (_four : ∀ t, ∀ j : Fin 4, window (ExtraZ.siteOK x.data.e x.data.q (a t) (δ t)) j.val = true) :
    Checked x T C a δ := by
  refine ⟨h.fixed,?_,?_,?_,?_⟩
  · refuses with_reducible exact _sites
    with_reducible exact h.sites
  · refuses with_reducible exact _mix
    with_reducible exact h.packed
  · refuses with_reducible exact _guard
    with_reducible exact h.aligned
  refuses with_reducible exact _extra
  refuses with_reducible exact _four
  with_reducible exact h.extra

theorem missing_scale (h : Binds x a) (_stale : Binds x b)
    (_exp : ∀ t, x.expansion t = BasisZ.expansion (x.data.tiers t) (a t))
    (_tables : ∀ t, BasisZ.Binds (x.data.tiers t) (a t)) :
    Binds x a := by
  refuses with_reducible exact _stale
  refuses with_reducible exact _exp
  refuses with_reducible exact _tables
  with_reducible exact h

theorem fallback (h : PayBranch.once x T = true) (pay : PaySite.Paid x T C)
    (hb : Binds x a) (hg : Guard x C a δ) : Checked x T C a δ :=
  (checked_iff x T C a δ pay.columns hb).mpr ⟨hg,h⟩

open StanleyWilf Filter Topology BasisPacket

theorem consumer (p : Bundle) (data : (t : Bool) → BasisZ.Tables p.n (p.decks t).l)
    (v : TreeCache (input (construct p data)))
    {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}
    (r : ContourParts.PacketReceipts (input (construct p data)) d cc ns) (pos : 0 < cap)
    (h : Ready (input (construct p data)) v)
    (pay : PaySite.Paid (input (construct p data)) v C)
    (hdr : Checked (input (construct p data)) v C data δ)
    (ranges : ∀ t j, PayBranch.Full (construct p data) v t j)
    (chains : ∀ t, TierWalk.Chain (input (construct p data)) t d.size cap 0
      (TierWalk.startStack (input (construct p data)) t))
    (seed : Complete (input (construct p data)) PayShard.starts 6)
    (keys : Complete (input (construct p data)) key 128)
    (masks : Complete (input (construct p data)) mask 96)
    (blocks : Complete (input (construct p data)) block 96)
    (copies : Complete (input (construct p data)) dest 96)
    (tags : Complete (input (construct p data)) label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  BasisPacket.endpoint (construct p data) data v C δ (binds p data) r pos h pay hdr
    ranges chains seed keys masks blocks copies tags

end BasisTests
