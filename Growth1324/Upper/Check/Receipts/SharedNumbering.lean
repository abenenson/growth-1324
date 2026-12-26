import Growth1324.Upper.Check.Receipts.Exactness
import Growth1324.Upper.Check.Numbering.NumberedColumns

/-! The same term supplies the site and row interfaces, including the two
different caps for the contour and the tier walks. -/
namespace Unified
open Sharded SiteIndex StanleyWilf Filter Topology

def site (a : PayWalk.Numbered) : SitePacket.Data :=
  ⟨a.q,a.gauge,a.features,a.tree,a.h,a.out,a.label,a.tags,a.freeGauge,a.free,a.d,a.p,
    a.strict,a.u,fun t => RowSource.tier (a.decks t),a.rows,a.policy,a.expansion,a.transfer⟩

theorem siteInput (a : PayWalk.Numbered) :
    SitePacket.input (site a) = RowSource.input (PayWalk.bundle a) := rfl

theorem identity (p : Packet) :
    SitePacket.input (site (numbered p)) = input p ∧
    (input p).data.n = 16796 ∧ (input p).data.e = numbering ∧
    (∀ i, (input p).data.e.symm i = unrank i) ∧
    (∀ t, (input p).data.tiers t = RowSource.tier (p.decks t)) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem rankSource (f : Fin 16796 → List ℕ) (i : Fin 16796) :
    decide (f i = (fun s => f (rank s)) (unrank i)) = true := by
  rw [decide_eq_true_eq]
  change f i = f (rank (unrank i))
  rw [rankUnrank]

variable (p : Packet) {c : Hoist.Cache (input p)} {T : PayWalk.Table 16796}
    {C : PayPack.Columns} {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

theorem siteBundle (h : Receipts p c T C d cc cap ns) :
    Joint.Bundle (SitePacket.input (site (numbered p))) C d cc ns :=
  join p c T C h.path h.pos h.cache h.rows h.pay h.seed h.keys h.masks h.work

theorem accepted (h : Receipts p c T C d cc cap ns) :
    Sharded.accept (input p) = true ∧ GlobalCheck.accept (input p).data = true :=
  ⟨(siteBundle p h).accept,(siteBundle p h).globalCheck⟩

theorem checkpoint (h : Receipts p c T C d cc cap ns) (t : Bool) (i : Contour.Site) :
    let D := p.decks t
    let l := Folded.Order.trace p.tree (fun _ => D.pack.root) (Folded.Order.next8 D.pack)
    ∃! j : Fin l.length, (l.get j).1 = Contour.enter i ∧ (l.get j).2 = D.word (rank i) :=
  SitePacket.checkpoint (site (numbered p)) (siteBundle p h).shared t i

theorem transformed (h : Receipts p c T C d cc cap ns) (i : Contour.Site) (j : Fin 26) :
    let b := GlobalCheck.payBook (input p).data
    PayWalk.psi (input p) c T (rank i) j =
      ExactGap.Q * ExactGap.Q^10 * b.φ (rank i) j -
        (ExactGap.Q-ExactGap.A)*ExactGap.accum numbering p.q (fun k => b.φ k j) 10
          (Contour.enter i) := by
  rw [PayWalk.psi_eq (input p) c T h.cache h.pay.source.walks]
  exact SitePacket.transformed (site (numbered p)) i j

theorem upper (h : Receipts p c T C d cc cap ns) : Bound 12 :=
  (SitePacket.endpoint (site (numbered p)) (siteBundle p h)).1

theorem rowEndpoint (h : Receipts p c T C d cc cap ns) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  have tier := (tiers p c h.path h.pos h.cache).mp h.rows
  obtain ⟨rows,ds,ls⟩ := restore p tier h.work
  exact PayWalk.endpoint C (bundle p) c T h.path h.pos h.cache h.rows h.pay h.seed h.keys
    h.masks rows ds ls

end Unified
