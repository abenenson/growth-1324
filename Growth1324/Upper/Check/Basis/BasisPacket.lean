import Growth1324.Upper.Check.Basis.Header

namespace BasisPacket
open RowSource Sharded GlobalCheck PayTab

/-- Build the two rational tables before forming the packet and its dependent rows. -/
def deck {n : ℕ} (d : Deck n) (a : BasisZ.Tables n d.l) : Deck n :=
  {d with
    extra := fun z l => (a.X z.1 l z.2 : ℚ) / 2^(40+a.σF)
    major := fun z l => (a.Y z.1 l z.2 : ℚ) / 2^(40+a.σR)}

variable (b : Bundle) (a : (t : Bool) → BasisZ.Tables b.n (b.decks t).l)

def construct : Bundle :=
  {b with
    decks := fun t => deck (b.decks t) (a t)
    rows := fun i => let v := b.rows i
                     ⟨v.coarse,v.code,v.x,v.a,v.g⟩
    expansion := fun t => BasisZ.expansion (tier (deck (b.decks t) (a t))) (a t)}

theorem binds : BasisHeader.Binds (input (construct b a)) a :=
  fun _ => ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,rfl⟩

theorem preserve (h : BasisHeader.Binds (input b) a) : construct b a = b := by
  let Row := (t : Bool) → Signed.Reserve b.n → Fin (b.decks t).l → ℚ
  let rebuild := fun (X Y : Row) (E : (t : Bool) → Coefficient.Expansion (tier (b.decks t))) =>
    {b with
      decks := fun t => {b.decks t with extra := X t, major := Y t}
      rows := fun i => let v := b.rows i
                       ⟨v.coarse,v.code,v.x,v.a,v.g⟩
      expansion := fun t => ⟨(E t).F,(E t).R⟩}
  let X : Row := fun t z l => ((a t).X z.1 l z.2 : ℚ) / 2^(40+(a t).σF)
  let Y : Row := fun t z l => ((a t).Y z.1 l z.2 : ℚ) / 2^(40+(a t).σR)
  let E := fun t => BasisZ.expansion (tier (b.decks t)) (a t)
  have he : X = fun t => (b.decks t).extra :=
    funext fun t => funext fun z => funext fun l => ((h t).1.1 z l).symm
  have hm : Y = fun t => (b.decks t).major :=
    funext fun t => funext fun z => funext fun l => ((h t).1.2 z l).symm
  have hv : E = b.expansion := funext fun t => (h t).2.symm
  change rebuild X Y E = b
  rw [he,hm,hv]

open StanleyWilf Filter Topology

variable (v : TreeCache (input b)) (C : PayShare.Columns) (δ : Bool → ℕ)
  {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}
/-- From the table binding, receipts and packet checks, obtain Bound 12 and a limit at most 11999/1000 dominating the positive-index roots. -/
theorem endpoint (binding : BasisHeader.Binds (input b) a)
    (r : ContourParts.PacketReceipts (input b) d cc ns) (pos : 0 < cap)
    (h : Ready (input b) v) (pay : PaySite.Paid (input b) v C)
    (hdr : BasisHeader.Checked (input b) v C a δ)
    (ranges : ∀ t j, PayBranch.Full b v t j)
    (chains : ∀ t, TierWalk.Chain (input b) t d.size cap 0 (TierWalk.startStack (input b) t))
    (seed : Complete (input b) PayShard.starts 6)
    (keys : Complete (input b) key 128) (masks : Complete (input b) mask 96)
    (blocks : Complete (input b) block 96) (copies : Complete (input b) dest 96)
    (tags : Complete (input b) label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  PayBranch.endpoint b v C r pos h
    ⟨((BasisHeader.checked_iff _ _ _ _ _ pay.columns binding).mp hdr).2,ranges,chains⟩
    pay seed keys masks blocks copies tags

end BasisPacket
