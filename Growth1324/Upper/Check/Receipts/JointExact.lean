import Growth1324.Upper.Check.Numbering.JointPacket

/-! Exactness ends at the compressed packet checker. -/
namespace Joint
open Sharded GlobalCheck ContourParts PayPack

variable {x : Input} {C : Columns} {d : Directory} {cap : ℕ} {ns : List ℕ}

/-- Used for the converse only. Every successful code already certifies its own room. -/
def Limits (x : Input) (C : Columns) : Prop :=
  Checked x C ∧ ∀ i, spaceAt C x i = true

theorem Shared.limits (h : Shared x C d cap ns) : Limits x C :=
  ⟨h.source,fun i => ((atCode h.source i).mp (h.codes i).success).1⟩

theorem sharedIff :
    Shared x C d cap ns ↔ Limits x C ∧ PacketReceipts x d cap ns ∧ guards x = true := by
  constructor
  · exact fun h => ⟨h.limits,h.path,h.guards⟩
  rintro ⟨⟨src,room⟩,r,h⟩
  obtain ⟨⟨⟨pay,_⟩,seed⟩,tier⟩ := (PayShard.guardsIff x).mp h
  have p := (passIff x C).mpr ⟨src,room,(PayShard.paymentIff x).mp pay⟩
  have f := (Fused.tiersLeft_iff x r).mpr ((tiers_iff x r).mp tier)
  simp only [Fused.tiers,Bool.and_eq_true,decide_eq_true_eq] at f
  exact ⟨src,p.2.1,fun i => ⟨p.2.2 i⟩,seed,r,f.1.1,f.1.2,
    fun t => (f.2 t).1,fun t => (f.2 t).2⟩

theorem bundleIff :
    Bundle x C d cap ns ↔ Limits x C ∧ PacketReceipts x d cap ns ∧ Sharded.accept x = true := by
  constructor
  · exact fun h => ⟨h.shared.limits,h.shared.path,h.accept⟩
  rintro ⟨lim,r,ok⟩
  obtain ⟨⟨g,k,m⟩,b,c,l⟩ := (Sharded.accept_iff x).mp ok
  exact ⟨sharedIff.mpr ⟨lim,r,g⟩,k,m,b,c,l⟩

theorem contourOfAccept (ok : Sharded.accept x = true) :
    ContourBinding.accept (book x.data) x.data.tree = true :=
  (Bool.and_eq_true_iff.mp ((compressed_iff x).mp ok).1).2

/-- An arbitrary fixed plan must have the right total and legal lengths. -/
theorem planIff :
    (∃ d, Bundle x C d cap ns) ↔ Limits x C ∧ Sharded.accept x = true ∧
      ns.sum = (Folded.Order.order x.data.tree).length ∧ ∀ n ∈ ns, 0 < n ∧ n ≤ cap := by
  constructor
  · rintro ⟨d,h⟩
    have plan := (planned_iff (book x.data) x.data.tree cap ns).mp
      ⟨d,(packet_iff x).mp h.shared.path⟩
    exact ⟨h.shared.limits,h.accept,plan.2⟩
  rintro ⟨lim,ok,len,bounds⟩
  obtain ⟨d,r⟩ := (planned_iff (book x.data) x.data.tree cap ns).mpr
    ⟨contourOfAccept ok,len,bounds⟩
  exact ⟨d,bundleIff.mpr ⟨lim,(packet_iff x).mpr r,ok⟩⟩

theorem acceptIff (pos : 0 < cap) :
    (∃ ns d, Bundle x C d cap ns) ↔ Limits x C ∧ Sharded.accept x = true := by
  constructor
  · rintro ⟨_,_,h⟩
    exact ⟨h.shared.limits,h.accept⟩
  rintro ⟨lim,ok⟩
  obtain ⟨ns,d,r⟩ := (packet_accept_iff x pos).mpr (contourOfAccept ok)
  exact ⟨ns,d,bundleIff.mpr ⟨lim,r,ok⟩⟩

end Joint
