import Growth1324.Upper.Check.SiteWalk.Boundary.BoundaryAccess
import Tests.Support.Shared.Refuses

namespace BoundaryTests
open Sharded hiding Complete
open BoundaryParts Assembly GlobalCheck Signed Graph.Binding.Mask

variable {x y : Input} {c c' : Hoist.Cache x} {cy : Hoist.Cache y}
  {a : Family} {t : Bool} {i j k n : ℕ}

theorem typed_slot (ok : Ticket x c t .slots j) (_tier : Ticket x c (!t) .slots j)
    (_cache : Ticket x c' t .slots j) (_packet : Ticket y cy t .slots j)
    (_next : Ticket x c t .slots (j+1)) (_row : Ticket x c t .rows j) :
    Ticket x c t .slots j := by
  refuses exact _tier
  refuses exact _cache
  refuses exact _packet
  refuses exact _next
  refuses exact _row
  exact ok

theorem typed_pieces (u : Nearest x c t j) (v : Placement x c t j) (w : Layout x c t j)
    (_tier : Placement x c (!t) j) (_other : Placement y cy t j)
    (_shift : Layout x c t (j+1)) : Ticket x c t .slots j := by
  refuses exact (pieces_iff x c t j).mpr ⟨u,_tier,w⟩
  refuses exact (pieces_iff x c t j).mpr ⟨u,_other,w⟩
  refuses exact (pieces_iff x c t j).mpr ⟨u,v,_shift⟩
  refuses exact (pieces_iff x c t j).mpr ⟨u,u,w⟩
  exact (pieces_iff x c t j).mpr ⟨u,v,w⟩

theorem typed_join (l : Ticket x c t a j) (r : Ticket x c t a (j+1))
    (_gap : Ticket x c t a (j+2)) (_other : Ticket y cy t a (j+1))
    (_tier : Ticket x c (!t) a (j+1)) : Batch x c t a j (j+2) := by
  refuses exact .pair (.one l) (.one l)
  refuses exact .pair (.one l) (.one _gap)
  refuses exact .pair (.one l) (.one _other)
  refuses exact .pair (.one l) (.one _tier)
  exact .pair (.one l) (.one r)

theorem no_gap (lo : i ≤ j) (hi : j < k) (missing : ¬ Ticket x c t a j) :
    ¬ Batch x c t a i k :=
  fun h => missing ((batch_iff.mp h).2 j lo hi)

theorem no_duplicate (p : Fin (size x t a)) (ne : i ≠ j)
    (b : start i ≤ p.val ∧ p.val < start i + width (size x t a) i) :
    ¬ (start j ≤ p.val ∧ p.val < start j + width (size x t a) j) :=
  fun h => ne ((unique_window p).unique b h)

theorem reversed (bad : j < i) : ¬ Batch x c t a i j :=
  fun h => bad.not_ge (batch_iff.mp h).1

theorem physical_roundtrip (D : Tier n) (z : Reserve n) (l : Fin D.m) :
    (rankLane D).symm (rankSlot D (z,l)) = (z,D.idx l) := by
  rw [← physical,Equiv.symm_apply_apply]

theorem wrong_lane (D : Tier n) (z : Reserve n) (l : Fin D.m) (u : Lane D.r D.k)
    (bad : u ≠ D.idx l) : rankLane D (z,u) ≠ rankSlot D (z,l) := by
  rw [← physical]
  exact fun eq => bad (congrArg Prod.snd ((rankLane D).injective eq))

theorem repeated_lane (D : Tier n) (l l' : Fin D.m) (bad : l ≠ l') :
    D.idx l ≠ D.idx l' := fun eq => bad (D.idx.injective eq)

theorem reserve_seven (s : Fin n) :
    (rankRow n (7,s)).val + 1 = 8*(s.val+1) := by
  rw [reserve_order]
  change 7 + 8*s.val + 1 = _
  omega

theorem lost_seven (s : Fin x.data.n)
    (bad : upAt (x.data.tiers t) c.values (pattern (x.data.tiers t)) (7,s) ≠ true) :
    ¬ Ticket x c t .rows ((7 + 8*s.val)/4096) :=
  fun h => bad (at_row h (7,s) rfl)

theorem bad_nearest (s : Fin x.data.n) (l : Fin (x.data.tiers t).m)
    (bad : nearAt (x.data.tiers t) c.values (c.matrices t) (7,s) l ≠ true) :
    ¬ Ticket x c t .slots ((rankSlot (x.data.tiers t) ((7,s),l)).val/4096) :=
  fun h => bad (at_slot h (7,s) l rfl).1

theorem bad_placement (z : Reserve x.data.n) (l : Fin (x.data.tiers t).m)
    (bad : ((x.data.tiers t).S ((x.data.tiers t).idx l) z).sumWord.lane ≠ l.val) :
    ¬ Ticket x c t .slots ((rankSlot (x.data.tiers t) (z,l)).val/4096) := by
  intro h
  have pass := (at_slot h z l rfl).2.1
  simp only [placeAt,position,decide_eq_true_eq] at pass
  exact bad pass.1

theorem bad_field (z : Reserve x.data.n) (l : Fin (x.data.tiers t).m)
    (bad : ((x.data.tiers t).rows z).block.fields l.val ≠
      (x.data.tiers t).X z ((x.data.tiers t).idx l)) :
    ¬ Ticket x c t .slots ((rankSlot (x.data.tiers t) (z,l)).val/4096) := by
  intro h
  have pass := (at_slot h z l rfl).2.2
  simp only [fieldAt,field,decide_eq_true_eq] at pass
  exact bad pass.1

theorem empty_domain (eq : size x t a = 0) :
    Complete x c t a ∧ ∀ j, ¬ Ticket x c t a j := by
  constructor
  · intro j b
    omega
  intro j h
  have := (ticket_iff.mp h).1
  omega

theorem no_sites (eq : x.data.n = 0) : size x t .slots = 0 ∧ size x t .rows = 0 := by
  simp [size,eq]

theorem no_lanes (D : Tier n) (r : D.r = 0) (k : D.k = 0) : n*8*D.m = 0 := by
  simp [lane_count D,r,k]

theorem no_active (D : Tier n) (k : D.k = 0) :
    D.m = D.r ∧ Hoist.count D = 0 := by
  simp [lane_count D,k,Hoist.count]

theorem no_base (D : Tier n) (r : D.r = 0) : D.m = 8*D.k := by
  simp [lane_count D,r]

theorem empty_slots_keep_rows (m : (x.data.tiers t).m = 0) (hn : 0 < x.data.n) :
    size x t .slots = 0 ∧ 0 < size x t .rows := by
  simp [size,m,hn]

theorem zero_width_fails (D : Tier n) (e : Contour.Site ≃ Fin n) (B : Folded.Order.Book)
    (hn : 0 < n) (m : D.m = 0) : header e B D ≠ true := by
  intro h
  unfold header at h
  have room := ((of_decide_eq_true h).2.2.2.2.2.resolve_left hn.ne').2
  unfold Folded.Order.Arithmetic.squareRoom at room
  exact (Nat.ne_of_gt (of_decide_eq_true room).1) m

theorem partial_last (lo : start j < size x t a) (hi : size x t a < start (j+1)) :
    0 < width (size x t a) j ∧ width (size x t a) j < 4096 ∧
    start j + width (size x t a) j = size x t a ∧
    (Ticket x c t a j ↔ ∀ p : Fin (size x t a), start j ≤ p.val → test x c t a p = true) ∧
    ¬ Ticket x c t a (j+1) := by
  rw [ticket_iff,ticket_iff]
  unfold width start at *
  refine ⟨by omega,by omega,by omega,?_,fun h => hi.not_ge h.1.le⟩
  constructor
  · exact fun h p b => h.2 p (by omega)
  exact fun h => ⟨lo,fun p b => h p (by omega)⟩

theorem bad_last (p : Fin (size x t a)) (last : p.val+1 = size x t a)
    (bad : test x c t a p ≠ true) : ¬ Ticket x c t a (BoundaryParts.count (size x t a) - 1) :=
  fun h => bad ((ticket_iff.mp h).2 p (by unfold BoundaryParts.count; omega))

theorem exact_last (eq : size x t a = start (j+1)) :
    width (size x t a) j = 4096 ∧ ¬ Ticket x c t a (j+1) := by
  rw [ticket_iff]
  unfold width start at *
  exact ⟨by omega,fun h => (ne_of_lt h.1) eq.symm⟩

variable {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

theorem missing_tier (absent : ¬ Complete x c t a) : ¬ Receipts x c d cap :=
  fun h => absent (h.ranges t a)

theorem missing_walk (absent : ¬ TierWalk.Chain x t d.size cap 0 (TierWalk.startStack x t)) :
    ¬ Receipts x c d cap := fun h => absent (h.walks t)

theorem same_packet (once : headers x c = true) (rs : ∀ t a, Complete x c t a)
    (walks : ∀ t, TierWalk.Chain x t d.size cap 0 (TierWalk.startStack x t))
    (_foreign : ∀ t, TierWalk.Chain y t d.size cap 0 (TierWalk.startStack y t))
    (_changed : ∀ t a, Complete x c' t a) :
    Receipts x c d cap := by
  refuses exact ⟨once,rs,_foreign⟩
  refuses exact ⟨once,_changed,walks⟩
  refuses exact ⟨once,fun _ => rs true,walks⟩
  refuses exact ⟨once,rs,fun _ => walks false⟩
  exact ⟨once,rs,walks⟩

theorem consumer (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap)
    (cache : Hoist.Receipts x c) (once : headers x c = true)
    (lo : ∀ a, Batch x c false a 0 (BoundaryParts.count (size x false a)))
    (hi : ∀ a, Batch x c true a 0 (BoundaryParts.count (size x true a)))
    (wl : TierWalk.Chain x false d.size cap 0 (TierWalk.startStack x false))
    (wh : TierWalk.Chain x true d.size cap 0 (TierWalk.startStack x true))
    (pay : PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true)
    (seed : Graph.Binding.Mask.seeds x.data.d x.data.p = true)
    (keys : Sharded.Complete x key 128) (masks : Sharded.Complete x mask 96)
    (rows : Sharded.Complete x block 96) (copies : Sharded.Complete x dest 96)
    (tags : Sharded.Complete x label 2) :
    StanleyWilf.Bound 12 ∧ (∃ L : ℝ, Filter.Tendsto StanleyWilf.root Filter.atTop (nhds L) ∧
      (∀ m : ℕ, 0 < m → StanleyWilf.root m ≤ L) ∧ L ≤ 11999/1000) := by
  refine BoundaryParts.endpoint x c r pos cache ⟨once,?_,?_⟩ pay seed keys masks rows copies tags
  · intro t a
    cases t
    · exact join_iff.mp (lo a)
    exact join_iff.mp (hi a)
  intro t
  cases t
  · exact wl
  exact wh

end BoundaryTests
