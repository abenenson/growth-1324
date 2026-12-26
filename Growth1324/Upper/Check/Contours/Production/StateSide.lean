import Growth1324.Upper.Check.Contours.Production.Chunks.ContourTicket
import Growth1324.Upper.Check.Contours.Production.SharedFacts
import Growth1324.Upper.Check.Production.RealTables
import Growth1324.Upper.Data.Sites.Fine.Plan.AllConstants

/-! The state side of the packet from the packed state table.

`fill Y` takes the directory, the state records, the prices, the contour tree and the constants of the
fine plan from the checked numbers. All other tables come from `Y`. The trees below are functions of
the packed table and hold no second copy of a number. -/

namespace RealPacket
open Contour ContourParts RealWalk
open PayTab (Tab)

/-- The number of the state that has this spelling. -/
noncomputable def rankOf (n : ℕ) : ℕ :=
  RealWalk.real.slot (addr (Base.stateOf (Base.letters 20 n [])).val) - 1

noncomputable def wordOf (i : ℕ) : ℕ := Base.number (suffix (RealWalk.read RealWalk.real i).val)

/-- Weight, gauge, closing gauge, price code, expiry code plus one, finish site, own site plus one or 0,
finish rank, parent, first child, next sibling. -/
noncomputable def nodeOf (i : ℕ) : List ℕ :=
  let w := RealWalk.real.node i
  [qOf w,gOf w,gOf (RealWalk.real.node (finOf w)),codeOf w,dueOf w,siteOf w,
    if kOf w = 0 then rOf w+1 else 0,finOf w,
    upOf w,kidOf w,nextOf w]

noncomputable def rankTab : Tab ℕ := Tab.fill rankOf 20 0
noncomputable def wordTab : Tab ℕ := Tab.fill wordOf 15 0
noncomputable def nodeTab : Tab (List ℕ) := Tab.fill nodeOf 15 0
noncomputable def priceTab : Tab ℤ := Tab.fill (fun c => (RealWalk.real.price c : ℤ)) 15 0

theorem rank_get (d i : ℕ) : rankTab.get d 20 i = if i < 2^20 then rankOf i else d := by
  rw [rankTab,Tab.read,Nat.zero_add]
theorem word_get (d i : ℕ) : wordTab.get d 15 i = if i < 2^15 then wordOf i else d := by
  rw [wordTab,Tab.read,Nat.zero_add]
theorem node_get (d : List ℕ) (i : ℕ) : nodeTab.get d 15 i = if i < 2^15 then nodeOf i else d := by
  rw [nodeTab,Tab.read,Nat.zero_add]
theorem price_get (d : ℤ) (i : ℕ) :
    priceTab.get d 15 i = if i < 2^15 then (RealWalk.real.price i : ℤ) else d := by
  rw [priceTab,Tab.read,Nat.zero_add]

attribute [irreducible] rankTab wordTab nodeTab priceTab

noncomputable def fineTier (y : PacketJoin.TierTables) : PacketJoin.TierTables :=
  { y with
    offsets := WalkTables.fineOffsets
    mask := WalkTables.fineMask
    blank := WalkTables.fineBlank
    root := WalkTables.fineRoot }

variable (Y : PacketJoin.Tables)

noncomputable def fill : PacketJoin.Tables :=
  { Y with
    tier := fun t => cond t (Y.tier true) (fineTier (Y.tier false))
    stateRank := rankTab
    stateWord := wordTab
    stateNode := nodeTab
    stateCount := N
    cc := 256
    cap := 256
    ns := List.replicate 92 256 ++ [162]
    tree := realTree
    price := priceTab }

/-- The packet tables with this state side. -/
noncomputable abbrev X : PacketJoin.Tables := PacketJoin.real (fill Y)

/-! ## The directory -/

theorem number_lt (w : Contour.Word) : Base.number w < 2^(w.length+1) := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    have e : Base.number (w ++ [b]) = 2*Base.number w + b.toNat := by
      simp only [Base.number,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have l : b.toNat ≤ 1 := Bool.toNat_le b
    rw [e,List.length_append,List.length_singleton,pow_succ]
    omega

theorem spelled (s : State) : Base.stateOf (Base.letters 20 (Base.number (suffix s.val)) []) = s := by
  have l := (Sites.decode s.property).2
  rw [Base.letters_number _ _ _ (by omega),List.append_nil,Base.stateOf_suffix]

theorem rank_fill (s : State) : PacketJoin.rank (X Y) s = RealWalk.real.slot (addr s.val) - 1 := by
  have l := (Sites.decode s.property).2
  have lt : Base.number (suffix s.val) < 2^20 :=
    (number_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  change rankTab.get N 20 (Base.number (suffix s.val)) = _
  rw [rank_get,ite_eq_left lt,rankOf,spelled]

/-- For i ≥ 2^15 the packed reader returns the start. The next theorem identifies the packet reader with it. -/
theorem read_out {i : ℕ} (h : 2^15 ≤ i) : RealWalk.read RealWalk.real i = enter start := by
  have z : RealWalk.real.node i = 0 := by
    change (if i < 23714 then _ else 0) = 0
    exact ite_eq_right (by omega)
  rw [RealWalk.read,z,show rOf 0 = 0 from rfl,show kOf 0 = 0 from rfl,st_site (by decide)]
  exact congrArg enter ((SiteIndex.zero _).mp (SiteIndex.rankUnrank _))

theorem read_fill (i : ℕ) : PacketJoin.read (X Y) i = RealWalk.read RealWalk.real i := by
  change Base.stateOf (Base.letters 20 (wordTab.get 0 15 i) []) = _
  rw [word_get]
  split
  · exact spelled _
  · next h =>
    rw [read_out (by omega)]
    rfl

/-- **The directory of the packet is the directory of the packed table.** -/
theorem dir_fill : PacketJoin.dir (X Y) = RealWalk.dir RealWalk.real := by
  change (⟨N,PacketJoin.rank (X Y),PacketJoin.read (X Y)⟩ : Directory) = ⟨N,_,_⟩
  rw [funext (rank_fill Y),funext (read_fill Y)]

/-! ## Weights, prices and features -/

theorem node_fill {i : ℕ} (hi : i < N) (j : ℕ) :
    PacketJoin.node (X Y) i j = (nodeOf i)[j]?.getD 0 := by
  change (nodeTab.get [] 15 i)[j]?.getD 0 = _
  rw [node_get,ite_eq_left (hi.trans (by decide))]

theorem own_rank {i : ℕ} (o : Own RealWalk.real i) :
    PacketJoin.rank (X Y) (RealWalk.read RealWalk.real i) = i := by
  rw [rank_fill,o,Nat.add_sub_cancel]

/-- **The packet reads the packed table,** with no premise. -/
theorem loose : Loose RealWalk.real _root_.Tables.phi (PacketJoin.input (X Y)) where
  q i hi o small := by
    have n : PacketJoin.node (X Y) (PacketJoin.rank (X Y) (RealWalk.read RealWalk.real i)) 0 =
        qOf (RealWalk.real.node i) := by
      rw [own_rank Y o,node_fill Y hi]
      rfl
    have lt : qOf (RealWalk.real.node i) < 805306368 := by
      rw [show Packed.Q = 1073741824 from rfl] at small
      omega
    change (PacketJoin.q (X Y) (RealWalk.read RealWalk.real i)).val = _
    rw [PacketJoin.q]
    rw [dite_eq_left (by rw [n]; exact lt)]
    exact n
  gauge i hi o := by
    change PacketJoin.node (X Y) (PacketJoin.rank (X Y) (RealWalk.read RealWalk.real i)) 1 = _
    rw [own_rank Y o,node_fill Y hi]
    rfl
  h c := by
    change priceTab.get 1 15 (Base.codeNo (PayShard.code c)) = _
    rw [Base.codeNo_code,price_get,ite_eq_left (c.isLt.trans (by decide))]
  features r := by
    change PacketJoin.features (X Y) (SiteIndex.rank (SiteIndex.unrank r)).val = _
    rw [SiteIndex.rankUnrank]
    rfl

end RealPacket
