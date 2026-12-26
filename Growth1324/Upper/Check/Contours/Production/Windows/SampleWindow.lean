import Growth1324.Upper.Check.Contours.Production.StateSide
import Growth1324.Upper.Check.Contours.Production.Windows.SamplePieces
import Growth1324.Upper.Check.Contours.Production.Chunks.SampleChunk

/-! The walk fields `first`, `last` and `step` of `PacketJoin.Checks`, with fine window 25 as the sample.

`cuts Y t j` is the stack before window `j` of tier `t`. It is computed from the packed state table and
the constants of the plan. The step uses the original light window with `next8` and `atSite`. -/
namespace RealPacket
open Contour Folded.Order RealWalk
open PacketJoin (dims)
open TableCodec (Bank)

variable (Y : PacketJoin.Tables)

/-- The word of state `i` from the word `u` of its parent. The close word comes from the rule. -/
noncomputable def stepX (t : Bool) (i u : ℕ) : ℕ :=
  Packed.token ((30+162)*(2*(dims t).m+1)) 7 (qOf (RealWalk.real.node i)) u
    (PacketJoin.closeWord (X Y) t (siteOf (RealWalk.real.node i))) ((X Y).tier t).blank
    ((X Y).tier t).offsets ((X Y).tier t).mask

/-- The stacks between the windows of both walks. -/
noncomputable def cuts (t : Bool) (j : ℕ) : TierWalk.Cursor :=
  wframes RealWalk.real _root_.Tables.phi
    (cutW RealWalk.real (stepX Y t) ((X Y).tier t).root (256*j))

/-! ## Both ends of both walks -/

theorem up_root : upOf (RealWalk.real.node 0) = 0 := by decide +kernel

theorem cut_first (f : ℕ → ℕ → ℕ) (r : ℕ) : cutW RealWalk.real f r 0 = [(0,r)] := by
  rw [cutW,ite_eq_left (by decide),up_root]
  rfl

/-- Field `first`, for both tiers. -/
theorem first (t : Bool) : cuts Y t 0 = TierWalk.startStack (PacketJoin.input (X Y)) t := by
  rw [cuts,Nat.mul_zero,cut_first]
  simp only [wframes,List.map_cons,List.map_nil,wframe,root.2,decide_true]
  rfl

theorem steps_eq : PacketJoin.steps (X Y) = 93 := by
  change (23714+(256-1))/256 = 93
  decide

/-- Field `last`, for both tiers. -/
theorem last (t : Bool) : cuts Y t (PacketJoin.steps (X Y)) = [] := by
  rw [steps_eq,cuts,cutW,ite_eq_right (by decide)]
  rfl

/-! ## One step and one test in the packet -/

/-- `next8` of the packet at an accepted state. -/
theorem next_ok (t : Bool) {q₀ j : ℕ} (a : Facts (F := _root_.Tables.phi) RealWalk.real q₀ j)
    (u : ℕ) : next8 ((PacketJoin.input (X Y)).data.tiers t).pack (read RealWalk.real j)
      (lit RealWalk.real _root_.Tables.phi j) u = stepX Y t j u := by
  change Packed.token _ 7 (qOf (RealWalk.real.node j)) u (PacketJoin.closeWord (X Y) t
    (SiteIndex.rank (Contour.finish (read RealWalk.real j))).val) _ _ _ = _
  rw [a.closed,SiteIndex.rankUnrank]
  rfl

theorem step_fine : stepX Y false = stepF := by
  funext i u
  rw [stepF_eq]
  rfl

/-- The header and 63 listed parts suffice for window 25. Every part the window
reads is in this list. -/
structure FoldHere (F : Bank) : Prop where
  head : Fold F
  parts : ∀ p, p ∈ WalkTables.foldList25 → F.parts.get 0 F.depth p = WalkTables.fold25 p

theorem covered_parts {i : ℕ} (h : covered i = true) (k : kOf (RealWalk.real.node i) = 0) {j : ℕ}
    (hj : j < 2792) :
    (2792*rOf (RealWalk.real.node i)+j)/65536 ∈ WalkTables.foldList25 := by
  rw [covered,Word22.strict_eq,k,Word22.strict_eq] at h
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p,hp,ep⟩ := List.any_eq_true.mp x
  obtain ⟨q,hq,eq⟩ := List.any_eq_true.mp y
  have ep := Nat.eq_of_beq_eq_true ep
  have eq := Nat.eq_of_beq_eq_true eq
  generalize 2792*rOf (RealWalk.real.node i) = a at *
  rcases (show (a+j)/65536 = a/65536 ∨ (a+j)/65536 = (a+2791)/65536 by omega) with e | e
  · rw [e,ep]; exact hp
  · rw [e,eq]; exact hq

theorem facts25 {j : ℕ} (l : 6400 ≤ j) (r : j < 6656) :
    Facts (F := _root_.Tables.phi) RealWalk.real (qOf (RealWalk.real.node 10)) j := by
  apply facts
  by_cases a : j < 6464
  · exact part_ok chunk25_a l (by omega)
  by_cases b : j < 6528
  · exact part_ok chunk25_b (by omega) (by omega)
  by_cases c : j < 6592
  · exact part_ok chunk25_c (by omega) (by omega)
  exact part_ok chunk25_d (by omega) (by omega)

/-! ## Window 25 -/

theorem span25 : TierWalk.span (X Y).stateCount (X Y).cap 25 = 256 := by
  change min 256 (23714-25*256) = 256
  decide

theorem cuts_fine {j i : ℕ} (e : 256*j = i) :
    cuts Y false j = wframes RealWalk.real _root_.Tables.phi (cutF i) := by
  rw [cuts,step_fine,e]
  rfl

attribute [local irreducible] stepF goodP cutF

/-- **One of the 186 windows behind the field `step`:** the fine tier, window 25, states 6400 to 6655.
It leads from the stack before the window to the stack before the next one. -/
theorem step25 (h : FoldHere (Y.tier false).fold) :
    TierWalk.lightWindow (PacketJoin.input (X Y)) false (X Y).stateCount (X Y).cap 25
      (cuts Y false 25) = some (cuts Y false (25+1)) := by
  rw [TierWalk.lightWindow,ite_eq_left (show 0 < (X Y).cap ∧ 25*(X Y).cap < (X Y).stateCount from
    (by decide : 0 < 256 ∧ 25*256 < 23714))]
  rw [span25,cuts_fine Y (by decide : 256*25 = 6400),cuts_fine Y (by decide : 256*(25+1) = 6656)]
  have w := walk25
  unfold walkF at w
  refine run_words (f := stepF) (g := goodP WalkTables.fold25) w (fun j l r u => ?_)
    fun j l r v g => ?_
  · rw [next_ok Y false (facts25 l r),step_fine]
  · have a := facts25 l r
    refine site_ok a fun k => (goodP_read g k).trans ?_
    have c : covered j = true := by
      have all := List.all_eq_true.mp covered25 (j-6400) (List.mem_range.mpr (by omega))
      rwa [Nat.add_sub_cancel' l] at all
    exact (point_eq h.head a.site fun i hi => h.parts _ (covered_parts c k hi)).symm

/-- The original ticket of the window, through the site order of the close rule. -/
theorem ticket25 (h : FoldHere (Y.tier false).fold) :
    TierWalk.Ticket (PacketJoin.input (X Y)) false (X Y).stateCount (X Y).cap 25
      (cuts Y false 25) (cuts Y false 26) :=
  (TierWalk.ticket_light (PacketJoin.fine_applies (fill Y))).mpr (step25 Y h)

/-- The window joins the chain of the windows after it. -/
theorem link25 (h : FoldHere (Y.tier false).fold)
    (rest : TierWalk.Chain (PacketJoin.input (X Y)) false (X Y).stateCount (X Y).cap 26
      (cuts Y false 26)) :
    TierWalk.Chain (PacketJoin.input (X Y)) false (X Y).stateCount (X Y).cap 25 (cuts Y false 25) :=
  .link (ticket25 Y h) rest

/-- The premise on the fold bank can be met. -/
theorem fold_exists : ∃ F, FoldHere F := by
  refine ⟨⟨128,65536,46894432,2^127,10,PayTab.Tab.fill WalkTables.fold25 10 0⟩,
    ⟨rfl,rfl,rfl,rfl⟩,fun p hp => ?_⟩
  have small : ∀ p ∈ WalkTables.foldList25, p < 2^10 := by decide +kernel
  change (PayTab.Tab.fill WalkTables.fold25 10 0).get 0 10 p = _
  rw [PayTab.Tab.read,ite_eq_left (small p hp),Nat.zero_add]

end RealPacket
