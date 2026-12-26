import Growth1324.Upper.Check.Contours.Production.Windows.SampleWindow

/-! One altered fold record is refused by the original light window 25.

State 6401 is the first boundary state of the window. Its site is 10340 and its record starts at field
33440 of fold part 440. The altered part has the first digit of this record raised by one. -/
namespace RealPacket
open Contour Folded.Order RealWalk Word22
open TableCodec (Bank)

/-! ## Two facts for every state, so that nothing is evaluated -/

/-- A boundary state whose word is not the word of its site ends the run. -/
theorem run_none {t : Table} {F : Bank} {P : Plan} {word : Fin 16796 → ℕ} {q₀ j u v n : ℕ}
    {k : TierWalk.Cursor} (z : j ≠ 0) (a : Facts (F := F) t q₀ j) (b : kOf (t.node j) = 0)
    (step : next8 P (RealWalk.read t j) (lit t F j) u = v)
    (ne : v ≠ word ⟨rOf (t.node j),a.site⟩) :
    TierWalk.run (next8 P) (Fused.atSite SiteIndex.numbering word) (n+1)
      (wframe t F (j,u) :: k) = none := by
  have val : TierWalk.value (next8 P) (wframe t F (j,u)) = v := by
    change (if decide (j = 0) = true then u else next8 P (RealWalk.read t j) (lit t F j) u) = _
    rw [ite_eq_right (by simpa using z)]
    exact step
  have s : RealWalk.read t j = Scan.init SiteIndex.numbering ⟨rOf (t.node j),a.site⟩ := by
    rw [RealWalk.read,b]
    exact st_site a.site
  rw [TierWalk.run,val]
  exact ite_eq_right fun ok => ne ((Fused.atSite_iff SiteIndex.numbering word _ v).mp ok _ s)

theorem ne_of_beq {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  rintro rfl
  rw [Nat.beq_refl] at h
  cases h

variable (Y : PacketJoin.Tables)

/-- The required word of a fine site is the checkpoint of its fold record. -/
theorem word_fine (i : Fin 16796) : ((PacketJoin.input (X Y)).data.tiers false).word i =
    TableCodec.checkpoint (Y.tier false).fold 174 i.val := rfl

/-! ## The altered record -/

noncomputable def altered (p : ℕ) : ℕ :=
  if Nat.beq p 440 then WalkTables.fold25 440 + 2^(128*33440) else WalkTables.fold25 p

/-- The word that the walk brings to state 6401. -/
noncomputable def brought : ℕ :=
  (upto RealWalk.real stepF rootF 24 (upOf (RealWalk.real.node 6401))).1

theorem place : rOf (RealWalk.real.node 6401) = 10340 ∧ kOf (RealWalk.real.node 6401) = 0 ∧
    (2792*10340)/65536 = 440 ∧ (2792*10340)%65536 = 33440 := by decide +kernel

/-- The stored record gives the word of the walk. The altered one does not. -/
theorem verdicts :
    Nat.beq (stepF 6401 brought) (point WalkTables.fold25 (2792*rOf (RealWalk.real.node 6401))) = true ∧
    Nat.beq (stepF 6401 brought) (point altered (2792*rOf (RealWalk.real.node 6401))) = false := by
  decide +kernel

/-- State 6400 is no boundary state, so its step reads no fold record. -/
theorem before : hopW RealWalk.real stepF (goodP altered) 1 6400 (cutF 6400) = some (cutF 6401) := by
  decide +kernel

theorem split25 : cutF 6401 = (6401,brought) ::
    (upto RealWalk.real stepF rootF 24 (upOf (RealWalk.real.node 6401))).2 := by
  rw [cutF,cutW,ite_eq_left (by decide)]
  rfl

theorem open_state : kOf (RealWalk.real.node 6400) ≠ 0 := by decide +kernel

theorem covered_one : covered 6401 = true := List.all_eq_true.mp covered25 1 (by decide)

attribute [local irreducible] stepF goodP cutF brought altered point

/-- The fold bank as in `FoldHere`, with the one altered part. -/
structure FoldAltered (F : Bank) : Prop where
  head : Fold F
  parts : ∀ p, p ∈ WalkTables.foldList25 → F.parts.get 0 F.depth p = altered p

/-- If the fine bank satisfies `FoldAltered`, the light window returns `none`. -/
theorem refused (h : FoldAltered (Y.tier false).fold) :
    TierWalk.lightWindow (PacketJoin.input (X Y)) false (X Y).stateCount (X Y).cap 25
      (cuts Y false 25) = none := by
  have own := facts25 (j := 6401) (by decide) (by decide)
  have free := facts25 (j := 6400) (by decide) (by decide)
  rw [TierWalk.lightWindow,ite_eq_left (show 0 < (X Y).cap ∧ 25*(X Y).cap < (X Y).stateCount from
    (by decide : 0 < 256 ∧ 25*256 < 23714)),span25,cuts_fine Y (by decide : 256*25 = 6400),
    show 256 = 1+(254+1) from rfl,TierWalk.run_add,
    run_words (f := stepF) (g := goodP altered) before (fun j l r u => ?_) fun j l r v _ => ?_]
  · rw [Option.bind_some,split25]
    have w := point_eq h.head own.site fun i hi =>
      h.parts _ (covered_parts covered_one place.2.1 hi)
    have s := next_ok Y false own brought
    rw [step_fine] at s
    exact run_none (by decide) own place.2.1 s fun e =>
      ne_of_beq verdicts.2 (e.trans ((word_fine Y _).trans w))
  · obtain rfl : j = 6400 := by omega
    rw [next_ok Y false free,step_fine]
  · obtain rfl : j = 6400 := by omega
    exact site_ok free fun k => absurd k open_state

#print axioms refused
#print axioms verdicts
end RealPacket
