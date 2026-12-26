import Growth1324.Upper.Check.Contours.Production.Windows.WholeTables
import Tests.Upper.Contours.RefusedFineFold

/-! One altered fold record is refused by the original light window 25 of the coarse tier.

State 6401 is the first boundary state of the window. The altered bank raises the first digit of the
record of its site by one. -/
namespace RealPacket
open Contour Folded.Order RealWalk Word22
open TableCodec (Bank)

/-- The record of site 10340 starts at field 1480*10340 of the bank. -/
def spot : ℕ := 1480*10340

noncomputable def alteredC (p : ℕ) : ℕ :=
  if Nat.beq p (spot/65536) then coarseP (spot/65536) + 2^(128*(spot%65536)) else coarseP p

noncomputable def broughtC : ℕ :=
  (upto RealWalk.real stepC rootC 24 (upOf (RealWalk.real.node 6401))).1

/-- The stored record gives the word of the walk. The altered one does not. -/
theorem verdictsC :
    Nat.beq (stepC 6401 broughtC) (Coarse.point coarseP (1480*rOf (RealWalk.real.node 6401))) = true ∧
    Nat.beq (stepC 6401 broughtC) (Coarse.point alteredC (1480*rOf (RealWalk.real.node 6401))) =
      false := by decide +kernel

theorem beforeC : hopW RealWalk.real stepC (goodC alteredC) 1 (256*25) (cutW RealWalk.real stepC rootC (256*25)) =
    some (cutW RealWalk.real stepC rootC 6401) := by decide +kernel

theorem splitC : cutW RealWalk.real stepC rootC 6401 = (6401,broughtC) ::
    (upto RealWalk.real stepC rootC 24 (upOf (RealWalk.real.node 6401))).2 := by
  rw [cutW,ite_eq_left (by decide)]
  rfl

attribute [local irreducible] stepC goodC broughtC alteredC coarseP Coarse.point

/-- The tables of `whole` with another coarse fold bank. -/
noncomputable def swapped (F : Bank) (Y : PacketJoin.Tables) : PacketJoin.Tables :=
  { whole Y with
    tier := fun t => cond t { (whole Y).tier true with fold := F } ((whole Y).tier false) }

variable (Y : PacketJoin.Tables)

theorem step_swapped (F : Bank) : stepX (swapped F Y) true = stepC := by
  funext i u
  rw [stepC_eq]
  rfl

/-- The required word of a site over the bank `F`. -/
theorem word_swapped (F : Bank) (r : ℕ) (hr : r < 16796) :
    ((PacketJoin.input (X (swapped F Y))).data.tiers true).word ⟨r,hr⟩ =
      TableCodec.checkpoint F 92 r := rfl

/-- The coarse light window returns `none` for any `Coarse.Fold` bank that agrees with `alteredC` at every part. -/
theorem refusedC {F : Bank} (h : Coarse.Fold F) (parts : ∀ p, F.parts.get 0 F.depth p = alteredC p) :
    TierWalk.lightWindow (PacketJoin.input (X (swapped F Y))) true (X (swapped F Y)).stateCount
      (X (swapped F Y)).cap 25 (cuts (swapped F Y) true 25) = none := by
  have own := all_facts 6401 (by decide)
  have free := all_facts 6400 (by decide)
  have e : cuts (swapped F Y) true 25 = wframes RealWalk.real _root_.Tables.phi
      (cutW RealWalk.real stepC rootC (256*25)) := by
    rw [cuts,step_swapped]
    rfl
  rw [TierWalk.lightWindow,ite_eq_left (show 0 < (X (swapped F Y)).cap ∧
    25*(X (swapped F Y)).cap < (X (swapped F Y)).stateCount from
    (by decide : 0 < 256 ∧ 25*256 < 23714)),span25,e,show 256 = 1+(254+1) from rfl,TierWalk.run_add,
    run_words (f := stepC) (g := goodC alteredC) beforeC (fun j l r u => ?_) fun j l r v _ => ?_]
  · rw [Option.bind_some,splitC]
    have w := Coarse.point_eq h own.site fun i _ => parts _
    have s := next_ok (swapped F Y) true own broughtC
    rw [step_swapped] at s
    exact run_none (by decide) own place.2.1 s fun e =>
      ne_of_beq verdictsC.2 (e.trans ((word_swapped Y F _ own.site).trans w))
  · obtain rfl : j = 6400 := by omega
    rw [next_ok (swapped F Y) true free,step_swapped]
  · obtain rfl : j = 6400 := by omega
    exact site_ok free fun k => absurd k open_state

#print axioms refusedC
#print axioms verdictsC
end RealPacket
