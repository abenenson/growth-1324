import Growth1324.Upper.Check.Contours.Production.Windows.PieceBank
import Growth1324.Upper.Check.Contours.Production.Chunks.AllChunks
import Growth1324.Upper.Check.Contours.Production.Windows.SampleWindow

/-! The tables that store both plans and both fold banks, and the link from the pieces of the walks to the
original light window. A table that this file does not name comes from `Y`. -/
namespace RealPacket
open Contour Folded.Order RealWalk
open PacketJoin (dims)
open TableCodec (Bank)

/-- The tiers of `Y` with the stored constants and fold banks. The fine constants come from `fill`. -/
noncomputable def whole (Y : PacketJoin.Tables) : PacketJoin.Tables :=
  { Y with
    tier := fun t => cond t
      { Y.tier true with
        offsets := FoldTables.coarseOffsets
        mask := FoldTables.coarseMask
        blank := FoldTables.coarseBlank
        root := FoldTables.coarseRoot
        fold := FoldTables.coarseFold }
      { Y.tier false with fold := FoldTables.fineFold } }

attribute [local irreducible] stepF stepC goodP goodC fineP coarseP point Coarse.point

variable (Y : PacketJoin.Tables)

/-- The required word of a site is the checkpoint of its fold record. -/
theorem word_at (t : Bool) (i : Fin 16796) : ((PacketJoin.input (X Y)).data.tiers t).word i =
    TableCodec.checkpoint ((X Y).tier t).fold (dims t).m i.val := rfl

theorem cut_out (f : ℕ → ℕ → ℕ) (r : ℕ) {i : ℕ} (h : 23714 ≤ i) : cutW RealWalk.real f r i = [] :=
  ite_eq_right (show ¬ i < 23714 by omega)

/-- A piece spanning a valid window gives the light window when the step and root agree and the site test implies the required word. -/
theorem window_of {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Bool} {r n : ℕ} (t : Bool) {j : ℕ} (hj : j < 93)
    (size : n = min 256 (23714-j*256)) (w : Piece f g r (256*j) n) (hf : stepX Y t = f)
    (hr : ((X Y).tier t).root = r)
    (site : ∀ i (hi : i < N) v, g i v = true → kOf (RealWalk.real.node i) = 0 →
      v = ((PacketJoin.input (X Y)).data.tiers t).word
        ⟨rOf (RealWalk.real.node i),(all_facts i hi).site⟩) :
    TierWalk.lightWindow (PacketJoin.input (X Y)) t (X Y).stateCount (X Y).cap j (cuts Y t j) =
      some (cuts Y t (j+1)) := by
  have e (m : ℕ) : cuts Y t m = wframes RealWalk.real _root_.Tables.phi
      (cutW RealWalk.real f r (256*m)) := by rw [cuts,hf,hr]
  have s : TierWalk.span (X Y).stateCount (X Y).cap j = n := size.symm
  have stop : cutW RealWalk.real f r (256*(j+1)) = cutW RealWalk.real f r (256*j+n) := by
    by_cases b : j < 92
    · rw [show n = 256 by omega,Nat.mul_succ]
    · rw [cut_out f r (by omega),cut_out f r (by omega)]
  rw [TierWalk.lightWindow,ite_eq_left (show 0 < (X Y).cap ∧ j*(X Y).cap < (X Y).stateCount from
    (⟨by decide,by omega⟩ : 0 < 256 ∧ j*256 < 23714)),s,e,e,stop]
  have lt {i : ℕ} (b : i < 256*j+n) : i < N := show i < 23714 by omega
  have w := w
  unfold Piece at w
  refine run_words (f := f) (g := g) w (fun i a b u => ?_) fun i a b v h => ?_
  · rw [next_ok Y t (all_facts i (lt b)),hf]
  · exact site_ok (all_facts i (lt b)) (site i (lt b) v h)

theorem step_coarse : stepX (whole Y) true = stepC := by
  funext i u
  rw [stepC_eq]
  rfl

/-- The required words over the stored banks. The site number stays a variable, so nothing is evaluated. -/
theorem word_stored_fine (r : ℕ) (hr : r < 16796) :
    ((PacketJoin.input (X (whole Y))).data.tiers false).word ⟨r,hr⟩ =
      TableCodec.checkpoint FoldTables.fineFold 174 r := rfl

theorem word_stored_coarse (r : ℕ) (hr : r < 16796) :
    ((PacketJoin.input (X (whole Y))).data.tiers true).word ⟨r,hr⟩ =
      TableCodec.checkpoint FoldTables.coarseFold 92 r := rfl

theorem site_fine (i : ℕ) (hi : i < N) (v : ℕ) (h : goodP fineP i v = true)
    (k : kOf (RealWalk.real.node i) = 0) :
    v = ((PacketJoin.input (X (whole Y))).data.tiers false).word
      ⟨rOf (RealWalk.real.node i),(all_facts i hi).site⟩ := by
  have p := point_eq (F := FoldTables.fineFold) (P := fineP) ⟨rfl,rfl,rfl,rfl⟩ (all_facts i hi).site
    fun j _ => by unfold fineP; rfl
  exact (goodP_read h k).trans (p.symm.trans (word_stored_fine Y _ (all_facts i hi).site).symm)

theorem site_coarse (i : ℕ) (hi : i < N) (v : ℕ) (h : goodC coarseP i v = true)
    (k : kOf (RealWalk.real.node i) = 0) :
    v = ((PacketJoin.input (X (whole Y))).data.tiers true).word
      ⟨rOf (RealWalk.real.node i),(all_facts i hi).site⟩ := by
  have p := Coarse.point_eq (F := FoldTables.coarseFold) (P := coarseP) ⟨rfl,rfl,rfl,rfl⟩
    (all_facts i hi).site fun j _ => by unfold coarseP; rfl
  exact (goodC_read h k).trans (p.symm.trans (word_stored_coarse Y _ (all_facts i hi).site).symm)

/-! ## Presence -/

theorem fine_here : PacketJoin.bankHere FoldTables.fineFold (16796*8*(2*174+1)) = true := by
  decide +kernel
theorem coarse_here : PacketJoin.bankHere FoldTables.coarseFold (16796*8*(2*92+1)) = true := by
  decide +kernel

/-- The field `fold` of `PacketJoin.Present`. -/
theorem fold_here (t : Bool) : PacketJoin.bankHere ((X (whole Y)).tier t).fold
    (16796*8*(2*(dims t).m+1)) = true := by
  cases t
  · exact fine_here
  · exact coarse_here

/-- Every state record carries its mark. The tree of the states is complete by construction, so the test
of presence says nothing about the records. The test of each state reads the mark. -/
theorem node_here {i : ℕ} (hi : i < N) : present (RealWalk.real.node i) = true :=
  (all_facts i hi).stored.1.1.1

/-- Every price that the walk reads is stored: the price of each state and of the state above it. -/
theorem price_here {i : ℕ} (hi : i < N) : 0 < RealWalk.real.price (codeOf (RealWalk.real.node i)) ∧
    0 < RealWalk.real.price (codeOf (RealWalk.real.node (upOf (RealWalk.real.node i)))) :=
  ⟨(all_facts i hi).price,(all_facts i hi).stored.2⟩

end RealPacket
