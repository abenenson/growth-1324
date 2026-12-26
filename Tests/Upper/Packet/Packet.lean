import Growth1324.Upper.Check.Packet.PacketFeatures
import Tests.Upper.Rounding.ContourRows
import Tests.Upper.Prices.SignedSum
import Tests.Upper.Prices.PaymentRefusals

open GlobalCheck GlobalClient Graph.Binding Graph.Binding.Mask
open Folded.Order (Literal passed)
namespace GlobalControls

variable (s : Packet)

theorem nonpositive {w : Graph.Word} (hw : w ∈ Graph.codes) (bad : s.h w ≤ 0) :
    accept s ≠ true := by
  exact fun ok => bad.not_gt (positive s ok hw)

theorem divergent {w : Graph.Word} (hw : w ∈ Graph.codes)
    (bad : ((book s).H w : ℤ) ≠ (payBook s).h w) : accept s ≠ true := by
  exact fun ok => bad (exactPrice s ok hw).1

variable {i : Contour.State} {x p : Literal}

theorem wrongCurrent (t : (i,x,p) ∈ passed s.tree)
    (bad : (x.hs : ℤ) ≠ s.h (ContourBinding.current i.val)) : accept s ≠ true := by
  exact fun ok => bad (supplied s ok i t).2.2.1

theorem wrongParent (t : (i,x,p) ∈ passed s.tree)
    (bad : (p.hs : ℤ) ≠ s.h (ContourBinding.current (Contour.O i.val))) :
    accept s ≠ true := by
  exact fun ok => bad (supplied s ok i t).2.2.2.1

theorem wrongQ (t : (i,x,p) ∈ passed s.tree) (bad : x.q ≠ (s.q i).val) :
    accept s ≠ true := by
  exact fun ok => bad (supplied s ok i t).1

theorem wrongGauge (t : (i,x,p) ∈ passed s.tree) (bad : x.g ≠ s.gauge i) :
    accept s ≠ true := by
  exact fun ok => bad (supplied s ok i t).2.1

theorem staleFeature (a : Contour.Site) (t : (Contour.enter a,x,p) ∈ passed s.tree)
    (bad : x.here ≠ some (s.features a)) : accept s ≠ true := by
  exact fun ok => bad (feature s ok a t).1

theorem staleDue (t : (ContourBinding.bent,x,p) ∈ passed s.tree)
    (bad : x.ho.map Int.ofNat ≠ some (s.h ContourBinding.bentCode)) : accept s ≠ true := by
  intro ok
  exact bad (supplied s ok ContourBinding.bent t).2.2.2.2

theorem reversed (t : (ContourBinding.bent,x,p) ∈ passed s.tree)
    (wrong : x.ho.map Int.ofNat = some (s.h ContourBinding.bentCode.reverse))
    (diff : s.h ContourBinding.bentCode.reverse ≠ s.h ContourBinding.bentCode) :
    accept s ≠ true := by
  apply staleDue s t
  exact fun h => diff (Option.some.inj (wrong.symm.trans h))

theorem polarity (t : (ContourBinding.bent,x,p) ∈ passed s.tree)
    (wrong : x.ho.map Int.ofNat = some (s.h (RootBinding.bits ContourBinding.bentCode)))
    (diff : s.h (RootBinding.bits ContourBinding.bentCode) ≠ s.h ContourBinding.bentCode) :
    accept s ≠ true := by
  apply staleDue s t
  exact fun h => diff (Option.some.inj (wrong.symm.trans h))

theorem missingState (a : Contour.State) (bad : a ∉ (passed s.tree).map Prod.fst) :
    accept s ≠ true := by
  exact fun ok => ContourBinding.omitted_trace a bad (contour s ok)

theorem missingKey (k : Fin 520198) (miss : s.d.blocks k.val = none) :
    accept s ≠ true := by
  intro ok
  have h := global_sound (split_checks (graph s ok)).1
  have hit := (all_blocks h k.isLt).2.1
  cases miss.symm.trans hit

theorem missingSeed (w : Graph.Word) (hw : w ∈ Graph.codes)
    (miss : rootOK s.d s.p w ≠ true) : accept s ≠ true := by
  intro ok
  exact miss (List.all_eq_true.mp (starts s ok) _ hw)

theorem missingPayment (w : Graph.Word) (hw : w ∈ Graph.codes) (ne : w ≠ [])
    (miss : 1 ∉ s.tags w) : accept s ≠ true := by
  exact fun ok => PayRejection.lostBang s.e s.q s.d (payBook s) hw ne miss (payment s ok)

theorem missingBlock (c : Fin 392348) (miss : s.d.rows c.val = none) :
    accept s ≠ true := by
  intro ok
  have h := blocks_iff.mp (split_checks (graph s ok)).2.2 c.val c.isLt
  obtain ⟨_,_,_,_,_,hit,_⟩ := block_specification h
  cases miss.symm.trans hit

theorem zeroMask (c : Fin 392348) (zero : s.p.use c.val = 0) : accept s ≠ true := by
  exact fun ok => (everyBlock s ok c).1.ne' zero

theorem lostDemand (c : Fin 392348) (j : Fin 8) {a r : ℕ} (hr : r < 8)
    (edge : Tv s.d c.val j = some (jump a r)) (miss : (s.p.use a).testBit r = false) :
    accept s ≠ true := by
  intro ok
  have req := (mask_closed (split_checks (graph s ok)).2.2 c.isLt hr edge).1
  exact Bool.false_ne_true (miss.symm.trans req.1.2.2.2)

theorem lostCoarse (c : Fin 392348) (j : Fin 8) {a r : ℕ} (hr : r < 8)
    (edge : Tv s.d c.val j = some (jump a r)) (coarse : s.p.coarse c.val = true)
    (fine : s.p.coarse a = false) (miss : (s.p.usc a).testBit r = false) :
    accept s ≠ true := by
  intro ok
  have req := (mask_closed (split_checks (graph s ok)).2.2 c.isLt hr edge).1
  exact Bool.false_ne_true (miss.symm.trans (req.2 coarse fine).2)

theorem signFlip (c : Fin 392348) (j : Fin 8) (nz : (s.rows c).code j ≠ 0)
    (bad : Tv s.d c.val j = some (-((s.rows c).code j))) : accept s ≠ true := by
  exact fun ok => AssemblyTests.signFlip (payBook s) s.p s.u s.d c.val _ (s.rows c)
    j nz bad (everyBlock s ok c).2

theorem lostSlot (c : Fin 392348) (j : Fin 8) (bad : Tv s.d c.val j = none) :
    accept s ≠ true := by
  exact fun ok => (AssemblyTests.missingZero (payBook s) s.p s.u s.d c.val _ (s.rows c)
    j bad).2 (everyBlock s ok c).2

theorem lostCopy (a r : ℕ) (use : Used s.p a r) (fine : s.p.coarse a = false)
    (size : s.p.usc a < 256) (bit : (s.p.usc a).testBit r = true)
    (miss : s.u.dest a r = none) : accept s ≠ true := by
  intro ok
  have h := assembly s ok
  unfold Assembly.assemblyOK at h
  have cp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
  exact AssemblyTests.missingTarget (payBook s) s.p s.u a r use fine size bit miss cp

end GlobalControls
