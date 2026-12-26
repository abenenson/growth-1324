import Growth1324.Upper.Check.Packet.PacketBound

open GlobalCheck StanleyWilf Filter Topology Graph.Binding Graph.Binding.Mask
namespace GlobalClient

variable (s : Packet) (ok : accept s = true)
include ok

theorem checked :
    ContourBinding.pricesOK (book s) = true ∧
    Charge.Tests (ExactGap.bias s.q) (PayCheck.heightQ (payBook s))
      (ContourBinding.g (book s) s.tree) ExactGap.y ∧
    RootBinding.Payments s.e (ExactGap.bias s.q) Folded.Error.alpha s.d
      (PayCheck.outputQ (payBook s)) (PayCheck.tagQ (payBook s))
      (PayCheck.heightQ (payBook s)) := by
  refine ⟨pricesOK s ok,tests s ok,?_⟩
  rw [← Assembly.sameAlpha]
  exact PayCheck.payments s.e s.q s.d (payBook s) (payment s ok)

theorem windows :
    (∀ j, j < 128 → checkRange (keyOK s.d) 12 (lo j) (len j) = true) ∧
    seeds s.d s.p = true ∧
    (∀ j, j < 96 → checkRange (blockOK s.d s.p s.strict) 12
      (Graph.Binding.Mask.start j) (Graph.Binding.Mask.count j) = true) := by
  exact ⟨keys s ok,starts s ok,spans s ok⟩

theorem everyBlock (c : Fin 392348) :
    0 < s.p.use c.val ∧ Assembly.blockGuard (payBook s) (s.tiers (s.p.coarse c.val))
      (s.rows c) s.d s.p s.u c.val = true := by
  have h := blocks_iff.mp (split_checks (graph s ok)).2.2 c.val c.isLt
  have pos := (block_specification h).2.1
  have a := assembly s ok
  unfold Assembly.assemblyOK at a
  have all := (Bool.and_eq_true_iff.mp a).2
  unfold Assembly.allBlocks at all
  exact ⟨pos,of_decide_eq_true (PayCheck.all_sites.mp all c) pos.ne'⟩

theorem supplied (i : Contour.State) {x p : Folded.Order.Literal}
    (row : (i,x,p) ∈ Folded.Order.passed s.tree) :
    x.q = (s.q i).val ∧ x.g = s.gauge i ∧
    (x.hs : ℤ) = s.h (ContourBinding.current i.val) ∧
    (p.hs : ℤ) = s.h (ContourBinding.current (Contour.O i.val)) ∧
    x.ho.map Int.ofNat = (Charge.expire i.val).map (fun w => s.h (RootBinding.bits w)) := by
  obtain ⟨q,g,_,here,_,nextPrice,due,_,_⟩ := ContourBinding.reads (contour s ok) row
  refine ⟨q,g,?_,?_,?_⟩
  · rw [here]
    exact (exactPrice s ok (ContourBinding.current_member i)).1
  · rw [nextPrice]
    exact (exactPrice s ok (ContourBinding.current_member (Contour.advance i))).1
  rw [due]
  cases e : Charge.expire i.val with
  | none => rfl
  | some w =>
    have k : ContourBinding.oldest i.val = some (RootBinding.bits w) := by
      rw [ContourBinding.oldest_eq,e,Option.map_some]
    exact congrArg some (exactPrice s ok (ContourBinding.oldest_member i k).1).1

theorem feature (a : Contour.Site) {x p : Folded.Order.Literal}
    (row : (Contour.enter a,x,p) ∈ Folded.Order.passed s.tree) :
    x.here = some (s.features a) ∧ (s.features a).length = 26 ∧
      ∀ v ∈ s.features a, v ≤ 2^43 := by
  obtain ⟨h,f,_⟩ := ContourBinding.accepted (contour s ok)
  have hx := ((Folded.Order.passed_iff h _ _ _).mp row).1
  rw [hx,Folded.Order.here_eq]
  exact ⟨rfl,Folded.Order.rows h f a⟩
/-- Packet acceptance gives `Bound 12` and bounds all positive-length roots by their limit, at most 11999/1000. -/
theorem endpoint :
    StanleyWilf.Bound 12 ∧
    (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  exact ⟨bound s ok,growth s ok⟩

theorem allRoots (m : ℕ) (hm : 0 < m) :
    (Nat.card {π : Equiv.Perm (Fin m) // Avoids π} : ℝ) ^ (1 / (m : ℝ)) ≤ 11999/1000 := by
  obtain ⟨_,_,all,h⟩ := growth s ok
  exact (all m hm).trans h

end GlobalClient
