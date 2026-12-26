import Growth1324.Upper.Check.Packet.Packet

open StanleyWilf Filter Topology Graph.Binding Graph.Binding.Mask
namespace GlobalCheck

variable (s : Packet) (ok : accept s = true)
include ok

theorem keys (j : ℕ) (hj : j < 128) :
    checkRange (keyOK s.d) 12 (lo j) (len j) = true := by
  have all : allShards (keyOK s.d) = true := (split_checks (graph s ok)).1
  have h : shardOK (keyOK s.d) j = true := List.all_eq_true.mp all j (List.mem_range.mpr hj)
  exact (Bool.and_eq_true_iff.mp h).2

theorem starts : seeds s.d s.p = true := by
  exact (split_checks (graph s ok)).2.1

theorem spans (j : ℕ) (hj : j < 96) :
    checkRange (blockOK s.d s.p s.strict) 12 (Graph.Binding.Mask.start j)
      (Graph.Binding.Mask.count j) = true := by
  have all := (split_checks (graph s ok)).2.2
  have h : part s.d s.p s.strict j = true := List.all_eq_true.mp all j (List.mem_range.mpr hj)
  exact (Bool.and_eq_true_iff.mp h).2

theorem assembled :
    RootBinding.Copies s.p (Assembly.decodedData (payBook s) s.u) ∧
    RootBinding.Local s.e (ExactGap.bias s.q) ExactGap.alpha s.d s.p
      (Assembly.decodedData (payBook s) s.u) := by
  exact Assembly.assembled s.e s.q (payBook s) s.d s.p s.u (book s) s.tree
    s.tiers s.rows (assembly s ok)

/-- `ExactGap.constants` supplies the bounds on α. Packet acceptance supplies the remaining proof fields. -/
def input : Walk.Input :=
  ⟨s.n, s.e, ExactGap.bias s.q, ExactGap.alpha, ExactGap.y, PayCheck.heightQ (payBook s),
    g s, s.d, s.p, Assembly.decodedData (payBook s) s.u, s.strict,
    ExactGap.constants.1, ExactGap.constants.2.1.le, tests s ok,
    PayCheck.payments s.e s.q s.d (payBook s) (payment s ok),
    (assembled s ok).1, (assembled s ok).2, keys s ok, starts s ok, spans s ok⟩

theorem finite (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), (Walk.I i : ℝ) * (1000/11999 : ℝ) ^ i) ≤
      (1000/11999 : ℝ) / ExactGap.alpha := by
  exact Assembly.finite s.e s.q (payBook s) s.d s.p s.u (book s) s.tree s.tiers s.rows
    (assembly s ok) (payment s ok) (tests s ok) (keys s ok) (starts s ok) (spans s ok) N

theorem radius : Walk.x (input s ok).α (input s ok).y = 1000/11999 := by
  change Walk.x ExactGap.alpha ExactGap.y = _
  rw [WalkClient.exact_cast, ExactGap.constants.2.2.2.2]
  norm_num

theorem room : Walk.ratio (input s ok) < 1 := by
  have a : (0 : ℝ) < (input s ok).α := Rat.cast_pos.mpr (input s ok).ha
  rw [Walk.ratio,Walk.x,mul_assoc,mul_comm ((input s ok).α : ℝ),mul_div_cancel_right₀ _ a.ne']
  change (1 - (ExactGap.alpha : ℝ)) * ExactGap.y < 1
  exact_mod_cast ExactGap.constants.2.2.2.1

theorem counts (m : ℕ) :
    (Nat.card {π : Equiv.Perm (Fin m) // Avoids π} : ℝ) * (1000/11999 : ℝ)^m ≤
      (1 - (1000/11999 : ℝ) / ExactGap.alpha)⁻¹ := by
  have h := CoverageClient.finite_bound (input s ok) (room s ok) m
  rw [radius s ok] at h
  exact h

/-- Given an accepted packet, the positive-length roots are bounded by their limit, which is at most 11999/1000. -/
theorem growth :
    ∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000 := by
  exact (Walk.target Walk.encoding (input s ok) (room s ok) (radius s ok)).1

theorem bound : StanleyWilf.Bound 12 := by
  exact Assembly.conditional s.e s.q (payBook s) s.d s.p s.u (book s) s.tree s.tiers s.rows
    (assembly s ok) (payment s ok) (tests s ok) (keys s ok) (starts s ok) (spans s ok)

end GlobalCheck
