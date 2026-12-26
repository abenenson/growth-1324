import Growth1324.Upper.Check.Keys.Production.Starts.OneWindow

/-! One window of the field `seed` of `PacketJoin.Checks`, from the source words alone. The graph
and the plan are views of one store, so no packet and no link is a premise. -/
namespace PriceKey
open Graph Graph.Binding Graph.Binding.KeyPack Word22

theorem sweep_seed (d : Tables) (p : Mask.Plan) {f : Nat → Bool} {j : Nat} (hj : j < 6)
    (sound : ∀ i : Fin 23714, i.val ≠ 0 → f i.val = true →
      PayShard.seedAt d p (PayShard.code i) = true) (h : sweep f j = true) :
    Sharded.window (fun i => PayShard.seedAt d p (PayShard.code i)) j = true := by
  refine (Sharded.window_iff _).mpr ⟨by unfold Mask.start; omega,fun i hi => ?_⟩
  have lt := i.isLt
  have t := (checkRange_iff.mp h).2 i.val (by omega) (by omega)
  simp only [strict_eq,Bool.or_eq_true,Nat.beq_eq] at t
  by_cases z : i.val = 0
  · have e : PayShard.code i = [] := (PayShard.emptyIndex i).mpr z
    rw [e]
    exact Mask.need_finish.mpr ⟨by decide,fun h => absurd h Bool.false_ne_true⟩
  · exact sound i z (t.resolve_left z)

/-- The row masks enter through `Copied`, which the accepted key pieces supply. -/
theorem light_seed {J K : Joint} (s : Sub J K) (cp : Copied K) (lab : Nat → Bool) {j : Nat}
    (hj : j < 6) (h : light J j = true) :
    Sharded.window (fun i => PayShard.seedAt (tables K.store) (K.plan lab) (PayShard.code i)) j
      = true :=
  sweep_seed _ _ hj (fun _ ne => light_sound s cp ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    (linked_plan K lab) ne) h

end PriceKey
