import Growth1324.Upper.Check.Keys.Production.Store.ComputedRows
import Growth1324.Upper.Check.Keys.Production.Scans.ClosingPremises

/-! The field `keys` over any joined store, from the scans of the 128 pieces of `J7.pieces`. No file
of the packet join is imported. -/
namespace PriceKey
open Graph.Binding Graph.Binding.KeyPack

variable {K : Joint} {lab : Nat → Bool}

/-- What a run over all 128 pieces supplies. -/
def ScansOf (K : Joint) (lab : Nat → Bool) : Prop := ∀ y, y ∈ J7.pieces →
  joinScan K lab y.start y.plan = some y.own

/-- `meets` turns the scans into the joined law of every rank. The owner total, the spare rows and
the mask half are not used. -/
theorem law_store (s : ScansOf K lab) : ∀ i, i < 520198 → JoinAt K lab i :=
  fun i hi => (chainJ_sound meets (Nat.le_refl _) s).2.1 i (Nat.zero_le _) hi

theorem small_store (s : ScansOf K lab) : Small K.store ∧ Copied K :=
  have j := joined_all (law_store s)
  ⟨j.1,j.2.1⟩

/-- All 128 shards of the key check. -/
theorem keys_store (s : ScansOf K lab) :
    ∀ j, j < 128 → shardOK (keyOK (tables K.store)) j = true :=
  fun j hj => List.all_eq_true.mp (joined_all (law_store s)).2.2 j (List.mem_range.mpr hj)

end PriceKey
