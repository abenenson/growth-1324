import Growth1324.Upper.Check.Walks.BranchPayments
import Tests.Support.Upper.PrefixCount

namespace PayConsumers
open Sharded GlobalCheck PayTab PayShard

/-- Label arguments for a successful code check, also for a separate room proof on that row. -/
def demands (i : Fin 23714) := if i.val = 0 then [] else expected (code i)

theorem empty : demands 0 = [] := rfl

theorem nonempty (i : Fin 23714) (hi : i.val ≠ 0) :
    demands i = expected (code i) ∧ (demands i).Nodup ∧
    (demands i).length = min 9 (Graph.opens (code i)) + 1 ∧ 1 ∈ demands i := by
  rw [demands,ite_eq_right hi]
  refine ⟨rfl,(distinct _).2,exactTags (decode i).1,?_⟩
  rw [expectedEq]
  exact List.mem_map.mpr ⟨[],PayCheck.mem_prefixes.mpr
    ⟨⟨rfl,.inl rfl,by decide⟩,code i,rfl⟩,rfl⟩

theorem consumer_iff (i : Fin 23714) (l : ℕ) :
    l ∈ demands i ↔ i.val ≠ 0 ∧
      ∃ u, Graph.Legal u ∧ u <+: code i ∧ Graph.tag u = l := by
  by_cases z : i.val = 0
  · simp [demands,z]
  rw [(nonempty i z).1,expectedEq,List.mem_map]
  simp only [PayCheck.mem_prefixes,and_assoc]
  exact (and_iff_right z).symm

theorem reads (x : Input) (C : PayShare.Columns) (i : Fin 23714)
    (ok : PayShare.code x C i = true) (hi : i.val ≠ 0) :
    ∃ a, direct x.data.d (code i) = some a ∧
      ∀ l ∈ demands i, PayPack.test 151 C.thin
        (PayPack.labelCell (C.view (payBook x.data)) (x.data.h (code i))
          (PayPack.demand (C.view (payBook x.data)) (vector (payBook x.data) a)) l) = true := by
  have ne := mt (emptyIndex i).mp hi
  unfold PayShare.code PayPack.checkAt PayPack.runCode at ok
  rw [ite_eq_right ne] at ok
  cases e : direct x.data.d (code i) with
  | none => simp [e] at ok
  | some a =>
    rw [(nonempty i hi).1]
    simp only [e,Bool.and_eq_true,PayPack.row,List.all_eq_true] at ok
    exact ⟨a,rfl,ok.2.2.2.2.2⟩

open Graph.Binding

theorem quarters (p : ℕ → Bool) (f a n : ℕ) :
    checkRange p (f+2) a n =
      ((checkRange p f a (n/2/2) && checkRange p f (a+n/2/2) (n/2-n/2/2)) &&
       (checkRange p f (a+n/2) ((n-n/2)/2) &&
        checkRange p f (a+n/2+(n-n/2)/2) ((n-n/2)-(n-n/2)/2))) := rfl

theorem wrong_second : (5/2 - 5/2/2 : ℕ) ≠ (5-5/4)/2 := by decide

theorem field_scale (v : FreeRound.Vec) (j : Fin 26) :
    Coefficient.unpack v j = (v j : ℚ) / ((2^40 : ℤ) : ℚ) := rfl

theorem step_scale : ExactGap.alpha = (424128020 : ℚ) / ((2^30 : ℤ) : ℚ) := by
  rw [ExactGap.alpha,ExactGap.A,ExactGap.Q]
  norm_num

end PayConsumers
