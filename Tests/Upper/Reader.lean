import Growth1324.Upper.Survival.RootStep
import Tests.Support.Upper.ListedSlots
import Growth1324.Upper.Reader.SuffixCode

open StanleyWilf Placement Partition Payment Floor Scan ScanHistory Signed.Gap.RealGap
open ReturnLaw Bounds RootCut RootStep
open Contour (Site Word)
open Signed (Reserve)
noncomputable section
namespace ContinuationTests

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) {α : ℚ} (ha : 0 < α) (hb : α ≤ 1)

theorem scheduleClient (f : Forest) (gs : Gaps) (h : gs.length = (f.word 0).length) :
    ∃! xs, Commitment.Arranged f xs (schedule gs (f.word 0)) :=
  recoverGaps (Partition.complete f h)

theorem splitClient (c d : Forest) (a : Run (.node c d)) :
    ∃! p : List ℕ × Run c × Run d, events p.1 ++ p.2.1.val ++ .back :: p.2.2.val = a.val := by
  let E := Partition.split c d
  refine ⟨E.symm a,congrArg Subtype.val (E.apply_symm_apply a),?_⟩
  intro p h
  exact E.injective ((Subtype.ext h).trans (E.apply_symm_apply a).symm)

include ha hb

theorem sumClient (f : Forest) (i : Fin n) (r : R) (rs : Stack) :
    (∑' a : Run f, (Bridge.execute e b α a.val (r::rs) i : ℝ)) = survive e b α f r i :=
  (stackMass e b ha hb f r rs i).tsum_eq

theorem signedClient (f : Forest) (K : Reward n) (s : Stack) (i : Fin n) :
    Summable (fun a : Run f ↦ |pay e b α a.val K s i|) ∧
    HasSum (fun k : ℕ ↦ ∑' a : (fun a : Run f ↦ a.val.length) ⁻¹' {k},
      pay e b α a.val.val K s i) (Nested.total e b α f K s i) :=
  ⟨(Nested.absoluteSum e b ha hb f K s i).summable,Nested.regroup e b ha hb f K s i _⟩

theorem earlyClient (f : Forest) (d : History) (K : Reward n) (x y : R) (ys rs : Stack)
    (i : Fin n) :
    HasSum (fun a : Run f ↦ pay e b α ((a.val ++ backs (y::ys)) ++ d) K (x::y::(ys ++ rs)) i)
      (Nested.total e b α f (pay e b α [.back] (pay e b α d K)) (x::restore ys y::rs) i) := by
  refine (earlySum e b ha hb f (pay e b α d K) x y ys rs i).congr_fun ?_
  intro a
  rw [Payment.bind]

theorem rootClient (v H : Word → ℝ) (D X : Word → Fin n → ℝ)
    (hv : ∀ f, 0 ≤ v (key f)) (hp : ∀ f, 0 < H (key f))
    (hs : ShortPrice v H) (hl : LongPrice v H)
    (bs : ShortBlock e b D α) (bl : LongBlock e b D X α)
    (pp : PrefixPay H D X) (fp : FreePay H e b D α)
    (f : Forest) (i : Fin n) :
    (∑' x : Inputs f, (probability e b α (SourceOrder.run x.val) i : ℝ)) ≤ price v f.mirror :=
  (sources e b ha hb f i 7 (Or.inr rfl)).2.trans (outer v e b ha hb hv
    (fun g ↦ (simultaneous v H e b ha hb D X hv hp hs hl bs bl pp fp g).2) f.mirror (7,i))

omit ha hb in
theorem concrete (bias : Bias) {a : ℚ} (lo : 0 < a) (hi : a ≤ 1) (f : Forest)
    (i : Fin Bridge.count) :
    Summable (fun x : Inputs f ↦ (probability Bridge.numbering bias a (SourceOrder.run x.val) i : ℝ)) ∧
    (∑' x : Inputs f, (probability Bridge.numbering bias a (SourceOrder.run x.val) i : ℝ)) ≤
      survive Bridge.numbering bias a f.mirror 0 i :=
  (sources Bridge.numbering bias lo hi f i 0 (Or.inl rfl))

/-- Strict reversal for terminal −1 when `0 < α < 1`. The first bare close
followed by a stop has positive probability at every initial boundary. -/
theorem negative (lt : α < 1) (i : Fin n) :
    value α (G e b) (fun _ ↦ -1) i < value α (B e b) (fun _ ↦ -1) (0,i) := by
  refine hasSum_lt (i := [0]) ?_ ?_ (freeSum e b ha hb _ i) (reserveSum e b ha hb _ 0 i)
  · intro w
    have p : (0 : ℝ) ≤ probability e b α (events w) i :=
      Rat.cast_nonneg.mpr (Invariant.positive e b ha.le hb _ _)
    apply mul_le_mul_of_nonneg_left _ p
    change (-1 : ℝ) ≤ (finalFloor w 0).elim 0 (fun _ ↦ -1)
    cases finalFloor w 0 <;> simp
  have p : (0 : ℝ) < probability e b α (events [0]) i := by
    apply Rat.cast_pos.mpr
    simp only [events,List.map_cons,List.map_nil,List.singleton_append,probability,
      weight,Finset.range_zero,Finset.prod_empty,Function.iterate_zero_apply,one_mul,mul_one]
    exact mul_pos (mul_pos (sub_pos.mpr lt) (sub_pos.mpr (b.hi _))) ha
  rw [show finalFloor [0] 0 = none from rfl]
  simp [p]

omit ha hb in
theorem signedTerminal (i : Fin n) :
    pay e b 1 [.stop,.back] (ReturnLaw.boundary (fun _ ↦ -1)) [0] i = -1 := by
  simp [pay,probability,move,ReturnLaw.boundary]

omit ha hb in
theorem sensitive (i : Fin n) :
    pay e b 1 [.stop,.back] (lift (fun j ↦ (j.1.val : ℝ))) [3] i ≠
    pay e b 1 [.stop] (lift (fun j ↦ (j.1.val : ℝ))) [3] i := by
  change (probability e b 1 [.stop,.back] i : ℝ) * (3 : ℕ) ≠
    (probability e b 1 [.stop] i : ℝ) * (0 : ℕ)
  norm_num [probability]

omit ha hb in
theorem readsOlder (i : Fin n) :
    pay e b 1 [] (fun s _ ↦ (s.length : ℝ)) [0,5] i ≠
    pay e b 1 [] (fun s _ ↦ (s.length : ℝ)) [0] i := by
  norm_num [pay,probability,move]

omit ha hb

def leaf := Forest.node .nil .nil
def chain := Forest.node leaf .nil
def twins := Forest.node .nil leaf

theorem emptyGaps : schedule [[],[]] (chain.word 0) = [.stop,.stop,.back,.back] := rfl
theorem emptySiblings : schedule [[],[]] (twins.word 0) = [.stop,.back,.stop,.back] := rfl

theorem noTrailing : ¬ Commitment.Arranged leaf [[],[0]] [.stop,.back] := by
  intro h
  have k := width h 0
  contradiction

theorem noSkipped : ¬ Commitment.Arranged chain [[]] [.stop,.back] := by
  intro h
  have k := width h 0
  contradiction

theorem wrongReturn : ¬ Commitment.Arranged twins [[],[]] [.stop,.stop,.back,.back] := by
  intro h
  have k := Partition.actual h
  cases k

theorem noOutput : ¬ ∃ gs, Commitment.Arranged .nil gs [.emit 0] := by
  rintro ⟨_,h⟩
  cases h

theorem differentCuts : schedule [[],[1]] (chain.word 0) ≠ schedule [[1],[]] (chain.word 0) := by
  intro h
  cases h

theorem frozenChild : move (schedule [[],[0]] (chain.word 0)) [7] = none := rfl
theorem survivingSibling : move (schedule [[],[0]] (twins.word 0)) [7] = some [7] := rfl
theorem premature : move [.emit 0,.back] [0,3] = none ∧ move [.back,.emit 0] [0,3] = some [2] :=
  ⟨rfl,rfl⟩
theorem extraReturn : move [.back,.back] [1,4] = none := rfl
theorem cappedReturn : move (backs [3,1]) [5,3,1,2] = some [7,2] := rfl
theorem nestedSaving : move (schedule [[],[2]] (chain.word 0)) [1,6] = some [2,6] := rfl
theorem addedBranch : move (events [0]) [0] = none ∧ move (events [0]) [7] = some [0,7] :=
  ⟨rfl,rfl⟩

def line : ℕ → Forest
  | 0 => .nil
  | k+1 => .node (line k) .nil

theorem unseen : key (line 10) = key (line 11) ∧ vertices (line 10) ≠ vertices (line 11) :=
  ⟨rfl,by decide⟩

theorem noKnownChild : key ((line 9).join (line 2)) = (line 9).path ++ [true] := rfl

end ContinuationTests
