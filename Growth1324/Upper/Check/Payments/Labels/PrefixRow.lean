import Growth1324.Upper.Check.Payments.Labels.RootAddress
import Growth1324.Upper.Check.Packet.WindowBound

open Graph Graph.Binding FreeRound PayCheck Sharded
namespace PayShard

def expected (w : Word) := (prefixes w).map fastTag
/-- Computing the prefix labels with `fastTag` gives exactly the list produced by `Graph.tag`. -/
theorem expectedEq (w : Word) : expected w = (prefixes w).map Graph.tag := by
  apply List.map_congr_left
  exact fun _ hu => tagEq (mem_prefixes.mp hu).1

theorem tagBound {w : Word} (hw : w ∈ codes) : (expected w).length ≤ 21 := by
  have len : w.length ≤ 20 := by
    have := word_bound w
    rcases codes_mem.mp hw with ⟨a,b,c⟩ | ⟨a,_,c⟩ <;> omega
  rw [expected,List.length_map,prefixes]
  exact (List.length_filter_le _ _).trans (by rw [List.length_map,List.length_range]; omega)

def pieces (n : ℕ) := (n + 4095) / 4096

theorem siteCover (n j : ℕ) : Mask.start j < n ↔ j < pieces n := by
  unfold pieces Mask.start
  omega

theorem siteWindows {n : ℕ} (p : Fin n → Bool) :
    (∀ j, j < pieces n → window p j = true) ↔ every p = true := by
  exact windows_iff _ _ (siteCover n)

variable {n : ℕ} (e : Contour.Site ≃ Fin n) (q : ExactGap.Weights)
  (d : Tables) (b : Book n)

def vector (a : ℤ) := b.out ((a.toNat - 1)/8) ((a.toNat - 1)%8)

def scalar (w : Word) :=
  decide (0 < b.h w) && (if w = [] then decide (b.h w = ExactGap.U) else
    match direct d w with
    | none => false
    | some a => decide (0 < a) &&
        (decide (b.tags w = expected w) && gaugeOK b.free (vector b a) (b.g w)))

/-- Test the supplied labels and the gap at one site. The caller `tile` supplies `expected w`. -/
def point (w : Word) (v z : Vec) (ls : List ℕ) (i : Fin n) :=
  (ls.all fun l => labelOK (dot v (b.φ i)) (b.h w) (dot (b.label l) (b.φ i))) &&
    gapOK e q b v z w i

def tile (w : Word) (j : ℕ) :=
  if w = [] then false else
    match direct d w with
    | none => false
    | some a =>
      let v := vector b a
      let z := transform b.free v (b.g w)
      decide (0 < a) && window (point e q b w v z (expected w)) j

theorem rowEq (w : Word) (v : Vec) (ht : b.tags w = expected w) :
    (∀ j, j < pieces n →
      window (point e q b w v (transform b.free v (b.g w)) (expected w)) j = true) ↔
    every (fun i => labelsOK b v w i &&
      gapOK e q b v (transform b.free v (b.g w)) w i) = true := by
  rw [siteWindows,← ht]
  rfl

/-- Keep all scalar obligations apart from the replaceable per-code site test. -/
theorem codeIff {w : Word} (hw : w ∈ codes) :
    codeOK e q d b w = true ↔
      scalar d b w = true ∧ (w ≠ [] → ∀ j, j < pieces n → tile e q d b w j = true) := by
  by_cases emp : w = []
  · simp only [codeOK,scalar,emp,ite_true,ne_eq,not_true_eq_false,false_implies,and_true]
  simp only [codeOK,scalar,tile,ite_false,directEq d hw,ne_eq,emp,
    not_false_eq_true,true_implies]
  cases Mask.readRoot d w with
  | none => simp [atRoot]
  | some a =>
    simp only [atRoot,rowOK,tagsOK,← expectedEq,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨pos,addr,ht,gauge,sites⟩
      exact ⟨⟨pos,addr,ht,gauge⟩,fun j hj => ⟨addr,(rowEq e q b w (vector b a) ht).mpr sites j hj⟩⟩
    rintro ⟨⟨pos,addr,ht,gauge⟩,sites⟩
    exact ⟨pos,addr,ht,gauge,(rowEq e q b w (vector b a) ht).mp fun j hj => (sites j hj).2⟩

end PayShard
