import Growth1324.Upper.Check.Guards.FreeTerm
import Growth1324.Upper.Prices.PriceReads

open ExactGap FreeRound RootBinding Contour Scan
open Graph.Binding Graph.Binding.Mask
namespace PayCheck

/-- Fields at scale U. The same block and label rows are decoded for
the local checker. Auxiliary copies do not enter the payment test. -/
structure Book (n : ℕ) where
  φ : Fin n → Vec
  out : ℕ → ℕ → Vec
  label : ℕ → Vec
  h : Graph.Word → ℤ
  tags : Graph.Word → List ℕ
  g : Graph.Word → ℤ
  free : MapF

variable {n : ℕ} (e : Site ≃ Fin n) (q : Weights) (d : Tables) (b : Book n)

def heightQ (w : Graph.Word) := price (b.h w)
def outputQ (c r : ℕ) (i : Fin n) := ExactGap.val (dot (b.out c r) (b.φ i))
def tagQ (l : ℕ) (i : Fin n) := ExactGap.val (dot (b.label l) (b.φ i))

def data (copies : ℕ → ℕ → Fin n → ℚ) (labels : ℕ → Fin n → ℚ) : Data n :=
  ⟨outputQ b,copies,tagQ b,labels⟩

def legalB (u : Graph.Word) : Bool :=
  decide (Graph.need u = 0 ∧ (u = [] ∨ u.getLast? = some false) ∧ Graph.opens u < 10)

def prefixes (w : Graph.Word) :=
  ((List.range (w.length+1)).map fun k ↦ w.take k).filter legalB

def tagsOK (w : Graph.Word) (ls : List ℕ) :=
  decide (ls = (prefixes w).map Graph.tag)

def every (p : Fin n → Bool) := (List.finRange n).all p

def labelOK (x h r : ℤ) := decide (U*x ≤ h*r)
def bangOK (r : ℤ) := decide (U^2 ≤ r)
def capOK (t h : ℤ) := decide (t ≤ h*U)

def base (i : Fin n) :=
  basisOK (b.φ i) b.free.bf && bangOK (dot (b.label 1) (b.φ i))

def labelsOK (v : Vec) (w : Graph.Word) (i : Fin n) :=
  (b.tags w).all fun l ↦ labelOK (dot v (b.φ i)) (b.h w) (dot (b.label l) (b.φ i))

def gapOK (v z : Vec) (w : Graph.Word) (i : Fin n) :=
  let f := fun j ↦ dot z (b.φ j)
  stepOK (dot v (b.φ i)) (accum e q f 10 (init e i)) (f i) &&
    capOK (dot (rounded z b.free.bf) (b.φ i)) (b.h w)

def rowOK (v : Vec) (w : Graph.Word) :=
  let z := transform b.free v (b.g w)
  tagsOK w (b.tags w) && (gaugeOK b.free v (b.g w) &&
    every (fun i ↦ labelsOK b v w i && gapOK e q b v z w i))

/-- Missing and nonpositive addresses fail for every nonempty word. -/
def atRoot (w : Graph.Word) : Option ℤ → Bool
  | none => false
  | some a => decide (0 < a) &&
      rowOK e q b (b.out ((a.toNat - 1)/8) ((a.toNat - 1)%8)) w

def codeOK (w : Graph.Word) :=
  decide (0 < b.h w) && (if w = [] then decide (b.h w = U)
    else atRoot e q b w (readRoot d w))

def check := every (base b) && Graph.codes.all (codeOK e q d b)

theorem mem_prefixes {u w : Graph.Word} :
    u ∈ prefixes w ↔ Graph.Legal u ∧ u <+: w := by
  rw [prefixes,List.mem_filter,legalB,decide_eq_true_eq]
  constructor
  · rintro ⟨m,hu⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    exact ⟨hu,List.take_prefix _ _⟩
  rintro ⟨hu,hp⟩
  exact ⟨List.mem_map.mpr ⟨u.length,List.mem_range.mpr (Nat.lt_succ_of_le hp.length_le),
    (List.prefix_iff_eq_take.mp hp).symm⟩,hu⟩

theorem tags_exact {w : Graph.Word} {ls : List ℕ} (t : tagsOK w ls = true) (l : ℕ) :
    l ∈ ls ↔ ∃ u, Graph.Legal u ∧ u <+: w ∧ Graph.tag u = l := by
  unfold tagsOK at t
  rw [of_decide_eq_true t,List.mem_map]
  simp only [mem_prefixes,and_assoc]

theorem all_sites {p : Fin n → Bool} :
    every p = true ↔ ∀ i, p i = true := by
  exact ⟨fun h i ↦ List.all_eq_true.mp h i (List.mem_finRange i),
    fun h ↦ List.all_eq_true.mpr fun i _ ↦ h i⟩

theorem all_codes (h : check e q d b = true) {w : Graph.Word} (hw : w ∈ Graph.codes) :
    codeOK e q d b w = true := by
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 w hw

theorem actual_site (h : check e q d b = true) (s : Site) :
    base b (e s) = true := by
  exact all_sites.mp (Bool.and_eq_true_iff.mp h).1 (e s)

theorem checked_root (h : check e q d b = true) {w : Graph.Word} (hw : w ∈ Graph.codes)
    (ne : w ≠ []) :
    ∃ v, rowOK e q b v w = true ∧
      entry d (outputQ b) (bits w) = fun i ↦ ExactGap.val (dot v (b.φ i)) := by
  have hc := (Bool.and_eq_true_iff.mp (all_codes e q d b h hw)).2
  rw [ite_eq_right ne] at hc
  cases hr : readRoot d w with
  | none =>
    rw [hr] at hc
    contradiction
  | some a =>
    rw [hr,atRoot,Bool.and_eq_true,decide_eq_true_eq] at hc
    refine ⟨_,hc.2,?_⟩
    funext i
    rw [entry,undo,hr,lookup,ite_eq_right hc.1.ne',ite_eq_left hc.1]
    rfl

end PayCheck
