import Growth1324.Upper.Check.Payments.Columns.ColumnReceipts

namespace PayPack
open ExactGap FreeRound PayCheck PayShard Graph

variable {n : ℕ} {e : Contour.Site ≃ Fin n} {q : Weights} {b : Book n} {C : Columns}

theorem fieldTest {t : ℕ} {o : ℤ} {c : Cell} {f : Packed.Vec}
    (ho : Ones (t+1) n o) (hc : Tracks (t+1) n c f) (p : Fin n → Bool)
    (eq : ∀ i : Fin n, 0 ≤ f i.val ↔ p i = true) :
    test t o c = true ↔ safe t c = true ∧ ∀ i, p i = true := by
  rw [testIff ho hc]
  exact and_congr_right fun _ =>
    ⟨fun all i => (eq i).mp (all i.val i.isLt),
      fun all i hi => (eq ⟨i,hi⟩).mpr (all _)⟩

def stepCell (C : Columns) (v z : Vec) :=
  minus (mix C.wide gapOffset C.psi z) (times stepFactor (mix C.wide offset C.phiWide v))

def capCell (C : Columns) (h bf : ℤ) (z : Vec) :=
  minus (constant C.thin (h*U)) (mix C.thin offset C.phiThin (rounded z bf))

def demand (C : Columns) (v : Vec) := times U (mix C.thin offset C.phiThin v)
def labelCell (C : Columns) (h : ℤ) (due : Cell) (l : ℕ) :=
  minus (times h (C.lab l)) due

theorem stepTest (h : Certified e q b C) (v z : Vec) :
    test 479 C.wide (stepCell C v z) = true ↔ safe 479 (stepCell C v z) = true ∧
    ∀ i, stepOK (dot v (b.φ i))
      (accum e q (fun j => dot z (b.φ j)) 10 (Scan.init e i)) (dot z (b.φ i)) = true := by
  have o := onesSpec h.1.1
  have p := mixSpec o (columnSpec h.2.2.2.1) z
  have d := mixSpec o (columnSpec h.2.1) v
  refine fieldTest (t := 479) o (minusSpec p (timesSpec stepFactor d)) _ ?_
  intro i
  rw [atIndex,atIndex]
  exact stepIdentity e q b v z i

theorem capTest (h : Certified e q b C) (w : Word) (z : Vec) :
    test 151 C.thin (capCell C (b.h w) b.free.bf z) = true ↔
    safe 151 (capCell C (b.h w) b.free.bf z) = true ∧
    ∀ i, capOK (dot (rounded z b.free.bf) (b.φ i)) (b.h w) = true := by
  have o := onesSpec h.1.2
  have d := mixSpec o (columnSpec h.2.2.1) (rounded z b.free.bf)
  refine fieldTest (t := 151) o (minusSpec (constSpec o (b.h w*U)) d) _ ?_
  intro i
  rw [atIndex,sub_nonneg,capOK,decide_eq_true_eq]

theorem labelTest (h : Certified e q b C) (w : Word) (v : Vec)
    {l : ℕ} (hl : l ∈ expected w) :
    test 151 C.thin (labelCell C (b.h w) (demand C v) l) = true ↔
    safe 151 (labelCell C (b.h w) (demand C v) l) = true ∧
    ∀ i, labelOK (dot v (b.φ i)) (b.h w) (dot (b.label l) (b.φ i)) = true := by
  have o := onesSpec h.1.2
  have d := mixSpec o (columnSpec h.2.2.1) v
  refine fieldTest (t := 151) o
    (minusSpec (timesSpec (b.h w) (cached h hl)) (timesSpec U d)) _ ?_
  intro i
  rw [atIndex,sub_nonneg,labelOK,decide_eq_true_eq]

abbrev Test := ℕ → ℤ → Cell → Bool
def room (t : ℕ) (_ : ℤ) := safe t

/-- Applying room exposes just the sufficient guards. The actual test checks them inline. -/
def row (p : Test) (C : Columns) (b : Book n) (w : Word) (v z : Vec) :=
  let due := demand C v
  (p 479 C.wide (stepCell C v z) && p 151 C.thin (capCell C (b.h w) b.free.bf z)) &&
    (expected w).all fun l => p 151 C.thin (labelCell C (b.h w) due l)

theorem rowIff (h : Certified e q b C) (w : Word) (v z : Vec)
    (ht : b.tags w = expected w) :
    row test C b w v z = true ↔ row room C b w v z = true ∧
      every (fun i => labelsOK b v w i && gapOK e q b v z w i) = true := by
  simp only [row,room,Bool.and_eq_true,stepTest h,capTest h,List.all_eq_true,all_sites,
    labelsOK,ht,gapOK]
  constructor
  · rintro ⟨⟨⟨sg,st⟩,⟨cg,cap⟩⟩,tags⟩
    exact ⟨⟨⟨sg,cg⟩,fun l hl => ((labelTest h w v hl).mp (tags l hl)).1⟩,
      fun i => ⟨fun l hl => ((labelTest h w v hl).mp (tags l hl)).2 i,st i,cap i⟩⟩
  rintro ⟨⟨⟨sg,cg⟩,tags⟩,sites⟩
  exact ⟨⟨⟨sg,fun i => (sites i).2.1⟩,⟨cg,fun i => (sites i).2.2⟩⟩,
    fun l hl => (labelTest h w v hl).mpr ⟨tags l hl,fun i => (sites i).1 l hl⟩⟩

end PayPack
