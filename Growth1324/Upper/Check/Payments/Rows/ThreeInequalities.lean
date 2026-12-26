import Growth1324.Upper.Check.Payments.Rows.PackedRow

namespace PayPack
open Graph Graph.Binding FreeRound PayCheck PayShard GlobalCheck Sharded

variable {n : ℕ} {e : Contour.Site ≃ Fin n} {q : ExactGap.Weights} {b : Book n} {C : Columns}

/-- The three tests share the root lookup. The step and cap tests use the transformed vector. -/
def runCode (C : Columns) (d : Tables) (b : Book n) (w : Word) :=
  decide (0 < b.h w) && (if w = [] then decide (b.h w = ExactGap.U) else
    match direct d w with
    | none => false
    | some a =>
      let v := vector b a
      decide (0 < a) && (decide (b.tags w = expected w) &&
        (gaugeOK b.free v (b.g w) && row test C b w v (transform b.free v (b.g w)))))

/-- No arithmetic guard is needed on an empty or absent row. -/
def fitsCode (C : Columns) (d : Tables) (b : Book n) (w : Word) :=
  if w = [] then true else
    match direct d w with
    | none => true
    | some a =>
      let v := vector b a
      row room C b w v (transform b.free v (b.g w))

theorem wordIff (h : Certified e q b C) (d : Tables) {w : Word} (hw : w ∈ codes) :
    runCode C d b w = true ↔ fitsCode C d b w = true ∧ codeOK e q d b w = true := by
  by_cases emp : w = []
  · simp only [runCode,fitsCode,codeOK,emp,ite_true,true_and]
  simp only [runCode,fitsCode,codeOK,ite_eq_right emp,directEq d hw]
  cases Mask.readRoot d w with
  | none => simp [atRoot]
  | some a =>
    simp only [atRoot,rowOK,tagsOK,← expectedEq,Bool.and_eq_true,decide_eq_true_eq]
    have eq := fun ht => rowIff h w (vector b a) (transform b.free (vector b a) (b.g w)) ht
    constructor
    · rintro ⟨pos,addr,ht,gauge,ok⟩
      have pass := (eq ht).mp ok
      exact ⟨pass.1,pos,addr,ht,gauge,pass.2⟩
    rintro ⟨bound,pos,addr,ht,gauge,ok⟩
    exact ⟨pos,addr,ht,gauge,(eq ht).mpr ⟨bound,ok⟩⟩

def Checked (x : Input) (C : Columns) :=
  Certified x.data.e x.data.q (payBook x.data) C

def checkAt (C : Columns) (x : Input) (i : Fin 23714) :=
  runCode C x.data.d (payBook x.data) (PayShard.code i)

def spaceAt (C : Columns) (x : Input) (i : Fin 23714) :=
  fitsCode C x.data.d (payBook x.data) (PayShard.code i)

variable {x : Input}
/-- For checked columns, a code passes exactly when it fits the arithmetic bounds and passes the original per-code check. -/
theorem atCode (h : Checked x C) (i : Fin 23714) :
    checkAt C x i = true ↔ spaceAt C x i = true ∧ perCode x i := by
  exact wordIff h _ (PayShard.decode i).1

theorem shardIff (h : Checked x C) (i : Fin 23714) :
    checkAt C x i = true ↔ spaceAt C x i = true ∧
      scalar x.data.d (payBook x.data) (PayShard.code i) = true ∧
      (i.val ≠ 0 → Complete x (sites i) (pieces x.data.n)) := by
  rw [atCode h,perCodeIff]

/-- The window proof may be assembled from separate single-code declarations. -/
theorem replace (h : Checked x C) (base : Complete x foundation (pieces x.data.n))
    (rows : ∀ i, checkAt C x i = true) : PaymentPass x := by
  exact replaceRows x (checkAt C) (fun i ok => ((atCode h i).mp ok).2) base
    (fun j hj => ⟨(six _).mpr rows j hj⟩)

def Pass (x : Input) (C : Columns) :=
  Checked x C ∧ Complete x foundation (pieces x.data.n) ∧ ∀ i, checkAt C x i = true

/-- Exact relative to the source and arithmetic guards. -/
theorem passIff (x : Input) (C : Columns) :
    Pass x C ↔ Checked x C ∧ (∀ i, spaceAt C x i = true) ∧
      PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true := by
  rw [Pass,← paymentIff]
  apply and_congr_right
  intro h
  constructor
  · rintro ⟨base,rows⟩
    exact ⟨fun i => ((atCode h i).mp (rows i)).1,replace h base rows⟩
  rintro ⟨bound,pass⟩
  exact ⟨pass.1,fun i => (shardIff h i).mpr
    ⟨bound i,(headerIff x).mp pass.2.1 i,pass.2.2 i⟩⟩

open StanleyWilf Filter Topology

theorem join (ok : Pass x C) (seeds : Complete x starts 6)
    (contour : ContourPass x) (tiers : tierGuards x = true)
    (keys : Complete x key 128) (masks : Complete x mask 96)
    (rows : Complete x block 96) (copies : Complete x dest 96) (tags : Complete x label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  exact PayShard.fromReceipts x (replace ok.1 ok.2.1 ok.2.2) seeds contour tiers
    keys masks rows copies tags

end PayPack
