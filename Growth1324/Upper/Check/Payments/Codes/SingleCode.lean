import Growth1324.Upper.Check.Walks.SitePayments

/-! Payment of single codes from literal tables through the original test `PayShare.code`.

`run` is the unchanged `PayPack.runCode`, with its label words read from a table. `code_eq` takes it
to `PayShare.code` in any packet that agrees with the literal tables where the code reads them. It
needs one receipt for each label of the code and no evidence about the sites. `paid` adds the size
guard and the scalar payment, and it uses `Ready`, the walk check and `PaySite.pre`. -/
namespace PayOrig
open Sharded GlobalCheck PayTab PayCheck FreeRound
open PayPack hiding Columns

/-- The columns with their label words read from a table. -/
def stored (C : PayShare.Columns) (L : ℕ → PayPack.Cell) : PayPack.Columns :=
  ⟨C.wide,C.thin,C.phiWide,C.phiThin,C.psi,L⟩

section Run
variable {n m : ℕ} (C : PayShare.Columns) (L : ℕ → PayPack.Cell)

/-- The original test of one code, with stored label words. -/
def run (d : Graph.Binding.Tables) (b : Book n) (w : Graph.Word) : Bool :=
  PayPack.runCode (stored C L) d b w

/-- One label word is the combination of the thin columns at its label. -/
def receipt (b : Book n) (l : ℕ) : Bool :=
  decide (L l = mix C.thin offset C.phiThin (b.label l))

variable {C L} {b : Book n} {w : Graph.Word}

theorem row_labels (labels : ∀ l ∈ PayShard.expected w, L l = C.lab b l) (v z : Vec) :
    PayPack.row PayPack.test (stored C L) b w v z =
      PayPack.row PayPack.test (C.view b) b w v z := by
  unfold PayPack.row
  dsimp only
  refine congrArg₂ (· && ·) rfl (Bool.eq_iff_iff.mpr ?_)
  simp only [List.all_eq_true]
  refine forall₂_congr fun l hl => ?_
  rw [labelCell,labelCell,show (stored C L).lab l = (C.view b).lab l from labels l hl]
  rfl

/-- A run reads the table of words only at the labels of its own code. -/
theorem run_labels (labels : ∀ l ∈ PayShard.expected w, L l = C.lab b l)
    (d : Graph.Binding.Tables) : run C L d b w = PayPack.runCode (C.view b) d b w := by
  unfold run PayPack.runCode
  simp only [row_labels labels]

/-- The graph rank whose block a nonempty code reads. -/
def key (w : Graph.Word) : ℕ :=
  let a := Graph.parse w
  if Graph.opens w < 10 then Graph.within (Graph.shortKey a.front)
    else PayShard.markedIndex a.front (a.rest.getD [])

variable {d d' : Graph.Binding.Tables} {b' : Book m}

/-- The root lookup reads one entry of the block table. -/
theorem direct_eq (h : d.blocks (key w) = d'.blocks (key w)) :
    PayShard.direct d w = PayShard.direct d' w := by
  have fetch : Graph.Binding.fetchBlock d (key w) = Graph.Binding.fetchBlock d' (key w) := by
    unfold Graph.Binding.fetchBlock
    rw [h]
  unfold PayShard.direct
  split
  · rfl
  exact congrArg (fun o : Option ℕ => o.map fun k => Graph.Binding.jump k 0) fetch

/-- For a fixed code, columns and label words, these six agreements suffice to give equal runs. -/
theorem run_eq (root : PayShard.direct d w = PayShard.direct d' w) (price : b.h w = b'.h w)
    (gauge : b.g w = b'.g w) (tags : b.tags w = b'.tags w) (free : b.free = b'.free)
    (out : ∀ a, PayShard.direct d' w = some a → PayShard.vector b a = PayShard.vector b' a) :
    run C L d b w = run C L d' b' w := by
  unfold run PayPack.runCode
  rw [root,price,gauge,tags,free]
  cases look : PayShard.direct d' w with
  | none => rfl
  | some a =>
    dsimp only
    rw [out a look]
    unfold PayPack.row
    rw [price,free]

end Run

/-- The packet agrees with the literal tables at every entry that code `w` reads. -/
structure Reads {m : ℕ} (x : Input) (d' : Graph.Binding.Tables) (b' : Book m)
    (w : Graph.Word) : Prop where
  block : x.data.d.blocks (key w) = d'.blocks (key w)
  out : ∀ a, PayShard.direct d' w = some a →
    PayShard.vector (payBook x.data) a = PayShard.vector b' a
  price : x.data.h w = b'.h w
  gauge : x.data.freeGauge w = b'.g w
  tags : x.data.tags w = b'.tags w
  free : x.data.free = b'.free
  labels : ∀ l ∈ PayShard.expected w, x.data.label l = b'.label l

variable {m : ℕ} {x : Input} {T : TreeCache x} {C : PayShare.Columns} {L : ℕ → PayPack.Cell}
  {d' : Graph.Binding.Tables} {b' : Book m} {i : Fin 23714}

/-- The run and the original test of the packet are the same Boolean, so refusals transfer too. -/
theorem code_eq (reads : Reads x d' b' (PayShard.code i))
    (words : ∀ l ∈ PayShard.expected (PayShard.code i), receipt C L b' l = true) :
    PayShare.code x C i = run C L d' b' (PayShard.code i) := by
  have labels : ∀ l ∈ PayShard.expected (PayShard.code i), L l = C.lab (payBook x.data) l := by
    intro l hl
    have word := of_decide_eq_true (words l hl)
    rw [← reads.labels l hl] at word
    exact word
  rw [← run_eq (b := payBook x.data) (direct_eq reads.block) reads.price reads.gauge reads.tags
    reads.free reads.out,run_labels labels]
  rfl

/-- The site evidence gives every premise of the packed inequalities. -/
theorem certified (h : Ready x T) (walks : Five x (walkOK x T))
    (columns : PaySite.pre x T C = true) : Checked x (C.view (payBook x.data)) := by
  rw [← precheckIff,← PayWalk.pre_eq x (cache x T) (table x T) _ (receipts x T h)
    ((walk_iff x T).mp walks),← PayShare.pre_eq,← PaySite.pre_eq]
  exact columns

/-- The original test, its guard at the full column sizes and the scalar payment of the code. -/
theorem paid (h : Ready x T) (walks : Five x (walkOK x T)) (columns : PaySite.pre x T C = true)
    (reads : Reads x d' b' (PayShard.code i))
    (words : ∀ l ∈ PayShard.expected (PayShard.code i), receipt C L b' l = true)
    (ok : run C L d' b' (PayShard.code i) = true) :
    PayShare.code x C i = true ∧ PayShare.roomAt x C i = true ∧ PayShard.perCode x i := by
  have full : PayShare.code x C i = true := (code_eq reads words).trans ok
  exact ⟨full,(PayPack.atCode (certified h walks columns) i).mp full⟩

/-! Reading literal tables. A missing branch reads as the default. -/

def vec (t : Tab ℤ) : Vec := fun j => t.get 0 5 j.val

/-- The number of a code in the order of `PayShard.code`. -/
def place (w : Graph.Word) : ℕ := PayShard.number (Graph.labelForest w)

theorem place_code (i : Fin 23714) : place (PayShard.code i) = i.val := (PayShard.decode i).2

/-- The same tables with another price. No receipt reads a price. -/
def priced (b : Book m) (p : ℤ) : Book m := { b with h := fun _ => p }

theorem receipt_priced (b : Book m) (p : ℤ) (l : ℕ) :
    receipt C L (priced b p) l = receipt C L b l := rfl

/-- A refusal on the literal tables is a refusal of the original test in the packet. -/
theorem refused {p : ℤ} (reads : Reads x d' (priced b' p) (PayShard.code i))
    (words : ∀ l ∈ PayShard.expected (PayShard.code i), receipt C L b' l = true)
    (no : run C L d' (priced b' p) (PayShard.code i) = false) : PayShare.code x C i = false :=
  (code_eq reads fun l hl => (receipt_priced b' p l).trans (words l hl)).trans no

end PayOrig
