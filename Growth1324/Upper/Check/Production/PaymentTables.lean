import Growth1324.Upper.Check.Production.Premises.FeatureEvidence
import Growth1324.Upper.Check.Payments.Codes.SingleCode

/-! The seven tables that the payment of a code reads: blocks, output rows, prices, gauge, tags, the
free map and labels.

There is one set. `sourceWith B R` reads it for the packet and `book B R` for the run of the original
test `PayShare.code`, so `PayOrig.Reads` is a lookup for every code, every bank and every row side.
Output rows and labels are those of the row side `R`, which is the same argument in both. No gauge
state check and no comparison of columns occurs here. -/
namespace Base
open Intake PayTab PayOrig

variable (B : Bank) (R : RowSide shape)

/-- The common tables as the run reads them. -/
def book : PayCheck.Book 16796 :=
  ⟨fun i j => B.phi i.val j.val,R.out,R.label,fun w => B.price.get 1 15 (codeNo w),
    fun w => B.tags.get [] 15 (codeNo w),fun w => B.freeGauge.get 0 15 (codeNo w),B.free⟩

/-- Output rows only. Comparing the two books as a whole would unfold the features. -/
theorem vector_book (a : ℤ) :
    PayShard.vector (GlobalCheck.payBook (input B R).data) a = PayShard.vector (book B R) a := by
  have o : (GlobalCheck.payBook (input B R).data).out = R.out := rfl
  unfold PayShard.vector
  rw [o]
  rfl

/-- **The packet agrees with its own tables at every word.** Each part is one lookup. -/
theorem reads (w : Graph.Word) : Reads (input B R) B.graph (book B R) w :=
  ⟨rfl,fun a _ => vector_book B R a,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

/-- Price, tags and gauge of code `i` are entry `i` of their tables. -/
theorem book_code (i : Fin 23714) :
    (book B R).h (PayShard.code i) = B.price.get 1 15 i.val ∧
    (book B R).tags (PayShard.code i) = B.tags.get [] 15 i.val ∧
    (book B R).g (PayShard.code i) = B.freeGauge.get 0 15 i.val :=
  ⟨price_code B R i,tags_code B R i,gauge_code B R i⟩

/-- For a module that holds only the entries of its own codes: seven lookups by number. -/
theorem reads_part {m : ℕ} {d : Graph.Binding.Tables} {b : PayCheck.Book m} (i : Fin 23714)
    (block : B.graph.blocks (key (PayShard.code i)) = d.blocks (key (PayShard.code i)))
    (out : ∀ a, PayShard.direct d (PayShard.code i) = some a →
      PayShard.vector (book B R) a = PayShard.vector b a)
    (price : B.price.get 1 15 i.val = b.h (PayShard.code i))
    (gauge : B.freeGauge.get 0 15 i.val = b.g (PayShard.code i))
    (tags : B.tags.get [] 15 i.val = b.tags (PayShard.code i))
    (free : B.free = b.free)
    (labels : ∀ l ∈ PayShard.expected (PayShard.code i), R.label l = b.label l) :
    Reads (input B R) d b (PayShard.code i) :=
  ⟨block,fun a h => (vector_book B R a).trans (out a h),(price_code B R i).trans price,(gauge_code B R i).trans gauge,
    (tags_code B R i).trans tags,free,labels⟩

variable {L : ℕ → PayPack.Cell}

/-- With the label receipts of the code, the original test is the run on the common tables. The two
are equal Booleans, so a refusal of the run refuses the packet. -/
theorem code_run (i : Fin 23714)
    (words : ∀ l ∈ PayShard.expected (PayShard.code i),
      receipt B.columns L (book B R) l = true) :
    PayShare.code (input B R) B.columns i =
      run B.columns L B.graph (book B R) (PayShard.code i) :=
  code_eq (reads B R _) words

/-- The payment part of `Goal`, from premises that do not mention `Reads`. -/
theorem paid_runs (walks : Five (input B R) (walkOK (input B R) (cache B R)))
    (columns : PaySite.pre (input B R) (cache B R) B.columns = true)
    (base : Sharded.Complete (input B R) PayShard.foundation 5)
    (words : ∀ i, ∀ l ∈ PayShard.expected (PayShard.code i),
      receipt B.columns L (book B R) l = true)
    (runs : ∀ i, run B.columns L B.graph (book B R) (PayShard.code i) = true) :
    PaySite.Paid (input B R) (cache B R) B.columns :=
  ⟨walks,columns,base,fun i => (code_run B R i (words i)).trans (runs i)⟩

/-! ### Presence

An absent entry reads as the default, and the default price 1 is positive. -/

/-- Entry `i` of a table of height `h` is a leaf. -/
def here {α : Type} : Tab α → ℕ → ℕ → Bool
  | .leaf _, 0, i => i == 0
  | .node l r, h+1, i => if i < 2^h then here l h i else here r h (i-2^h)
  | _, _, _ => false

theorem get_here {α : Type} (d e : α) (t : Tab α) (h i : ℕ) :
    t.get d h i = if here t h i = true then t.get e h i else d := by
  induction t generalizing h i with
  | leaf a =>
    cases h with
    | zero => by_cases z : i = 0 <;> simp [Tab.get,here,z]
    | succ h => rfl
  | node l r hl hr =>
    cases h with
    | zero => rfl
    | succ h =>
      by_cases s : i < 2^h
      · simp only [Tab.get,here,ite_eq_left s]
        exact hl h i
      · simp only [Tab.get,here,ite_eq_right s]
        exact hr h (i-2^h)

/-- The price, the tags and the gauge of code `i` are stored. -/
def Bank.entry (i : ℕ) : Bool :=
  here B.price 15 i && (here B.tags 15 i && here B.freeGauge 15 i)

/-- With its entry stored, no default reaches the three reads of a code. -/
theorem entry_reads (i : Fin 23714) (yes : B.entry i.val = true) (p g : ℤ) (t : List ℕ) :
    (sourceWith B R).h (PayShard.code i) = B.price.get p 15 i.val ∧
    (sourceWith B R).tags (PayShard.code i) = B.tags.get t 15 i.val ∧
    (sourceWith B R).freeGauge (PayShard.code i) = B.freeGauge.get g 15 i.val := by
  simp only [Bank.entry,Bool.and_eq_true] at yes
  exact ⟨(price_code B R i).trans ((get_here 1 p _ _ _).trans (ite_eq_left yes.1)),
    (tags_code B R i).trans ((get_here [] t _ _ _).trans (ite_eq_left yes.2.1)),
    (gauge_code B R i).trans ((get_here 0 g _ _ _).trans (ite_eq_left yes.2.2))⟩

/-- **A missing price reads as 1.** Only the test of presence sees it. -/
theorem price_lost (i : Fin 23714) (no : here B.price 15 i.val = false) :
    (sourceWith B R).h (PayShard.code i) = 1 ∧ B.entry i.val = false :=
  ⟨(price_code B R i).trans ((get_here 1 1 _ _ _).trans
    (by simp only [no,Bool.false_eq_true,ite_false])),by simp only [Bank.entry,no,Bool.false_and]⟩

/-! ### A second copy that differs -/

theorem price_refused (i : Fin 23714) (p : ℤ) (ne : B.price.get 1 15 i.val ≠ p) :
    ¬ Reads (input B R) B.graph (priced (book B R) p) (PayShard.code i) :=
  fun h => ne ((price_code B R i).symm.trans h.price)

theorem label_refused {m : ℕ} {d : Graph.Binding.Tables} {b : PayCheck.Book m} {w : Graph.Word}
    {l : ℕ} (hl : l ∈ PayShard.expected w) (ne : R.label l ≠ b.label l) :
    ¬ Reads (input B R) d b w :=
  fun h => ne (h.labels l hl)

theorem block_refused {m : ℕ} {d : Graph.Binding.Tables} {b : PayCheck.Book m} {w : Graph.Word}
    (ne : B.graph.blocks (key w) ≠ d.blocks (key w)) : ¬ Reads (input B R) d b w :=
  fun h => ne h.block

end Base
