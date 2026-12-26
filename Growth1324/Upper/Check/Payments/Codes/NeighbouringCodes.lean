import Growth1324.Upper.Check.Payments.Codes.FastTestSound

/-! Neighbouring codes with computed label words.

A chunk combines the thin columns once for each of its labels, before its first code, and keeps the
numerals in a search tree. No label word is stored in a file. Each code first proves that all its
labels are in the tree, so a missing label is a refusal. `chunk_run` gives the unchanged test with
the words `C.lab b`, which is how `Checks` states it. -/
namespace PayFold
open FreeRound PayPack PayCheck
open P9Leaf (force force_eq each)

/-- The labels of a chunk in search order. -/
inductive Keys where
  | nil : Keys
  | node : Keys → ℕ → Keys → Keys

/-- The same tree with the word and the size of each label. -/
inductive Words where
  | nil : Words
  | node : Words → ℕ → ℤ → ℤ → Words → Words

noncomputable section

def has (t : Words) (l : ℕ) : Bool :=
  Words.rec (motive := fun _ => Bool) false
    (fun _ k _ _ _ left right => cond (Nat.beq l k) true (cond (Nat.blt l k) left right)) t

def look (t : Words) (l : ℕ) : Cell :=
  Words.rec (motive := fun _ => Cell) (Int.ofNat 0,Int.ofNat 0)
    (fun _ k word size _ left right =>
      cond (Nat.beq l k) (word,size) (cond (Nat.blt l k) left right)) t

/-- Computes the word of every key, from left to right, and hands the finished tree on. -/
def wordsK (cell : ℕ → (ℤ → ℤ → Bool) → Bool) (t : Keys) : (Words → Bool) → Bool :=
  Keys.rec (motive := fun _ => (Words → Bool) → Bool) (fun K => K .nil)
    (fun _ k _ left right K => left fun l => cell k fun word size => right fun r =>
      K (.node l k word size r)) t

variable {n : ℕ}

/-- One label word: the thin columns combined at the label. -/
def labelK (M : Lists) (C : PayShare.Columns) (b : Book n) (l : ℕ) (K : ℤ → ℤ → Bool) : Bool :=
  listK (b.label l) fin26 fun u => cellK C.thin (Int.ofNat (Nat.pow 2 42)) u M.thin K

/-- One code of a chunk: its labels are present, and it passes the new form. -/
def codeOn (M : Lists) (C : PayShare.Columns) (d : Graph.Binding.Tables) (b : Book n) (t : Words)
    (i : ℕ) : Bool :=
  if h : i < 23714 then
    and (allK (has t) (b.tags (PayShard.code ⟨i,h⟩)))
      (fast M C (look t) d b (PayShard.code ⟨i,h⟩))
  else true

/-- The codes from `a` to `a + k - 1`. -/
def chunk (M : Lists) (C : PayShare.Columns) (d : Graph.Binding.Tables) (b : Book n) (keys : Keys)
    (a k : ℕ) : Bool :=
  wordsK (labelK M C b) keys fun t =>
    each (fun j => force (Nat.add a j) fun i => codeOn M C d b t i) k

end

/-! ### Soundness -/

variable {n : ℕ} {M : Lists} {C : PayShare.Columns} {d : Graph.Binding.Tables} {b : Book n}

theorem labelK_eq (A : Agrees M C b.free) (l : ℕ) (K : ℤ → ℤ → Bool) :
    labelK M C b l K = K (C.lab b l).1 (C.lab b l).2 := by
  unfold labelK
  rw [listK_eq,fin26_eq,A.thin,cellK_eq,bias_eq]
  rfl

/-- What the tree holds is the combination of its label. -/
def Holds (C : PayShare.Columns) (b : Book n) (t : Words) :=
  ∀ l, has t l = true → look t l = C.lab b l

theorem words_sound (A : Agrees M C b.free) {keys : Keys} {K : Words → Bool}
    (ok : wordsK (labelK M C b) keys K = true) : ∃ t, Holds C b t ∧ K t = true := by
  induction keys generalizing K with
  | nil => exact ⟨.nil,fun _ h => absurd h Bool.false_ne_true,ok⟩
  | node left k right goL goR =>
    change wordsK (labelK M C b) left (fun l => labelK M C b k fun word size =>
      wordsK (labelK M C b) right fun r => K (.node l k word size r)) = true at ok
    obtain ⟨l,hl,ok⟩ := goL ok
    rw [labelK_eq A] at ok
    obtain ⟨r,hr,ok⟩ := goR ok
    refine ⟨_,fun j h => ?_,ok⟩
    change cond (Nat.beq j k) true (cond (Nat.blt j k) (has l j) (has r j)) = true at h
    change cond (Nat.beq j k) (_,_) (cond (Nat.blt j k) (look l j) (look r j)) = _
    cases e : Nat.beq j k with
    | true => rw [Nat.eq_of_beq_eq_true e]; rfl
    | false =>
      rw [e] at h
      cases s : Nat.blt j k with
      | true => rw [s] at h; exact hl j h
      | false => rw [s] at h; exact hr j h

/-- Only the words of the code's own labels matter. -/
theorem run_table {L : ℕ → Cell} {w : Graph.Word} (labels : ∀ l ∈ b.tags w, L l = C.lab b l)
    (ok : PayOrig.run C L d b w = true) : PayOrig.run C (C.lab b) d b w = true := by
  by_cases ht : b.tags w = PayShard.expected w
  · rw [ht] at labels
    rw [PayOrig.run_labels (L := C.lab b) (b := b) (w := w) (fun _ _ => rfl) d,
      ← PayOrig.run_labels labels d]
    exact ok
  unfold PayOrig.run runCode at ok ⊢
  by_cases emp : w = []
  · simpa only [emp,ite_true] using ok
  rw [ite_eq_right emp] at ok
  cases found : PayShard.direct d w with
  | none => simp [found] at ok
  | some a => simp [found,ht] at ok

/-- A chunk proves the unchanged test of each of its codes. -/
theorem chunk_run (A : Agrees M C b.free) (wide : 0 ≤ C.wide) (thin : 0 ≤ C.thin) {keys : Keys}
    {a k : ℕ} (ok : chunk M C d b keys a k = true) (i : Fin 23714) (lo : a ≤ i.val)
    (hi : i.val < a + k) : PayOrig.run C (C.lab b) d b (PayShard.code i) = true := by
  obtain ⟨t,holds,ok⟩ := words_sound A ok
  have here := P9Leaf.each_iff.mp ok (i.val - a) (by omega)
  rw [force_eq,show Nat.add a (i.val - a) = i.val from Nat.add_sub_of_le lo] at here
  unfold codeOn at here
  rw [dite_eq_left i.isLt,Bool.and_eq_true,allK_eq,List.all_eq_true] at here
  exact run_table (fun l hl => holds l (here.1 l hl)) (fast_run A wide thin _ here.2)

/-- The same in the words of `Checks.runs`, where `L` is `PacketJoin.labelWord X` and the premise on
`L` holds by `rfl`. -/
theorem chunk_words (A : Agrees M C b.free) (wide : 0 ≤ C.wide) (thin : 0 ≤ C.thin)
    {L : ℕ → Cell} (words : ∀ l, L l = mix C.thin offset C.phiThin (b.label l)) {keys : Keys}
    {a k : ℕ} (ok : chunk M C d b keys a k = true) (i : Fin 23714) (lo : a ≤ i.val)
    (hi : i.val < a + k) : PayOrig.run C L d b (PayShard.code i) = true := by
  rw [show L = C.lab b from funext words]
  exact chunk_run A wide thin ok i lo hi

end PayFold
