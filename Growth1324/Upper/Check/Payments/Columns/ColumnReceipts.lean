import Growth1324.Upper.Check.Payments.Columns.SourceColumns
namespace PayPack
open FreeRound PayCheck PayShard Graph

structure Columns where
  wide : ℤ
  thin : ℤ
  phiWide : Row
  phiThin : Row
  psi : Row
  lab : ℕ → Cell

def offset : ℤ := 2^42
def gapOffset : ℤ := 2^374

variable {n : ℕ} (e : Contour.Site ≃ Fin n) (q : ExactGap.Weights) (b : Book n)
  (C : Columns)

def extend (a : Fin n → Vec) (i : ℕ) : Vec := if h : i < n then a ⟨i,h⟩ else fun _ => 0

theorem atIndex (a : Fin n → Vec) (i : Fin n) : extend a i.val = a i := by
  exact dite_eq_left i.isLt

def onesOK (s n : ℕ) (o : ℤ) := decide (o = (tree s 0 n n (fun _ => 1)).1)

theorem onesSpec {s n : ℕ} {o : ℤ} (h : onesOK s n o = true) : Ones s n o := by
  exact (of_decide_eq_true h).trans (treeSpec s 0 n n (fun _ => 1) le_rfl).1

def columnOK (s : ℕ) (β : ℤ) (a : Fin n → Vec) (r : Row) (j : Fin 26) :=
  source s n β (fun i => extend a i j) (r j)

theorem columnSpec {s : ℕ} {β : ℤ} {a : Fin n → Vec} {r : Row}
    (h : ∀ j, columnOK s β a r j = true) : ColumnsFit s n β r (extend a) := by
  intro j
  have z := sourceSpec (h j)
  exact ⟨z.1,z.2.1⟩

def cacheOK (l : ℕ) :=
  decide (C.lab l = mix C.thin offset C.phiThin (b.label l))

def countOK := decide (cell (counts 18) 9 ≤ 6917)

/-- A separate Boolean receipt for each reusable literal. -/
def Certified :=
  (onesOK 480 n C.wide = true ∧ onesOK 152 n C.thin = true) ∧
  (∀ j, columnOK 480 offset b.φ C.phiWide j = true) ∧
  (∀ j, columnOK 152 offset b.φ C.phiThin j = true) ∧
  (∀ j, columnOK 480 gapOffset (psiAt e q b) C.psi j = true) ∧
  countOK = true ∧ (∀ l, 0 < l → l ≤ 6918 → cacheOK b C l = true)

theorem expectedLimit (h : countOK = true) {w : Word} {l : ℕ} (hl : l ∈ expected w) :
    0 < l ∧ l ≤ 6918 := by
  rw [expectedEq] at hl
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  refine ⟨tag_pos u,?_⟩
  cases u with
  | nil => decide
  | cons c u =>
    have lt := List.idxOf_lt_length_of_mem
      (letters_mem.mpr ⟨(mem_prefixes.mp hu).1,by simp⟩)
    have same : (fun v : Word => decide (v.getLast? = some false)) = keep false := by
      funext v
      cases v <;> rfl
    have eq : letters = branch 18 0 9 false := by rw [letters,branch,same]
    have lim : cell (counts 18) 9 ≤ 6917 := of_decide_eq_true h
    have len := lengthBranch 18 0 9 false (by decide) (by decide)
    rw [← eq] at len
    rw [tag]
    change letters.length = cell (counts 18) 9 + 0 at len
    omega

variable {e q b C}

theorem cached (h : Certified e q b C) {w : Word} {l : ℕ} (hl : l ∈ expected w) :
    Tracks 152 n (C.lab l) (fun i => dot (b.label l) (extend b.φ i)) := by
  obtain ⟨lo,hi⟩ := expectedLimit h.2.2.2.2.1 hl
  rw [show C.lab l = _ from of_decide_eq_true (h.2.2.2.2.2 l lo hi)]
  exact mixSpec (onesSpec h.1.2) (columnSpec h.2.2.1) _

end PayPack
