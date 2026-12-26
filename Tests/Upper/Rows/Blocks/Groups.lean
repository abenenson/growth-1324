import Tests.Upper.Rows.Blocks.Boundaries
import Tests.Support.Shared.Refuses

open Assembly Graph.Binding Graph.Binding.Mask Coefficient
namespace BlockZ

variable {n : ℕ} (D : Tier n) (d : Data D) (L : TablesZ D) (x : Input D)
    (b : PayCheck.Book n) (p : Plan) (u : CopiesInt) (c : ℕ) (P : Bool → Policy) (T : Tables)

theorem inactive (h : p.use c = 0) :
    active D d L x b p u c P T = true := by simp [active,h]

theorem omitted (s : Fin 8) (h : ¬ Used p c s) (q : Policy) :
    write D d L x b p c q s = true := by simp [write,h]

theorem maskOverflow (h : 256 ≤ p.use c) (q : Policy) :
    storeZ D d L x b p c q = true ∧
    (check D d L x b p u c P T = true → routeOK T p c x.coarse x.code = true ∧
      reads b p u c P D (block D d x) (expansion D d) = true ∧
      normTest D x L.u L.b L.H = true) := by
  constructor
  · exact PayCheck.all_sites.mpr fun s =>
      omitted D d L x b p c s (fun hs => h.not_gt hs.2.2.1) q
  intro ok
  simp only [check,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1.2,ok.1.2,ok.1.1.2⟩

theorem unsigned (bad : x.G < 0 ∨ ∃ j, x.B j < 0) :
    check D d L x b p u c P T ≠ true := by
  intro ok
  simp only [check,normTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨g,a⟩ := ok.1.1.2.1.1
  rcases bad with h|⟨j,h⟩
  · exact h.not_ge g
  exact h.not_ge (a j)

theorem tierFlip (bad : x.coarse ≠ p.coarse c) :
    check D d L x b p u c P T ≠ true := by
  intro ok
  simp only [check,routeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact bad ok.1.1.1.2.1

theorem wrongCode (i : Fin 8) (bad : Tv T c i ≠ some (x.code i)) :
    check D d L x b p u c P T ≠ true := by
  intro ok
  simp only [check,routeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact bad (ok.1.1.1.2.2 i).1

theorem missing (i : Fin 8) (bad : get b p u c (x.code i) = none) :
    check D d L x b p u c P T ≠ true := by
  intro ok
  simp only [check,Bool.and_eq_true] at ok
  have hi := PayCheck.all_sites.mp ok.1.2 i
  simp [block,bad,same] at hi

theorem stale (q : Policy) (s : Fin 8) (j : Key D)
    (bad : L.C s j ≠ word L.t (matrix D d s j)) : ready D d L q ≠ true := by
  intro ok
  simp only [ready,colOK,Bool.and_eq_true,PayCheck.all_sites,decide_eq_true_eq] at ok
  exact bad ((ok.2 s).1 j)

theorem staleMirror (q : Policy) (j : Col D.k)
    (bad : L.H j ≠ mirrorCol D L.u j) : ready D d L q ≠ true := by
  intro ok
  simp only [ready,normRoom,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact bad (ok.1.2.1 j)

theorem usedError (s : Fin 8) (i : Field) (used : Used p c s)
    (h : ready D d L (P (p.coarse c)) = true)
    (bad : fieldOK (P (p.coarse c))
      (result D (block D d x) (expansion D d) (Floor.cap s)) (b.out c s) i ≠ true) :
    check D d L x b p u c P T ≠ true := by
  intro ok
  have sm := ((client D d L x b p u c P T h).mp ok).2
  simp only [smallBlock,Bool.and_eq_true] at sm
  exact bad (PayCheck.all_sites.mp (of_decide_eq_true (PayCheck.all_sites.mp sm.2 s) used) i)

theorem narrowStride (q : Policy) (h : L.t < d.r+1) : ready D d L q ≠ true := by
  intro ok
  simp only [ready,rowRoom,Bool.and_eq_true,PayCheck.all_sites,decide_eq_true_eq] at ok
  exact h.not_ge (ok.2 0).2.1

theorem strictInputs (j : Key D) (h : L.cap j < |dataVec D x j|) :
    check D d L x b p u c P T ≠ true := by
  intro ok
  simp only [check,inputOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact h.not_ge (ok.1.1.1.1 j)

theorem noTruncate (s : Fin 8) (i : Field) (us : Used p c s)
    (h : L.wc < |b.out c s i|) (q : Policy) :
    storeZ D d L x b p c q ≠ true := by
  intro ok
  unfold storeZ at ok
  rw [PayCheck.all_sites] at ok
  have a := ok s
  rw [write,ite_eq_left us,Bool.and_eq_true] at a
  have o := a.1
  unfold outputOK at o
  rw [decide_eq_true_eq] at o
  exact h.not_ge (o i)

def widthType (_x' : Col (D.k+1) → ℤ) (v : Col D.k → ℤ) : Col D.k → ℤ := by
  refuses exact _x'
  exact v

def tierType (E : Tier n) (_v : Input E) (w : Input D) : Input D := by
  refuses exact _v
  exact w

theorem changedOffset (q q' : Policy) (r : ℕ) (bad : q.offset ≠ q'.offset) :
    lo q r 0 ≠ lo q' r 0 := by
  simp only [lo,ite_true]
  intro e
  exact bad (mul_right_cancel₀ (Packed.base_pos (r+1)).ne' (by omega))

theorem unpicked (s : Fin 8) (i : Field) (h : ∀ j, i ≠ D.pick j) :
    lin (dataVec D x) (matrix D d s) i = x.G * D.c s i + ∑ l, x.B l * d.R s l i := by
  simp [lin,Fintype.sum_sum_type,dataVec,matrix,outside D s _ i h]

/-- A row of 25 entries is refused for its length alone. -/
def noShortRow (_f : Fin 25 → ℤ) (w : FreeRound.Vec) : FreeRound.Vec := by
  refuses exact _f
  exact w

end BlockZ
