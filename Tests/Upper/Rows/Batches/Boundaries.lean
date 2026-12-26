import Tests.Upper.Rows.Batches.Refusals

open Graph.Binding.Mask BlockZ
namespace BatchZ

theorem modes : dense 0 = false ∧ dense 1 = false ∧ dense 128 = false ∧
    dense 3 = true ∧ dense 129 = true ∧ dense 255 = true ∧ dense 256 = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mixedByte (p : Plan) (a b : Addr) (ha : p.use a = 3) (hb : p.use b = 129) :
    choose p a = true ∧ choose p b = true ∧
    Used p a 0 ∧ Used p b 0 ∧ Used p a 1 ∧ ¬ Used p b 1 ∧ ¬ Used p a 7 ∧ Used p b 7 := by
  simp only [choose,Used,ha,hb]
  exact ⟨rfl,rfl,⟨a.isLt,by decide,by decide,rfl⟩,⟨b.isLt,by decide,by decide,rfl⟩,
    ⟨a.isLt,by decide,by decide,rfl⟩,fun e => Bool.noConfusion e.2.2.2,
    fun e => Bool.noConfusion e.2.2.2,⟨b.isLt,by decide,by decide,rfl⟩⟩

theorem outsideByte (u : ℕ) (over : 256 ≤ u) : dense u = false := by
  simp [dense,not_lt.mpr over]

theorem shape : (span 382).length = 1024 ∧ (span 383).length = 156 ∧
    (span 384).length = 0 ∧ 156 = 64 + 64 + 28 := by
  rw [spanSize,spanSize,spanSize]
  omega

theorem adjacent (i : Addr) (j k : ℕ) (a : i ∈ span j) (b : i ∈ span k) : j = k :=
  ((member j i).mp a).symm.trans ((member k i).mp b)

theorem endOfList (check : List Addr → Bool) (xs : List Addr) (ne : xs ≠ []) :
    run check 0 xs = false := by simp [run,ne]

theorem short (check : List Addr → Bool) (xs : List Addr)
    (ne : xs ≠ []) (len : xs.length ≤ 64) :
    run check 1 xs = check xs := by
  simp [run,ne,List.take_of_length_le len,List.drop_eq_nil_of_le len]

theorem oneTooMany (check : List Addr → Bool) (xs : List Addr) (len : 64 < xs.length) :
    run check 1 xs = false := by
  have ne : xs ≠ [] := List.length_pos_iff.mp (by omega)
  have tail : xs.drop 64 ≠ [] := List.length_pos_iff.mp (by rw [List.length_drop]; omega)
  simp [run,ne,tail]

theorem fullAndTail (check : List Addr → Bool) (xs : List Addr) (len : xs.length = 65) :
    run check 2 xs = (check (xs.take 64) && check (xs.drop 64)) := by
  have ne : xs ≠ [] := List.length_pos_iff.mp (by omega)
  have tail : xs.drop 64 ≠ [] := List.length_pos_iff.mp (by rw [List.length_drop]; omega)
  have empty : xs.isEmpty ≠ true := by simp [ne]
  rw [run,ite_eq_right empty,short check _ tail (by rw [List.length_drop]; omega)]

theorem lastMixed (e : Fin 64 → ℤ) (t u : ℕ) (sel : Fin 64 → Bool)
    (fit : ∀ b, |e b| < Packed.base t) (hw : u ≤ t)
    (mixed : sel 0 = false ∧ sel 63 = true)
    (bad : ¬ inside u (e 63)) :
    maskedTest sel t u (gather (t+1) e) ≠ true := by
  intro h
  have p := (maskSpec sel e (treeEq (t+1) 6 64 (extend e)) fit hw).mp h
  exact bad (p 63 mixed.2)

end BatchZ
