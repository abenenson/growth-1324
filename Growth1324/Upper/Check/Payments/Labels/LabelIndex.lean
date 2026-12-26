import Growth1324.Upper.Keys.Masks.MaskClosure

open Graph
namespace PayShard

/-- One digit per forest of size at most ten, in size then Catalan order. -/
def code (i : Fin 23714) : Word :=
  let p := Graph.splitAt catalan 11 i.val
  visible (unrankF p.1 p.2)

def number (f : Forest) := total catalan (vertices f) + rankF f

theorem count : total catalan 11 = 23714 := by
  decide +kernel

theorem restoreVisible (f : Forest) (h : vertices f < 11) : labelForest (visible f) = f := by
  obtain ⟨ho,_⟩ := forest_stats f
  have parsed := parse_spell f []
  simp only [List.append_nil,parse,join_zero] at parsed
  have len := (sizes f []).2.1
  rw [List.append_nil,List.length_nil,Nat.add_zero] at len
  obtain ⟨v,hv,hop⟩ : ∃ v, spell f = visible f ++ v ∧ opens (visible f) = vertices f := by
    by_cases lt : vertices f < 10
    · rw [visible,through_short (by omega : opens (spell f) < 10)]
      exact ⟨[],(List.append_nil _).symm,ho⟩
    obtain ⟨o,_,_,v,hv⟩ := through_spec (d := 10) (w := spell f) (by decide) (by omega)
    exact ⟨v,hv,o.trans (by omega)⟩
  rw [hv,opens_append] at ho
  rw [hv,List.length_append] at len
  have tail := closes_only (show opens v = 0 by omega)
  rw [labelForest,show 2 * opens (visible f) - (visible f).length = v.length by omega,
    tail,← hv,parsed]
/-- Each index gives a valid code whose completed forest recovers the index. -/
theorem decode (i : Fin 23714) :
    code i ∈ codes ∧ number (labelForest (code i)) = i.val := by
  have hi : i.val < total catalan 11 := by rw [count]; exact i.isLt
  obtain ⟨s,a,e,hs,ha,eq⟩ := block_decode hi
  obtain ⟨hv,hr⟩ := forest_inverse ha
  simp only [code,e]
  refine ⟨actual_codes.mpr ⟨_,rfl⟩,?_⟩
  rw [restoreVisible (unrankF s a) (by rw [hv]; exact hs),number,hv,hr,eq]

theorem encode (f : Forest) (hs : vertices f < 11) :
    ∃ i : Fin 23714, code i = visible f := by
  obtain ⟨lt,e⟩ := block_encode hs (forest_encode f).1
  rw [count] at lt
  refine ⟨⟨_,lt⟩,?_⟩
  simp only [code,e,forest_recover]

theorem exactCodes (w : Word) : w ∈ codes ↔ ∃ i, code i = w := by
  constructor
  · intro h
    rcases codes_mem.mp h with hs | hl
    · obtain ⟨f,rfl,lt,_⟩ := short_form hs
      obtain ⟨i,e⟩ := encode f (by omega)
      exact ⟨i,e.trans (through_short (by rw [(forest_stats f).1]; exact lt))⟩
    obtain ⟨f,v,e,hf⟩ := completion hl.1
    obtain ⟨i,hi⟩ := encode f (by rw [hf,hl.2.2]; decide)
    refine ⟨i,?_⟩
    rw [hi,visible,e,← hl.2.2,through_end hl.2.1]
  rintro ⟨i,rfl⟩
  exact (decode i).1

theorem uniqueCode {i j : Fin 23714} (e : code i = code j) : i = j := by
  apply Fin.ext
  rw [← (decode i).2,e,(decode j).2]

theorem allCodes (p : Word → Bool) :
    codes.all p = true ↔ ∀ i, p (code i) = true := by
  rw [List.all_eq_true]
  constructor
  · exact fun h i => h _ (decode i).1
  intro h w hw
  obtain ⟨i,rfl⟩ := (exactCodes w).mp hw
  exact h i

end PayShard
