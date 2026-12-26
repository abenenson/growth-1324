module
prelude
public import Growth1324.Upper.Keys.Ranks.TagClasses

@[expose] public section
namespace Graph

variable {k t : Key} {a : Nat}

theorem encode_valid (h : Valid k) : rank k < cardinal ∧ unrank (rank k) = k := by
  obtain ⟨hp,⟨e,le⟩ | ⟨u,hu,e,le⟩⟩ := h
  · obtain ⟨lt,inv⟩ := class_encode hp le
    rw [e] at lt inv
    change within k < units at lt
    rw [rank_unit e,unrank,ite_eq_left lt]
    exact ⟨Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _),inv⟩
  · obtain ⟨lt,inv⟩ := class_encode hp (show weight k ≤ 10-opens u by omega)
    rw [e,kind_tag] at lt
    rw [e] at inv
    obtain ⟨hc,back⟩ := label_encode hu
    obtain ⟨hpair,div,rem⟩ := pair_encode hc lt
    change _ < groupWidth (opens u) at hpair
    obtain ⟨bound,eq⟩ := block_encode hu.2.2 hpair
    rw [rank_tag hu e]
    refine ⟨Nat.add_lt_add_left bound units,?_⟩
    rw [unrank,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
    simp only [decodeGroup,eq,div,rem,back,inv]

theorem decode_marked (h : a < marked) :
    Valid (decodeGroup a) ∧ rank (decodeGroup a) = units + a ∧
      (decodeGroup a).label ≠ 0 := by
  obtain ⟨d,j,e,hd,hj,ea⟩ := block_decode h
  unfold groupWidth at hj
  obtain ⟨hc,hi,ep⟩ := pair_decode hj
  let u := cutLabel (unrankF d (j/span 1 (10-d)))
  obtain ⟨hu,ho,hr⟩ := label_decode hd hc
  have ht : j%span 1 (10-d) < span (kind (tag u)) (10-d) := by rw [kind_tag]; exact hi
  have hb : Budget (tag u) (10-d) := by
    refine .inr ⟨u,hu,rfl,?_⟩
    rw [show opens u = d from ho]
    omega
  obtain ⟨hv,hl,hw⟩ := class_decode ht hb
  have eq : decodeGroup a = fromClass (tag u) (10-d) (j%span 1 (10-d)) := by
    simp only [decodeGroup,e,u]
  rw [eq]
  refine ⟨hv,?_,by rw [hl]; exact Nat.ne_of_gt (tag_pos u)⟩
  rw [rank_tag hu hl,ho,hr,hw,ep,ea]

theorem decode_valid (h : a < cardinal) : Valid (unrank a) ∧ rank (unrank a) = a := by
  unfold cardinal at h
  rw [unrank]
  split
  next lt =>
    obtain ⟨hv,hl,hw⟩ := class_decode (l := 0) (limit := 9) lt (.inl ⟨rfl,Nat.le_refl _⟩)
    exact ⟨hv,(rank_unit hl).trans hw⟩
  next =>
    obtain ⟨hv,hr,_⟩ := decode_marked (a := a-units) (by omega)
    exact ⟨hv,hr.trans (by omega)⟩

theorem rank_lt (h : Valid k) : rank k < 520198 := by
  rw [← key_count]
  exact (encode_valid h).1
/-- Decoding the rank of a valid key recovers that key. -/
theorem unrank_rank (h : Valid k) : unrank (rank k) = k := by
  exact (encode_valid h).2

theorem rank_injective (hk : Valid k) (ht : Valid t) (e : rank k = rank t) : k = t := by
  rw [← unrank_rank hk,e,unrank_rank ht]
/-- Every index below 520198 decodes to a valid key whose rank is that index. -/
theorem rank_unrank (h : a < 520198) : Valid (unrank a) ∧ rank (unrank a) = a := by
  rw [← key_count] at h
  exact decode_valid h

theorem coverage (a : Nat) : a < 520198 ↔
    ∃ k, Valid k ∧ rank k = a ∧ ∀ t, Valid t → rank t = a → t = k := by
  constructor
  · intro h
    obtain ⟨hv,hr⟩ := rank_unrank h
    exact ⟨_,hv,hr,fun t ht e => rank_injective ht hv (e.trans hr.symm)⟩
  · rintro ⟨k,hk,rfl,_⟩
    exact rank_lt hk

theorem unit_interval (h : Valid k) : rank k < 97269 ↔ k.label = 0 := by
  rw [← unit_count]
  rcases h with ⟨hp,⟨e,le⟩ | ⟨u,hu,e,_⟩⟩
  · have lt := (class_encode hp le).1
    rw [e] at lt
    rw [rank_unit e]
    exact iff_of_true lt e
  · rw [rank_tag hu e,e]
    exact iff_of_false (Nat.not_lt.mpr (Nat.le_add_right _ _)) (Nat.ne_of_gt (tag_pos u))

def indexOf (k : {k : Key // Valid k}) : Fin 520198 := ⟨rank k.val,rank_lt k.property⟩
def keyOf (a : Fin 520198) : {k : Key // Valid k} := ⟨unrank a.val,(rank_unrank a.isLt).1⟩

theorem bijection :
    (∀ k, keyOf (indexOf k) = k) ∧ (∀ a, indexOf (keyOf a) = a) := by
  exact ⟨fun k => Subtype.ext (unrank_rank k.property),fun a => Fin.ext (rank_unrank a.isLt).2⟩

end Graph
