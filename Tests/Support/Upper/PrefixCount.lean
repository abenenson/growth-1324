import Growth1324.Upper.Check.Payments.Labels.PrefixRow

open Graph PayCheck
namespace PayShard

theorem recoverPrefix {u w : Word} (hu : u ∈ prefixes w) :
    through (opens u) w = u := by
  obtain ⟨legal,v,rfl⟩ := mem_prefixes.mp hu
  rcases legal.2.1 with rfl | last
  · exact through_zero _
  exact through_end last v

theorem prefixLengths (w : Word) :
    (prefixes w).Pairwise (fun u v => u.length < v.length) := by
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro i j hi hj lt
  rw [List.mem_range] at hi hj
  rw [List.length_take_of_le (by omega : i ≤ w.length),
    List.length_take_of_le (by omega : j ≤ w.length)]
  exact lt

theorem distinct (w : Word) :
    ((prefixes w).map opens).Nodup ∧ (expected w).Nodup := by
  rw [expectedEq,List.Nodup,List.pairwise_map,List.pairwise_map]
  constructor
  · apply (prefixLengths w).imp_of_mem
    intro u v hu hv lt eq
    have a := recoverPrefix hu
    rw [eq,recoverPrefix hv] at a
    exact lt.ne (congrArg List.length a.symm)
  apply (prefixLengths w).imp_of_mem
  intro u v hu hv lt eq
  exact lt.ne (congrArg List.length (tag_inj (mem_prefixes.mp hu).1 (mem_prefixes.mp hv).1 eq))

theorem prefixRange {w : Word} (hn : Graph.need w = 0) (k : ℕ) :
    k ∈ (prefixes w).map opens ↔ k ∈ List.range (min 9 (opens w) + 1) := by
  rw [List.mem_range,List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨h,v,rfl⟩ := mem_prefixes.mp hu
    have := h.2.2
    rw [opens_append]
    omega
  intro h
  by_cases z : k = 0
  · subst k
    exact ⟨[],mem_prefixes.mpr ⟨⟨rfl,.inl rfl,by decide⟩,w,rfl⟩,rfl⟩
  obtain ⟨a,b,c,v,e⟩ := through_spec (d := k) (w := w) (by omega) (by omega)
  exact ⟨_,mem_prefixes.mpr ⟨⟨by omega,.inr c,by omega⟩,v,e.symm⟩,a⟩

/-- One obligation for each possible legal opening count, including zero. -/
theorem exactTags {w : Word} (hw : w ∈ codes) :
    (expected w).length = min 9 (opens w) + 1 := by
  have hn : Graph.need w = 0 := (codes_mem.mp hw).elim (·.1) (·.1)
  have eq := Nat.le_antisymm
    ((distinct w).1.length_le_of_subset (l₂ := List.range (min 9 (opens w) + 1))
      (fun k h => (prefixRange hn k).mp h))
    (List.nodup_range.length_le_of_subset (fun k h => (prefixRange hn k).mpr h))
  rw [List.length_map,List.length_range] at eq
  rw [expected,List.length_map,eq]

end PayShard
