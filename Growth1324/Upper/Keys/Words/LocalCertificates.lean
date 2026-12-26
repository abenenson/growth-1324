module
prelude
public import Growth1324.Upper.Keys.Words.Reachability

@[expose] public section
namespace Graph

/-- Separate local certificates can be reused. Each shard has one local check
and a pass over its explicit occurrence references against the common arrays. -/
theorem from_shards {roots : List Key} {g : Bundle}
    (localRows : ∀ s ∈ g.parts, checked g.dict s.rows s.count = true)
    (refs : ∀ s ∈ g.parts, s.items.toList.all (itemOK g) = true)
    (cells : g.table.toList.zipIdx.all (fun cb => cellOK g cb.2 cb.1) = true)
    (starts : g.starts.all (fun t => points g t.key t.block t.loc) = true)
    (prescribed : g.starts.map Start.key = roots) : SoundGraph roots g := by
  apply assembly_sound
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true prescribed, starts⟩,
    Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, cells⟩⟩
  intro s hs
  have hm := Array.mem_toList_iff.mp hs
  exact Bool.and_eq_true_iff.mpr ⟨localRows s hm, refs s hm⟩

/-- Compare accepted presentations on their own fuel bounds. No correspondence
between block numbers, dictionaries or representative locations is needed. -/
theorem presentation_independent {roots : List Key} {g g' : Bundle} {k : Key}
    (ok : assemble roots g = true) (ok' : assemble roots g' = true)
    (hr : Reach roots k) (pick : Choose) (entry : Nat) (past : History) :
    let b := g.dict (code k)
    let c := g'.dict (code k)
    ∃ trace : History,
      walk g pick (b+1) b entry past = some (trace,k.label) ∧
      walk g' pick (c+1) c entry past = some (trace,k.label) := by
  let b := g.dict (code k)
  let c := g'.dict (code k)
  obtain ⟨t,ht⟩ := ((assembly_sound ok).reachable k hr).2 pick entry past
  obtain ⟨u,hu⟩ := ((assembly_sound ok').reachable k hr).2 pick entry past
  have h₁ := (ht (b+c+1) (Nat.lt_succ_of_le (Nat.le_add_right b c))).2
  have h₂ := (hu (b+c+1) (Nat.lt_succ_of_le (Nat.le_add_left c b))).2
  have e : t = u := congrArg Prod.fst (Option.some.inj (h₁.symm.trans h₂))
  subst u
  exact ⟨t, (ht (b+1) (Nat.lt_succ_self b)).1, (hu (c+1) (Nat.lt_succ_self c)).1⟩

end Graph
