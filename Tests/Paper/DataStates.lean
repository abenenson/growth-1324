import Tests.Paper.DataValues

/-! # Comparison with the actual possible states -/

namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Motif.Bind.Ticks.Real (ps seed)
open Domino.Motif.Bind.Ticks.Full (sheet)
noncomputable section

/-- A site uses the same rates with its own rational slack column. -/
structure SiteBounds (t : MenuLaw) (c : Chain t) (h : GapState → ℚ) : Prop where
  base : t.base = β
  rates : ∀ b f i, t.rate b f i = law.rate b f i
  star : (h none : ℝ) = c.z 4
  atState : ∀ i f b, (h (some (i,f,b)) : ℝ) = t.slack b f i

variable {G F : Forest} {m b : Bool} {k i : ℕ}
variable {t : MenuLaw} {c : Chain t} {h : GapState → ℚ}

theorem trace_at (hk : k < nodes G) : (Context.trace G)[k]? = some (entryAt G k) := by
  have lt : k < (Context.trace G).length := by rw [Context.trace,Context.scan_length]; exact hk
  rw [entryAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
  rfl

theorem entry_gap (hk : k < nodes G) :
    (Context.gaps G ++ [G])[k]? = some (entryAt G k).2 := by
  rw [List.getElem?_append_left (by rwa [Context.gap_length]),Context.gaps,
    List.getElem?_map,trace_at hk]
  rfl

private def fits : Hint → GapState → Prop
  | .initial _, none => True
  | .initial d, some (j,F,_) => nonemptyLabel F ∧ j ≤ 4 ∧ d ≤ j
  | .seen _ _ d, none => 4 < d
  | .seen mask P d, some (j,F,b) =>
    nonemptyLabel F ∧ j ≤ 4 ∧ d = j ∧ Promotes F P ∧ (mask = false → F = P ∧ b = false)

private theorem fits_step {a : Hint} {s : GapState} (fit : fits a s) :
    fits a.advance (nextGap s) := by
  rcases s with _ | ⟨j,F,b⟩
  · cases a <;> simp only [fits,Hint.advance,nextGap] at *
    omega
  cases a with
  | initial d =>
    obtain ⟨lab,_,le⟩ := fit
    rw [nextGap]
    split
    · exact ⟨lab,by omega,by omega⟩
    trivial
  | seen mask P d =>
    obtain ⟨lab,_,eq,prom,exact'⟩ := fit
    subst j
    rw [nextGap]
    split
    · exact ⟨lab,by omega,rfl,prom,exact'⟩
    change 4 < d + 1
    omega

private theorem states (hg : nonemptyLabel G) (mode : Bool) (hk : k < nodes G) :
    (possible mode G k).Nonempty ∧ ∀ s ∈ possible mode G k, fits (Hint.read mode G k) s := by
  induction k with
  | zero =>
    rw [possible,Hint.read]
    refine ⟨⟨none,Or.inl rfl⟩,?_⟩
    rintro s (rfl | ⟨j,F,b,rfl,lab,le,age⟩)
    · trivial
    refine ⟨lab,le,?_⟩
    cases mode
    · exact age.resolve_right Bool.false_ne_true
    exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨⟨s,hs⟩,all⟩ := ih (by omega)
    have listed : (entryAt G (k+1)).2 ∈ labels :=
      Rule.Real.menu.internal G hg.1 _ (List.mem_map_of_mem (List.mem_of_getElem? (trace_at hk)))
    rw [possible,Hint.read,trace_at hk]
    dsimp only [Option.getD_some]
    by_cases e : (entryAt G (k+1)).2 = .nil
    · rw [ite_eq_left e,ite_eq_left e]
      refine ⟨⟨_,s,hs,rfl⟩,?_⟩
      rintro _ ⟨w,hw,rfl⟩
      exact fits_step (all w hw)
    rw [ite_eq_right e,ite_eq_right e]
    have lab : nonemptyLabel (entryAt G (k+1)).2 := ⟨listed,e⟩
    split
    · rename_i mask
      refine ⟨⟨_,_,false,lab,.refl _,rfl⟩,?_⟩
      rintro _ ⟨F,b,hF,p,rfl⟩
      exact ⟨hF,by decide,rfl,p,by simp [mask.1,mask.2]⟩
    · refine ⟨Set.singleton_nonempty _,?_⟩
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst w
      exact ⟨lab,by decide,rfl,.refl _,fun _ => ⟨rfl,rfl⟩⟩

namespace SiteBounds
variable (S : SiteBounds t c h)
include S

theorem slack_lower (hf : nonemptyLabel F) (hi : i ≤ 4) (b : Bool) :
    t.lower .nil i ≤ (h (some (i,F,b)) : ℝ) := by
  rw [S.atState]
  exact (t.extend (Promotes.empty F) hf.1 hi).2.2.2.trans (t.bounded b F hf.1 i hi).2.2

theorem chain_lower (hf : nonemptyLabel F) (hi : i ≤ 4) (age : 1 ≤ i) (b : Bool) :
    c.z i ≤ (h (some (i,F,b)) : ℝ) :=
  (c.frozen i age hi).trans (S.slack_lower hf hi b)

private theorem floor_bound {a : Hint} {s : GapState} (fit : fits a s) :
    a.stored c ≤ (h s : ℝ) := by
  rcases s with _ | ⟨j,F,b⟩
  · rw [S.star]
    cases a with
    | initial d =>
      rw [Hint.stored]
      split
      · exact (min_le_left _ _).trans (c.z_le _)
      exact c.z_le _
    | seen mask P d =>
      change 4 < d at fit
      rw [Hint.stored,ite_eq_right (not_le.mpr fit)]
  cases a with
  | initial d =>
    obtain ⟨hf,hi,age⟩ := fit
    rw [Hint.stored]
    split
    · by_cases zero : j = 0
      · subst j
        exact (min_le_right _ _).trans (S.slack_lower hf hi b)
      exact (min_le_left _ _).trans ((c.mono (show 1 ≤ j by omega)).trans
        (S.chain_lower hf hi (by omega) b))
    exact (c.mono age).trans (S.chain_lower hf hi (by omega) b)
  | seen mask P d =>
    obtain ⟨hf,hi,eq,prom,exact'⟩ := fit
    subst d
    have bound : (if mask then t.lower P j else t.slack false P j) ≤
        (h (some (j,F,b)) : ℝ) := by
      rw [S.atState]
      cases mask
      · rw [← (exact' rfl).1,(exact' rfl).2]
        exact le_rfl
      exact (t.extend prom hf.1 hi).2.2.2.trans (t.bounded b F hf.1 j hi).2.2
    rw [Hint.stored,ite_eq_left hi]
    dsimp only
    split
    · exact bound
    exact max_le bound (S.chain_lower hf hi (by omega) b)

theorem floor_least (hg : nonemptyLabel G) (mode : Bool) (hk : k < nodes G) :
    guarantee c mode G k ≤ leastHat h mode G k := by
  obtain ⟨ne,all⟩ := states hg mode hk
  apply le_csInf (ne.image _)
  rintro _ ⟨s,hs,rfl⟩
  exact S.floor_bound (all s hs)

private theorem bound_nil (hf : nonemptyLabel F) (hi : i ≤ 4) (b : Bool) :
    law.rate b F i ≤ t.cap .nil i := by
  rw [← S.rates]
  exact (t.bounded b F hf.1 i hi).2.1.trans (t.extend (Promotes.empty F) hf.1 hi).2.2.1

private theorem star_cap (hi : i ≤ 4) : β ≤ t.cap .nil i := by
  have e := (t.bounded false .nil Rule.Real.menu.empty i hi).2.1
  rwa [t.virtual,S.base] at e

private theorem cap_bound {a : Hint} {s : GapState} (fit : fits a s)
    (later : a ≠ .initial 0) : stateRate s ≤ a.cap t := by
  rcases s with _ | ⟨j,F,b⟩
  · cases a with
    | initial d =>
      rw [stateRate,Hint.cap]
      split
      · exact S.star_cap (by assumption)
      exact S.base.ge
    | seen mask P d =>
      change 4 < d at fit
      rw [stateRate,Hint.cap,ite_eq_right (not_le.mpr fit),S.base]
  cases a with
  | initial d =>
    obtain ⟨hf,hi,age⟩ := fit
    have pos : 0 < d := Nat.pos_of_ne_zero fun e => later (e ▸ rfl)
    rw [stateRate,Hint.cap,ite_eq_left (age.trans hi)]
    exact (S.bound_nil hf hi b).trans (t.falling d j pos age hi)
  | seen mask P d =>
    obtain ⟨hf,hi,eq,prom,exact'⟩ := fit
    subst d
    rw [stateRate,Hint.cap,ite_eq_left hi,← S.rates]
    cases mask
    · rw [(exact' rfl).1,(exact' rfl).2]
      exact le_rfl
    exact (t.bounded b F hf.1 j hi).1.trans (t.extend prom hf.1 hi).2.1

theorem max_le_cap (hg : nonemptyLabel G) (mode : Bool) (hk : k < nodes G) (pos : 0 < k) :
    u mode G k ≤ ceilings t mode G k := by
  obtain ⟨ne,all⟩ := states hg mode hk
  apply csSup_le (ne.image _)
  rintro _ ⟨s,hs,rfl⟩
  exact S.cap_bound (all s hs) (Hint.later _ _ pos)

theorem max_pos (hg : nonemptyLabel G) (mode : Bool) (hk : k < nodes G) :
    0 < u mode G k := by
  obtain ⟨⟨s,hs⟩,all⟩ := states hg mode hk
  have property (w : GapState) (hw : w ∈ possible mode G k) :
      0 < stateRate w ∧ stateRate w ≤ max (t.cap .nil 0) (t.cap .nil 1) := by
    rcases w with _ | ⟨j,F,b⟩
    · exact ⟨law.positive,le_max_of_le_left (S.star_cap (by decide))⟩
    have fit := all _ hw
    have ff : nonemptyLabel F ∧ j ≤ 4 := by
      cases a : Hint.read mode G k <;> rw [a] at fit <;> exact ⟨fit.1,fit.2.1⟩
    refine ⟨law.positive.trans_le (law.above b F ff.1.1 j),?_⟩
    have le := S.bound_nil ff.1 ff.2 b
    by_cases eq : j = 0
    · subst j
      exact le_max_of_le_left le
    exact le_max_of_le_right (le.trans (t.falling 1 j (by decide) (by omega) ff.2))
  have bd : BddAbove (stateRate '' possible mode G k) := by
    refine ⟨max (t.cap .nil 0) (t.cap .nil 1),?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (property w hw).2
  exact (property s hs).1.trans_le (le_csSup bd ⟨s,hs,rfl⟩)

end SiteBounds

end
end PaperLower
