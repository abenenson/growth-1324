module

public import Growth1324.Lower.Check.SiteTables
public import Growth1324.Lower.Finite.Runs.TwoSidedBounds

/-! # The path half of `RunFacts` from one table of intervals

`RunFacts.paths` asks for both ends of the run after every prior cut of every paid profile.
Those runs repeat: the same interval occurs after many cuts. Store each interval once, check
its row once, and read both ends from it. Cut zero reads the interval that starts at position
one, exactly as in `BillBounds`.

Nothing here takes a bound on a run as a premise. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

section Checks
variable {κ : Type}

/-- The signed table entries contain the stored box. A missing interval fails. -/
def cutOK (v : Code → Option Box) (T : RunTable) (p : Code) (k : ℕ) : Bool :=
  match v (Jump.suffix p (max 1 k)) with
  | none => false
  | some e => decide (T.left p k ≤ (e.lo:ℤ)) && decide ((e.hi:ℤ) ≤ T.right p k)

/-- Every prior cut of every listed profile. -/
abbrev PathLaw (v : Code → Option Box) (L : List (Code × κ)) (T : RunTable) : Prop :=
  ∀ a ∈ L, ∀ k ∈ priorN L a.1, cutOK v T a.1 k = true

/-- Read both ends straight from the store, so no table indexed by cuts is needed.
The value at a missing interval is irrelevant, because `CoverLaw` excludes it. -/
def runTable (v : Code → Option Box) (keep : Code → ℤ) : RunTable where
  left p k := ((v (Jump.suffix p (max 1 k))).map fun e ↦ (e.lo:ℤ)).getD 0
  right p k := ((v (Jump.suffix p (max 1 k))).map fun e ↦ (e.hi:ℤ)).getD 0
  keep := keep

abbrev CoverLaw (v : Code → Option Box) (L : List (Code × κ)) : Prop :=
  ∀ a ∈ L, ∀ k ∈ priorN L a.1, (v (Jump.suffix a.1 (max 1 k))).isSome = true

theorem CoverLaw.paths {v : Code → Option Box} {L : List (Code × κ)} (c : CoverLaw v L)
    (keep : Code → ℤ) : PathLaw v L (runTable v keep) := by
  intro a ha k hk
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp (c a ha k hk)
  simp [cutOK,runTable,he]

end Checks

noncomputable section
variable {κ : Type} {m : Menu} {B : Prices κ} {A : Assignment m B}
variable {h : Params} {r : ℝ} {L : List (Code × κ)} {T : RunTable}

theorem grain_tick (n : ℕ) {x : ℝ} : ((n:ℝ) ≤ grain*x ↔ tick n ≤ x) ∧
    (grain*x ≤ n ↔ x ≤ tick n) := by
  have pos : (0:ℝ) < 10^16 := by norm_num
  have e : ((grain:ℕ):ℝ) = 10^16 := by norm_num [grain]
  rw [e,tick,Int.cast_natCast,div_le_iff₀ pos,le_div_iff₀ pos,mul_comm x]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Both ends at one cut of any profile, from the integer rows. -/
theorem cut_sound {v : Code → Option Box} (hr : SmallRoot h.g r) (valid : h.Valid r)
    (rows : ∀ q e, v q = some e → rowOK h v q e = true) {p : Code} {k : ℕ}
    (ok : cutOK v T p k = true) :
    let V := run (Cuts.rate h.g) (den h.g r) (Jump.suffix p (max 1 k))
    tick (T.left p k) ≤ V ∧ V ≤ tick (T.right p k) := by
  unfold cutOK at ok
  split at ok
  · contradiction
  rename_i e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have b := enclosed hr valid rows (show Normal (Jump.suffix p (max 1 k)) from normal_part ..) he
  exact ⟨(tick_mono ok.1).trans ((grain_tick _).1.mp b.1),
    ((grain_tick _).2.mp b.2).trans (tick_mono ok.2)⟩

/-- The field `RunFacts.paths` gives both bounds at every prior cut of every paid profile. -/
theorem paths_sound {v : Code → Option Box} (hr : SmallRoot h.g r) (valid : h.Valid r)
    (rows : ∀ q e, v q = some e → rowOK h v q e = true)
    (pick : ∀ p, A.pick p = pickOf L p) (law : PathLaw v L T) :
    ∀ p i, A.pick p = some i → ∀ k ∈ A.prior p,
      let V := run (Cuts.rate h.g) (den h.g r) (Jump.suffix p (max 1 k))
      tick (T.left p k) ≤ V ∧ V ≤ tick (T.right p k) := by
  intro p i hp k hk
  rw [prior_eq pick] at hk
  exact cut_sound hr valid rows (law (p,i) (pickOf_mem ((pick p).symm.trans hp)) k hk)

/-- The upper bound at every prior cut of a paid profile. -/
theorem upper_paths {v : Code → Option Box} (hr : SmallRoot h.g r) (valid : h.Valid r)
    (rows : ∀ q e, v q = some e → rowOK h v q e = true)
    (pick : ∀ p, A.pick p = pickOf L p) (law : PathLaw v L T) :
    ∀ p i, A.pick p = some i → ∀ k ∈ A.prior p,
      run (Cuts.rate h.g) (den h.g r) (Jump.suffix p (max 1 k)) ≤ tick (T.right p k) :=
  fun p i hp k hk ↦ (paths_sound hr valid rows pick law p i hp k hk).2

/-- The complete record, once the separate lower bounds `keep` are supplied. -/
theorem run_facts {S : Shelf} {n : ℕ} (hr : SmallRoot h.g r) (root : rootOK h n = true)
    (ok : S.ok h = true) (pick : ∀ p, A.pick p = pickOf L p) (law : PathLaw S.read L T)
    (keep : ∀ p, tick (T.keep p) ≤ coefficient h.g r p) : RunFacts A h.g r T :=
  ⟨paths_sound hr (root_valid root hr) (fun _ _ x ↦ Shelf.found ok x) pick law,keep⟩

end
end Domino.Motif.Bind
