import Lean
import Growth1324.GrowthRate
import Tests.Support.Upper.BoundFromPacket
import Tests.Support.Upper.BoundFromReceipts
import Growth1324.Lower.Check.SplitLaw
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Tests.Support.Shared.Refuses

section

/-! # Consumer checks for the growth theorem

Accepted uses, refused uses, and an audit of the constants in the statement and of the axioms.
-/

open Filter Topology

namespace Growth1324

/-- The premise form used below: `P` holds for every limit of the roots. -/
abbrev AnyLimit (P : ℝ → Prop) : Prop :=
  ∀ L : ℝ, Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) → P L

/-! ## Accepted -/

/-- The statement with `a` and `Avoids` written out. -/
example : GrowthRate1324 ↔ ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (Nat.card {π : Equiv.Perm (Fin n) //
      ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ π i < π k ∧ π k < π j ∧ π j < π l} : ℝ) ^
        (1 / (n : ℝ))) atTop (𝓝 L) ∧
    11 < L ∧ L < 12 ∧
    (∀ t : ℝ, 0 < t → t < 1 / L → Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n) ∧
    (∀ t : ℝ, 1 / L < t → ¬ Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n) := Iff.rfl

/-- The main theorem has no hypothesis. -/
example : GrowthRate1324 := growth_rate_1324

/-- Both ends of the interval in the paper, for the numbers `a n` of the statement. The main theorem keeps only
`11 < L` and `L < 12`. -/
theorem growth_rate_ends : ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
    (11000001/1000000 : ℝ) ≤ L ∧ L ≤ 11999/1000 := by
  obtain ⟨L,lim⟩ := exists_limit
  refine ⟨L,lim,?_,limit_le_of_exists (GaugeMask.endpoint _ _ _ _ (PacketJoin.real_evidence
    (RealTables.checks (RealTables.open_of_windows Growth1324.Upper.Data.RowWindows.Facts.upto384)))).2 lim⟩
  rw [roots_eq_domino] at lim
  rw [tendsto_nhds_unique lim Domino.tendsto_ordinary]
  exact lower_end

/-- info: 'Growth1324.growth_rate_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms growth_rate_ends

/-- The premises of the conditional theorem have content: a property of every limit is a property of the limit that
exists. -/
example (P : ℝ → Prop) : AnyLimit P ↔
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧ P L := by
  constructor
  · intro h
    obtain ⟨L,lim⟩ := exists_limit
    exact ⟨L,lim,h L lim⟩
  · rintro ⟨L,lim,h⟩ M lim'
    rwa [tendsto_nhds_unique lim' lim]

/-- A premise that is false is refuted: the growth rate is not at most 2. -/
example : ¬ AnyLimit (· ≤ 2) := by
  intro h
  obtain ⟨L,lim⟩ := exists_limit
  have root := root_le_limit lim 4
  rw [first_counts.2.2.2.2.1] at root
  have pow := pow_le_pow_left₀ (by positivity) (root.trans (h L lim)) 4
  rw [one_div,Real.rpow_inv_natCast_pow (by positivity) (by norm_num)] at pow
  norm_num at pow

/-- The integer certificate supplies the upper premise. -/
example (s : GlobalCheck.Packet) (ok : GlobalCheck.accept s = true) (lower : AnyLimit (11 < ·)) :
    GrowthRate1324 :=
  growth_rate_1324_of_bounds lower (limit_lt_of_packet s ok)

/-- The separately checked receipts supply the same premise. -/
example {p : Gauge.Packet} {T : Bool → BatchZ.TierK} {v : PayTab.TreeCache (Gauge.input p)}
    {C : PayShare.Columns} {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}
    (receipts : GaugeMask.Evidence p T v C d cc cap ns) (lower : AnyLimit (11 < ·)) :
    GrowthRate1324 :=
  growth_rate_1324_of_bounds lower (limit_lt_of_receipts receipts)

/-! ## Refused

The last term is accepted. In each refused term one premise is missing, one is weaker, or the two are exchanged. -/

example (lower : AnyLimit (11 < ·)) (upper : AnyLimit (· < 12)) (upper' : AnyLimit (· ≤ 12))
    (lower' : AnyLimit (11 ≤ ·)) : GrowthRate1324 := by
  have _ : AnyLimit (11 ≤ ·) ∧ AnyLimit (· ≤ 12) := ⟨lower',upper'⟩
  refuses exact growth_rate_1324_of_bounds lower
  refuses with_reducible exact growth_rate_1324_of_bounds upper lower
  refuses with_reducible exact growth_rate_1324_of_bounds lower upper'
  refuses with_reducible exact growth_rate_1324_of_bounds lower' upper
  with_reducible exact growth_rate_1324_of_bounds lower upper

end Growth1324

/-! ## Audit -/

open Lean Elab Command

/-- The constants in the type and value of a constant. -/
def Growth1324.parts (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ match c with
    | .thmInfo v => v.value.getUsedConstants
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | .recInfo v => (v.rules.map (·.rhs.getUsedConstants)).toArray.flatten
    | _ => #[]

/-- The constants reached from `start`. With `proofs` false the walk stops at theorem declarations. -/
def Growth1324.below (env : Environment) (start : Array Name) (proofs : Bool) : NameHashSet :=
    Id.run do
  let mut todo := start
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    if !proofs && c matches .thmInfo _ then continue
    todo := todo ++ Growth1324.parts c
  return seen

-- The theorem's statement reaches only Mathlib, its dependencies and the statement file.
run_cmd do
  let env ← getEnv
  let some thm := env.find? ``Growth1324.growth_rate_1324_of_bounds | throwError "no theorem"
  let seen := Growth1324.below env thm.type.getUsedConstants false
  let outside := [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq]
  let mut own : List Name := []
  for n in seen.toList do
    let some i := env.getModuleIdxFor? n | throwError "{n} has no module"
    let some m := env.allImportedModuleNames[i.toNat]? | throwError "{n} has no module name"
    if outside.contains m.getRoot then continue
    unless m == `Growth1324.Statement do throwError "{n} comes from {m}"
    own := n :: own
  unless own.contains ``Growth1324.GrowthRate1324 do throwError "the walk missed the statement"
  logInfo m!"{seen.size} constants in the statement; outside Mathlib: {own}"

-- The axioms below imported Growth1324 declarations and the two bounds of `Tests.Support.Upper`, read from the proofs
-- themselves.
run_cmd do
  let env ← getEnv
  let mut start : Array Name := #[``Growth1324.limit_lt_of_packet, ``Growth1324.limit_lt_of_receipts]
  for (m, data) in env.allImportedModuleNames.zip env.header.moduleData do
    if m.getRoot == `Growth1324 then start := start ++ data.constNames
  let seen := Growth1324.below env start true
  let mut used : List Name := []
  for n in seen.toList do
    match env.find? n with
    | none => throwError "{n} is not in the environment"
    | some (.axiomInfo _) => used := n :: used
    | some _ => pure ()
  unless used.length == 3 && [`propext, `Classical.choice, `Quot.sound].all used.contains do
    throwError "axioms: {used}"
  let missing := [``Growth1324.first_counts, ``Growth1324.limit_lt_of_packet,
    ``Growth1324.limit_lt_of_receipts].filter (!seen.contains ·)
  unless missing.isEmpty do throwError "not audited: {missing}"
  logInfo m!"{start.size} constants, {seen.size} reached, axioms {used}"

#print axioms Growth1324.avoids_iff_not_contains
#print axioms Growth1324.first_counts
#print axioms Growth1324.root_le_limit
#print axioms Growth1324.limit_lt_of_packet
#print axioms Growth1324.limit_lt_of_receipts
#print axioms Growth1324.growth_rate_1324_of_bounds
#print axioms Growth1324.growth_rate_1324
#check @Growth1324.growth_rate_1324_of_bounds
#check @Growth1324.growth_rate_1324
#print Growth1324.GrowthRate1324

end

section

/-! # Checking the statement from outside the library

This section uses the imports at the top of the file. It restates pattern avoidance and the limit
with Mathlib notions, proves that the library's versions agree, and then uses the
conditional theorem to compare actual counts with powers of eleven. The last command
fails for a nonstandard axiom under `limit_spec`, `count_gt_of_splitLaw` or `Av1324.SplitLaw.eleven_lt`. -/

namespace Downstream
open Domino

/-- No four positions in increasing order carry values in the relative order 1324. -/
def Avoids {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ σ i < σ k ∧ σ k < σ j ∧ σ j < σ l

theorem avoids_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) : Avoids σ ↔ Avoids1324 σ := by
  unfold Avoids Avoids1324
  constructor
  · intro h i j k l ij jk kl ik kj jl
    exact h ⟨i, j, k, l, ij, jk, kl, ik, kj, jl⟩
  · rintro h ⟨i, j, k, l, ij, jk, kl, ik, kj, jl⟩
    exact h i j k l ij jk kl ik kj jl

/-- The library counts the permutations described above. -/
theorem count_eq (n : ℕ) :
    avCount n = Nat.card {σ : Equiv.Perm (Fin n) // Avoids σ} := by
  rw [avCount, Fintype.card_eq_nat_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ (avoids_iff σ).symm)

/-- `stanleyWilf1324` is the limit of the nth roots of these counts. -/
theorem limit_spec :
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.card {σ : Equiv.Perm (Fin n) // Avoids σ} : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds stanleyWilf1324) := by
  refine tendsto_ordinary.congr fun n ↦ ?_
  rw [Domino.root, count_eq n]

/-- Given a law with both halves, the count eventually exceeds `11 ^ n`. -/
theorem count_gt_of_splitLaw (s : Av1324.SplitLaw) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (11 : ℝ) ^ n < (Nat.card {σ : Equiv.Perm (Fin n) // Avoids σ} : ℝ) := by
  filter_upwards [tendsto_ordinary.eventually_const_lt s.eleven_lt,
    Filter.eventually_ne_atTop 0] with n h hn
  have e := pow_lt_pow_left₀ h (by norm_num) hn
  rw [Domino.root, one_div, Real.rpow_inv_natCast_pow (by positivity) hn] at e
  rwa [← count_eq n]

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``limit_spec, ``count_gt_of_splitLaw, ``Av1324.SplitLaw.eleven_lt] do
    for a in (← collectAxioms n) do
      unless allowed.contains a do throwError "{n} depends on {a}"

end Downstream

end
