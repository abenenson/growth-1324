module

public import Growth1324.Lower.Finite.Prefixes.Assignment

/-! # Interval costs in a retained suffix

Only paid labels need a sign test. Every longer omitted interval is
safe by the very same test or cancellation of the unpaid extension.
-/
@[expose] public section
namespace Domino.Motif
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open scoped Classical
noncomputable section

variable {κ : Type} [Fintype κ] {m : Menu} {B : Prices κ}
variable {g : ℕ} {r : ℝ} {t : Frozen m} {c : Chain t}
variable {A : Assignment m B} {w : κ → ℝ}

def coefficient (g : ℕ) (r : ℝ) (p : Code) := retained (Cuts.rate g) p [] / den g r

/-- The signed comparison is made before rounding the combined increment. -/
structure Ledger (A : Assignment m B) (w : κ → ℝ) (g : ℕ) (r : ℝ) (c : Chain t) : Prop where
  unit : c.b ≤ 1 + coefficient g r []
  seed : c.a ≤ 1 + coefficient g r [] + A.start w
  paid : ∀ f ∈ m.labels, f ≠ .nil → ∀ i, A.pick (Context.code f) = some i →
    0 ≤ coefficient g r (Context.code f) + A.debit (Cuts.rate g) (den g r) w (Context.code f)

namespace Ledger
variable (L : Ledger A w g r c) (hr : SmallRoot g r) {f G p : Forest} {i n : ℕ}

include L hr in
theorem safe (q : Code) (len : 0 < q.length) :
    0 ≤ coefficient g r q + A.debit (Cuts.rate g) (den g r) w q := by
  cases h : A.pick q with
  | none =>
    rw [A.debit_zero _ _ _ len h,add_zero]
    exact div_nonneg (Wider.retain_nn ..) (Jump.positive hr).2.le
  | some i =>
    obtain ⟨u,hu,ne,rfl⟩ := (A.valid h).2
    exact L.paid u hu ne i h

include L hr in
theorem nonnegative (hi : i ≤ n) (hn : n < nodes f) :
    0 ≤ (A.process w hr t f).combined i (n+1) := by
  let p := Context.code f
  have len : n < p.length := by simpa [p,Context.code_length]
  have ha : 0 ≤ c.a := by
    have h := (le_div_iff₀ (sub_pos.mpr c.strict)).mp c.fixed
    have e := mul_nonneg (c.positive 4) (sub_nonneg.mpr c.strict.le)
    linarith only [h,e,t.positive]
  have b := A.bill w hr t f hi hn
  dsimp only at b
  rw [Driver.combined,b]
  change 0 ≤ Frozen.ordinary p _ _ i (n+1) + _
  rw [Assignment.ordinary_eq _ _ _ hi len,add_add_add_comm]
  apply add_nonneg
  · by_cases h : i = n
    · rw [ite_eq_left h,ite_eq_left h]
      exact ha.trans L.seed
    simp [h]
  by_cases h : n+1-width p (n+1) ≤ i
  · rw [ite_eq_left h,ite_eq_left h]
    exact L.safe hr _ (by rw [length_part]; omega)
  rw [ite_eq_right h,ite_eq_right h,add_zero]

include L in
theorem empty (hn : n < nodes f) (e : (Context.gaps f ++ [f])[n+1]? = some .nil) :
    let D := A.process w hr t f
    (∀ i < n, D.Q i (n+1) = 0 ∧ D.bill i (n+1) = 0) ∧
      c.a ≤ D.combined n (n+1) ∧ c.b ≤ D.Q n (n+1) := by
  intro D
  have len : n < (Context.code f).length := by rwa [Context.code_length]
  have eq (k : ℕ) (hk : k ≤ n) :
      D.Q k (n+1) = (if k = n then 1 + coefficient g r [] else 0) ∧
      D.bill k (n+1) = (if k = n then A.start w else 0) := by
    have no : ¬ n+1-width (Context.code f) (n+1) ≤ k := by
      rw [Context.gap_width e,nodes]; omega
    constructor
    · change Frozen.ordinary (Context.code f) _ _ k (n+1) = _
      rw [Assignment.ordinary_eq _ _ _ hk len,ite_eq_right no,add_zero]
      rfl
    have b := A.bill w hr t f hk hn
    dsimp only at b
    rw [b,ite_eq_right no,add_zero]
  constructor
  · intro k hk
    simpa [hk.ne] using eq k hk.le
  obtain ⟨a,b⟩ := eq n le_rfl
  rw [Driver.combined,a,b,ite_eq_left rfl,ite_eq_left rfl]
  exact ⟨L.seed,L.unit⟩

theorem window {j : ℕ} (e : (Context.gaps f ++ [f])[j]? = some G)
    (hp : Promotes G p) (hi : i ≤ j) (l : j-i ≤ nodes p) :
    part (Context.code f) i j = Context.code (Context.trim (nodes p - (j-i)) p) := by
  have le : nodes G ≤ j := by have := Context.gap_barrier e; omega
  have h := hp.le
  have hj : j ≤ (Context.code f).length := by
    obtain ⟨u,_⟩ := List.getElem?_eq_some_iff.mp e
    rw [List.length_append,Context.gap_length,List.length_singleton] at u
    rw [Context.code_length]; omega
  have a := Context.gap_part e
  rw [Context.gap_width e] at a
  have b := Context.part_part (p := Context.code f) (show j-nodes G ≤ i by omega) hi hj
  rw [a,show j-(j-nodes G) = nodes G by omega] at b
  rw [← b,← Context.part_part (p := Context.code G)
    (show nodes G-nodes p ≤ i-(j-nodes G) by omega)
    (show i-(j-nodes G) ≤ nodes G by omega) (Context.code_length G).ge,
    Context.clipped hp,show nodes G-(nodes G-nodes p) = nodes p by omega,
    show i-(j-nodes G)-(nodes G-nodes p) = nodes p-(j-i) by omega,
    Context.trim_code (Nat.sub_le ..)]

/-- The ordinary and billed increments available at distance k from
the end of a pass on p, including the two base amounts at distance one. -/
def amounts (A : Assignment m B) (w : κ → ℝ) (g : ℕ) (r : ℝ) (c : Chain t)
    (p : Forest) (k : ℕ) : ℝ × ℝ :=
  let q := Context.code (Context.trim (nodes p-k) p)
  let a := coefficient g r q
  let u := A.debit (Cuts.rate g) (den g r) w q
  ((if k = 1 then c.b else 0) + a, (if k = 1 then c.a else 0) + (a+u))

include L in
theorem available (e : (Context.gaps f ++ [f])[n+1]? = some G)
    (hp : Promotes G p) (hi : i ≤ n) (hn : n < nodes f) (l : n+1-i ≤ nodes p) :
    let v := amounts A w g r c p (n+1-i)
    let D := A.process w hr t f
    v.1 ≤ D.Q i (n+1) ∧ v.2 ≤ D.combined i (n+1) := by
  have h : n+1-width (Context.code f) (n+1) ≤ i := by
    rw [Context.gap_width e]; have := hp.le; omega
  have len : n < (Context.code f).length := by rwa [Context.code_length]
  have b := A.bill w hr t f hi hn
  dsimp only at b
  have q := Assignment.ordinary_eq (Cuts.rate g) (den g r) _ hi len
  rw [ite_eq_left h,window e hp (by omega) l] at b q
  change (A.process w hr t f).Q i (n+1) = _ at q
  dsimp only [amounts,Driver.combined]
  rw [q,b,add_add_add_comm (if i = n then _ else (0 : ℝ))]
  have a : n+1-i = 1 ↔ i = n := by omega
  simp only [a]
  constructor
  · apply add_le_add _ le_rfl
    split
    · exact L.unit
    exact le_rfl
  · apply add_le_add _ le_rfl
    split
    · exact L.seed
    exact (zero_add _).ge

end Ledger
end
end Domino.Motif
