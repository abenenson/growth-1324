module

public import Growth1324.Lower.Finite.Labels.LabelTree
public import Growth1324.Lower.Finite.Rates.AllRates
public import Growth1324.Lower.Finite.Sites.SiteTests

/-! # The real tree of labels as a plot over places

A site is walked over a `Plot`, which names labels by places and may be cut into parts. The finite record at the
real menu asks for a walk over `Real.tree`. Here both are one tree.

* `trunk cut 18 0` cuts below each reached place where depth remains and `cut` is true. `branch i` is the part
  that belongs at place `i`. Put together they are `tree` (`trunk_tree`), for any choice of cuts.
* So shape, cover and range of the places need no test, and no tree is evaluated for them.
* `site_floors` and `site_walk` give the premises of the finite record at one site from tests by places in
  natural numbers, with the shared rates filled in. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Rule.Real
open Forest Checker Checker.Direct Checker.Direct.Cuts

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

private theorem kid_add {i : ℕ} (hi : i < 60000) : kid i+(kid (i+1)-kid i) = kid (i+1) :=
  Nat.add_sub_of_le (kin_all i (Nat.zero_le _) hi).1

/-! ## The plot -/

/-- `m` neighbors from place `a` on, each with the plot below it. -/
noncomputable def rowPlot (below : ℕ → Plot) : ℕ → ℕ → Plot
  | 0, _ => .nil
  | m+1, a => .node true a (Nat.beq (pointer 1 a) 0) (gapPlace a) (below a)
      (Matched.force (a+1) fun b ↦ rowPlot below m b)

/-- **The labels below place `i`**, down to `d` more vertices. At a place with `cut` stands a cut instead. -/
noncomputable def trunk (cut : ℕ → Bool) : ℕ → ℕ → Plot
  | 0, _ => .nil
  | d+1, i => bif cut i then .part i else
      Matched.force (kid i) fun x ↦ Matched.force (kid (i+1)-x) fun m ↦ rowPlot (trunk cut d) m x

/-- All labels below place `i`, without a cut. -/
noncomputable def branch : ℕ → Plot := trunk (fun _ ↦ false) 18

/-! ## It is the real tree -/

theorem row_congr {f g : ℕ → Grove} {m a : ℕ} (h : ∀ b, a ≤ b → b < a+m → f b = g b) : row f m a = row g m a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [row,row,force_eq,force_eq,h a le_rfl (by omega),ih fun b l r ↦ h b (by omega) (by omega)]

theorem rowPlot_fill {below : ℕ → Plot} {G : ℕ → Grove} (m a : ℕ) :
    ((rowPlot below m a).crown label).fill G = row (fun b ↦ ((below b).crown label).fill G) m a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [rowPlot,force_eq,Plot.crown,Crown.fill,ih,row,force_eq]
    rfl

theorem trunk_grove (d i : ℕ) : (trunk (fun _ ↦ false) d i).grove label = under d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [Plot.grove,trunk,Bool.cond_false,force_eq,force_eq,rowPlot_fill,under,force_eq,force_eq]
    exact row_congr fun b _ _ ↦ ih b

/-- No label has more than 18 vertices, so more levels add nothing. -/
theorem under_more (d e : ℕ) {i : ℕ} (hi : i < 60000) (full : 18 ≤ nodes (label i)+d) :
    under (d+e) i = under d i := by
  induction d generalizing i with
  | zero =>
    cases e with
    | zero => rfl
    | succ e =>
      have none : kid (i+1)-kid i = 0 := by
        by_contra ne
        have lt : kid i < kid (i+1) := by omega
        have n := kid_nodes hi le_rfl lt
        have s := label_nodes (lt.trans_le (kid_top hi))
        omega
      rw [Nat.zero_add]
      change under (e+1) i = .nil
      rw [under,force_eq,force_eq,none]
      rfl
  | succ d ih =>
    rw [Nat.succ_add,under,force_eq,force_eq,under,force_eq,force_eq]
    refine row_congr fun b l r ↦ ?_
    rw [kid_add hi] at r
    have n := kid_nodes hi l r
    exact ih (r.trans_le (kid_top hi)) (by omega)

/-- The cuts with their parts give back the labels below a place. -/
theorem trunk_fill (cut : ℕ → Bool) {d i : ℕ} (hi : i < 60000) (full : 18 ≤ nodes (label i)+d) :
    ((trunk cut d i).crown label).fill (fun j ↦ (branch j).grove label) = under d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [trunk]
    cases cut i with
    | true =>
      have a := under_more 18 (d+1) hi (Nat.le_add_left _ _)
      rw [Nat.add_comm,under_more (d+1) 18 hi full] at a
      exact (trunk_grove 18 i).trans a.symm
    | false =>
      rw [Bool.cond_false,force_eq,force_eq,rowPlot_fill,under,force_eq,force_eq]
      refine row_congr fun b l r ↦ ?_
      rw [kid_add hi] at r
      have n := kid_nodes hi l r
      exact ih (r.trans_le (kid_top hi)) (by omega)

/-- **The plot with its parts is the real tree**, wherever it is cut. -/
theorem trunk_tree (cut : ℕ → Bool) : Plot.tree label (trunk cut 18 0) branch = tree :=
  trunk_fill cut (by decide) (Nat.le_add_left _ _)

/-! ## Its places are stored -/

theorem gapF_lt (n : ℕ) {a : ℕ} (pos : 0 < a) (ha : a < 60000) : gapF n a < 60000 := by
  induction n generalizing a with
  | zero => exact Nat.succ_pos _
  | succ n ih =>
    obtain ⟨x,y⟩ := parts_lt pos ha
    rw [gapF,force_eq]
    rcases Nat.eq_zero_or_pos (pointer 1 a) with z|nz
    · rw [z]
      exact x.trans ha
    rw [Bool.eq_false_iff.mpr fun e ↦ nz.ne' (Nat.beq_eq.mp e),Bool.cond_false]
    exact ih nz (y.trans ha)

theorem rowPlot_inside {below : ℕ → Plot} {m a : ℕ} (pos : 0 < a) (top : a+m ≤ 60000)
    (h : ∀ b, a ≤ b → b < a+m → (below b).inside 60000 = true) : (rowPlot below m a).inside 60000 = true := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [rowPlot,force_eq,Plot.inside,Bool.cond_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,
      Nat.blt_eq]
    exact ⟨⟨⟨by omega,gapF_lt 18 pos (by omega)⟩,h a le_rfl (by omega)⟩,
      ih (by omega) (by omega) fun b l r ↦ h b (by omega) (by omega)⟩

theorem trunk_inside (cut : ℕ → Bool) (d : ℕ) {i : ℕ} (hi : i < 60000) : (trunk cut d i).inside 60000 = true := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [trunk]
    cases cut i with
    | true => rfl
    | false =>
      rw [Bool.cond_false,force_eq,force_eq]
      apply rowPlot_inside (kid_pos hi.le) <;> rw [kid_add hi]
      · exact kid_top hi
      · exact fun b _ r ↦ ih (r.trans_le (kid_top hi))

theorem rowPlot_cuts {below : ℕ → Plot} {m a j : ℕ} (h : j ∈ (rowPlot below m a).cuts) :
    ∃ b, a ≤ b ∧ b < a+m ∧ j ∈ (below b).cuts := by
  induction m generalizing a with
  | zero => exact absurd h List.not_mem_nil
  | succ m ih =>
    rw [rowPlot,force_eq,Plot.cuts,List.mem_append] at h
    rcases h with h|h
    · exact ⟨a,le_rfl,by omega,h⟩
    obtain ⟨b,l,r,h⟩ := ih h
    exact ⟨b,by omega,by omega,h⟩

/-- Cuts stand only where they were asked for. -/
theorem trunk_cuts {cut : ℕ → Bool} {d i j : ℕ} (hi : i < 60000) (h : j ∈ (trunk cut d i).cuts) :
    j < 60000 ∧ cut j = true := by
  induction d generalizing i with
  | zero => exact absurd h List.not_mem_nil
  | succ d ih =>
    rw [trunk] at h
    cases c : cut i with
    | true =>
      rw [c,Bool.cond_true,Plot.cuts,List.mem_singleton] at h
      rw [h]
      exact ⟨hi,c⟩
    | false =>
      rw [c,Bool.cond_false,force_eq,force_eq] at h
      obtain ⟨b,_,r,h⟩ := rowPlot_cuts h
      rw [kid_add hi] at r
      exact ih (r.trans_le (kid_top hi)) h

/-! ## One site by places -/

/-- The place of a label. -/
abbrev place : Forest → Option ℕ := placeBy names widths

/-- What a reader of places asks of the list of labels. -/
theorem suffixes : Suffixes label index.drop index.size 18 where
  zero := label_zero
  live _ pos hi e := pos.ne' ((label_nil hi).mp e)
  down _ pos hi := ⟨drop_lt pos hi,label_promotes pos hi⟩
  small _ hi := label_nodes hi

theorem common_empty (d : ℕ) : commonRates.cap .nil d = (capPos 0 d : ℤ) := by
  rw [← label_zero]
  exact common_cap (by decide) d

section Site
variable {n : ℕ} (D : SiteRecord index 14743 n)

/-- **The premises `safe`, `rows` and `falls` at one site**, from one test for each nonempty place. -/
theorem site_floors (start : StartLaw D.chain D.kept.value)
    (tests : ∀ i, 0 < i → i < 60000 → D.floorOk ratePos i = true) :
    (∀ f ∈ menu.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ Finset.range 5,
      0 ≤ ((D.data place).floors commonRates).slack mode f d) ∧
    (∀ f ∈ menu.labels, rowOk ((D.data place).floors commonRates) (D.data place).kept f = true) ∧
    ∀ f ∈ menu.labels, fallOk ((D.data place).floors commonRates) f = true :=
  D.floors_ok index_law suffixes (fun _ hi ↦ label_found hi) (fun _ hf ↦ mem_menu.mp hf)
    (fun b _ hi d _ ↦ (common_rate b hi d).symm) start tests

/-- **The premise `walks` at one site and mode.** The trunk is walked once and each branch from its own entry
state, all by places and in natural numbers. The cuts are free. -/
theorem site_walk (start : StartLaw D.chain D.kept.value)
    (tests : ∀ i, 0 < i → i < 60000 → D.floorOk ratePos i = true) {picks : PickTable ℕ} {T : RunTable}
    {keep own : ℕ → ℕ} {due : ℕ → ℤ} (owns : ∀ i, (keep i : ℤ)+due i = own i)
    (dues : Dues label 60000 widths picks.paid T D.bills (fun i ↦ (keep i : ℤ)) due) (cut : ℕ → Bool) {mode : Bool}
    {entry : ℕ → NatState}
    (first : (trunk cut 18 0).walkN (D.natTable ratePos upperPos keep own (capPos 0) 18) mode entry (none,[]) = true)
    (rest : ∀ i ∈ (trunk cut 18 0).cuts,
      (branch i).walkN (D.natTable ratePos upperPos keep own (capPos 0) 18) mode entry (entry i) = true) :
    tree.walk commonRates ((D.data place).floors commonRates) D.chain ((D.data place).charges widths picks T) mode
      (none,[]) = true := by
  have rates : ∀ b, ∀ i < index.size, ∀ d ≤ 4, (ratePos b i d : ℤ) = commonRates.rate b (label i) d :=
    fun b _ hi d _ ↦ (common_rate b hi d).symm
  have uppers : ∀ i < index.size, ∀ d ≤ 4, (upperPos i d : ℤ) = commonRates.upper (label i) d :=
    fun _ hi d _ ↦ (common_upper hi d).symm
  have found : ∀ i < index.size, place (label i) = some i := fun _ hi ↦ label_found hi
  have up : (trunk cut 18 0).inside index.size = true := trunk_inside cut 18 (by decide)
  have down : ∀ i ∈ (trunk cut 18 0).cuts, (branch i).inside index.size = true :=
    fun _ hi ↦ trunk_inside _ 18 (trunk_cuts (by decide) hi).1
  have h := D.walks_ok index_law suffixes found rates uppers start tests (fun d _ ↦ common_empty d) owns dues up down
    first rest
  rw [← trunk_tree cut]
  exact Plot.walk_tree suffixes (D.table_agrees suffixes found rates uppers dues) up down h.1 h.2

end Site

end Domino.Motif.Bind.Rule.Real
