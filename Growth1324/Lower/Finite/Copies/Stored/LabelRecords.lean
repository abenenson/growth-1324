module

public import Growth1324.Lower.Finite.Copies.Scaled.ScaledAssignment
public import Growth1324.Lower.Finite.Copies.Stored.BoundRecords

/-! # One checked record for each label

A record carries its own label, the index of its source, the deleted gaps in
the numbering of the label, the gaps kept and the rounded factor. The test
recomputes the path from the deletion order and checks the mask, remaining code and factor using the
label. Records are found by label. Their order on the sheet has no meaning.

The sheet yields copies, prices, and the assignment. What it takes from
outside are the source codes in the order of their indices, the original tests
of the sources and the menu that lists the labels.
-/
@[expose] public section
namespace Domino.Motif
open Forest Checker.Direct.Cuts

/-- The code of a forest, read from its gaps. -/
def digits (f : Forest) : List ℕ := ((Context.gaps f ++ [f]).drop 1).map nodes

theorem code_digits (f : Forest) : Context.code f = digits f := by
  have len : (digits f).length = nodes f := by simp [digits,Context.gap_length]
  refine Context.ext_width ((Context.code_length f).trans len.symm) fun i hi ↦ ?_
  rw [Context.code_length] at hi
  cases i with
  | zero => rfl
  | succ i =>
    have h : i+1 < (Context.gaps f ++ [f]).length := by
      rw [List.length_append,Context.gap_length,List.length_singleton]
      omega
    have h' : 1+i < (Context.gaps f ++ [f]).length := by omega
    rw [Context.gap_width (List.getElem?_eq_getElem h)]
    simp only [Checker.Direct.width,digits,Nat.add_one_ne_zero,beq_iff_eq,ite_false,
      Nat.add_sub_cancel,List.getElem?_map,List.getElem?_drop,List.getElem?_eq_getElem h',
      Option.map_some,Option.getD_some]
    exact congrArg nodes (by simp only [Nat.add_comm 1 i])

end Domino.Motif

namespace Domino.Checker.Direct.Cuts.Copy
open Jump Jump.Prices
noncomputable section

instance (p : Code) : Decidable (Whole p) :=
  inferInstanceAs (Decidable (clip p 1 = p ∧ width p p.length = p.length))

/-- One record. The gaps in `order` and `kept` are numbered in the label. -/
structure Line where
  label : Code
  source : ℕ
  order : List ℕ
  kept : List ℕ
  tick : ℕ
deriving DecidableEq

variable {S lo hi : ℕ} {codes : List Code}

namespace Line

/-- The deletions, each numbered in the code at hand. -/
def path (e : Line) : List ℕ := current [] e.order

/-- The source code. An index outside the list reads the empty code. -/
def reads (codes : List Code) (e : Line) : Code := codes.getD e.source []

/-- The test of one record. Label and source are not empty, the deleted gaps
are interior and distinct, the mask is their complement, the source serves what
is left at equal length, and the stored factor is the floor after every step. -/
def Good (S lo hi : ℕ) (codes : List Code) (e : Line) : Prop :=
  (e.label ≠ [] ∧ Whole e.label) ∧
  (e.order.Nodup ∧ ∀ k ∈ e.order, 0 < k ∧ k < e.label.length) ∧
  names e.label e.path = e.kept ∧
  (e.reads codes ≠ [] ∧ (e.reads codes).length = (erases e.label e.path).length ∧
    ∀ j ≤ (e.reads codes).length, width (e.reads codes) j ≤ width (erases e.label e.path) j) ∧
  floors S lo hi S e.label e.path = e.tick

instance (S lo hi : ℕ) (codes : List Code) (e : Line) : Decidable (e.Good S lo hi codes) :=
  inferInstanceAs (Decidable ((e.label ≠ [] ∧ Whole e.label) ∧
    (e.order.Nodup ∧ ∀ k ∈ e.order, 0 < k ∧ k < e.label.length) ∧
    names e.label e.path = e.kept ∧
    (e.reads codes ≠ [] ∧ (e.reads codes).length = (erases e.label e.path).length ∧
      ∀ j ≤ (e.reads codes).length,
        width (e.reads codes) j ≤ width (erases e.label e.path) j) ∧
    floors S lo hi S e.label e.path = e.tick))

variable {e : Line}

theorem Good.interior (h : e.Good S lo hi codes) : inner e.label e.path = true :=
  inner_of_order h.2.1.1 h.2.1.2

theorem Good.lt (h : e.Good S lo hi codes) : e.source < codes.length := by
  by_contra n
  refine h.2.2.2.1.1 ?_
  rw [reads,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt n)]
  rfl

/-- The mask and the list of deletions are complements within the label. -/
theorem Good.mask (h : e.Good S lo hi codes) (j : ℕ) :
    j ∈ e.kept ↔ j ≤ e.label.length ∧ j ∉ e.order := by
  rw [← h.2.2.1]
  exact mem_names h.2.1.1 h.2.1.2

variable {b : Prices (Fin codes.length)} (named : ∀ i, b.code i = codes.getD i [])

/-- A record that passes, as a recorded copy. The label is its shape. -/
def copy (e : Line) (h : e.Good S lo hi codes) : GapStep.Copy b.code where
  shape := e.label
  path := e.path
  index := ⟨e.source,h.lt⟩
  whole := h.1.2
  valid := (legal_iff _ _).mpr h.interior
  serves := by
    rw [named,source_eq]
    refine .inr ⟨?_,h.2.2.2.1.2⟩
    rw [← source_eq]
    exact GapStep.source_whole _ h.1.2 ((legal_iff _ _).mpr h.interior)

theorem copy_guard (h : e.Good S lo hi codes) : Guard (e.copy named h) :=
  ⟨h.1.1,by
    change b.code ⟨e.source,h.lt⟩ ≠ []
    rw [named]
    exact h.2.2.2.1.1⟩

end Line

/-- Records that all pass, no two with the same label. -/
structure Sheet (S lo hi : ℕ) (codes : List Code) where
  rows : List Line
  good : ∀ e ∈ rows, e.Good S lo hi codes
  labels : (rows.map Line.label).Nodup

namespace Sheet
variable (s : Sheet S lo hi codes) {p : Code}

theorem row_good (i : Fin s.rows.length) : s.rows[i].Good S lo hi codes :=
  s.good _ (List.getElem_mem i.2)

/-! ### Records are found by label -/

/-- The record of a label. The outer option says whether there is one. -/
def pick (p : Code) : Option (Option (Fin s.rows.length)) :=
  ((List.finRange s.rows.length).find? fun i ↦ decide (s.rows[i].label = p)).map some

theorem pick_label {t : Option (Fin s.rows.length)} (h : s.pick p = some t) :
    ∃ i, t = some i ∧ s.rows[i].label = p := by
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i,rfl,by simpa using List.find?_some hi⟩

theorem label_inj {i j : Fin s.rows.length} (h : s.rows[i].label = s.rows[j].label) : i = j := by
  have hi : i.1 < (s.rows.map Line.label).length := by simp
  have hj : j.1 < (s.rows.map Line.label).length := by simp
  exact Fin.ext ((s.labels.getElem_inj_iff (hi := hi) (hj := hj)).mp (by simpa using h))

/-- Every record is found under its own label. -/
theorem pick_row (i : Fin s.rows.length) : s.pick s.rows[i].label = some (some i) := by
  unfold pick
  cases h : (List.finRange s.rows.length).find?
      fun j ↦ decide (s.rows[j].label = s.rows[i].label) with
  | none => exact absurd (List.find?_eq_none.mp h i (List.mem_finRange i)) (by simp)
  | some j =>
    have t : j = i := s.label_inj (by simpa using List.find?_some h)
    rw [t]
    rfl

/-- A label without a record gets no copy. -/
theorem pick_none (h : ∀ e ∈ s.rows, e.label ≠ p) : s.pick p = none := by
  cases e : s.pick p with
  | none => rfl
  | some t =>
    obtain ⟨i,_,hi⟩ := s.pick_label e
    exact absurd hi (h _ (List.getElem_mem i.2))

/-- **The order of the records does not matter.** On a rearranged sheet each
label finds the same record, with the same source, path, mask and factor. -/
theorem order_free (s' : Sheet S lo hi codes) (h : s.rows.Perm s'.rows)
    {i : Fin s.rows.length} (hi : s.pick p = some (some i)) :
    ∃ i', s'.pick p = some (some i') ∧ s'.rows[i'] = s.rows[i] := by
  obtain ⟨j,e,hj⟩ := s.pick_label hi
  obtain rfl := Option.some.inj e
  obtain ⟨n,hn,row⟩ := List.getElem_of_mem (h.mem_iff.mp (List.getElem_mem i.2))
  refine ⟨⟨n,hn⟩,?_,row⟩
  have t := s'.pick_row ⟨n,hn⟩
  rwa [show s'.rows[(⟨n,hn⟩ : Fin s'.rows.length)].label = p from
    (congrArg Line.label row).trans hj] at t

/-! ### The prices of a sheet -/

variable {ι : Type} {g : ℕ} {r : ℝ} (hr : SmallRoot g r) (floor : Floors r S lo hi)
variable {b : Prices (Fin codes.length)} (named : ∀ i, b.code i = codes.getD i [])
variable (seed : Fin codes.length) (empty : b.code seed = [])

/-- One copy for each record, and the seed. -/
def copies : Option (Fin s.rows.length) → GapStep.Copy b.code
  | none => ⟨[],[],seed,whole_nil,trivial,.inl empty⟩
  | some i => s.rows[i].copy named (s.row_good i)

def table : Copies r b (Option (Fin s.rows.length)) :=
  ofPaths hr floor b (s.copies named seed empty)

theorem table_code (i : Fin s.rows.length) :
    (s.table hr floor named seed empty).prices.code (some i) = s.rows[i].label := rfl

theorem table_source (i : Fin s.rows.length) :
    (s.table hr floor named seed empty).src (some i) = ⟨s.rows[i].source,(s.row_good i).lt⟩ := rfl

/-- The budget multiplies the source budget by the stored integer divided by `S`. -/
theorem table_budget (i : Fin s.rows.length) :
    (s.table hr floor named seed empty).prices.budget (some i) =
      s.rows[i].tick / S * b.budget ⟨s.rows[i].source,(s.row_good i).lt⟩ := by
  rw [← (s.row_good i).2.2.2.2]
  rfl

theorem seed_budget :
    (s.table hr floor named seed empty).prices.budget none = b.budget seed :=
  ofPaths_empty hr floor (s.copies named seed empty) (a := none) rfl

theorem table_checked (test : b.Checked (rate g) (den g r)) :
    (s.table hr floor named seed empty).prices.Checked (rate g) (den g r) :=
  ofPaths_checked hr floor b _ test

/-- A record is assigned exactly to whole codes of its own length that are at least as wide. -/
theorem table_assigned (i : Fin s.rows.length) :
    (s.table hr floor named seed empty).prices.Assigned p (some i) ↔
      Whole p ∧ Wider s.rows[i].label p :=
  assigned_iff hr floor (s.copies named seed empty) (a := some i) (s.row_good i).1.1

/-! ### The assignment -/

variable {m : Motif.Menu}

/-- The assignment of a sheet. `menu` says that each label on the sheet
is the code of a label of the menu. -/
def assignment (pos : 0 < b.budget seed) (one : S ≤ lo ∧ S ≤ hi)
    (menu : ∀ e ∈ s.rows, ∃ f ∈ m.labels, Motif.digits f = e.label)
    (live : ∀ i, s.rows[i].label = [1] →
      0 < b.budget ⟨s.rows[i].source,(s.row_good i).lt⟩) :
    Motif.Assignment m (s.table hr floor named seed empty).prices :=
  Motif.copyAssignment (s.table hr floor named seed empty) none rfl
    (s.seed_budget hr floor named seed empty) pos s.pick
    (fun {p t} h ↦ by
      obtain ⟨i,rfl,hi⟩ := s.pick_label h
      obtain ⟨f,hf,e⟩ := menu _ (List.getElem_mem i.2)
      refine ⟨hi,f,hf,?_,(Motif.code_digits f).trans (e.trans hi)⟩
      rintro rfl
      exact (s.row_good i).1.1 (e.symm.trans rfl))
    (fun {t} h ↦ by
      obtain ⟨i,rfl,hi⟩ := s.pick_label h
      exact ofPaths_pos hr floor one (s.copies named seed empty) (a := some i) (live i hi))

/-- **A checked sheet pays.** From the root test and the original tests of
the sources, given valid floors and the seed, menu and positivity conditions of the assignment. -/
theorem assignment_pays (pos : 0 < b.budget seed) (one : S ≤ lo ∧ S ≤ hi)
    (menu : ∀ e ∈ s.rows, ∃ f ∈ m.labels, Motif.digits f = e.label)
    (live : ∀ i, s.rows[i].label = [1] →
      0 < b.budget ⟨s.rows[i].source,(s.row_good i).lt⟩)
    (test : b.Checked (rate g) (den g r)) (p q : Code) :
    let A := s.assignment hr floor named seed empty pos one menu live
    (s.table hr floor named seed empty).prices.charge
      (A.table (rate g) (den g r) p) (A.table (rate g) (den g r) q) ≤
        paired (rate g) (den g r) p q :=
  Motif.Assignment.copy_pays (K := s.table hr floor named seed empty) _ hr test p q

/-! ### Site amounts -/

variable (x : Fin codes.length → ℕ) (trial : Fin codes.length → ℝ)
variable (fits : ∀ i, (x i : ℝ) / S ≤ b.budget i * trial i)

/-- Source bills at one site, carried to the records. They enter the discount
of each copy and never its budget. -/
def sites : SitePay (s.table hr floor named seed empty).prices
    (fun t ↦ trial ((s.table hr floor named seed empty).src t)) :=
  sitePay (s.table hr floor named seed empty).prices lo hi
    (fun t ↦ (s.copies named seed empty t).index) (fun t ↦ (s.copies named seed empty t).shape)
    (fun t ↦ (s.copies named seed empty t).path) (fun _ ↦ rfl) x trial fits

/-- The amount of a record is its source bill times the stored factor, with one
more floor. -/
theorem site_amount (i : Fin s.rows.length) :
    (s.sites hr floor named seed empty x trial fits).amount (some i) =
      (x ⟨s.rows[i].source,(s.row_good i).lt⟩ * s.rows[i].tick / S : ℕ) / S := by
  rw [← (s.row_good i).2.2.2.2]
  rfl

theorem site_seed : (s.sites hr floor named seed empty x trial fits).amount none = x seed / S :=
  congrArg (fun n : ℕ ↦ (n:ℝ)/S) (scaled_nil lo hi floor.scale (x seed) [])

/-- **The amounts in a site proof.** Coordinates and trial points belong
to the sources and are read through the source index. The ledger and the plans
for the resulting discount stay hypotheses, since prices do not imply them. -/
def siteProof {A : Motif.Assignment m (s.table hr floor named seed empty).prices}
    {t : Motif.Frozen m} {X point : Fin codes.length → ℝ} {a : Fin 80}
    (feasible : ∀ i, point i ∈ Transport.box)
    (fits : ∀ i, (x i : ℝ) / S ≤
      b.budget i * Transport.Gibbs.Network.trial (X i - Transport.Gibbs.site a) (point i))
    (localTable : Motif.Frozen m) (common : Motif.SameRates localTable t)
    (chain : Motif.Chain localTable)
    (ledger : Motif.Ledger A (s.sites hr floor named seed empty x _ fits).discount g r chain)
    (plans : Motif.Plans A (s.sites hr floor named seed empty x _ fits).discount g r chain) :
    Motif.SiteProof A g r t (fun i ↦ X ((s.table hr floor named seed empty).src i)) a :=
  Motif.SiteProof.of_amounts
    (point := fun i ↦ point ((s.table hr floor named seed empty).src i))
    (s.sites hr floor named seed empty x _ fits) localTable common chain
    (fun _ ↦ feasible _) ledger plans

end Sheet
end
end Domino.Checker.Direct.Cuts.Copy
