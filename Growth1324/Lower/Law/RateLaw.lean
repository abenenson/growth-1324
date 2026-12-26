module

public import Growth1324.Lower.Law.Context.PromotedSuffix

/-! # The longest listed promoted suffix and its rate bounds -/
@[expose] public section
namespace Domino.Motif
open Forest Checker.Direct.Cuts
noncomputable section

/-- The same menu is used for both modes and all five rates. -/
structure Menu where
  labels : Finset Forest
  empty : .nil ∈ labels
  singleton : .node .nil .nil ∈ labels
  closed : ∀ f ∈ labels, promote f ∈ labels
  internal : ∀ f ∈ labels, ∀ g ∈ Context.gaps f, g ∈ labels

theorem Promotes.split {f g : Forest} (h : Promotes f g) :
    f = g ∨ Promotes (promote f) g := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ ih =>
    rcases ih with rfl|u
    · exact Or.inr (.refl _)
    · exact Or.inr (.step u)

theorem Promotes.empty (f : Forest) : Promotes f .nil := by
  by_cases h : f = .nil
  · subst f
    exact .refl _
  exact (Promotes.step (.refl f)).trans (Promotes.empty (promote f))
termination_by nodes f
decreasing_by exact promote_lt h

namespace Menu
variable (m : Menu)

def label (f : Forest) : Forest :=
  if _h : f ∈ m.labels then f else label (promote f)
termination_by nodes f
decreasing_by
  apply promote_lt
  rintro rfl
  exact absurd m.empty (by assumption)

def hidden (f : Forest) : Bool := decide (f ∉ m.labels)

theorem exact_label {f : Forest} (h : f ∈ m.labels) : m.label f = f := by
  rw [label,dite_eq_left h]

theorem label_spec (f : Forest) :
    m.label f ∈ m.labels ∧ Promotes f (m.label f) ∧
    ∀ g ∈ m.labels, Promotes f g → Promotes (m.label f) g := by
  by_cases h : f ∈ m.labels
  · rw [m.exact_label h]
    exact ⟨h,.refl _,fun _ _ p ↦ p⟩
  have hn : f ≠ .nil := fun e ↦ h (e ▸ m.empty)
  rw [label,dite_eq_right h]
  have p := label_spec (promote f)
  refine ⟨p.1,(Promotes.step (.refl f)).trans p.2.1,fun g hg r ↦ p.2.2 _ hg ?_⟩
  exact r.split.resolve_left fun e ↦ h (e ▸ hg)
termination_by nodes f
decreasing_by exact promote_lt hn

theorem label_ne {f : Forest} (h : f ≠ .nil) : m.label f ≠ .nil := by
  by_cases e : f ∈ m.labels
  · rwa [m.exact_label e]
  rw [label,dite_eq_right e]
  apply label_ne
  cases f with
  | nil => contradiction
  | node c f =>
    cases c with
    | node => simp [promote,join]
    | nil =>
      cases f with
      | nil => exact False.elim (e m.singleton)
      | node => simp [promote,join]
termination_by nodes f
decreasing_by exact promote_lt h

/-- Reconstruct an earlier gap in the retained label. In either mode
the true recorded label still promotes to the local description. In
mode zero or at a nonroot both the label and mode are determined. -/
theorem reconstruct (f : Forest) {i : ℕ} (hi : i < nodes (m.label f)) :
    ∃ p q : Context.Entry, (Context.trace (m.label f))[i]? = some p ∧
      (Context.trace f)[nodes f - nodes (m.label f) + i]? = some q ∧
      p.2 ∈ m.labels ∧ Promotes (m.label q.2) p.2 ∧
      (m.hidden f = false ∨ p.1 = false → m.label q.2 = p.2 ∧ m.hidden q.2 = false) := by
  obtain ⟨p,q,hp,hq,prom,ex⟩ := Context.entry (m.label_spec f).2.1 hi
  have mem : p.2 ∈ m.labels := m.internal _ (m.label_spec f).1 _
    (List.mem_map_of_mem (List.mem_of_getElem? hp))
  refine ⟨p,q,hp,hq,mem,(m.label_spec q.2).2.2 _ mem prom,?_⟩
  intro g
  have eq : q = p := by
    rcases g with g|g
    · have t : f ∈ m.labels := by simpa [hidden] using g
      rw [m.exact_label t] at hp hq
      rw [Nat.sub_self,zero_add] at hq
      exact Option.some.inj (hq.symm.trans hp)
    · exact ex g
  rw [eq]
  exact ⟨m.exact_label mem,by simp [hidden,mem]⟩

end Menu

/-- Pointwise bounds for one site. A frozen floor concerns the residual
at that site, and a ceiling concerns the common rate. -/
structure Frozen (m : Menu) where
  rate : Bool → Forest → ℕ → ℝ
  slack : Bool → Forest → ℕ → ℝ
  upper : Forest → ℕ → ℝ
  lower : Forest → ℕ → ℝ
  cap : Forest → ℕ → ℝ
  base : ℝ
  positive : 0 < base
  above : ∀ b f, f ∈ m.labels → ∀ d, base ≤ rate b f d
  virtual : ∀ b d, rate b .nil d = base
  tail : ∀ b f, f ∈ m.labels → ∀ d, 4 < d → rate b f d = base
  bounded : ∀ b f, f ∈ m.labels → ∀ d ≤ 4,
    rate b f d ≤ upper f d ∧ rate b f d ≤ cap f d ∧ lower f d ≤ slack b f d
  promotion : ∀ f ∈ m.labels, ∀ d ≤ 4,
    upper f d ≤ upper (promote f) d ∧ cap f d ≤ cap (promote f) d ∧
    lower (promote f) d ≤ lower f d
  falling : ∀ i j, 0 < i → i ≤ j → j ≤ 4 → cap .nil j ≤ cap .nil i

namespace Frozen
variable {m : Menu} (t : Frozen m)

def actual (f : Forest) := t.rate (m.hidden f) (m.label f)
def certified (f : Forest) := t.slack (m.hidden f) (m.label f)

theorem extend {f g : Forest} (h : Promotes f g) (hf : f ∈ m.labels) {d : ℕ}
    (hd : d ≤ 4) : g ∈ m.labels ∧ t.upper f d ≤ t.upper g d ∧
      t.cap f d ≤ t.cap g d ∧ t.lower g d ≤ t.lower f d := by
  induction h with
  | refl => exact ⟨hf,le_rfl,le_rfl,le_rfl⟩
  | @step g _ ih =>
    obtain ⟨u,c,l⟩ := t.promotion g ih.1 d hd
    exact ⟨m.closed g ih.1,ih.2.1.trans u,ih.2.2.1.trans c,l.trans ih.2.2.2⟩

/-- A retained description suffices for both envelope directions. -/
theorem context {f g : Forest} (h : Promotes (m.label f) g) {d : ℕ} (hd : d ≤ 4) :
    t.actual f d ≤ t.upper g d ∧ t.actual f d ≤ t.cap g d ∧
    t.lower g d ≤ t.certified f d := by
  have hf := (m.label_spec f).1
  obtain ⟨u,c,l⟩ := t.bounded (m.hidden f) _ hf d hd
  obtain ⟨_,v,w,q⟩ := t.extend h hf hd
  exact ⟨u.trans v,c.trans w,q.trans l⟩

theorem known {f : Forest} (h : f ∈ m.labels) :
    t.actual f = t.rate false f ∧ t.certified f = t.slack false f := by
  simp [actual,certified,Menu.hidden,h,m.exact_label h]

theorem actual_pos (f : Forest) (d : ℕ) : 0 < t.actual f d :=
  t.positive.trans_le (t.above _ _ (m.label_spec f).1 d)

/-- A lower bound on the depth is sufficient before a trigger is identified.
In particular depths beyond four are covered by the virtual row. -/
theorem unknown (f : Forest) {i j : ℕ} (hi : 0 < i) (hj : i ≤ j) :
    t.actual f j ≤ if i ≤ 4 then t.cap .nil i else t.base := by
  by_cases h : j ≤ 4
  · rw [ite_eq_left (hj.trans h)]
    exact (t.context (f := f) (Promotes.empty _) h).2.1.trans (t.falling i j hi hj h)
  rw [actual,t.tail _ _ (m.label_spec f).1 _ (lt_of_not_ge h)]
  split
  · rename_i ht
    have e := (t.bounded false .nil m.empty i ht).2.1
    rwa [t.virtual] at e
  · exact le_rfl

/-- At every depth these are the exact and censored rates used by
the logarithmic disjoint-cylinder calculation. -/
def rates (d : ℕ) : Rates where
  labels := m.labels
  empty := m.empty
  closed := m.closed
  T f := t.rate true (m.label f) d
  r f := t.rate false (m.label f) d
  pos f := t.positive.trans_le (t.above _ _ (m.label_spec f).1 _)
  rp f := t.positive.trans_le (t.above _ _ (m.label_spec f).1 _)

theorem ceiling (d : ℕ) (f : Forest) :
    (t.rates d).ceiling f = t.rate true (m.label f) d := by
  by_cases h : f ∈ m.labels
  · exact (t.rates d).ceiling_eq f h
  have hn : f ≠ .nil := fun e ↦ h (e ▸ m.empty)
  rw [Rates.ceiling,dite_eq_right (show f ∉ (t.rates d).labels from h),
    Menu.label,dite_eq_right h]
  exact ceiling d (promote f)
termination_by nodes f
decreasing_by exact promote_lt hn

theorem actual_eq (d : ℕ) (f : Forest) : t.actual f d = (t.rates d).rate f := by
  rw [Rates.rate,t.ceiling]
  by_cases h : f ∈ m.labels
  · rw [ite_eq_left (show f ∈ (t.rates d).labels from h)]
    simp [actual,Menu.hidden,h,rates]
  · rw [ite_eq_right (show f ∉ (t.rates d).labels from h)]
    simp [actual,Menu.hidden,h]

end Frozen
end
end Domino.Motif
