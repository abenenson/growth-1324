module

public import Growth1324.Lower.MaskedJoins.Queue

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open TreeGaps Growth1324.Forest.Trace BlockRenewal
open scoped ENNReal Classical
noncomputable section

def vol {α : Type} (P : α → Prop) (w : α → ℝ≥0∞) :=
  ∑' a, if P a then w a else 0

theorem vol_sub {α : Type} (P : α → Prop) (w : α → ℝ≥0∞) :
    vol P w = ∑' a : Subtype P, w a.val := by
  exact (tsum_subtype (s := {a | P a}) w).symm

theorem vol_map {α β : Type} {P : α → Prop} {Q : β → Prop}
    (f : α → β) (w : β → ℝ≥0∞) (ok : ∀ a, P a → Q (f a))
    (inj : ∀ a b, P a → P b → f a = f b → a = b)
    (sur : ∀ b, Q b → ∃ a, P a ∧ f a = b) :
    vol Q w = vol P (fun a => w (f a)) := by
  let g : Subtype P → Subtype Q := fun a => ⟨f a.val,ok _ a.property⟩
  have h : Function.Bijective g := by
    refine ⟨fun a b e => Subtype.ext (inj _ _ a.property b.property (congrArg Subtype.val e)), ?_⟩
    intro b
    obtain ⟨a,p,e⟩ := sur b.val b.property
    exact ⟨⟨a,p⟩,Subtype.ext e⟩
  rw [vol_sub,vol_sub]
  exact ((Equiv.ofBijective g h).tsum_eq (fun b => w b.val)).symm

theorem vol_congr {α : Type} {P Q : α → Prop} {w u : α → ℝ≥0∞}
    (eq : ∀ a, P a ↔ Q a) (same : ∀ a, P a → w a = u a) :
    vol P w = vol Q u := by
  apply tsum_congr
  intro a
  by_cases h : P a
  · simp [h,(eq a).mp h,same a h]
  · simp [h,← eq a]

theorem vol_scale {α : Type} (P : α → Prop) (w : α → ℝ≥0∞) (c : ℝ≥0∞) :
    vol P (fun a => c * w a) = c * vol P w := by
  rw [vol_sub,vol_sub,ENNReal.tsum_mul_left]

theorem vol_empty {α : Type} {P : α → Prop} {w : α → ℝ≥0∞} (h : ∀ a, ¬P a) :
    vol P w = 0 := by simp [vol,h]

def bill (h : ℝ) (A H G : Forest) (s : Bits) := ENNReal.ofReal (charge h A H G s)
def live (h : ℝ) (A H G : Forest) (E : ℕ → Prop) (p : Bool) :=
  vol (Accept A H G E p) (bill h A H G)
def rest (h : ℝ) (A H G : Forest) (E : ℕ → Prop) (p : Bool) :=
  vol (Continue A H G E p) (bill h A H G)
def first (h : ℝ) (A H G : Forest) (E : ℕ → Prop) (p x : Bool) :=
  vol (fun s => s[0]? = some x ∧ Accept A H G E p s) (bill h A H G)

variable {A H G D : Forest} {E E' : ℕ → Prop} {p : Bool} {h : ℝ}

theorem first_y (hh : 0 < h) (sub : ∀ n, E n → Boundary (node D :: G) n)
    (sh : ∀ n, E (half (node D)+n) ↔ E' n) :
    first h A H (node D::G) E p false =
      ENNReal.ofReal (offset h A) * ∑' d : Segment A H,
        if d.child = D then rest h d.active d.tail G E' true else 0 := by
  let P : Segment A H × Bits → Prop := fun z =>
    z.1.child = D ∧ Continue z.1.active z.1.tail G E' true z.2
  unfold first
  rw [vol_map (P := P) (fun z => z.1.letters ++ z.2) _ ?_ ?_ ?_]
  · unfold vol
    rw [tsum_prod',← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro d
    by_cases eq : d.child = D
    · subst D
      have nn : 0 ≤ offset h A := by unfold offset; split <;> positivity
      simp only [P,true_and,ite_true,rest,vol,bill,d.price hh.ne',ENNReal.ofReal_mul nn,
        ← ENNReal.tsum_mul_left,mul_ite,mul_zero]
    · simp [P,eq]
  · rintro ⟨d,v⟩ ⟨e,c⟩
    change d.child = D at e
    subst D
    exact d.assemble sub sh c p
  · rintro ⟨d,v⟩ ⟨r,s⟩ ⟨e,_⟩ ⟨f,_⟩ w
    have u := Segment.unique (d := d) (r := r) (v := v) (s := s) (e.trans f.symm) w
    exact Prod.ext u.1 u.2
  · rintro s ⟨a,b⟩
    obtain ⟨d,v,e,w,c⟩ := Segment.decompose sub sh a b
    exact ⟨(d,v),⟨e,c⟩,w⟩

end
end Growth1324.Lower.MaskedJoins
