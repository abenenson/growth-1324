module

public import Growth1324.Lower.Finite.Copies.Scaled.SmallestLabel
public import Mathlib.Order.Filter.AtTopBot.Finset

/-! # One inserted gap in the joint forest series

`ker` sums forests by the smallest label on each side. Its root split is a
recursion with nonnegative terms, bounded below for the infinite series and
above for every finite layer. Deleting gap `e` from `p` leaves a code `c`,
and an induction on the layers of `c` carries one factor across the gap.
The inserted gap gives `C` alone. The larger factor also uses the next gap when it reaches back.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.GapStep
open Forest Finset Filter Topology
noncomputable section

/-- Entries indexed by an interval of gaps on each side. -/
abbrev Fam := ℕ → ℕ → ℕ → ℕ → ℝ

/-- All smallest labels from `l` on. -/
def row (X : Fam) (l m a b : ℕ) := ∑ v ∈ Ico l (m+1), X v m a b

def drop (q : Code) (X : Fam) (l k u b : ℕ) := ∑ j ∈ span q u b, X l k u j

def conv (p q : Code) (X : Fam) (l m a b : ℕ) :=
  ∑ k ∈ span p l m, ∑ u ∈ Ico a (b+1), row X k m a u * drop q X l k u b

def seed (l m a b : ℕ) : ℝ := if l = m ∧ a = b then 1 else 0

def cell (z : ℝ) (p q : Code) (l m a b : ℕ) (F : Forest) : ℝ :=
  z^nodes F * (touch p F l m:ℝ) * meet q F a b

def lay (z : ℝ) (p q : Code) (s : Finset Forest) : Fam :=
  fun l m a b ↦ ∑ F ∈ s, cell z p q l m a b F

def ker (z : ℝ) (p q : Code) : Fam := fun l m a b ↦ ∑' F, cell z p q l m a b F

variable {z : ℝ} {p q c : Code} {l m a b e k : ℕ}

theorem cell_nn (hz : 0 ≤ z) (F : Forest) : 0 ≤ cell z p q l m a b F :=
  mul_nonneg (mul_nonneg (pow_nonneg hz _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem lay_nn (hz : 0 ≤ z) (s : Finset Forest) (l m a b : ℕ) : 0 ≤ lay z p q s l m a b :=
  sum_nonneg fun F _ ↦ cell_nn hz F

theorem ker_nn (hz : 0 ≤ z) (l m a b : ℕ) : 0 ≤ ker z p q l m a b :=
  tsum_nonneg fun F ↦ cell_nn hz F

theorem row_nn {X : Fam} (nx : ∀ l m a b, 0 ≤ X l m a b) (l m a b : ℕ) : 0 ≤ row X l m a b :=
  sum_nonneg fun _ _ ↦ nx _ _ _ _

theorem drop_nn {X : Fam} (nx : ∀ l m a b, 0 ≤ X l m a b) (l k u b : ℕ) : 0 ≤ drop q X l k u b :=
  sum_nonneg fun _ _ ↦ nx _ _ _ _

theorem row_self (X : Fam) (m a b : ℕ) : row X m m a b = X m m a b := by simp [row]

/-! ### The root split on finite sets of forests -/

private theorem swap (s : Finset Forest) (I J : Finset ℕ) (G : Forest → ℕ → ℕ → ℝ) :
    ∑ x ∈ s, ∑ k ∈ I, ∑ u ∈ J, G x k u = ∑ k ∈ I, ∑ u ∈ J, ∑ x ∈ s, G x k u :=
  sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)

private theorem row_lay (z : ℝ) (p q : Code) (s : Finset Forest) (k m a u : ℕ) :
    row (lay z p q s) k m a u = ∑ F ∈ s,
      z^nodes F * ((∑ v ∈ Ico k (m+1), touch p F v m : ℕ):ℝ) * meet q F a u := by
  unfold row lay
  rw [sum_comm]
  refine sum_congr rfl fun F _ ↦ ?_
  simp only [cell,Nat.cast_sum,mul_sum,sum_mul]

private theorem drop_lay (z : ℝ) (p q : Code) (s : Finset Forest) (l k u b : ℕ) :
    drop q (lay z p q s) l k u b = ∑ F ∈ s,
      z^nodes F * (touch p F l k:ℝ) * ((∑ j ∈ span q u b, meet q F u j : ℕ):ℝ) := by
  unfold drop lay
  rw [sum_comm]
  refine sum_congr rfl fun F _ ↦ ?_
  simp only [cell,Nat.cast_sum,mul_sum]

private theorem cell_node (z : ℝ) (p q : Code) (l m a b : ℕ) (f d : Forest) :
    cell z p q l m a b (.node d f) = ∑ k ∈ span p l m, ∑ u ∈ Ico a (b+1),
      z * ((z^nodes f * ((∑ v ∈ Ico k (m+1), touch p f v m : ℕ):ℝ) * meet q f a u) *
        (z^nodes d * (touch p d l k:ℝ) * ((∑ j ∈ span q u b, meet q d u j : ℕ):ℝ))) := by
  rw [cell,touch,meet,Nat.cast_sum,Nat.cast_sum,mul_sum (span p l m),sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Nat.cast_mul,Nat.cast_mul,nodes,pow_succ,pow_add]
  ring

theorem lay_square (z : ℝ) (p q : Code) (s : Finset Forest) (l m a b : ℕ) :
    lay z p q (square s) l m a b = seed l m a b + z * conv p q (lay z p q s) l m a b := by
  change ∑ F ∈ square s, cell z p q l m a b F = _
  rw [sum_square]
  congr 1
  · by_cases h : l = m <;> by_cases t : a = b <;> simp [cell,touch,meet,nodes,seed,h,t]
  simp_rw [cell_node]
  refine (sum_congr rfl fun f _ ↦ swap s _ _ _).trans ((swap s _ _ _).trans ?_)
  rw [conv,mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [row_lay,drop_lay,sum_mul_sum,mul_sum]
  exact sum_congr rfl fun f _ ↦ (mul_sum _ _ _).symm

theorem lay_next (hz : 0 ≤ z) (K l m a b : ℕ) :
    lay z p q (layer (K+1)) l m a b ≤
      seed l m a b + z * conv p q (lay z p q (layer K)) l m a b := by
  rw [← lay_square]
  exact sum_le_sum_of_subset_of_nonneg (layer_upper K) fun F _ _ ↦ cell_nn hz F

/-! ### The infinite series satisfies the same split from below -/

variable {g : ℕ} {r : ℝ}

theorem rate_nn (g : ℕ) : 0 ≤ rate g := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def turn : Forest ≃ Forest := ⟨mirror,mirror,mirror_mirror,mirror_mirror⟩

theorem cell_summable (hr : SmallRoot g r) (hp : Normal p) (hq : Whole q)
    (hm : m ≤ p.length) (hb : b ≤ q.length) : Summable (cell (rate g) p q l m a b) := by
  have h := turn.summable_iff.mpr (joint_sum hr hp hq).summable
  refine Summable.of_nonneg_of_le (fun F ↦ cell_nn (rate_nn g) F) (fun F ↦ ?_) h
  change _ ≤ rate g^nodes F.mirror * (allAt p F.mirror.mirror:ℝ) * allAt q F.mirror
  rw [nodes_mirror,mirror_mirror]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (touch_le F hm))
    (pow_nonneg (rate_nn g) _)) (Nat.cast_le.mpr (meet_le F hb)) (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (rate_nn g) _) (Nat.cast_nonneg _))

theorem layers : Tendsto layer atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ h ↦ layer_sub h) fun F ↦
    ⟨nodes F+1,mem_layer.mpr (Nat.lt_succ_self _)⟩

theorem lay_tendsto (hr : SmallRoot g r) (hp : Normal p) (hq : Whole q)
    (hm : m ≤ p.length) (hb : b ≤ q.length) :
    Tendsto (fun K ↦ lay (rate g) p q (layer K) l m a b) atTop
      (𝓝 (ker (rate g) p q l m a b)) := by
  have h := (cell_summable (l := l) (a := a) hr hp hq hm hb).hasSum
  rw [HasSum,SummationFilter.unconditional_filter] at h
  exact h.comp layers

theorem ker_super (hr : SmallRoot g r) (hp : Normal p) (hq : Whole q)
    (hm : m ≤ p.length) (hb : b ≤ q.length) :
    seed l m a b + rate g * conv p q (ker (rate g) p q) l m a b ≤ ker (rate g) p q l m a b := by
  have t : Tendsto (fun K ↦ seed l m a b +
      rate g * conv p q (lay (rate g) p q (layer K)) l m a b) atTop
      (𝓝 (seed l m a b + rate g * conv p q (ker (rate g) p q) l m a b)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    unfold conv row drop
    refine tendsto_finsetSum _ fun k hk ↦ tendsto_finsetSum _ fun u hu ↦ ?_
    have hk := (mem_span.mp hk).1.2
    have hu := Nat.le_of_lt_succ (mem_Ico.mp hu).2
    refine (tendsto_finsetSum _ fun v _ ↦ ?_).mul (tendsto_finsetSum _ fun j hj ↦ ?_)
    · exact lay_tendsto hr hp hq hm (hu.trans hb)
    · exact lay_tendsto hr hp hq (hk.trans hm) ((mem_span.mp hj).1.2.trans hb)
  refine le_of_tendsto' t fun K ↦ ?_
  rw [← lay_square]
  exact (cell_summable hr hp hq hm hb).sum_le_tsum _ fun F _ ↦ cell_nn (rate_nn g) F

/-! ### Skipping one gap -/

/-- Gap `j` of the shorter code, as a gap of the longer one. Gap `e` is new. -/
def skip (e j : ℕ) := if j < e then j else j+1

theorem skip_lt {j : ℕ} (h : j < e) : skip e j = j := ite_eq_left h
theorem skip_ge {j : ℕ} (h : e ≤ j) : skip e j = j+1 := ite_eq_right (Nat.not_lt.mpr h)

theorem le_skip (e j : ℕ) : j ≤ skip e j := by
  unfold skip
  split <;> omega

theorem skip_strict (e : ℕ) : StrictMono (skip e) := by
  intro i j h
  unfold skip
  split <;> split <;> omega

/-- `p` has the gaps of `c` and one more at `e`, with no old barrier tighter.
For normal codes and `e` beyond the last gap this is the relation `Wider`. -/
structure Slot (e : ℕ) (c p : Code) : Prop where
  size : p.length = skip e c.length
  loose : ∀ j ≤ c.length, low p (skip e j) ≤ skip e (low c j)

theorem Slot.within (h : Slot e c p) {j : ℕ} (hj : j ≤ c.length) : skip e j ≤ p.length :=
  ((skip_strict e).monotone hj).trans_eq h.size.symm

theorem Slot.reach (h : Slot e c p) (hm : m ≤ c.length) (hk : k ∈ span c l m) :
    skip e k ∈ span p (skip e l) (skip e m) := by
  obtain ⟨⟨s,t⟩,d⟩ := mem_span.mp hk
  have mono := (skip_strict e).monotone
  exact mem_span.mpr ⟨⟨mono s,mono t⟩,(h.loose k (t.trans hm)).trans (mono d)⟩

theorem inject {f : ℕ → ℕ} (hf : Function.Injective f) {s t : Finset ℕ} {A B : ℕ → ℝ}
    (st : ∀ i ∈ s, f i ∈ t) (h : ∀ i ∈ s, A i ≤ B (f i)) (nn : ∀ j ∈ t, 0 ≤ B j) :
    ∑ i ∈ s, A i ≤ ∑ j ∈ t, B j := by
  have e : ∑ j ∈ s.image f, B j = ∑ i ∈ s, B (f i) := sum_image fun _ _ _ _ h ↦ hf h
  exact (sum_le_sum h).trans (e.ge.trans (sum_le_sum_of_subset_of_nonneg
    (image_subset_iff.mpr st) fun j hj _ ↦ nn j hj))

variable {X Y : Fam}

theorem row_skip (nx : ∀ l m a b, 0 ≤ X l m a b) {l' m' : ℕ} (hl : l' ≤ skip e l)
    (hm : skip e m ≤ m') (h : ∀ v ≤ m, Y v m a b ≤ X (skip e v) m' a b) :
    row Y l m a b ≤ row X l' m' a b := by
  have mono := (skip_strict e).monotone
  refine inject (skip_strict e).injective (fun v hv ↦ ?_) (fun v hv ↦ ?_) fun _ _ ↦ nx _ _ _ _
  · obtain ⟨s,t⟩ := mem_Ico.mp hv
    exact mem_Ico.mpr ⟨hl.trans (mono s),
      Nat.lt_succ_of_le ((mono (Nat.le_of_lt_succ t)).trans hm)⟩
  · exact h v (Nat.le_of_lt_succ (mem_Ico.mp hv).2)

theorem drop_le {l' k' u : ℕ} (h : ∀ j, u ≤ j → j ≤ b → Y l k u j ≤ X l' k' u j) :
    drop q Y l k u b ≤ drop q X l' k' u b :=
  sum_le_sum fun j hj ↦ h j (mem_span.mp hj).1.1 (mem_span.mp hj).1.2

/-- The part of a row below the new gap gains by hypothesis. The part above
gains by the inserted gap itself. -/
theorem row_gain {f : ℝ} (hf : 0 ≤ f) (nx : ∀ l m a b, 0 ≤ X l m a b) (hk : k ≤ e) (em : e ≤ m)
    (emb : ∀ v ≤ m, Y v m a b ≤ X (skip e v) (m+1) a b)
    (low : ∀ v < e, f * Y v m a b ≤ X v (m+1) a b)
    (key : f * row X (e+1) (m+1) a b ≤ row X e (m+1) a b) :
    f * row Y k m a b ≤ row X k (m+1) a b := by
  have s (Z : Fam) {M : ℕ} (hM : e ≤ M+1) :
      row Z k M a b = ∑ v ∈ Ico k e, Z v M a b + row Z e M a b :=
    (sum_Ico_consecutive _ hk hM).symm
  rw [s Y (by omega),s X (by omega),mul_add,mul_sum]
  refine add_le_add (sum_le_sum fun v hv ↦ low v (mem_Ico.mp hv).2) ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hf) key
  exact row_skip nx (skip_ge le_rfl).ge (skip_ge em).le emb

section Induction
variable {Z : ℕ → Fam}

/-- Every layer of the shorter code embeds. -/
theorem embed (hz : 0 ≤ z) (h : Slot e c p) (nx : ∀ l m a b, 0 ≤ X l m a b)
    (nz : ∀ K l m a b, 0 ≤ Z K l m a b) (z0 : ∀ l m a b, Z 0 l m a b = 0)
    (zs : ∀ K l m a b, Z (K+1) l m a b ≤ seed l m a b + z * conv c q (Z K) l m a b)
    (xs : ∀ {l m a b}, m ≤ p.length → b ≤ q.length →
      seed l m a b + z * conv p q X l m a b ≤ X l m a b) (K : ℕ) :
    ∀ {l m a b}, m ≤ c.length → b ≤ q.length → Z K l m a b ≤ X (skip e l) (skip e m) a b := by
  induction K with
  | zero =>
    intro l m a b _ _
    rw [z0]
    exact nx _ _ _ _
  | succ K ih =>
    intro l m a b hm hb
    refine (zs K l m a b).trans (le_trans ?_ (xs (h.within hm) hb))
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ hz)
    · simp only [seed,(skip_strict e).injective.eq_iff]
    unfold conv
    refine inject (skip_strict e).injective (fun k hk ↦ h.reach hm hk) (fun k hk ↦ ?_)
      fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (row_nn nx _ _ _ _) (drop_nn nx _ _ _ _)
    have km := (mem_span.mp hk).1.2
    refine sum_le_sum fun u hu ↦ ?_
    have ub := Nat.le_of_lt_succ (mem_Ico.mp hu).2
    exact mul_le_mul (row_skip nx le_rfl le_rfl fun v _ ↦ ih hm (ub.trans hb))
      (drop_le fun j _ hj ↦ ih (km.trans hm) (hj.trans hb)) (drop_nn (nz K) _ _ _ _)
      (row_nn nx _ _ _ _)

/-- Intervals around the new gap gain the factor `f`. -/
theorem gain {f : ℝ} (hf : 0 ≤ f) (hz : 0 ≤ z) (h : Slot e c p)
    (nx : ∀ l m a b, 0 ≤ X l m a b)
    (nz : ∀ K l m a b, 0 ≤ Z K l m a b) (z0 : ∀ l m a b, Z 0 l m a b = 0)
    (zs : ∀ K l m a b, Z (K+1) l m a b ≤ seed l m a b + z * conv c q (Z K) l m a b)
    (xs : ∀ {l m a b}, m ≤ p.length → b ≤ q.length →
      seed l m a b + z * conv p q X l m a b ≤ X l m a b)
    (key : ∀ {m a b}, e < m → m ≤ p.length → a ≤ b → b ≤ q.length →
      f * row X (e+1) m a b ≤ row X e m a b) (K : ℕ) :
    ∀ {l m a b}, l < e → e ≤ m → m ≤ c.length → a ≤ b → b ≤ q.length →
      f * Z K l m a b ≤ X l (m+1) a b := by
  induction K with
  | zero =>
    intro l m a b _ _ _ _ _
    rw [z0,mul_zero]
    exact nx _ _ _ _
  | succ K ih =>
    intro l m a b le em hm ab hb
    have sm : skip e m = m+1 := skip_ge em
    have mp : m+1 ≤ p.length := sm.symm.trans_le (h.within hm)
    have base {v m a b : ℕ} (hm : m ≤ c.length) (hb : b ≤ q.length) :
        Z K v m a b ≤ X (skip e v) (skip e m) a b := embed hz h nx nz z0 zs xs K hm hb
    refine le_trans (mul_le_mul_of_nonneg_left (zs K l m a b) hf) (le_trans ?_ (xs mp hb))
    have s0 : seed l m a b = 0 := ite_eq_right fun t ↦ by omega
    have s1 : seed l (m+1) a b = 0 := ite_eq_right fun t ↦ by omega
    rw [s0,s1,zero_add,zero_add,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hz
    unfold conv
    rw [mul_sum]
    refine inject (skip_strict e).injective (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (row_nn nx _ _ _ _) (drop_nn nx _ _ _ _)
    · have t := h.reach hm hk
      rwa [skip_lt le,sm] at t
    obtain ⟨⟨lk,km⟩,_⟩ := mem_span.mp hk
    rw [mul_sum]
    refine sum_le_sum fun u hu ↦ ?_
    obtain ⟨au,ub⟩ := mem_Ico.mp hu
    have uq : u ≤ q.length := (Nat.le_of_lt_succ ub).trans hb
    have emb (v : ℕ) (_ : v ≤ m) : Z K v m a u ≤ X (skip e v) (m+1) a u := by
      have t := base (v := v) (a := a) hm uq
      rwa [sm] at t
    rcases Nat.lt_or_ge k e with ke|ek
    · rw [skip_lt ke,← mul_assoc]
      refine mul_le_mul (row_gain hf nx ke.le em emb (fun v hv ↦ ih hv em hm au uq)
        (key (Nat.lt_succ_of_le em) mp au uq)) (drop_le fun j _ hj ↦ ?_)
        (drop_nn (nz K) _ _ _ _) (row_nn nx _ _ _ _)
      have t := base (v := l) (a := u) (km.trans hm) (hj.trans hb)
      rwa [skip_lt le,skip_lt ke] at t
    · rw [skip_ge ek,mul_left_comm]
      refine mul_le_mul (row_skip nx (skip_ge ek).ge sm.le emb) ?_
        (mul_nonneg hf (drop_nn (nz K) _ _ _ _)) (row_nn nx _ _ _ _)
      unfold drop
      rw [mul_sum]
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨uj,jb⟩ := (mem_span.mp hj).1
      exact ih le ek (km.trans hm) uj (jb.trans hb)

end Induction

/-! ### The factor of one gap -/

/-- The small branch of the forest series in unscaled form. -/
structure Root (z C : ℝ) : Prop where
  z0 : 0 ≤ z
  eqn : C = 1 + z*C^2
  one : 1 ≤ C
  two : C < 2

theorem Root.half {C : ℝ} (h : Root z C) : 2*(z*C) < 1 := by
  by_contra t
  have := mul_le_mul_of_nonneg_right (not_lt.mp t) (zero_le_one.trans h.one)
  nlinarith [h.eqn,h.two]

theorem Root.gap {C : ℝ} (h : Root z C) : 0 < 2-C := sub_pos.mpr h.two

/-- The factor of the gap `e` in the code `p` being served. The width test
reads the gap right after `e`. -/
def factor (C : ℝ) (p : Code) (e : ℕ) : ℝ := if 1 ≤ width p (e+1) then (2-C)⁻¹ else C

theorem Root.le_full {C : ℝ} (h : Root z C) : C ≤ (2-C)⁻¹ := by
  rw [le_inv_comm₀ (zero_lt_one.trans_le h.one) h.gap,← one_div,
    le_div_iff₀ (zero_lt_one.trans_le h.one)]
  nlinarith [sq_nonneg (C-1)]

theorem Root.le_factor {C : ℝ} (h : Root z C) (p : Code) (e : ℕ) : C ≤ factor C p e := by
  unfold factor
  split
  · exact h.le_full
  · exact le_rfl

theorem Root.factor_nn {C : ℝ} (h : Root z C) (p : Code) (e : ℕ) : 0 ≤ factor C p e :=
  zero_le_one.trans (h.one.trans (h.le_factor p e))

section Key
variable {C : ℝ}

theorem inner_ge (nx : ∀ l m a b, 0 ≤ X l m a b) (ab : a ≤ b) (l k m : ℕ) :
    row X k m a b * X l k b b ≤ ∑ u ∈ Ico a (b+1), row X k m a u * drop q X l k u b := by
  have t : X l k b b = drop q X l k b b := by rw [drop,span_self,sum_singleton]
  rw [t]
  exact single_le_sum (f := fun u ↦ row X k m a u * drop q X l k u b)
    (fun _ _ ↦ mul_nonneg (row_nn nx _ _ _ _) (drop_nn nx _ _ _ _))
    (mem_Ico.mpr ⟨ab,Nat.lt_succ_self _⟩)

theorem conv_ge (nx : ∀ l m a b, 0 ≤ X l m a b) (ab : a ≤ b) (hk : k ∈ span p l m) :
    row X k m a b * X l k b b ≤ conv p q X l m a b :=
  (inner_ge (q := q) nx ab l k m).trans (single_le_sum
    (f := fun k ↦ ∑ u ∈ Ico a (b+1), row X k m a u * drop q X l k u b)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (row_nn nx _ _ _ _) (drop_nn nx _ _ _ _)) hk)

theorem conv_ge_two (nx : ∀ l m a b, 0 ≤ X l m a b) (ab : a ≤ b) {i j : ℕ} (ij : i ≠ j)
    (hi : i ∈ span p l m) (hj : j ∈ span p l m) :
    row X i m a b * X l i b b + row X j m a b * X l j b b ≤ conv p q X l m a b := by
  refine (add_le_add (inner_ge (q := q) nx ab l i m) (inner_ge (q := q) nx ab l j m)).trans ?_
  rw [← sum_pair (f := fun k ↦ ∑ u ∈ Ico a (b+1), row X k m a u * drop q X l k u b) ij]
  exact sum_le_sum_of_subset_of_nonneg (insert_subset hi (singleton_subset_iff.mpr hj))
    fun _ _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (row_nn nx _ _ _ _) (drop_nn nx _ _ _ _)

variable (R : Root z C) (nx : ∀ l m a b, 0 ≤ X l m a b)
  (xs : ∀ {l m a b}, m ≤ p.length → b ≤ q.length →
    seed l m a b + z * conv p q X l m a b ≤ X l m a b)
include R nx xs

/-- One gap alone carries at least the whole forest series. -/
theorem diag {j t : ℕ} (hj : j ≤ p.length) (ht : t ≤ q.length) : C ≤ X j j t t := by
  have h := xs (l := j) (a := t) hj ht
  have d := conv_ge (p := p) (q := q) (l := j) (m := j) (k := j) nx (le_refl t)
    (by rw [span_self]; exact mem_singleton_self _)
  rw [row_self] at d
  rw [seed,ite_eq_left ⟨rfl,rfl⟩] at h
  have h' := (add_le_add_right (mul_le_mul_of_nonneg_left d R.z0) 1).trans h
  have nn := nx j j t t
  generalize X j j t t = D at h' nn ⊢
  by_contra s
  have s := not_le.mp s
  have small : z*(C+D) < 1 := by
    have := mul_le_mul_of_nonneg_left s.le R.z0
    nlinarith [R.half]
  nlinarith [mul_pos (sub_pos.mpr s) (sub_pos.mpr small),R.eqn]

omit R nx in
theorem row_succ (hm : e < m) (hp : m ≤ p.length) (hb : b ≤ q.length) :
    row X (e+1) m a b + z * conv p q X e m a b ≤ row X e m a b := by
  have x : row X e m a b = X e m a b + row X (e+1) m a b :=
    sum_eq_sum_Ico_succ_bot (by omega) _
  have h := xs (l := e) (a := a) hp hb
  have s : seed e m a b = 0 := ite_eq_right fun t ↦ by omega
  rw [s,zero_add] at h
  linarith

/-- Roots at the new gap alone give the factor `C`, with no width test. -/
theorem key_plain (hm : e < m) (hp : m ≤ p.length) (ab : a ≤ b) (hb : b ≤ q.length) :
    C * row X (e+1) m a b ≤ row X e m a b := by
  have h := row_succ xs (a := a) hm hp hb
  have d := conv_ge (p := p) (q := q) nx ab
    (mem_span.mpr ⟨⟨le_refl e,hm.le⟩,low_le p e⟩)
  have D := diag R nx xs (hm.le.trans hp) hb
  have x0 := row_nn nx e m a b
  have t := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left D x0).trans d) R.z0
  have u := mul_le_mul_of_nonneg_left (t.trans (le_sub_iff_add_le'.mpr h))
    (zero_le_one.trans R.one)
  nlinarith [congrArg (row X e m a b * ·) R.eqn]

/-- The two gaps `e` and `e+1` together, when the second reaches the first. -/
theorem pair_cell (hw : 1 ≤ width p (e+1)) (hp : e+1 ≤ p.length) {t : ℕ} (ht : t ≤ q.length) :
    C*(C-1) ≤ (2-C) * X e (e+1) t t := by
  have lo : low p (e+1) ≤ e := by
    unfold low
    omega
  have h := xs (l := e) (a := t) hp ht
  have s : seed e (e+1) t t = 0 := ite_eq_right fun t ↦ by omega
  have x : row X e (e+1) t t = X e (e+1) t t + row X (e+1) (e+1) t t :=
    sum_eq_sum_Ico_succ_bot (by omega) _
  have d := conv_ge_two (p := p) (q := q) (l := e) (m := e+1) nx (le_refl t)
    (Nat.lt_succ_self e).ne (mem_span.mpr ⟨⟨le_rfl,Nat.le_succ e⟩,low_le p e⟩)
    (mem_span.mpr ⟨⟨Nat.le_succ e,le_rfl⟩,lo⟩)
  have D := diag R nx xs ((Nat.le_succ e).trans hp) ht
  have E := diag R nx xs hp ht
  have v0 := nx e (e+1) t t
  rw [x,row_self] at d
  rw [s,zero_add] at h
  generalize X e (e+1) t t = v at *
  generalize X e e t t = A at *
  generalize X (e+1) (e+1) t t = B at *
  have C0 : 0 ≤ C := zero_le_one.trans R.one
  have one : (v+C)*C + C*v ≤ (v+B)*A + B*v :=
    add_le_add (mul_le_mul (add_le_add_right E v) D C0 (by linarith))
      (mul_le_mul_of_nonneg_right E v0)
  have two := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (one.trans d) R.z0).trans h) C0
  have three : z*C^2 = C-1 := by linarith [R.eqn]
  have four : C*(z*((v+C)*C + C*v)) = (C-1)*(2*v+C) := by
    linear_combination (2*v+C)*three
  rw [four] at two
  linarith

/-- With a reaching neighbour the full factor `1/(2-C)` holds. -/
theorem key_full (hw : 1 ≤ width p (e+1)) (hm : e < m) (hp : m ≤ p.length) (ab : a ≤ b)
    (hb : b ≤ q.length) : (2-C)⁻¹ * row X (e+1) m a b ≤ row X e m a b := by
  have lo : low p (e+1) ≤ e := by
    unfold low
    omega
  have h := row_succ xs (a := a) hm hp hb
  have d := conv_ge_two (p := p) (q := q) (l := e) (m := m) nx ab
    (Nat.lt_succ_self e).ne (mem_span.mpr ⟨⟨le_rfl,hm.le⟩,low_le p e⟩)
    (mem_span.mpr ⟨⟨Nat.le_succ e,hm⟩,lo⟩)
  have D := diag R nx xs (hm.le.trans hp) hb
  have V := pair_cell R nx xs hw (hm.trans_le hp) hb
  have x0 := row_nn nx e m a b
  have y0 := row_nn nx (e+1) m a b
  rw [inv_mul_le_iff₀ R.gap]
  generalize row X e m a b = x at *
  generalize row X (e+1) m a b = y at *
  generalize X e (e+1) b b = v at *
  have C0 : 0 ≤ C := zero_le_one.trans R.one
  have one := mul_le_mul_of_nonneg_left
    ((add_le_add_left (mul_le_mul_of_nonneg_left D x0) (y*v)).trans d) R.z0
  have two := mul_le_mul_of_nonneg_left (one.trans (le_sub_iff_add_le'.mpr h)) C0
  have three : z*C^2 = C-1 := by linarith [R.eqn]
  have four : C*(z*(x*C+y*v)) = (C-1)*x + z*C*(y*v) := by linear_combination x*three
  rw [four] at two
  have five : C*y + z*C*(y*v) ≤ x := by linarith
  have six := mul_le_mul_of_nonneg_left V (mul_nonneg (mul_nonneg R.z0 C0) y0)
  have seven : z*C*y*(C*(C-1)) = (C-1)^2*y := by linear_combination (C-1)*y*three
  rw [seven] at six
  have eight := mul_le_mul_of_nonneg_left five R.gap.le
  linarith

theorem key (hm : e < m) (hp : m ≤ p.length) (ab : a ≤ b) (hb : b ≤ q.length) :
    factor C p e * row X (e+1) m a b ≤ row X e m a b := by
  unfold factor
  split
  · exact key_full R nx xs ‹_› hm hp ab hb
  · exact key_plain R nx xs hm hp ab hb

end Key

/-! ### The infinite series -/

section Series
variable {C : ℝ}

theorem ker_embed (hr : SmallRoot g r) (h : Slot e c p) (hc : Normal c) (hp : Normal p)
    (hq : Whole q) (hm : m ≤ c.length) (hb : b ≤ q.length) :
    ker (rate g) c q l m a b ≤ ker (rate g) p q (skip e l) (skip e m) a b :=
  le_of_tendsto' (lay_tendsto hr hc hq hm hb) fun K ↦
    embed (Z := fun K ↦ lay (rate g) c q (layer K)) (rate_nn g) h (ker_nn (rate_nn g))
      (fun K ↦ lay_nn (rate_nn g) (layer K)) (fun _ _ _ _ ↦ by simp [lay,layer])
      (fun K ↦ lay_next (rate_nn g) K) (ker_super hr hp hq) K hm hb

theorem ker_gain (hr : SmallRoot g r) (R : Root (rate g) C) (h : Slot e c p) (hc : Normal c)
    (hp : Normal p) (hq : Whole q) (le : l < e) (em : e ≤ m) (hm : m ≤ c.length) (ab : a ≤ b)
    (hb : b ≤ q.length) :
    factor C p e * ker (rate g) c q l m a b ≤ ker (rate g) p q l (m+1) a b :=
  le_of_tendsto' ((lay_tendsto hr hc hq hm hb).const_mul _) fun K ↦
    gain (Z := fun K ↦ lay (rate g) c q (layer K)) (R.factor_nn p e) (rate_nn g) h
      (ker_nn (rate_nn g)) (fun K ↦ lay_nn (rate_nn g) (layer K))
      (fun _ _ _ _ ↦ by simp [lay,layer]) (fun K ↦ lay_next (rate_nn g) K)
      (ker_super hr hp hq) (key R (ker_nn (rate_nn g)) (ker_super hr hp hq)) K le em hm ab hb

theorem ker_row_embed (hr : SmallRoot g r) (h : Slot e c p) (hc : Normal c) (hp : Normal p)
    (hq : Whole q) (hm : m ≤ c.length) (hb : b ≤ q.length) {l' : ℕ} (hl : l' ≤ skip e l) :
    row (ker (rate g) c q) l m a b ≤ row (ker (rate g) p q) l' (skip e m) a b :=
  row_skip (ker_nn (rate_nn g)) hl le_rfl fun _ _ ↦ ker_embed hr h hc hp hq hm hb

theorem ker_row_gain (hr : SmallRoot g r) (R : Root (rate g) C) (h : Slot e c p) (hc : Normal c)
    (hp : Normal p) (hq : Whole q) (le : l ≤ e) (em : e ≤ m) (hm : m ≤ c.length) (ab : a ≤ b)
    (hb : b ≤ q.length) :
    factor C p e * row (ker (rate g) c q) l m a b ≤ row (ker (rate g) p q) l (m+1) a b := by
  have sm : skip e m = m+1 := skip_ge em
  have mp : m+1 ≤ p.length := sm.symm.trans_le (h.within hm)
  refine row_gain (R.factor_nn p e) (ker_nn (rate_nn g)) le em (fun v _ ↦ ?_)
    (fun v hv ↦ ker_gain hr R h hc hp hq hv em hm ab hb)
    (key R (ker_nn (rate_nn g)) (ker_super hr hp hq) (Nat.lt_succ_of_le em) mp ab hb)
  have t := ker_embed (l := v) (a := a) hr h hc hp hq hm hb
  rwa [sm] at t

/-! ### The retained series -/

theorem retained_ker (z : ℝ) (p q : Code) :
    retained z p q = ker z p q 0 p.length 0 q.length := by
  refine (turn.tsum_eq fun F ↦ z^nodes F * (hit p F.mirror:ℝ) * hit q F).symm.trans
    (tsum_congr fun F ↦ ?_)
  change z^nodes F.mirror * (hit p F.mirror.mirror:ℝ) * hit q F.mirror = _
  rw [nodes_mirror,mirror_mirror,hit_touch,hit_meet,cell]

/-- Gap zero is kept, so hits of the shorter code stay hits. -/
theorem retained_embed (hr : SmallRoot g r) (h : Slot e c p) (e0 : 0 < e) (hc : Normal c)
    (hp : Normal p) (hq : Whole q) : retained (rate g) c q ≤ retained (rate g) p q := by
  have t := ker_embed (l := 0) (a := 0) hr h hc hp hq le_rfl le_rfl
  rwa [skip_lt e0,← h.size,← retained_ker,← retained_ker] at t

theorem retained_gain (hr : SmallRoot g r) (R : Root (rate g) C) (h : Slot e c p) (e0 : 0 < e)
    (ec : e ≤ c.length) (hc : Normal c) (hp : Normal p) (hq : Whole q) :
    factor C p e * retained (rate g) c q ≤ retained (rate g) p q := by
  have t := ker_gain (a := 0) hr R h hc hp hq e0 ec le_rfl (Nat.zero_le _) le_rfl
  rwa [← skip_ge ec,← h.size,← retained_ker,← retained_ker] at t

end Series

end
end Domino.Checker.Direct.Cuts.GapStep
