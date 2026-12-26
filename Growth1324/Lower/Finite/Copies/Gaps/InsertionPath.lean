module

public import Growth1324.Lower.Finite.Copies.Gaps.OneInsertion

/-! # Paths of interior insertions

A copy of a representative records the path of deleted gaps that leads from
the served code to its source. The price of the path is the product of the
factors read from the intermediate codes. It is not a function of the two
lengths. The selection and the rebuilt copy both use this one product.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.GapStep
open Forest Finset

variable {g k : ℕ} {r z C : ℝ} {c p q : Code}

/-! ### Deleting one gap -/

/-- A barrier behind the deleted gap moves down with the later gaps. A
barrier at the deleted gap moves to the next kept one. -/
def back (k L : ℕ) := if k < L then L-1 else L

def del (p : Code) (k : ℕ) : Code :=
  (List.range (p.length-1)).map fun i ↦ i+1 - back k (low p (skip k (i+1)))

theorem del_length (p : Code) (k : ℕ) : (del p k).length = p.length-1 := by simp [del]

theorem back_le (p : Code) (k j : ℕ) : back k (low p (skip k j)) ≤ j := by
  have h := low_le p (skip k j)
  generalize low p (skip k j) = L at h ⊢
  unfold skip at h
  unfold back
  split_ifs at h ⊢ <;> omega

theorem del_width {j : ℕ} (hj : j ≤ (del p k).length) :
    width (del p k) j = j - back k (low p (skip k j)) := by
  cases j with
  | zero => simp [width]
  | succ j =>
    rw [del_length] at hj
    simp [width,del,show j < p.length-1 from hj]

theorem del_low {j : ℕ} (hj : j ≤ (del p k).length) :
    low (del p k) j = back k (low p (skip k j)) := by
  change j - width (del p k) j = _
  have := back_le p k j
  rw [del_width hj]
  omega

/-- Deleting a gap and reinserting it loosens every barrier. -/
theorem del_slot (hk : k < p.length) : Slot k (del p k) p := by
  refine ⟨?_,fun j hj ↦ ?_⟩
  · rw [del_length,skip_ge (by omega)]
    omega
  · rw [del_low hj]
    generalize low p (skip k j) = L
    unfold back skip
    split_ifs <;> omega

theorem normal_width {a : Code} (h : ∀ j ≤ a.length, width a j ≤ j) : Normal a := by
  have s : part a 0 a.length = a := by
    refine code_ext (by rw [length_part]; omega) fun j hj ↦ ?_
    rw [length_part] at hj
    have hj : j ≤ a.length := by omega
    rw [width_part _ _ _ _ (by omega),Nat.zero_add,min_eq_left (h j hj)]
  have n := normal_part a 0 a.length
  rwa [s] at n

theorem del_whole (hp : Whole p) (hk : k < p.length) : Whole (del p k) := by
  have e : skip k (del p k).length = p.length := (del_slot hk).size.symm
  have b : low p p.length = 0 := by
    unfold low
    rw [hp.2,Nat.sub_self]
  refine ⟨normal_width fun j hj ↦ ?_,?_⟩
  · rw [del_width hj]
    exact Nat.sub_le _ _
  · rw [del_width le_rfl,e,b]
    simp [back]

/-! ### Paths -/

/-- The code left after deleting the listed gaps in order. -/
def source : Code → List ℕ → Code
  | p, [] => p
  | p, k::ks => source (del p k) ks

/-- Every deleted gap is interior in the code it is deleted from. -/
def legal : Code → List ℕ → Prop
  | _, [] => True
  | p, k::ks => (0 < k ∧ k < p.length) ∧ legal (del p k) ks

theorem source_whole : ∀ (ks : List ℕ) {p : Code}, Whole p → legal p ks → Whole (source p ks)
  | [], _, hp, _ => hp
  | _::ks, _, hp, h => source_whole ks (del_whole hp h.1.2) h.2

theorem source_length : ∀ (ks : List ℕ) {p : Code}, legal p ks →
    (source p ks).length + ks.length = p.length
  | [], _, _ => rfl
  | k::ks, p, h => by
    have t := source_length ks h.2
    have := h.1.2
    rw [del_length] at t
    rw [source,List.length_cons]
    omega

/-- A path never reaches the empty code from a nonempty one. -/
theorem source_pos : ∀ (ks : List ℕ) {p : Code}, 0 < p.length → legal p ks →
    0 < (source p ks).length
  | [], _, n, _ => n
  | k::ks, p, _, h => source_pos ks (by
      have := h.1
      rw [del_length]
      omega) h.2

noncomputable section

/-- The product of the step factors, each read from its own intermediate code. -/
def price (C : ℝ) : Code → List ℕ → ℝ
  | _, [] => 1
  | p, k::ks => factor C p k * price C (del p k) ks

theorem price_nn (R : Root z C) : ∀ (ks : List ℕ) (p : Code), 0 ≤ price C p ks
  | [], _ => zero_le_one
  | k::ks, p => mul_nonneg (R.factor_nn p k) (price_nn R ks _)

theorem Root.factor_le_full (R : Root z C) (p : Code) (e : ℕ) : factor C p e ≤ (2-C)⁻¹ := by
  unfold factor
  split
  · exact le_rfl
  · exact R.le_full

/-- Both blanket powers are only bounds on the path price. -/
theorem price_bounds (R : Root z C) : ∀ (ks : List ℕ) (p : Code),
    C^ks.length ≤ price C p ks ∧ price C p ks ≤ ((2-C)⁻¹)^ks.length
  | [], _ => ⟨(pow_zero _).le,(pow_zero _).ge⟩
  | k::ks, p => by
    obtain ⟨a,b⟩ := price_bounds R ks (del p k)
    have c0 : 0 ≤ C := zero_le_one.trans R.one
    rw [List.length_cons,pow_succ',pow_succ',price]
    exact ⟨mul_le_mul (R.le_factor p k) a (pow_nonneg c0 _) (R.factor_nn p k),
      mul_le_mul (R.factor_le_full p k) b (price_nn R ks _) (inv_nonneg.mpr R.gap.le)⟩

/-- **One path.** The path price of the source is paid against every whole
partner. -/
theorem path_le (hr : SmallRoot g r) (hq : Whole q) : ∀ (ks : List ℕ) {p : Code}, Whole p →
    legal p ks → price (cat r) p ks * paired (rate g) (den g r) (source p ks) q ≤
      paired (rate g) (den g r) p q
  | [], p, _, _ => by rw [price,source,one_mul]
  | k::ks, p, hp, h => by
    obtain ⟨⟨k0,hk⟩,t⟩ := h
    have hc := del_whole hp hk
    rw [price,source,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (path_le hr hq ks hc t) ((cat_root hr).factor_nn p k)).trans
      (paired_step hr (del_slot hk) k0 (by rw [del_length]; omega) hc hp hq)

/-- **Two paths.** Each side pays its own path price. -/
theorem pair_le (hr : SmallRoot g r) (hp : Whole p) (hq : Whole q) {ks js : List ℕ}
    (h : legal p ks) (k : legal q js) :
    price (cat r) p ks * (price (cat r) q js *
      paired (rate g) (den g r) (source p ks) (source q js)) ≤ paired (rate g) (den g r) p q := by
  have a := path_le hr (source_whole ks hp h) js hq k
  rw [paired_flip _ _ (source q js),paired_flip _ _ q] at a
  exact (mul_le_mul_of_nonneg_left a (price_nn (cat_root hr) ks p)).trans
    (path_le hr hq ks hp h)

/-- The self pair costs the square of the same path price. -/
theorem self_le (hr : SmallRoot g r) (hp : Whole p) {ks : List ℕ} (h : legal p ks) :
    price (cat r) p ks^2 * paired (rate g) (den g r) (source p ks) (source p ks) ≤
      paired (rate g) (den g r) p p := by
  rw [sq,mul_assoc]
  exact pair_le hr hp hp h h

/-! ### Service at the end of a path -/

theorem tour_one (hr : SmallRoot g r) (hp : Normal p) {l : ℕ} (hl : l ≤ p.length) :
    1 ≤ tour (rate g) (den g r) p l := by
  rw [tour_eq hr hp hl]
  refine le_add_of_nonneg_right (sum_nonneg fun j hj ↦ ?_)
  exact mul_nonneg (div_nonneg (arc_nn _ _ _ _) (den_gt hr).le)
    (tour_nn hr hp j (Nat.le_of_lt_succ (mem_Ico.mp hj).2))

theorem act_empty (hr : SmallRoot g r) (hp : Normal p) {F : Code → ℝ} (hF : ∀ x, 0 ≤ F x) :
    act (rate g) (den g r) [] F ≤ act (rate g) (den g r) p F := by
  rcases eq_or_ne p [] with e|e
  · rw [e]
  have s : act (rate g) (den g r) [] F = F [] := by simp [act,width,paths]
  have b : 0 ∈ roots p := mem_roots.mpr ⟨Nat.zero_le _,rfl⟩
  rw [s,act_sum]
  refine le_trans ?_ (single_le_sum
    (f := fun i ↦ tour (rate g) (den g r) p (max 1 i) * F (p.take i))
    (fun i hi ↦ mul_nonneg (one_cut hr hp (mem_roots.mp hi).1) (hF _)) b)
  exact le_mul_of_one_le_left (hF []) (tour_one hr hp (List.length_pos_iff.mpr e))

/-- At a small root, the empty code serves any normal code against any normal partner with factor one. -/
theorem paired_empty (hr : SmallRoot g r) (hp : Normal p) (hq : Normal q) :
    paired (rate g) (den g r) [] q ≤ paired (rate g) (den g r) p q := by
  rw [← one_mul (paired _ _ [] q)]
  unfold paired
  refine act_same hr hq _ fun j _ _ ↦ ?_
  rw [one_mul]
  exact act_empty hr hp fun _ ↦ interaction_nn hr _ _

/-- The relation `Prices.Assigned`, with the fields of `Wider` written
out. Its module is not imported here. -/
def Serves (c p : Code) := c = [] ∨
  (Whole p ∧ c.length = p.length ∧ ∀ j ≤ c.length, width c j ≤ width p j)

theorem served_le (hr : SmallRoot g r) (h : Serves c p) (hc : Whole c) (hp : Whole p)
    (hq : Whole q) : paired (rate g) (den g r) c q ≤ paired (rate g) (den g r) p q := by
  rcases h with e|⟨_,len,le⟩
  · rw [e]
    exact paired_empty hr hp.1 hq.1
  · exact paired_wider hr len le hc hp hq

/-! ### Copies of a checked price table -/

variable {ι κ : Type} {code : ι → Code} {β : ι → ℝ} {score : ι → ι → ℝ}

/-- A served code with the recorded path to a representative. -/
structure Copy (code : ι → Code) where
  shape : Code
  path : List ℕ
  index : ι
  whole : Whole shape
  valid : legal shape path
  serves : Serves (code index) (source shape path)

/-- The rebuilt budget is the recorded path price times the saved budget. -/
def Copy.budget (C : ℝ) (β : ι → ℝ) (K : Copy code) := price C K.shape K.path * β K.index

/-- **All pair tests of all copies.** The three parts are the fields
`complete` and `nn` of the structure `Prices` and its predicate
`Checked`, for the copied table. The indices range over all pairs, so self
pairs and two copies of one representative are included. -/
theorem copies_checked (hr : SmallRoot g r) (complete : ∀ i, Whole (code i))
    (nn : ∀ i, 0 ≤ β i)
    (test : ∀ i j, β i * β j * Real.exp (score i j) ≤
      paired (rate g) (den g r) (code i) (code j)) (K : κ → Copy code) :
    (∀ a, Whole (K a).shape) ∧ (∀ a, 0 ≤ (K a).budget (cat r) β) ∧
      ∀ a b, (K a).budget (cat r) β * (K b).budget (cat r) β *
        Real.exp (score (K a).index (K b).index) ≤
          paired (rate g) (den g r) (K a).shape (K b).shape := by
  have P := price_nn (cat_root hr)
  refine ⟨fun a ↦ (K a).whole,fun a ↦ mul_nonneg (P _ _) (nn _),fun a b ↦ ?_⟩
  have sa := source_whole _ (K a).whole (K a).valid
  have sb := source_whole _ (K b).whole (K b).valid
  have s := served_le hr (K a).serves (complete _) sa (complete (K b).index)
  have t := served_le hr (K b).serves (complete _) sb sa
  rw [paired_flip _ _ (code (K b).index),paired_flip _ _ (source (K b).shape _)] at t
  have u := (test _ _).trans (s.trans t)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u
    (P (K b).path (K b).shape)) (P (K a).path (K a).shape)).trans
      (pair_le hr (K a).whole (K b).whole (K a).valid (K b).valid))
  unfold Copy.budget
  ring

/-! ### Selection -/

theorem fold_hit {α : Type} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    s.fold max b f = b ∨ ∃ i ∈ s, s.fold max b f = f i := by
  rcases (le_fold_max (s.fold max b f)).mp le_rfl with h|⟨i,hi,h⟩
  · exact .inl (h.antisymm ((le_fold_max b).mpr (.inl le_rfl)))
  · exact .inr ⟨i,hi,h.antisymm ((le_fold_max (f i)).mpr (.inr ⟨i,hi,le_rfl⟩))⟩

/-- The best weight of a code: its own weight, or one deletion with the
factor of that step and the best weight of the shorter code. -/
def best (C : ℝ) (w : Code → ℝ) : ℕ → Code → ℝ
  | 0, p => w p
  | n+1, p => (Ico 1 p.length).fold max (w p) fun k ↦ factor C p k * best C w n (del p k)

def pick (C : ℝ) (w : Code → ℝ) (p : Code) := best C w p.length p

/-- The selected weight is one recorded path price times the source weight. -/
theorem best_path (C : ℝ) (w : Code → ℝ) : ∀ (n : ℕ) (p : Code), ∃ ks, legal p ks ∧
    best C w n p = price C p ks * w (source p ks)
  | 0, p => ⟨[],trivial,(one_mul _).symm⟩
  | n+1, p => by
    rcases fold_hit (Ico 1 p.length) (w p) (fun k ↦ factor C p k * best C w n (del p k))
      with h|⟨k,hk,h⟩
    · exact ⟨[],trivial,h.trans (one_mul _).symm⟩
    · obtain ⟨ks,l,e⟩ := best_path C w n (del p k)
      refine ⟨k::ks,⟨mem_Ico.mp hk,l⟩,h.trans ?_⟩
      rw [e,price,source,mul_assoc]

/-- At a root, no legal path of length at most `n` beats `best C w n p`. -/
theorem le_best (R : Root z C) (w : Code → ℝ) : ∀ (ks : List ℕ) (n : ℕ) (p : Code),
    legal p ks → ks.length ≤ n → price C p ks * w (source p ks) ≤ best C w n p
  | [], 0, p, _, _ => (one_mul _).le
  | [], n+1, p, _, _ => (one_mul _).trans_le ((le_fold_max (w p)).mpr (.inl le_rfl))
  | k::ks, n+1, p, h, l => by
    rw [price,source,mul_assoc,best]
    exact (le_fold_max _).mpr (.inr ⟨k,mem_Ico.mpr h.1,mul_le_mul_of_nonneg_left
      (le_best R w ks n (del p k) h.2 (Nat.le_of_succ_le_succ l)) (R.factor_nn p k)⟩)

theorem le_pick (R : Root z C) (w : Code → ℝ) {ks : List ℕ} (h : legal p ks) :
    price C p ks * w (source p ks) ≤ pick C w p :=
  le_best R w ks _ p h (by
    have := source_length ks h
    omega)

open scoped Classical in
/-- The weight of a code before any deletion: the best representative that
serves it from `I` (including any empty codes), with `x o` also eligible. -/
def base (code : ι → Code) (x : ι → ℝ) (I : Finset ι) (o : ι) (c : Code) :=
  (I.filter fun i ↦ Serves (code i) c).fold max (x o) x

theorem base_hit (x : ι → ℝ) (I : Finset ι) {o : ι} (ho : code o = []) (c : Code) :
    ∃ i, Serves (code i) c ∧ base code x I o c = x i := by
  classical
  rcases fold_hit (I.filter fun i ↦ Serves (code i) c) (x o) x with h|⟨i,hi,h⟩
  · exact ⟨o,.inl ho,by unfold base; convert h⟩
  · exact ⟨i,(mem_filter.mp hi).2,by unfold base; convert h⟩

theorem le_base (x : ι → ℝ) {I : Finset ι} (o : ι) {i : ι} (hi : i ∈ I)
    (h : Serves (code i) c) : x i ≤ base code x I o c := by
  classical
  unfold base
  exact (le_fold_max _).mpr (.inr ⟨i,mem_filter.mpr ⟨hi,h⟩,le_rfl⟩)

/-- Every copy of a listed representative is a candidate of the selection,
at its rebuilt budget. -/
theorem copy_le_pick (R : Root z C) (h : ι → ℝ) {I : Finset ι} (o : ι) (K : Copy code)
    (hi : K.index ∈ I) : K.budget C β * h K.index ≤
      pick C (base code (fun i ↦ β i * h i) I o) K.shape := by
  refine le_trans ?_ (le_pick R _ K.valid)
  rw [Copy.budget,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_base (fun i ↦ β i * h i) o hi K.serves) (price_nn R _ _)

/-- **Selection and reconstruction use one path price.** At every site
profile `h` the selected weight of a whole code is the rebuilt budget of a
recorded copy times the profile of its representative. That same budget
passes the pair test against every copy, on both sides and with itself. -/
theorem pick_paid (hr : SmallRoot g r) (complete : ∀ i, Whole (code i)) (nn : ∀ i, 0 ≤ β i)
    (test : ∀ i j, β i * β j * Real.exp (score i j) ≤
      paired (rate g) (den g r) (code i) (code j))
    (I : Finset ι) {o : ι} (ho : code o = []) (h : ι → ℝ) (hp : Whole p) :
    ∃ K : Copy code, K.shape = p ∧
      pick (cat r) (base code (fun i ↦ β i * h i) I o) p = K.budget (cat r) β * h K.index ∧
      ∀ L : Copy code,
        K.budget (cat r) β * L.budget (cat r) β * Real.exp (score K.index L.index) ≤
          paired (rate g) (den g r) p L.shape ∧
        L.budget (cat r) β * K.budget (cat r) β * Real.exp (score L.index K.index) ≤
          paired (rate g) (den g r) L.shape p := by
  obtain ⟨ks,l,e⟩ := best_path (cat r) (base code (fun i ↦ β i * h i) I o) p.length p
  obtain ⟨i,s,b⟩ := base_hit (fun i ↦ β i * h i) I ho (source p ks)
  refine ⟨⟨p,ks,i,hp,l,s⟩,rfl,?_,fun L ↦ ?_⟩
  · rw [pick,e,b,Copy.budget,mul_assoc]
  · have t := (copies_checked hr complete nn test (id : Copy code → Copy code)).2.2
    exact ⟨t _ L,t L _⟩

end
end Domino.Checker.Direct.Cuts.GapStep
