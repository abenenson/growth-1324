module

public import Growth1324.Upper.Survival.Gap

/-! # Reading a forest with a reserve

`read F K m i` is the value before the forest `F` of the first row, if `K` is the value after it and the innermost
pending opening outside of `F` has reserve `m`. Each opening inside of `F` brings its own reserve, which starts at
zero.

`read_remove` removes one pending parent: reading with an outer reserve that is larger by `b + 1` levels is reading
under the parent, plus the descents through the parent's reserve in the middle of the forest.
-/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper.Survival

/-! ## Sums over the cuts of a forest -/

def cutSum (T : Forest → Forest → ℝ) (F : Forest) : ℝ := ((cuts F).map fun p => T p.1 p.2).sum

/-- The sum over the cuts with a nonempty second part. -/
def cutLt (T : Forest → Forest → ℝ) (F : Forest) : ℝ := cutSum (fun I J => if J = .nil then 0 else T I J) F

theorem cutSum_nil (T : Forest → Forest → ℝ) : cutSum T .nil = T .nil .nil := by simp [cutSum, cuts]

theorem cutSum_node (T : Forest → Forest → ℝ) (c f : Forest) :
    cutSum T (.node c f) = T .nil (.node c f) + cutSum (fun I J => T (.node c I) J) f := by
  simp [cutSum, cuts, Function.comp_def]

theorem cutLt_nil (T : Forest → Forest → ℝ) : cutLt T .nil = 0 := by simp [cutLt, cutSum_nil]

theorem cutLt_node (T : Forest → Forest → ℝ) (c f : Forest) :
    cutLt T (.node c f) = T .nil (.node c f) + cutLt (fun I J => T (.node c I) J) f := by
  simp [cutLt, cutSum_node]

theorem cutSum_congr {T U : Forest → Forest → ℝ} {F : Forest} (h : ∀ I J, I.join J = F → T I J = U I J) :
    cutSum T F = cutSum U F := by
  induction F generalizing T U with
  | nil => simpa [cutSum_nil] using h .nil .nil rfl
  | node c f _ ih =>
    rw [cutSum_node, cutSum_node, h .nil _ rfl, ih fun I J e => h (.node c I) J (by rw [← e]; rfl)]

theorem cutLt_congr {T U : Forest → Forest → ℝ} {F : Forest}
    (h : ∀ I J, I.join J = F → J ≠ .nil → T I J = U I J) : cutLt T F = cutLt U F := by
  refine cutSum_congr fun I J e => ?_
  by_cases hJ : J = .nil
  · simp [hJ]
  · simp only [hJ, ite_false]
    exact h I J e hJ

theorem cutSum_mono {T U : Forest → Forest → ℝ} {F : Forest} (h : ∀ I J, T I J ≤ U I J) :
    cutSum T F ≤ cutSum U F := by
  induction F generalizing T U with
  | nil => simpa [cutSum_nil] using h .nil .nil
  | node c f _ ih =>
    rw [cutSum_node, cutSum_node]
    exact add_le_add (h _ _) (ih fun I J => h (.node c I) J)

theorem cutSum_nonneg {T : Forest → Forest → ℝ} (h : ∀ I J, 0 ≤ T I J) (F : Forest) : 0 ≤ cutSum T F :=
  List.sum_nonneg fun a ha => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    exact h p.1 p.2

theorem cutSum_add (T U : Forest → Forest → ℝ) (F : Forest) :
    cutSum (fun I J => T I J + U I J) F = cutSum T F + cutSum U F := by
  simp [cutSum, List.sum_map_add]

theorem cutSum_mul (a : ℝ) (T : Forest → Forest → ℝ) (F : Forest) :
    cutSum (fun I J => a * T I J) F = a * cutSum T F := by
  simp [cutSum, List.sum_map_mul_left]

theorem cutSum_sub (T U : Forest → Forest → ℝ) (F : Forest) :
    cutSum (fun I J => T I J - U I J) F = cutSum T F - cutSum U F := by
  have := cutSum_add (fun I J => T I J - U I J) U F
  simp only [sub_add_cancel] at this
  linarith

theorem cutSum_eq_lt (T : Forest → Forest → ℝ) (F : Forest) : cutSum T F = cutLt T F + T F .nil := by
  induction F generalizing T with
  | nil => simp [cutLt_nil, cutSum_nil]
  | node c f _ ih => rw [cutSum_node, cutLt_node, ih]; ring

/-- A sum over cuts can be taken out of an additive operator. -/
theorem cutSum_out {A : Val → ℝ} (hA : ∀ X Y, Bdd X → Bdd Y → A (X + Y) = A X + A Y)
    {T : Forest → Forest → Val} (hT : ∀ I J, Bdd (T I J)) (F : Forest) :
    Bdd (fun m i => cutSum (fun I J => T I J m i) F) ∧
      A (fun m i => cutSum (fun I J => T I J m i) F) = cutSum (fun I J => A (T I J)) F := by
  induction F generalizing T with
  | nil => exact ⟨by simpa [cutSum_nil] using hT .nil .nil, by simp [cutSum_nil]⟩
  | node c f _ ih =>
    obtain ⟨b, e⟩ := ih fun I J => hT (.node c I) J
    simp only [cutSum_node]
    refine ⟨(hT .nil (.node c f)).add b, ?_⟩
    rw [← e]
    exact hA _ _ (hT _ _) b

theorem cutLt_out {A : Val → ℝ} (h0 : A 0 = 0) (hA : ∀ X Y, Bdd X → Bdd Y → A (X + Y) = A X + A Y)
    {T : Forest → Forest → Val} (hT : ∀ I J, Bdd (T I J)) (F : Forest) :
    Bdd (fun m i => cutLt (fun I J => T I J m i) F) ∧
      A (fun m i => cutLt (fun I J => T I J m i) F) = cutLt (fun I J => A (T I J)) F := by
  have := cutSum_out hA (T := fun I J => if J = .nil then 0 else T I J) (fun I J => by
    split
    · exact .zero
    · exact hT I J) F
  have e : ∀ m i, cutSum (fun I J => (if J = .nil then 0 else T I J : Val) m i) F
      = cutLt (fun I J => T I J m i) F := fun m i => cutSum_congr fun I J _ => by split <;> rfl
  simp only [e] at this
  refine ⟨this.1, this.2.trans (cutSum_congr fun I J _ => ?_)⟩
  split
  · exact h0
  · rfl

/-! ## Reading -/

variable (R : Reader)

def read : Forest → Val → Val
  | .nil, K => K
  | .node c f, K => gapVal R fun m j => read c (fun n => read f K (m + n)) 0 j

theorem read_nil (K : Val) : read R .nil K = K := rfl

theorem read_node (c f : Forest) (K : Val) :
    read R (.node c f) K = gapVal R fun m j => read R c (fun n => read R f K (m + n)) 0 j := rfl

theorem abs_read_le (F : Forest) {K : Val} {C : ℝ} (hC : 0 ≤ C) (h : ∀ m i, |K m i| ≤ C) (m : ℕ∞) (i : Mask) :
    |read R F K m i| ≤ C := by
  induction F generalizing K m i with
  | nil => exact h m i
  | node c f ic ih =>
    exact abs_gapVal_le R hC (fun m i => ic (fun n i => ih h (m + n) i) 0 i) m i

theorem Bdd.read {K : Val} (h : Bdd K) (F : Forest) : Bdd (read R F K) := by
  obtain ⟨C, hC, hK⟩ := h.nonneg
  exact ⟨C, fun m i => abs_read_le R F hC hK m i⟩

/-- The value after the opening of the first tree. -/
theorem Bdd.inner {K : Val} (h : Bdd K) (c f : Forest) :
    Bdd fun m j => Survival.read R c (fun n => Survival.read R f K (m + n)) 0 j := by
  obtain ⟨C, hC, hK⟩ := h.nonneg
  exact ⟨C, fun m i => abs_read_le R c hC (fun n i => abs_read_le R f hC hK (m + n) i) 0 i⟩

theorem read_add (F : Forest) {K L : Val} (h : Bdd K) (l : Bdd L) : read R F (K + L) = read R F K + read R F L := by
  induction F generalizing K L with
  | nil => rfl
  | node c f ic ih =>
    rw [read_node, read_node, read_node, ← gapVal_add R (h.inner R c f) (l.inner R c f)]
    congr 1
    funext m j
    rw [ih h l]
    exact congrFun (congrFun (ic ((h.read R f).shift (m + ·)) ((l.read R f).shift (m + ·))) 0) j

theorem read_smul (F : Forest) {K : Val} (h : Bdd K) (a : ℝ) : read R F (a • K) = a • read R F K := by
  induction F generalizing K with
  | nil => rfl
  | node c f ic ih =>
    rw [read_node, read_node, ← gapVal_smul R (h.inner R c f)]
    congr 1
    funext m j
    rw [ih h]
    exact congrFun (congrFun (ic ((h.read R f).shift (m + ·))) 0) j

theorem read_zero (F : Forest) : read R F 0 = 0 := by
  have := read_smul R F .zero 0
  simpa using this

theorem gapVal_zero : gapVal R 0 = 0 := by
  have := gapVal_smul R .zero 0
  simpa using this

theorem read_nonneg (F : Forest) {K : Val} (h : Bdd K) (h0 : ∀ m i, 0 ≤ K m i) (m : ℕ∞) (i : Mask) :
    0 ≤ read R F K m i := by
  induction F generalizing K m i with
  | nil => exact h0 m i
  | node c f ic ih =>
    exact gapVal_nonneg R (h.inner R c f)
      (fun m i => ic ((h.read R f).shift (m + ·)) (fun n i => ih h h0 (m + n) i) 0 i) m i

theorem read_join (F G : Forest) (K : Val) : read R (F.join G) K = read R F (read R G K) := by
  induction F generalizing K with
  | nil => rfl
  | node c f _ ih =>
    rw [show (Forest.node c f).join G = .node c (f.join G) from rfl, read_node, read_node, ih]

theorem read_cutLt (F G : Forest) {T : Forest → Forest → Val} (hT : ∀ I J, Bdd (T I J)) (m : ℕ∞) (i : Mask) :
    read R G (fun m i => cutLt (fun I J => T I J m i) F) m i = cutLt (fun I J => read R G (T I J) m i) F :=
  (cutLt_out (A := fun X => read R G X m i) (by simp [read_zero])
    (fun X Y hX hY => by simp [read_add R G hX hY]) hT F).2

theorem read_cutSum (F G : Forest) {T : Forest → Forest → Val} (hT : ∀ I J, Bdd (T I J)) (m : ℕ∞) (i : Mask) :
    read R G (fun m i => cutSum (fun I J => T I J m i) F) m i = cutSum (fun I J => read R G (T I J) m i) F :=
  (cutSum_out (A := fun X => read R G X m i)
    (fun X Y hX hY => by simp [read_add R G hX hY]) hT F).2

theorem gapVal_cutLt (F : Forest) {T : Forest → Forest → Val} (hT : ∀ I J, Bdd (T I J)) (m : ℕ∞) (i : Mask) :
    gapVal R (fun m i => cutLt (fun I J => T I J m i) F) m i = cutLt (fun I J => gapVal R (T I J) m i) F :=
  (cutLt_out (A := fun X => gapVal R X m i) (by simp [gapVal_zero])
    (fun X Y hX hY => by simp [gapVal_add R hX hY]) hT F).2

/-! ## The first descent through the reserve -/

/-- The value of `Y` when the second row is first `m + 1` levels below its start, with `F` read before. -/
def descVal (F : Forest) (Y : Mask → ℝ) : Val := read R F (fallVal R Y)

theorem bdd_descVal (F : Forest) (Y : Mask → ℝ) : Bdd (descVal R F Y) := (bdd_fallVal R Y).read R F

/-- Removal of one parent. -/
theorem read_remove (F : Forest) {K : Val} (h : Bdd K) (m b : ℕ∞) (i : Mask) :
    read R F K (m + b + 1) i = read R F (fun n => K (n + b + 1)) m i
      + cutLt (fun I J => descVal R I (read R J K b) m i) F := by
  induction F generalizing K m b i with
  | nil => simp [read_nil, cutLt_nil]
  | node c f ic ih =>
    have hK' : Bdd fun n => K (n + b + 1) := h.shift fun n => n + b + 1
    have hT : ∀ I J, Bdd (descVal R I (read R J K b)) := fun I J => bdd_descVal R I _
    have inner : (fun (n : ℕ∞) j => read R c (fun l => read R f K (n + b + 1 + l)) 0 j)
        = (fun n j => read R c (fun l => read R f (fun n => K (n + b + 1)) (n + l)) 0 j)
          + fun n j => cutLt (fun I J => read R c (fun l => descVal R I (read R J K b) (n + l)) 0 j) f := by
      funext n j
      have e : (fun l => read R f K (n + b + 1 + l)) = (fun l => read R f (fun n => K (n + b + 1)) (n + l))
          + fun l j => cutLt (fun I J => descVal R I (read R J K b) (n + l) j) f := by
        funext l j
        rw [show n + b + 1 + l = n + l + b + 1 by rw [add_right_comm (n + b) 1 l, add_right_comm n b l]]
        exact ih h (n + l) b j
      rw [e, read_add R c ((hK'.read R f).shift (n + ·))
        (cutLt_out (A := fun _ => 0) rfl (by simp) (fun I J => (hT I J).shift (n + ·)) f).1]
      simp only [Pi.add_apply]
      rw [read_cutLt R f c (T := fun I J l => descVal R I (read R J K b) (n + l)) fun I J => (hT I J).shift (n + ·)]
    have hS : ∀ I J, Bdd fun n j => read R c (fun l => descVal R I (read R J K b) (n + l)) 0 j :=
      fun I J => (bdd_fallVal R _).inner R c I
    rw [read_node, gapVal_split R (h.inner R c f), inner, gapVal_add R (hK'.inner R c f)
      (cutLt_out (A := fun _ => 0) rfl (by simp) hS f).1, Pi.add_apply, Pi.add_apply,
      gapVal_cutLt R f (T := fun I J n j => read R c (fun l => descVal R I (read R J K b) (n + l)) 0 j) hS, cutLt_node,
      read_node]
    change _ + _ + fallVal R (read R (.node c f) K b) m i = _ + (descVal R .nil _ m i + _)
    rw [descVal, read_nil, add_assoc, add_comm (cutLt _ _)]
    rfl

/-- A descent by `m + b + 2` levels is one by `m + 1` levels and then one by `b + 1`. -/
theorem descVal_split (F : Forest) (Y : Mask → ℝ) (m b : ℕ∞) (i : Mask) :
    descVal R F Y (m + b + 1) i = cutSum (fun I J => descVal R I (descVal R J Y b) m i) F := by
  rw [cutSum_eq_lt, descVal, read_remove R F (bdd_fallVal R Y), add_comm]
  congr 1
  simp only [fallVal_comp]
  rfl

theorem descVal_nonneg (F : Forest) {Y : Mask → ℝ} (h : ∀ i, 0 ≤ Y i) (m : ℕ∞) (i : Mask) :
    0 ≤ descVal R F Y m i := read_nonneg R F (bdd_fallVal R Y) (fallVal_nonneg R h) m i

theorem descVal_smul (F : Forest) (a : ℝ) (Y : Mask → ℝ) : descVal R F (a • Y) = a • descVal R F Y := by
  rw [descVal, fallVal_smul, read_smul R F (bdd_fallVal R Y)]
  rfl

theorem descVal_add (F : Forest) (Y Z : Mask → ℝ) : descVal R F (Y + Z) = descVal R F Y + descVal R F Z := by
  rw [descVal, fallVal_add, read_add R F (bdd_fallVal R Y) (bdd_fallVal R Z)]
  rfl

theorem abs_descVal_le (F : Forest) {Y : Mask → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |Y i| ≤ C) (m : ℕ∞) (i : Mask) :
    |descVal R F Y m i| ≤ C := abs_read_le R F hC (abs_fallVal_le R hC h) m i

end Growth1324.Upper.Survival
