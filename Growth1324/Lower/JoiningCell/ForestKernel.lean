module

public import Growth1324.Lower.JoiningCell.RootPlacements

/-! # Finite joint kernel over ordered forests

`square s` contains the empty forest and every forest formed by
choosing children and remaining siblings independently from `s`.
The first profile reads `f.mirror` and the second reads `f`, so the root orders are opposite.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts
open Finset Forest
noncomputable section

def nodes : Forest → ℕ
  | .nil => 0
  | .node c f => nodes c + nodes f + 1

theorem nodes_mirror (f : Forest) : nodes f.mirror = nodes f := by
  have e (x y : Forest) : nodes (x.join y) = nodes x + nodes y := by
    induction x <;> simp_all [join,nodes]; omega
  induction f <;> simp_all [nodes,mirror]; omega

def pair : Forest × Forest ↪ Forest where
  toFun p := .node p.2 p.1
  inj' := by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl

def square (s : Finset Forest) := insert .nil ((s ×ˢ s).map pair)

def layer : ℕ → Finset Forest
  | 0 => ∅
  | k+1 => (square (layer k)).filter fun f ↦ nodes f < k+1

variable {f : Forest} {s t : Finset Forest} {k m g : ℕ} {a b : Code}

@[simp] theorem mem_square (s : Finset Forest) (c f : Forest) :
    Forest.node c f ∈ square s ↔ f ∈ s ∧ c ∈ s := by
  simp [square,pair]

@[simp] theorem mem_layer : f ∈ layer k ↔ nodes f < k := by
  induction k generalizing f with
  | zero => simp [layer]
  | succ k ih =>
    cases f with
    | nil => simp [layer,square,nodes]
    | node c f =>
      rw [layer,mem_filter,mem_square,ih,ih,nodes]
      omega

theorem layer_sub (h : k ≤ m) : layer k ⊆ layer m :=
  fun _ h' ↦ mem_layer.mpr ((mem_layer.mp h').trans_le h)

theorem layer_upper (k : ℕ) : layer (k+1) ⊆ square (layer k) := by
  rw [layer]
  exact filter_subset _ _

theorem square_upper (k : ℕ) : square (layer k) ⊆ layer (k+k+1) := by
  intro f hf
  cases f with
  | nil => simp [nodes]
  | node c f =>
    simp only [mem_square,mem_layer] at hf
    rw [mem_layer,nodes]
    omega

theorem sum_square (s : Finset Forest) (F : Forest → ℝ) :
    ∑ x ∈ square s, F x = F .nil + ∑ f ∈ s, ∑ c ∈ s, F (.node c f) := by
  have h : Forest.nil ∉ (s ×ˢ s).map pair := by simp [pair]
  rw [square,sum_insert h,sum_map,sum_product]
  rfl

def term (g : ℕ) (f : Forest) (X Y : ℕ) :=
  (unit:ℝ) * ((unit:ℝ)/g)^nodes f * X * Y

def mass (g : ℕ) (s : Finset Forest) : Values where
  total a b := ∑ f ∈ s, term g f (allAt a f.mirror) (allAt b f)
  last a b := ∑ f ∈ s, term g f (endAt a f.mirror) (allAt b f)

theorem nonneg (g : ℕ) (f : Forest) (x y : ℕ) : 0 ≤ term g f x y := by
  unfold term
  positivity

theorem mass_pos (g : ℕ) (s : Finset Forest) : (mass g s).Positive :=
  fun _ _ ↦ ⟨sum_nonneg fun _ _ ↦ nonneg _ _ _ _,sum_nonneg fun _ _ ↦ nonneg _ _ _ _⟩

theorem mono (g : ℕ) (h : s ⊆ t) : (mass g s).Below (mass g t) :=
  fun _ _ _ _ ↦ ⟨sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ nonneg _ _ _ _,
    sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ nonneg _ _ _ _⟩

theorem flip (g k : ℕ) (a b : Code) :
    (mass g (layer k)).total a b = (mass g (layer k)).total b a := by
  refine sum_nbij' mirror mirror ?_ ?_ (fun _ _ ↦ mirror_mirror _) (fun _ _ ↦ mirror_mirror _) ?_
  · simp [nodes_mirror]
  · simp [nodes_mirror]
  · intro f _
    rw [mirror_mirror,term,term,nodes_mirror]
    ring

theorem base (g : ℕ) (s : Finset Forest) (b : Code) :
    (mass g s).last [] b = (mass g s).total [] b := by
  apply sum_congr rfl
  intro f _
  simp [endAt,allAt,end_zero]

theorem accum (hp : Normal a) (ne : a ≠ []) (g : ℕ) (s : Finset Forest) (b : Code) :
    (mass g s).total a b = (mass g s).total (prev a) b + (mass g s).last a b := by
  simp only [mass,← sum_add_distrib]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [all_prev hp ne,term,term,term,Nat.cast_add,mul_add,add_mul]

private theorem node_prod (g : ℕ) (f c : Forest) (x y u v : ℕ) :
    term g (.node c f) (x*u) (y*v) = term g f x y * term g c u v / g := by
  simp only [term,nodes,pow_succ,pow_add,Nat.cast_mul]
  ring

theorem origin (g : ℕ) (s : Finset Forest) : (mass g (square s)).total [] [] =
    unit + (mass g s).total [] [] * (mass g s).total [] [] / g := by
  simp only [mass,allAt,List.length_nil,(end_zero _ _).2,sum_square]
  rw [sum_mul]
  simp only [mul_sum,div_eq_mul_inv,sum_mul]
  have hn : term g .nil 1 1 = unit := by simp [term,nodes]
  rw [hn]
  congr 1
  refine sum_congr rfl fun f _ ↦ sum_congr rfl fun c _ ↦ ?_
  simpa [div_eq_mul_inv] using node_prod g f c 1 1 1 1

private theorem bilinear (g : ℕ) (c f : Forest) {m n : ℕ} (X U Y V : ℕ → ℕ) :
    term g (.node c f) (∑ i ∈ range m, X i * U i) (∑ j ∈ range n, Y j * V j) =
      ∑ i ∈ range m, ∑ j ∈ range n, term g f (X i) (Y j) * term g c (U i) (V j) / g := by
  simp_rw [← node_prod]
  unfold term
  simp only [Nat.cast_sum,mul_sum,sum_mul]
  rw [sum_comm]

private theorem exchange (s : Finset Forest) (m n : ℕ) (F : Forest → Forest → ℕ → ℕ → ℝ) :
    (∑ f ∈ s, ∑ c ∈ s, ∑ i ∈ range m, ∑ j ∈ range n, F f c i j) =
      ∑ i ∈ range m, ∑ j ∈ range n, ∑ f ∈ s, ∑ c ∈ s, F f c i j := by
  simp_rw [← sum_product' (s := range m) (t := range n)]
  simp_rw [← sum_product' (s := s) (t := s)]
  exact sum_comm

/-- Full two-sided root decomposition, including repeated endpoint gaps. -/
theorem expose (g : ℕ) (s : Finset Forest) (ha : Normal a) (ne : a ≠ []) (b : Code) :
    (mass g (square s)).last a b = (mass g s).raw a b / g := by
  simp only [mass,Values.raw,Values.splitTerm,sum_square]
  have h0 : term g .nil (endAt a Forest.nil.mirror) (allAt b .nil) = 0 := by
    simp [term,mirror,endAt,stop,(List.length_pos_iff.mpr ne).ne]
  rw [h0,zero_add]
  simp_rw [end_node ha,all_node,bilinear]
  rw [exchange]
  simp only [floorGap,div_eq_mul_inv,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm]

end
end Domino.Checker.Direct.Cuts
