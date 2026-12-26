import Growth1324.Upper.Layers.Chains

open StanleyWilf RootCut
noncomputable section
namespace Walk

abbrev Block := Σ n, Av n

def zeroBlock : Block := ⟨0,Equiv.refl _,fun i => Fin.elim0 i⟩

def pair (a b : Block) : Block :=
  ⟨a.1+b.1, skew a.2.val b.2.val, a.2.property.skew_sum b.2.property⟩

def read (a : Block) (i : ℕ) : ℕ :=
  if h : i < a.1 then (a.2.val ⟨i,h⟩).val else 0

theorem ext {a b : Block} (e : a.1 = b.1)
    (h : ∀ i, i < a.1 → read a i = read b i) : a = b := by
  obtain ⟨n,p⟩ := a
  obtain ⟨m,q⟩ := b
  change n = m at e
  subst m
  have eq : p = q := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply Fin.ext
    simpa only [read,dite_eq_left i.isLt] using h i.val i.isLt
  rw [eq]

theorem read_pair (a b : Block) (i : ℕ) (h : i < a.1 + b.1) :
    read (pair a b) i = if i < a.1 then b.1 + read a i else read b (i - a.1) := by
  rw [read,dite_eq_left (show i < (pair a b).1 from h)]
  by_cases k : i < a.1
  · rw [ite_eq_left k,read,dite_eq_left k]
    change (skew a.2.val b.2.val (Fin.castAdd b.1 (⟨i,k⟩ : Fin a.1))).val = _
    have left (j : Fin a.1) :
        (skew a.2.val b.2.val (Fin.castAdd b.1 j)).val = b.1 + (a.2.val j).val := by
      simp [skew,Nat.add_comm]
    exact left ⟨i,k⟩
  have t : i - a.1 < b.1 := by omega
  rw [ite_eq_right k,read,dite_eq_left t]
  have e : (⟨i,h⟩ : Fin (a.1+b.1)) = Fin.natAdd a.1 (⟨i-a.1,t⟩ : Fin b.1) :=
    Fin.ext (by simp; omega)
  change (skew a.2.val b.2.val ⟨i,h⟩).val = _
  rw [e]
  have right (j : Fin b.1) :
      (skew a.2.val b.2.val (Fin.natAdd a.1 j)).val = (b.2.val j).val := by
    simp [skew]
  exact right ⟨i-a.1,t⟩

theorem left_id (a : Block) : pair zeroBlock a = a := by
  apply ext (Nat.zero_add _)
  intro i h
  rw [read_pair _ _ _ h]
  simp [zeroBlock]

theorem right_id (a : Block) : pair a zeroBlock = a := by
  refine ext rfl ?_
  intro i h
  rw [read_pair _ _ _ h,ite_eq_left (show i < a.1 from h)]
  exact Nat.zero_add _

theorem assoc (a b c : Block) : pair (pair a b) c = pair a (pair b c) := by
  apply ext (Nat.add_assoc a.1 b.1 c.1)
  intro i h
  change i < a.1 + b.1 + c.1 at h
  rw [read_pair _ _ _ h,read_pair a (pair b c) _ (show i < a.1 + (b.1+c.1) by omega)]
  change (if i < a.1+b.1 then c.1 + read (pair a b) i else read c (i-(a.1+b.1))) =
    if i < a.1 then b.1+c.1+read a i else read (pair b c) (i-a.1)
  by_cases k : i < a.1
  · have j : i < a.1+b.1 := by omega
    rw [ite_eq_left j,read_pair _ _ _ j,ite_eq_left k,ite_eq_left k]
    omega
  rw [ite_eq_right k,read_pair b c _ (by omega)]
  by_cases j : i < a.1+b.1
  · rw [ite_eq_left j,read_pair _ _ _ j,ite_eq_right k,ite_eq_left (by omega)]
  rw [ite_eq_right j,ite_eq_right (by omega),Nat.sub_sub]

def Indecomposable (p : Block) : Prop :=
  0 < p.1 ∧ ¬ ∃ a b : Block, 0 < a.1 ∧ 0 < b.1 ∧ p = pair a b

abbrev Piece := {p : Block // Indecomposable p}

def assemble : List Piece → Block
  | [] => zeroBlock
  | a :: l => pair a.val (assemble l)

theorem combine (l r : List Piece) : assemble (l ++ r) = pair (assemble l) (assemble r) := by
  induction l with
  | nil => exact (left_id _).symm
  | cons a l ih => rw [List.cons_append,assemble,assemble,ih,assoc]

theorem factors (p : Block) : ∃ l : List Piece, assemble l = p := by
  suffices ∀ n, ∀ q : Block, q.1 = n → ∃ l, assemble l = q from this _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hn
    by_cases z : q.1 = 0
    · exact ⟨[],ext z.symm (fun i hi => (Nat.not_lt_zero i hi).elim)⟩
    by_cases s : ∃ a b : Block, 0 < a.1 ∧ 0 < b.1 ∧ q = pair a b
    · obtain ⟨a,b,ha,hb,rfl⟩ := s
      change a.1 + b.1 = n at hn
      obtain ⟨l,rfl'⟩ := ih a.1 (by omega) a rfl
      obtain ⟨r,e⟩ := ih b.1 (by omega) b rfl
      exact ⟨l ++ r,by rw [combine,rfl',e]⟩
    exact ⟨[⟨q,Nat.pos_of_ne_zero z,s⟩],right_id q⟩

def factor (p : Block) := Classical.choose (factors p)

theorem factor_inj : Function.Injective factor := by
  exact Function.LeftInverse.injective (g := assemble) (fun p => Classical.choose_spec (factors p))

theorem assembled_size (l : List Piece) :
    weight (fun a : Piece => a.val.1) l = (assemble l).1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a.val.1 + weight _ l = a.val.1 + (assemble l).1
    rw [ih]

end Walk
