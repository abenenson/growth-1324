module

public import Growth1324.Upper.Survival.Drop

/-! # The recent pending openings of a first row

`stackOf x` lists, for each opening of `x` that is still pending, the forest read since then, the latest first.
`recent_split` cuts a first row with a nonzero mask at the earliest pending opening that the mask still sees. The
segment after it, completed by closings, is a forest `A` with at most eight vertices. With one more leaf it is a
forest `B`, and `trim B = A`.
-/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper.Survival

/-! ## Words of forests -/

def enc : Forest → List (Fin 2)
  | .nil => []
  | .node c f => 0 :: (enc c ++ 1 :: enc f)

theorem enc_join (F G : Forest) : enc (F.join G) = enc F ++ enc G := by
  induction F with
  | nil => rfl
  | node c f _ ih => simp [Forest.join, enc, ih]

theorem count_enc (F : Forest) : (enc F).count 0 = size F := by
  induction F with
  | nil => rfl
  | node c f ic ih => simp [enc, size, ic, ih]

/-- The word before the forest of the latest pending opening. -/
def pre : List Forest → List (Fin 2)
  | [] => []
  | G :: t => pre t ++ enc G ++ [0]

/-- The forest after closing all pending openings. -/
def complete : Forest → List Forest → Forest
  | F, [] => F
  | F, G :: t => complete (G.join (.node F .nil)) t

def vertices : List Forest → ℕ
  | [] => 0
  | G :: t => size G + 1 + vertices t

theorem size_complete (t : List Forest) : ∀ F, size (complete F t) = size F + vertices t := by
  induction t with
  | nil => intro F; rfl
  | cons G t ih =>
    intro F
    rw [complete, ih, size_join, vertices]
    simp only [size]
    omega

theorem count_pre (t : List Forest) : (pre t).count 0 = vertices t := by
  induction t with
  | nil => rfl
  | cons G t ih => simp [pre, vertices, ih, count_enc]; omega

theorem pre_append (t u : List Forest) : pre (t ++ u) = pre u ++ pre t := by
  induction t with
  | nil => simp [pre]
  | cons G t ih => simp [pre, ih]

/-- Closing all pending openings completes the word. -/
theorem enc_complete (t : List Forest) : ∀ F, pre t ++ enc F ++ List.replicate t.length 1 = enc (complete F t) := by
  induction t with
  | nil => intro F; simp [pre, complete]
  | cons G t ih =>
    intro F
    rw [complete, ← ih, enc_join]
    simp [pre, enc, List.replicate_succ]

/-! ## The last vertex -/

theorem trim_node {f : Forest} (c : Forest) (h : f ≠ .nil) : trim (.node c f) = .node c (trim f) := by
  cases f with
  | nil => exact absurd rfl h
  | node d g => cases c <;> rfl

theorem trim_single {c : Forest} (h : c ≠ .nil) : trim (.node c .nil) = .node (trim c) .nil := by
  cases c with
  | nil => exact absurd rfl h
  | node d g => rfl

theorem join_ne_nil (G : Forest) {F : Forest} (h : F ≠ .nil) : G.join F ≠ .nil := by
  cases G with
  | nil => exact h
  | node c f => simp [Forest.join]

theorem trim_join (G : Forest) {F : Forest} (h : F ≠ .nil) : trim (G.join F) = G.join (trim F) := by
  induction G with
  | nil => rfl
  | node c f _ ih =>
    rw [Forest.join, trim_node c (join_ne_nil f h), ih]
    rfl

theorem trim_complete (t : List Forest) : ∀ {F : Forest}, F ≠ .nil → trim (complete F t) = complete (trim F) t := by
  induction t with
  | nil => intro F _; rfl
  | cons G t ih =>
    intro F h
    rw [complete, ih (join_ne_nil G (by simp)), trim_join G (by simp), trim_single h]
    rfl

theorem before_node {f : Forest} (c : Forest) (h : f ≠ .nil) (i : Mask) :
    before i (.node c f) = before (down (pass (up i) c)) f := by
  cases f with
  | nil => exact absurd rfl h
  | node d g => cases c <;> rfl

theorem before_join (G : Forest) {F : Forest} (h : F ≠ .nil) : ∀ i, before i (G.join F) = before (pass i G) F := by
  induction G with
  | nil => intro i; rfl
  | node c f _ ih =>
    intro i
    rw [Forest.join, before_node c (join_ne_nil f h), ih]
    rfl

theorem before_single {c : Forest} (h : c ≠ .nil) (i : Mask) : before i (.node c .nil) = before (up i) c := by
  cases c with
  | nil => exact absurd rfl h
  | node d g => rfl

theorem pass_join (G F : Forest) : ∀ i, pass i (G.join F) = pass (pass i G) F := by
  induction G with
  | nil => intro i; rfl
  | node c f _ ih =>
    intro i
    rw [Forest.join, pass, ih]
    rfl

/-! ## The mask of a stack -/

/-- The mask after a stack of pending openings. -/
def maskOf : List Forest → Mask
  | [] => 0
  | F :: t => pass (up (maskOf t)) F

theorem before_complete (t : List Forest) : ∀ {F : Forest}, F ≠ .nil →
    before 1 (complete F t) = before (up (maskOf t)) F := by
  induction t with
  | nil => intro F _; rw [complete, maskOf]; congr 1
  | cons G t ih =>
    intro F h
    rw [complete, ih (join_ne_nil G (by simp)), before_join G (by simp), before_single h]
    rfl

theorem double_iter_val (n : ℕ) (i : Mask) : (double^[n] i).val = 2 ^ n * i.val % 512 := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply', double]
    simp only [ih]
    rw [Nat.mul_mod_mod, pow_succ]
    congr 1
    ring

theorem down_double_iter (n : ℕ) (i : Mask) : down (double^[n] i) = double^[n] (down i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', down_double, ih, ← Function.iterate_succ_apply' double]

theorem double_zero (n : ℕ) : double^[n] 0 = 0 := by
  apply Fin.ext
  rw [double_iter_val]
  change 2 ^ n * 0 % 512 = 0
  simp

theorem pass_eq (F : Forest) : ∀ i, pass i F = double^[size F] i := by
  induction F with
  | nil => intro i; rfl
  | node c f ic ih =>
    intro i
    have e : size (.node c f) = size f + (size c + 1) := by simp only [size]; omega
    rw [pass, ih, ic, down_double_iter, down_up, e, Function.iterate_add_apply, Function.iterate_succ_apply]

theorem double_iter_large {n : ℕ} (h : 9 ≤ n) (i : Mask) : double^[n] i = 0 := by
  apply Fin.ext
  rw [double_iter_val]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_assoc]
  exact Nat.mul_mod_right 512 _

theorem double_iter_up {n : ℕ} {i j : Mask} (h : double^[n + 1] i = double^[n + 1] j) :
    double^[n] (up i) = double^[n] (up j) := by
  have h' := congrArg Fin.val h
  rw [double_iter_val, double_iter_val] at h'
  apply Fin.ext
  rw [double_iter_val, double_iter_val]
  have e : ∀ k : Mask, 2 ^ n * (up k).val % 512 = (2 ^ (n + 1) * k.val + 2 ^ n) % 512 := fun k => by
    change 2 ^ n * ((2 * k.val + 1) % 512) % 512 = _
    rw [Nat.mul_mod_mod]
    congr 1
    ring
  rw [e, e, Nat.add_mod, h', ← Nat.add_mod]

/-! ## The stack of a word -/

def close : List Forest → List Forest
  | F :: G :: t => G.join (.node F .nil) :: t
  | _ => []

def stackOf (x : List (Fin 2)) : List Forest := x.foldl (fun l e => if e = 0 then .nil :: l else close l) []

def maskFrom (i : Mask) (x : List (Fin 2)) : Mask := x.foldl (fun i e => if e = 0 then up i else down i) i

theorem stackOf_open (x : List (Fin 2)) : stackOf (x ++ [0]) = .nil :: stackOf x := by simp [stackOf]
theorem stackOf_close (x : List (Fin 2)) : stackOf (x ++ [1]) = close (stackOf x) := by simp [stackOf]
theorem maskFrom_open (i : Mask) (x : List (Fin 2)) : maskFrom i (x ++ [0]) = up (maskFrom i x) := by simp [maskFrom]
theorem maskFrom_close (i : Mask) (x : List (Fin 2)) : maskFrom i (x ++ [1]) = down (maskFrom i x) := by
  simp [maskFrom]

theorem maskFrom_eq (x : List (Fin 2)) : maskFrom 0 x = maskOf (stackOf x) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x e ih =>
    have he : e = 0 ∨ e = 1 := by omega
    rcases he with rfl | rfl
    · rw [maskFrom_open, stackOf_open, ih]
      rfl
    · rw [maskFrom_close, stackOf_close, ih]
      generalize stackOf x = l
      match l with
      | [] => decide
      | [F] =>
        change down (pass (up 0) F) = 0
        rw [pass_eq, down_double_iter, down_up, ← Function.iterate_succ_apply double, double_zero]
      | F :: G :: t =>
        change _ = pass (up (maskOf t)) (G.join (.node F .nil))
        rw [pass_join]
        rfl

/-- A row is its past, the earliest pending opening and the stack. -/
theorem exists_prefix (x : List (Fin 2)) : ∀ F t, stackOf x = F :: t → ∃ y, x = y ++ 0 :: (pre t ++ enc F) := by
  induction x using List.reverseRecOn with
  | nil => intro F t h; exact absurd h (by simp [stackOf])
  | append_singleton x e ih =>
    intro F t h
    have he : e = 0 ∨ e = 1 := by omega
    rcases he with rfl | rfl
    · rw [stackOf_open] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      cases hs : stackOf x with
      | nil => exact ⟨x, by simp [pre, enc]⟩
      | cons G u =>
        obtain ⟨y, hy⟩ := ih G u hs
        exact ⟨y, by rw [hy]; simp [pre, enc]⟩
    · rw [stackOf_close] at h
      match hs : stackOf x with
      | [] => rw [hs] at h; exact absurd h (by simp [close])
      | [G] => rw [hs] at h; exact absurd h (by simp [close])
      | G :: G' :: u =>
        rw [hs] at h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        obtain ⟨y, hy⟩ := ih G (G' :: u) hs
        exact ⟨y, by rw [hy]; simp [pre, enc, enc_join]⟩

/-- The mask sees only an initial part of the stack with few vertices. -/
theorem recent_stack (l : List Forest) : ∀ c, double^[c] (maskOf l) ≠ 0 → ∃ F t u, l = F :: (t ++ u) ∧
    double^[c] (maskOf (F :: t)) = double^[c] (maskOf l) ∧ c + (size F + vertices t) ≤ 8 := by
  induction l with
  | nil => intro c h; exact absurd (double_zero c) h
  | cons F t ih =>
    intro c h
    have e : ∀ t, double^[c] (maskOf (F :: t)) = double^[c + size F] (up (maskOf t)) := fun t => by
      rw [maskOf, pass_eq, Function.iterate_add_apply]
    by_cases h0 : double^[c + size F + 1] (maskOf t) = 0
    · refine ⟨F, [], t, rfl, ?_, ?_⟩
      · rw [e, e]
        exact double_iter_up (by rw [h0, maskOf, double_zero])
      · by_contra hc
        rw [e] at h
        exact h (double_iter_large (by simp only [vertices] at hc; omega) _)
    · obtain ⟨F', t', u, rfl, h1, h2⟩ := ih _ h0
      refine ⟨F, F' :: t', u, rfl, ?_, ?_⟩
      · rw [e, e]
        exact double_iter_up h1
      · simp only [vertices]
        omega

/-- The cut at the earliest pending opening that the mask sees. -/
theorem recent_split (x : List (Fin 2)) (h : maskFrom 0 x ≠ 0) : ∃ y F t, x = y ++ 0 :: (pre t ++ enc F) ∧
    before 1 (complete .nil (F :: t)) = maskFrom 0 x ∧ size F + vertices t ≤ 8 := by
  rw [maskFrom_eq] at h ⊢
  obtain ⟨F, t, u, hl, h1, h2⟩ := recent_stack (stackOf x) 0 h
  obtain ⟨y, hy⟩ := exists_prefix x F (t ++ u) hl
  have hu : ∃ y', y ++ 0 :: pre u = y' ++ [0] := by
    cases u with
    | nil => exact ⟨y, rfl⟩
    | cons G u => exact ⟨y ++ 0 :: (pre u ++ enc G), by simp [pre]⟩
  obtain ⟨y', hy'⟩ := hu
  refine ⟨y', F, t, ?_, ?_, by omega⟩
  · rw [hy, pre_append]
    have := congrArg (· ++ (pre t ++ enc F)) hy'
    simpa using this
  · rw [complete, before_complete t (join_ne_nil F (by simp)), before_join F (by simp)]
    exact h1

theorem trim_complete_leaf (F : Forest) (t : List Forest) : trim (complete .nil (F :: t)) = complete F t := by
  rw [complete, trim_complete t (join_ne_nil F (by simp)), trim_join F (by simp)]
  simp [trim]

end Growth1324.Upper.Survival
