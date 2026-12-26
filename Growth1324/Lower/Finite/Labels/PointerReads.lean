module

public import Growth1324.Lower.Finite.Labels.KeptRows

/-! # Labels read from their pointers

A list of labels stores each nonempty label by two earlier places: the forest without its last root, and the
children of that root. `labelAt` reads the forest at a place. `keyAt` computes the key of its code from the
same two pointers, without the forest and without a stored column.

`keyAt` is zero when a pointer does not go back or when the label has 32 vertices or more. One walk that finds
the keys increasing therefore gives everything that the shared index and the selector ask of a label list:

* the reader satisfies the equations of the stored form (`labelAt_zero`, `labelAt_step`);
* different places hold different labels (`labelAt_inj`);
* every digit is below 32, and the key is the key of the actual code (`labelAt_key`);
* with `size ≤ 2^depth`, bisection finds each label at its own place (`placeBy_labelAt`). -/
@[expose] public section
namespace Domino.Motif.Bind.Rule
open Forest Checker Checker.Direct Checker.Direct.Cuts

/-! ## The code of a forest, in a form that can be evaluated -/

/-- Widths of the gaps after the first, with the end gap. -/
def widths (f : Forest) : Code := ((Context.gaps f++[f]).drop 1).map nodes

theorem widths_length (f : Forest) : (widths f).length = nodes f := by
  rw [widths,List.length_map,List.length_drop,List.length_append,Context.gap_length,List.length_singleton,
    Nat.add_sub_cancel]

/-- These are the codes that a site asks for. -/
theorem widths_code (f : Forest) : widths f = Context.code f := by
  refine List.ext_getElem ((widths_length f).trans (Context.code_length f).symm) fun i hi hj ↦ ?_
  have len : i+1 < (Context.gaps f++[f]).length := by
    rw [widths_length] at hi
    rw [List.length_append,Context.gap_length,List.length_singleton]
    omega
  have w := Context.gap_width (List.getElem?_eq_getElem len)
  have e : width (Context.code f) (i+1) = (Context.code f)[i] := by simp [width,hj]
  refine Eq.trans ?_ (w.symm.trans e)
  simp only [widths,List.getElem_map,List.getElem_drop,Nat.add_comm 1 i]

theorem widths_le {f : Forest} {d : ℕ} (hd : d ∈ widths f) : d ≤ nodes f := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hd
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop hg)
  have b := Context.gap_barrier (List.getElem?_eq_getElem hi)
  have lt := hi
  rw [List.length_append,Context.gap_length,List.length_singleton] at lt
  omega

private theorem widths_zero (c : Forest) : 0 :: widths c = (Context.gaps c).map nodes++[nodes c] := by
  cases c with
  | nil => rfl
  | node a b => simp [widths,Context.gaps_node,nodes]

private theorem widths_join (p c : Forest) : widths (p.join (.node c .nil)) =
    widths p++((Context.gaps c).map nodes++[nodes p+nodes c+1]) := by
  have g : Context.gaps (p.join (.node c .nil)) = Context.gaps p++p::Context.gaps c := by
    rw [Context.gaps_join]
    simp only [Context.scan,List.map_cons,List.append_nil]
    rw [Context.forget .nil c false]
    rfl
  have n : nodes (p.join (.node c .nil)) = nodes p+nodes c+1 := by
    rw [nodes_join]
    simp only [nodes]
    omega
  have split : Context.gaps p++p::Context.gaps c++[p.join (.node c .nil)] =
      (Context.gaps p++[p])++(Context.gaps c++[p.join (.node c .nil)]) := by simp
  rw [widths,g,split,List.drop_append_of_le_length (by simp),List.map_append,List.map_append,
    List.map_singleton,n]
  rfl

/-! ## Keys by recursion -/

private theorem fold_add (a : ℕ) (l : Code) :
    l.foldl (fun n d ↦ 32*n+d) a = a*32^l.length+l.foldl (fun n d ↦ 32*n+d) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons d l ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,ih (32*0+d),List.length_cons,pow_succ]
    ring

private theorem fold_lt {l : Code} (h : ∀ d ∈ l, d < 32) (a : ℕ) :
    l.foldl (fun n d ↦ 32*n+d) a < (a+1)*32^l.length := by
  induction l generalizing a with
  | nil => simp
  | cons d l ih =>
    have hd := h d List.mem_cons_self
    rw [List.foldl_cons,List.length_cons,pow_succ]
    calc
      _ < (32*a+d+1)*32^l.length := ih (fun e he ↦ h e (List.mem_cons_of_mem _ he)) _
      _ ≤ (32*(a+1))*32^l.length := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

/-- The key of a label from the keys of its two parts. -/
theorem rawKey_join (p c : Forest) : rawKey (widths (p.join (.node c .nil)))+32^nodes c =
    rawKey (widths p)*32^(nodes c+1)+rawKey (widths c)+nodes p+1 := by
  have len : ((Context.gaps c).map nodes).length = nodes c := by rw [List.length_map,Context.gap_length]
  have a := fold_add (rawKey (widths p)) ((Context.gaps c).map nodes)
  have b := fold_add 1 ((Context.gaps c).map nodes)
  have k : rawKey (widths c) = _ := fold_add 1 (widths c)
  have k' := fold_add 32 (widths c)
  rw [len] at a b
  rw [widths_length] at k k'
  have z := congrArg (List.foldl (fun n d ↦ 32*n+d) 1) (widths_zero c)
  rw [List.foldl_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,show 32*1+0 = 32 from rfl,k',b] at z
  have e : rawKey (widths (p.join (.node c .nil))) =
      32*((Context.gaps c).map nodes).foldl (fun n d ↦ 32*n+d) (rawKey (widths p))+(nodes p+nodes c+1) := by
    rw [widths_join,rawKey,List.foldl_append,List.foldl_append]
    rfl
  rw [e,a,k,pow_succ]
  generalize 32^nodes c = x at z ⊢
  have f : (widths c).foldl (fun n d ↦ 32*n+d) 0 =
      32*((Context.gaps c).map nodes).foldl (fun n d ↦ 32*n+d) 0+nodes c := by omega
  rw [f]
  ring

/-- Below 32 vertices the key shows the number of vertices. -/
theorem rawKey_size {f : Forest} (h : nodes f < 32) : (rawKey (widths f)).log2/5 = nodes f := by
  have low : 32^nodes f ≤ rawKey (widths f) := by
    have e : rawKey (widths f) = _ := fold_add 1 (widths f)
    rw [widths_length] at e
    omega
  have high : rawKey (widths f) < 2*32^nodes f := by
    have e : rawKey (widths f) < _ := fold_lt (fun d hd ↦ (widths_le hd).trans_lt h) 1
    rw [widths_length] at e
    omega
  have e : (32:ℕ)^nodes f = 2^(5*nodes f) := by rw [pow_mul]; norm_num
  rw [e] at low high
  have ne : rawKey (widths f) ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) low).ne'
  rw [(Nat.log2_eq_iff ne).mpr ⟨low,by rw [pow_succ]; omega⟩]
  omega

/-! ## The reader -/

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

private theorem beq_zero {i : ℕ} (h : 0 < i) : Nat.beq i 0 = false := by
  cases i with
  | zero => omega
  | succ i => rfl

section
variable (left kids : ℕ → ℕ)

/-- The forest at a place, for a bounded number of steps. -/
def forestF : ℕ → ℕ → Forest
  | 0, _ => .nil
  | n+1, i => bif Nat.beq i 0 then .nil else
      (forestF n (left i)).join (.node (forestF n (kids i)) .nil)

/-- **The label at a place.** Place zero holds the empty label. -/
def labelAt (i : ℕ) : Forest := forestF left kids i i

/-- The key of a label from the keys of its two parts, or zero at 32 vertices. -/
def keyStep (x y : ℕ) : ℕ :=
  Matched.force (x.log2/5) fun n ↦ Matched.force (y.log2/5) fun m ↦
    bif Nat.blt 0 x && Nat.blt 0 y && Nat.blt (n+m) 31 then x*32^(m+1)+y+n+1-32^m else 0

/-- The key at a place, or zero if a pointer does not go back. -/
def keyF : ℕ → ℕ → ℕ
  | 0, i => bif Nat.beq i 0 then 1 else 0
  | n+1, i => bif Nat.beq i 0 then 1 else
      Matched.force (left i) fun l ↦ Matched.force (kids i) fun k ↦
        bif Nat.blt l i && Nat.blt k i then
          Matched.force (keyF n l) fun x ↦ Matched.force (keyF n k) fun y ↦ keyStep x y
        else 0

/-- **The key at a place**, computed from the pointers. A label below 32 vertices needs no more steps. -/
def keyAt (i : ℕ) : ℕ := keyF left kids 32 i

/-- The key table of the first `size` places, for `PickTable.find`. -/
def keyTable (size depth : ℕ) : PickTable ℕ := ⟨size,depth,keyAt left kids,id⟩

end

/-! ## One walk over the keys -/

def rise (key : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | m+1, i, x => Matched.force (i+1) fun j ↦ Matched.force (key j) fun y ↦ Nat.blt x y && rise key m j y

/-- The keys from place `i` to place `i+m` increase. Each key is computed once. -/
def climb (key : ℕ → ℕ) (m i : ℕ) : Bool := Matched.force (key i) fun x ↦ rise key m i x

/-- Increasing keys between two places. Pieces are put together with `Rising.trans`. -/
def Rising (key : ℕ → ℕ) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → key i < key (i+1)

theorem Rising.trans {key : ℕ → ℕ} {a b c : ℕ} (h : Rising key a b) (u : Rising key b c) : Rising key a c :=
  fun i l r ↦ (lt_or_ge i b).elim (h i l) fun g ↦ u i g r

private theorem rise_sound {key : ℕ → ℕ} {m i : ℕ} (h : rise key m i (key i) = true) :
    Rising key i (i+m) := by
  induction m generalizing i with
  | zero => intro j a b; omega
  | succ m ih =>
    simp only [rise,force_eq,Bool.and_eq_true,Nat.blt_eq] at h
    intro j a b
    rcases a.eq_or_lt with rfl|lt
    · exact h.1
    exact ih h.2 j lt (by omega)

theorem climb_sound {key : ℕ → ℕ} {m i : ℕ} (h : climb key m i = true) : Rising key i (i+m) := by
  rw [climb,force_eq] at h
  exact rise_sound h

/-! ## What the walk gives -/

section
variable {left kids : ℕ → ℕ} {size : ℕ}

/-- Both pointers of a nonempty label go back. -/
def Back (left kids : ℕ → ℕ) (size : ℕ) : Prop := ∀ i, 0 < i → i < size → left i < i ∧ kids i < i

private theorem forest_fuel (back : Back left kids size) (i : ℕ) (hi : i < size) :
    ∀ n, i ≤ n → forestF left kids n i = labelAt left kids i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro n le
    rcases i.eq_zero_or_pos with rfl|pos
    · cases n <;> rfl
    obtain ⟨a,b⟩ := back i pos hi
    obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    obtain ⟨j,hj⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    have one (m : ℕ) (hm : j ≤ m) : forestF left kids (m+1) i =
        (labelAt left kids (left i)).join (.node (labelAt left kids (kids i)) .nil) := by
      rw [forestF,beq_zero pos,Bool.cond_false,ih _ a (a.trans hi) m (by omega),
        ih _ b (b.trans hi) m (by omega)]
    have e := one j le_rfl
    rw [← hj] at e
    rw [one n (by omega)]
    exact e.symm

theorem labelAt_zero : labelAt left kids 0 = .nil := rfl

/-- **The stored form.** This is the premise of `KeptIndex.promote_drop`. -/
theorem labelAt_step (back : Back left kids size) {i : ℕ} (pos : 0 < i) (hi : i < size) :
    labelAt left kids i = (labelAt left kids (left i)).join (.node (labelAt left kids (kids i)) .nil) := by
  obtain ⟨a,b⟩ := back i pos hi
  rw [← forest_fuel back i hi (i+1) (by omega),forestF,beq_zero pos,Bool.cond_false,
    forest_fuel back _ (a.trans hi) i a.le,forest_fuel back _ (b.trans hi) i b.le]

private theorem keyStep_left (y : ℕ) : keyStep 0 y = 0 := by
  simp only [keyStep,force_eq,show Nat.blt 0 0 = false from rfl,Bool.false_and,Bool.cond_false]

private theorem keyStep_right (x : ℕ) : keyStep x 0 = 0 := by
  simp only [keyStep,force_eq,show Nat.blt 0 0 = false from rfl,Bool.and_false,Bool.false_and,Bool.cond_false]

private theorem keyStep_sound {p c : Forest} (hp : nodes p < 32) (hc : nodes c < 32)
    (h : keyStep (rawKey (widths p)) (rawKey (widths c)) ≠ 0) :
    nodes (p.join (.node c .nil)) < 32 ∧
      keyStep (rawKey (widths p)) (rawKey (widths c)) = rawKey (widths (p.join (.node c .nil))) := by
  have n : nodes (p.join (.node c .nil)) = nodes p+nodes c+1 := by
    rw [nodes_join]
    simp only [nodes]
    omega
  simp only [keyStep,force_eq,rawKey_size hp,rawKey_size hc] at h ⊢
  rw [Bool.cond_eq_ite] at h ⊢
  split at h
  · rename_i ok
    rw [ite_eq_left ok]
    simp only [Bool.and_eq_true,Nat.blt_eq] at ok
    exact ⟨by omega,Nat.sub_eq_of_eq_add (rawKey_join p c).symm⟩
  contradiction

private theorem keyF_back {n i : ℕ} (pos : 0 < i) (h : keyF left kids n i ≠ 0) : left i < i ∧ kids i < i := by
  cases n with
  | zero =>
    rw [keyF,beq_zero pos] at h
    exact absurd rfl h
  | succ n =>
    rw [keyF,beq_zero pos,Bool.cond_false] at h
    simp only [force_eq] at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i ok
      simpa only [Bool.and_eq_true,Nat.blt_eq] using ok
    contradiction

private theorem keyF_sound (back : Back left kids size) (n : ℕ) {i : ℕ} (hi : i < size)
    (h : keyF left kids n i ≠ 0) : nodes (labelAt left kids i) < 32 ∧
      keyF left kids n i = rawKey (widths (labelAt left kids i)) := by
  induction n generalizing i with
  | zero =>
    rcases i.eq_zero_or_pos with rfl|pos
    · exact ⟨by rw [labelAt_zero]; decide,rfl⟩
    rw [keyF,beq_zero pos] at h
    exact absurd rfl h
  | succ n ih =>
    rcases i.eq_zero_or_pos with rfl|pos
    · exact ⟨by rw [labelAt_zero]; decide,rfl⟩
    obtain ⟨a,b⟩ := back i pos hi
    rw [labelAt_step back pos hi]
    rw [keyF,beq_zero pos,Bool.cond_false] at h ⊢
    simp only [force_eq,Nat.blt_eq.mpr a,Nat.blt_eq.mpr b,Bool.and_self,Bool.cond_true] at h ⊢
    obtain ⟨sl,el⟩ := ih (a.trans hi) fun e ↦ h (by rw [e]; exact keyStep_left _)
    obtain ⟨sk,ek⟩ := ih (b.trans hi) fun e ↦ h (by rw [e]; exact keyStep_right _)
    rw [el,ek] at h ⊢
    exact keyStep_sound sl sk h

variable (up : ∀ i, i+1 < size → keyAt left kids i < keyAt left kids (i+1))
include up

private theorem keyAt_ne {i : ℕ} (hi : i < size) : keyAt left kids i ≠ 0 := by
  cases i with
  | zero => exact Nat.one_ne_zero
  | succ i => exact ((Nat.zero_le _).trans_lt (up i hi)).ne'

/-- Increasing keys leave no pointer that does not go back. -/
theorem back_of_up : Back left kids size := fun _ pos hi ↦ keyF_back pos (keyAt_ne up hi)

theorem labelAt_small {i : ℕ} (hi : i < size) : nodes (labelAt left kids i) < 32 :=
  (keyF_sound (back_of_up up) 32 hi (keyAt_ne up hi)).1

/-- **The key table is right**, with the guard on the digits. -/
theorem labelAt_key {i : ℕ} (hi : i < size) :
    codeKey (widths (labelAt left kids i)) = some (keyAt left kids i) := by
  obtain ⟨small,e⟩ := keyF_sound (back_of_up up) 32 hi (keyAt_ne up hi)
  have all : (widths (labelAt left kids i)).all (Nat.blt · 32) = true :=
    List.all_eq_true.mpr fun d hd ↦ Nat.blt_eq.mpr ((widths_le hd).trans_lt small)
  rw [codeKey,all,Bool.cond_true,keyAt,e]

/-- **Different places hold different labels.** This is the premise of `KeptIndex.Law.image`. -/
theorem labelAt_inj {i j : ℕ} (hi : i < size) (hj : j < size) (e : labelAt left kids i = labelAt left kids j) :
    i = j := by
  have same : keyAt left kids i = keyAt left kids j :=
    Option.some.inj ((labelAt_key up hi).symm.trans ((congrArg (codeKey ∘ widths) e).trans (labelAt_key up hj)))
  have mono {a b : ℕ} (ab : a < b) (hb : b < size) : keyAt left kids a < keyAt left kids b :=
    PickTable.mono (t := keyTable left kids size 0) up ab hb
  rcases lt_trichotomy i j with l|l|l
  · exact absurd same (mono l hj).ne
  · exact l
  exact absurd same.symm (mono l hi).ne

/-- **Each label is found at its own place**, for every code map that agrees with the codes on the labels. -/
theorem placeBy_labelAt {depth : ℕ} (deep : size ≤ 2^depth) {codes : Forest → Code}
    (same : ∀ i < size, codes (labelAt left kids i) = Context.code (labelAt left kids i)) {i : ℕ}
    (hi : i < size) : placeBy (keyTable left kids size depth) codes (labelAt left kids i) = some i :=
  placeBy_label (names := keyTable left kids size depth) (label := labelAt left kids) up deep (fun _ _ ↦ rfl)
    (fun j hj ↦ by
      rw [same j hj,← widths_code]
      exact labelAt_key up hj) hi

end

end Domino.Motif.Bind.Rule
