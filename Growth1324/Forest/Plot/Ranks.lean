module

public import Growth1324.Statement
public import Growth1324.Forest.Trace

@[expose] public section

/-! Coordinates are zero based. The vertical coordinate increases down the page. -/

namespace Growth1324.Forest.Plot
open Trace

abbrev Graph := ℕ → ℕ → Prop

structure Square (n : ℕ) (g : Graph) : Prop where
  bounds : ∀ {x y}, g x y → x < n ∧ y < n
  row : ∀ {x}, x < n → ∃ y, g x y
  col : ∀ {y}, y < n → ∃ x, g x y
  rowEq : ∀ {x y z}, g x y → g x z → y = z
  colEq : ∀ {x y z}, g x y → g z y → x = z

def Clean (g : Graph) : Prop :=
  ∀ ⦃a b c i j k⦄, g a i → g b j → g c k → a < b → b < c → k < i → i < j → False

def Safe (g : Graph) : Prop :=
  ∀ ⦃a b c d i j k l⦄, g a i → g b j → g c k → g d l →
    a < b → b < c → c < d → l < j → j < k → k < i → False

theorem capacity {m n : ℕ} {g : Graph}
    (total : ∀ i < m, ∃ j < n, g i j)
    (inj : ∀ {i k j}, g i j → g k j → i = k) : m ≤ n := by
  have h (i : Fin m) : ∃ j : Fin n, g i j := by
    obtain ⟨j, hj, e⟩ := total i i.isLt
    exact ⟨⟨j, hj⟩, e⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro i k e
    exact Fin.ext (inj (hf i) (e.symm ▸ hf k))
  simpa using Fintype.card_le_of_injective f hi

variable {w v : Bits} {b c : Bool} {i j k l p q n : ℕ}

theorem lengths (w : Bits) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp <;> omega

theorem occBound (a : Occ w b i p) : i < w.count b ∧ p < w.length := by
  obtain ⟨s, t, rfl, rfl, rfl⟩ := a
  rw [List.count_append, List.count_cons_self, List.length_append, List.length_cons]
  omega

theorem occAt (h : p < w.length) : ∃ b i, Occ w b i p :=
  ⟨w[p], _, occ_iff.mpr ⟨by simp [h], rfl⟩⟩

theorem occSame (a : Occ w b i p) (d : Occ w c j p) : b = c ∧ i = j := by
  obtain ⟨u, e⟩ := occ_iff.mp a
  obtain ⟨v, f⟩ := occ_iff.mp d
  have := Option.some.inj (u.symm.trans v)
  subst c
  exact ⟨rfl, e.symm.trans f⟩

theorem countMono (w : Bits) (b : Bool) (h : p ≤ q) :
    (w.take p).count b ≤ (w.take q).count b := by
  have e := congrArg (List.count b) (List.take_append_drop p (w.take q))
  rw [List.count_append, List.take_take, Nat.min_eq_left h] at e
  omega

theorem occLt (a : Occ w b i p) (h : p < q) : i < (w.take q).count b := by
  apply lt_of_lt_of_le _ (countMono w b h)
  obtain ⟨s, t, rfl, rfl, rfl⟩ := a
  rw [show s.length.succ = s.length + 1 by rfl, List.take_length_add_append]
  simp

theorem earlier (a : Occ w b i p) : p < q ↔ i < (w.take q).count b := by
  refine ⟨occLt a, fun h => ?_⟩
  by_contra! e
  have := countMono w b e
  have := (occ_iff.mp a).2
  omega

theorem order (a : Occ w b i p) (d : Occ w b j q) : p < q ↔ i < j := by
  rw [earlier a, (occ_iff.mp d).2]

theorem occAppend (a : Occ w b i p) (v : Bits) : Occ (w ++ v) b i p := by
  obtain ⟨s, t, rfl, rfl, rfl⟩ := a
  exact ⟨s, t ++ v, by simp, rfl, rfl⟩

theorem occPos (a : Occ w false j q) : q = (w.take q).count true + j := by
  have h := lengths (w.take q)
  rw [(occ_iff.mp a).2, List.length_take, Nat.min_eq_left (occBound a).2.le] at h
  exact h.symm

theorem wordExt (len : w.length = v.length)
    (eq : ∀ p : ℕ, w[p]? = some true ↔ v[p]? = some true) : w = v := by
  apply List.ext_getElem len
  intro i hi hj
  have h := eq i
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h
  cases a : w[i] <;> cases d : v[i] <;> simp_all

theorem closeExt (len : w.length = v.length)
    (eq : ∀ p : ℕ, w[p]? = some false ↔ v[p]? = some false) : w = v := by
  apply List.ext_getElem len
  intro i hi hj
  have h := eq i
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h
  cases a : w[i] <;> cases d : v[i] <;> simp_all

theorem prefixBound (w : Bits) (p : ℕ) (b : Bool) : (w.take p).count b ≤ w.count b := by
  have e := congrArg (List.count b) (List.take_append_drop p w)
  rw [List.count_append] at e
  omega

theorem balanceOf (e : w.count true = w.count false)
    (h : ∀ j q, Occ w false j q → j < (w.take q).count true) : Balanced w := by
  refine ⟨e, fun p _ => ?_⟩
  by_contra! bad
  obtain ⟨q, a⟩ := occ_exists (lt_of_lt_of_le bad (prefixBound w p false))
  have := h _ _ a
  have := countMono w true ((earlier a).mpr bad).le
  omega

theorem cutWord (f : ℕ → ℕ) (mono : Monotone f) (z : f 0 = 0) (n : ℕ) :
    ∃ w : Bits, w.count true = f n ∧ w.count false = n ∧
      ∀ j q, Occ w false j q → (w.take q).count true = f (j+1) := by
  induction n with
  | zero =>
    refine ⟨[], z.symm, rfl, fun _ _ a => ?_⟩
    exact False.elim (Nat.not_lt_zero _ (occBound a).1)
  | succ n ih =>
    obtain ⟨w, ht, hf, hw⟩ := ih
    let u := w ++ List.replicate (f (n+1) - f n) true
    have ut : u.count true = f (n+1) := by
      simp [u, ht, Nat.add_sub_of_le (mono (show n ≤ n+1 by omega))]
    have uf : u.count false = n := by simp [u, hf, List.count_replicate]
    refine ⟨u ++ [false], by simp [ut], by simp [uf], fun j q a => ?_⟩
    by_cases hj : j < n
    · obtain ⟨p, b⟩ := occ_exists (show j < w.count false by omega)
      have d := occAppend (occAppend b (List.replicate (f (n+1) - f n) true)) [false]
      have e := occ_unique a d
      have := occPos a
      have := occPos b
      have := hw _ _ b
      omega
    · have l := (occBound a).1
      simp [uf] at l
      have r : j = n := by omega
      subst j
      have d : Occ (u ++ [false]) false n u.length := ⟨u, [], rfl, uf, rfl⟩
      rw [occ_unique a d, List.take_left, ut]

end Growth1324.Forest.Plot
