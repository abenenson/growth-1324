import Growth1324.Upper.Reader.StoppedPaths.MaximumPrinciple

namespace Signed.Gap

variable {ι : Type}

/-- A stop after a finite list of row choices. Equal choices retain multiplicity. -/
structure Path (ι : Type) where
  edges : Row ι
  last : ι
  weight : Rat

def extend (α : Rat) (e : ι × Rat) (p : Path ι) : Path ι :=
  ⟨e :: p.edges, p.last, ((1 - α) * e.2) * p.weight⟩

/-- Stop now or follow one listed edge and stop later. Missing mass dies. -/
def paths (α : Rat) (B : Kernel ι) : Nat → ι → List (Path ι)
  | 0, _ => []
  | n + 1, i => ⟨[], i, α⟩ :: (B i).flatMap fun e =>
      (paths α B n e.1).map (extend α e)

def total (L : Pay ι) : List (Path ι) → Rat
  | [] => 0
  | p :: t => p.weight * L p.last + total L t

def trunc (α : Rat) (B : Kernel ι) (L : Pay ι) (n : Nat) : Pay ι :=
  fun i => total L (paths α B n i)

def iter (f : Pay ι → Pay ι) (x : Pay ι) : Nat → Pay ι
  | 0 => x
  | n + 1 => f (iter f x n)

structure Law (α : Rat) (B : Kernel ι) : Prop where
  pos : 0 < α
  one : α ≤ 1
  weights : ∀ i, ∀ p ∈ B i, 0 ≤ p.2
  bound : ∀ i, mass (B i) ≤ 1

variable {α : Rat} {B : Kernel ι} {L U Y : Pay ι} {K M : Rat}

theorem appendTotal (s t : List (Path ι)) :
    total L (s ++ t) = total L s + total L t := by
  induction s with
  | nil => rw [List.nil_append, total, Rat.zero_add]
  | cons p s ih => rw [List.cons_append, total, total, ih, Rat.add_assoc]

theorem extendTotal (e : ι × Rat) (ps : List (Path ι)) :
    total L (ps.map (extend α e)) = ((1 - α) * e.2) * total L ps := by
  induction ps with
  | nil => rw [List.map_nil, total, Rat.mul_zero]
  | cons p ps ih =>
    rw [List.map_cons, total, ih, total, Rat.mul_add]
    exact congrArg (fun x => x + (1 - α) * e.2 * total L ps)
      (Rat.mul_assoc ((1 - α) * e.2) p.weight (L p.last))

theorem branches (r : Row ι) (ps : ι → List (Path ι)) :
    total L (r.flatMap fun e => (ps e.1).map (extend α e)) =
    (1 - α) * act (fun j => total L (ps j)) r := by
  induction r with
  | nil => rw [List.flatMap_nil, total, act, Rat.mul_zero]
  | cons e r ih =>
    obtain ⟨j, w⟩ := e
    rw [List.flatMap_cons, appendTotal, extendTotal, ih, act, Rat.mul_add, Rat.mul_assoc]

theorem empty (i : ι) : trunc α B L 0 i = 0 := rfl

theorem succ (n : Nat) : trunc α B L (n + 1) = step α B L (trunc α B L n) := by
  funext i
  unfold trunc step
  rw [paths, total, branches]

theorem iterate (n : Nat) : trunc α B L n = iter (step α B L) (fun _ => 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ, iter, ih]

theorem immediate (n : Nat) : trunc 1 B L (n + 1) = L := by
  funext i
  rw [succ, step, Rat.sub_self, Rat.zero_mul, Rat.add_zero, Rat.one_mul]

theorem cont (h : Law α B) : 0 ≤ 1 - α := (Rat.le_iff_sub_nonneg _ _).mp h.one

theorem weights (h : Law α B) (n : Nat) (i : ι) :
    ∀ p ∈ paths α B n i, 0 ≤ p.weight := by
  induction n generalizing i with
  | zero => intro p hp; exact nomatch hp
  | succ n ih =>
    intro p hp
    rw [paths] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Rat.le_of_lt h.pos
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
    exact Rat.mul_nonneg (Rat.mul_nonneg (cont h) (h.weights i e he)) (ih e.1 q hq)

theorem absIff {a k : Rat} : a.abs ≤ k ↔ a ≤ k ∧ -a ≤ k := by
  constructor
  · intro hk
    have zero := Rat.le_trans Rat.abs_nonneg hk
    rcases Rat.le_total (a := 0) (b := a) with h | h
    · rw [Rat.abs_of_nonneg h] at hk
      exact ⟨hk, Rat.le_trans (by simpa only [Rat.neg_zero] using Rat.neg_le_neg h) zero⟩
    · rw [Rat.abs_of_nonpos h] at hk
      exact ⟨Rat.le_trans h zero, hk⟩
  · rintro ⟨hp, hn⟩
    rcases Rat.le_total (a := 0) (b := a) with h | h
    · rw [Rat.abs_of_nonneg h]; exact hp
    · rw [Rat.abs_of_nonpos h]; exact hn

theorem splitCost (α k : Rat) : α * k + (1 - α) * k = k := by
  rw [← Rat.add_mul, Rat.add_comm α, Rat.sub_add_cancel, Rat.one_mul]

/-- Track stop and continuation errors separately, even for different stop inputs. -/
theorem stepGap (h : Law α B) {x y : Pay ι} (hm : 0 ≤ M)
    (hl : ∀ j, L j - U j ≤ K) (hx : ∀ j, x j - y j ≤ M) (i : ι) :
    step α B L x i - step α B U y i ≤ α * K + (1 - α) * M := by
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.sub_right_le_iff_le_add.mp (hl i))
    (Rat.le_of_lt h.pos)
  have b := Rat.mul_le_mul_of_nonneg_left
    (rowBound (B i) (h.weights i) (h.bound i) hm hx) (cont h)
  rw [Rat.mul_add] at a b
  apply Rat.sub_right_le_iff_le_add.mpr
  unfold step
  rw [Rat.add_assoc (α * K), Rat.add_left_comm ((1 - α) * M), ← Rat.add_assoc (α * K)]
  exact addBound a b

theorem stepDist (h : Law α B) {x y : Pay ι}
    (hl : ∀ j, (L j - U j).abs ≤ K) (hx : ∀ j, (x j - y j).abs ≤ M) (i : ι) :
    (step α B L x i - step α B U y i).abs ≤ α * K + (1 - α) * M := by
  have hm := Rat.le_trans Rat.abs_nonneg (hx i)
  apply absIff.mpr
  constructor
  · exact stepGap h hm (fun j => (absIff.mp (hl j)).1) (fun j => (absIff.mp (hx j)).1) i
  · rw [Rat.neg_sub]
    exact stepGap h hm (fun j => by rw [← Rat.neg_sub]; exact (absIff.mp (hl j)).2)
      (fun j => by rw [← Rat.neg_sub]; exact (absIff.mp (hx j)).2) i

theorem zeroAct (r : Row ι) : act (fun _ => 0) r = 0 := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨j,w⟩ := e
    rw [act, Rat.mul_zero, Rat.zero_add, ih]

theorem minusZero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem bounded (h : Law α B) (b : ∀ i, (L i).abs ≤ K) (n : Nat) (i : ι) :
    (trunc α B L n i).abs ≤ K := by
  induction n generalizing i with
  | zero =>
    rw [empty, Rat.abs_zero]
    exact Rat.le_trans Rat.abs_nonneg (b i)
  | succ n ih =>
    have e := stepDist h (L := L) (U := fun _ => 0) (x := trunc α B L n)
      (y := fun _ => 0) (K := K) (M := K)
      (fun j => by rw [minusZero]; exact b j) (fun j => by rw [minusZero]; exact ih j) i
    have z : step α B (fun _ => 0) (fun _ => 0) i = 0 := by
      rw [step, zeroAct, Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
    rw [z, minusZero, splitCost] at e
    rw [succ]
    exact e

theorem tail (h : Law α B) (b : ∀ i, (L i).abs ≤ K) (n m : Nat) (i : ι) :
    (trunc α B L (n + m) i - trunc α B L n i).abs ≤ K * (1 - α)^n := by
  induction n generalizing i with
  | zero =>
    rw [Nat.zero_add, empty, minusZero, Rat.pow_zero, Rat.mul_one]
    exact bounded h b m i
  | succ n ih =>
    have e := stepDist h (L := L) (U := L) (K := 0)
      (fun j => by rw [Rat.sub_self, Rat.abs_zero]; exact Rat.le_refl) ih i
    rw [Rat.mul_zero, Rat.zero_add, Rat.mul_comm (1 - α), Rat.mul_assoc, ← Rat.pow_succ] at e
    rw [Nat.succ_add, succ (n + m), succ n]
    exact e

/-- Same tail control for the sum with absolute payments, before cancellation. -/
theorem absoluteTail (h : Law α B) (b : ∀ i, (L i).abs ≤ K) (n m : Nat) (i : ι) :
    let A := fun j => (L j).abs
    (trunc α B A (n + m) i - trunc α B A n i).abs ≤ K * (1 - α)^n := by
  apply tail h
  intro j
  rw [Rat.abs_of_nonneg Rat.abs_nonneg]
  exact b j

/-- D bounds the excess in the stop input, M bounds the negative part of Y. -/
theorem withError (h : Law α B) {D : Rat} (hd : 0 ≤ D)
    (hl : ∀ i, L i - U i ≤ D) (hy : Super α B U Y)
    (hm : 0 ≤ M) (hn : ∀ i, -Y i ≤ M) (n : Nat) (i : ι) :
    trunc α B L n i - Y i ≤ D + M * (1 - α)^n := by
  induction n generalizing i with
  | zero =>
    rw [empty, Rat.sub_eq_add_neg, Rat.zero_add, Rat.pow_zero, Rat.mul_one]
    have e := addBound hd (hn i)
    rw [Rat.zero_add] at e
    exact e
  | succ n ih =>
    have e := stepGap h (Rat.add_nonneg hd (Rat.mul_nonneg hm
      (Rat.pow_nonneg (n := n) (cont h)))) hl ih i
    rw [Rat.mul_add, ← Rat.add_assoc, splitCost, Rat.mul_comm (1 - α),
      Rat.mul_assoc, ← Rat.pow_succ] at e
    rw [succ]
    exact Rat.sub_right_le_iff_le_add.mpr
      (Rat.le_trans (Rat.sub_right_le_iff_le_add.mp e) (Rat.add_le_add_left.mpr (hy i)))

theorem dominate (h : Law α B) (hl : ∀ i, L i ≤ U i) (hy : Super α B U Y)
    (hm : 0 ≤ M) (hn : ∀ i, -Y i ≤ M) (n : Nat) (i : ι) :
    trunc α B L n i ≤ Y i + M * (1 - α)^n := by
  have e := withError h (D := 0) Rat.le_refl
    (L := L) (fun j => Rat.sub_right_le_iff_le_add.mpr (by rw [Rat.zero_add]; exact hl j))
    hy hm hn n i
  rw [Rat.zero_add] at e
  rw [Rat.add_comm]
  exact Rat.sub_right_le_iff_le_add.mp e

theorem rounded (h : Law α B) (hl : ∀ i, L i ≤ U i) (hy : Super α B U Y)
    (hm : 0 ≤ M) (hn : ∀ i, -Y i ≤ M) {κ : Type} (read : κ → ι) (out : Pay κ)
    (hr : ∀ j, Y (read j) ≤ out j) (n : Nat) (j : κ) :
    trunc α B L n (read j) ≤ out j + M * (1 - α)^n := by
  exact Rat.le_trans (dominate h hl hy hm hn n (read j)) (Rat.add_le_add_right.mpr (hr j))

/-- The inequality n α q^n + q^n ≤ 1 avoids division by q, even when q = 0. -/
theorem decay (ha : 0 < α) (h1 : α ≤ 1) (n : Nat) :
    (n : Rat) * α * (1 - α)^n + (1 - α)^n ≤ 1 := by
  have hq := (Rat.le_iff_sub_nonneg _ _).mp h1
  have ha0 := Rat.le_of_lt ha
  induction n with
  | zero =>
    simp only [Rat.pow_zero, Rat.mul_one, Rat.zero_mul, Rat.zero_add,
      show ((0 : Nat) : Rat) = 0 from rfl]
    exact Rat.le_refl
  | succ n ih =>
    have p := Rat.pow_nonneg (n := n) hq
    have decr : (1 - α)^(n+1) ≤ (1 - α)^n := by
      have z := Rat.mul_nonneg ha0 p
      have e := addBound z (Rat.le_refl (a := (1 - α) * (1 - α)^n))
      rw [Rat.zero_add, splitCost, Rat.mul_comm (1 - α), ← Rat.pow_succ] at e
      exact e
    have first := Rat.mul_le_mul_of_nonneg_left decr (Rat.mul_nonneg (Rat.natCast_nonneg
      (a := n)) ha0)
    have second := addBound (Rat.mul_le_mul_of_nonneg_left decr ha0)
      (Rat.le_refl (a := (1 - α)^(n+1)))
    have eq : α * (1 - α)^n + (1 - α)^(n+1) = (1 - α)^n := by
      rw [Rat.pow_succ, Rat.mul_comm ((1 - α)^n), splitCost]
    rw [eq] at second
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul,
      Rat.add_mul, Rat.add_assoc]
    exact Rat.le_trans (addBound first second) ih

/-- A rational epsilon estimate, with no completeness assumption. -/
theorem vanishes (ha : 0 < α) (h1 : α ≤ 1) (hm : 0 ≤ M) {ε : Rat} (he : 0 < ε) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → M * (1 - α)^n < ε := by
  let r := M / (α * ε)
  refine ⟨r.ceil.toNat + 1, ?_⟩
  intro n hn
  have low : r ≤ (r.ceil.toNat : Rat) :=
    Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr (Int.self_le_toNat _))
  have high := Rat.natCast_lt_natCast.mpr (show r.ceil.toNat < n from hn)
  have strict : r < (n : Rat) :=
    Rat.not_le.mp fun bad => Rat.not_le.mpr high (Rat.le_trans bad low)
  have lt := (Rat.div_lt_iff (Rat.mul_pos ha he)).mp strict
  rw [← Rat.mul_assoc] at lt
  apply Rat.not_le.mp
  intro bad
  have a := Rat.mul_le_mul_of_nonneg_left bad (Rat.mul_nonneg
    (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt ha))
  have p := Rat.pow_nonneg (n := n) ((Rat.le_iff_sub_nonneg _ _).mp h1)
  have e := addBound (Rat.le_refl (a := (n : Rat) * α * (1 - α)^n)) p
  rw [Rat.add_zero] at e
  have d := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans e (decay ha h1 n)) hm
  rw [Rat.one_mul, Rat.mul_assoc ((n : Rat) * α), Rat.mul_comm ((1 - α)^n)] at d
  exact Rat.not_le.mpr lt (Rat.le_trans a d)

variable {s : Nat}

/-- The two truncation horizons are independent. The free stop payment is
the actual finite reserve-zero sum. Both the full reserve and free candidates are tested. -/
theorem entrance {R : Kernel (Reserve s)} {l u y : Pay (Reserve s)}
    {G : Kernel (Boundary s)} {d z f : Pay (Boundary s)} {N : Rat}
    (h : Law α R) (hl : ∀ i, l i ≤ u i) (hy : Super α R u y)
    (hm : 0 ≤ M) (hn : ∀ i, -y i ≤ M) (hd : ∀ i, y (0, i) ≤ d i)
    (g : Law α G) (hz : Super α G d z) (hp : 0 ≤ N) (hq : ∀ i, -z i ≤ N)
    (hf : ∀ i, z i ≤ f i) (n m : Nat) :
    (∀ i, trunc α R l n (0, i) ≤ d i + M * (1 - α)^n) ∧
    (∀ i, trunc α G (fun j => trunc α R l n (0, j)) m i ≤
      f i + (M * (1 - α)^n + N * (1 - α)^m)) := by
  have stop := rounded h hl hy hm hn (Prod.mk (0 : Fin 8)) d hd n
  refine ⟨stop, ?_⟩
  intro i
  have e := withError g (L := fun j => trunc α R l n (0, j))
    (Rat.mul_nonneg hm (Rat.pow_nonneg (n := n) (cont h)))
    (fun j => Rat.sub_right_le_iff_le_add.mpr (by rw [Rat.add_comm]; exact stop j))
    hz hp hq m i
  rw [Rat.add_comm]
  exact Rat.le_trans (Rat.sub_right_le_iff_le_add.mp e) (Rat.add_le_add_left.mpr (hf i))

end Signed.Gap
