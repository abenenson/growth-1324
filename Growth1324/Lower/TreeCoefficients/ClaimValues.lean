module

public import Growth1324.Lower.TreeCoefficients.Claims

@[expose] public section

/-!
# The claimed forms have lower values

At a nonnegative solution of the rows, the value of each claimed form is a `LowerRecipe` value of its task. The
recursion runs over the number of vertices of the two active forests.
-/

namespace Growth1324.Lower.ProductRows.Sheet
open scoped Classical
noncomputable section
variable {n : ℕ} {T : Sheet n} {h : ℝ} {u : Fin n → ℝ} {y : ℕ → ℝ}

theorem row_lt {i : ℕ} {r : Row} (e : T.rows[i]? = some r) : T.first + i < T.size :=
  Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp e).1 _

theorem constant_lt {i k : ℕ} (e : T.constants[i]? = some k) : 1 + n + i < T.size := by
  have := (List.getElem?_eq_some_iff.mp e).1
  unfold size first
  omega

/-- A solution at nonnegative coordinates is nonnegative at the addresses of the sheet. -/
theorem Values.nonneg (hy : T.Values h u y) (link : T.Linked) (hh : 0 < h) (hu : ∀ j, 0 ≤ u j) (a : ℕ)
    (lt : a < T.size) : 0 ≤ y a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    obtain ⟨one, input, constant, row⟩ := hy
    by_cases a0 : a = 0
    · rw [a0, one]; exact zero_le_one
    by_cases a1 : a - 1 < n
    · have e := input ⟨a - 1, a1⟩
      rw [show 1 + (a - 1) = a by omega] at e
      rw [e]; exact hu _
    by_cases a2 : a < T.first
    · have k : a - (1 + n) < T.constants.length := by unfold first at a2; omega
      have e := constant (a - (1 + n)) _ (List.getElem?_eq_getElem k)
      rw [show 1 + n + (a - (1 + n)) = a by omega] at e
      rw [e]; positivity
    · have k : a - T.first < T.rows.length := by unfold size at lt; omega
      have g := List.getElem?_eq_getElem k
      obtain ⟨f, ts⟩ := link _ _ g
      have e := row _ _ g
      have back : T.first + (a - T.first) = a := by omega
      rw [back] at e f ts
      rw [e]
      refine mul_nonneg (ih _ f (f.trans lt)) (List.sum_nonneg fun x m => ?_)
      obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m
      obtain ⟨_, l, r⟩ := ts t mt
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hh.le _))
        (ih _ l (l.trans lt))) (ih _ r (r.trans lt))

/-- The values at the addresses of the sheet, and zero elsewhere. -/
def trim (T : Sheet n) (y : ℕ → ℝ) (a : ℕ) : ℝ := if a < T.size then y a else 0

theorem trim_eq {a : ℕ} (lt : a < T.size) : T.trim y a = y a := ite_eq_left lt

/-- A solution stays one when the values outside the sheet are set to zero. -/
theorem Values.trim (hy : T.Values h u y) (link : T.Linked) : T.Values h u (T.trim y) := by
  obtain ⟨one, input, constant, row⟩ := hy
  refine ⟨?_, fun j => ?_, fun i k e => ?_, fun i r e => ?_⟩
  · rw [trim_eq (by unfold size first; omega), one]
  · rw [trim_eq (by unfold size first; omega), input]
  · rw [trim_eq (constant_lt e), constant i k e]
  · have lt := row_lt e
    obtain ⟨f, ts⟩ := link i r e
    rw [trim_eq lt, row i r e, trim_eq (f.trans lt)]
    refine congrArg (y r.factor * ·) (congrArg List.sum (List.map_congr_left fun t m => ?_))
    rw [trim_eq ((ts t m).2.1.trans lt), trim_eq ((ts t m).2.2.trans lt)]

end
end Growth1324.Lower.ProductRows.Sheet

namespace Growth1324.Lower.TreeCoefficients
open BlockRenewal MaskedJoins MaskedJoins.ReadingMap AlignedTransfer TreeGaps ProductRows Form
open scoped Classical
noncomputable section
variable {B : Library} {L : ReadingMap B} {n : ℕ} {T : Sheet n} {h : ℝ} {y : ℕ → ℝ}

theorem Reach.value {u : Fin n → ℝ} {f g : Form} (hh : 0 < h) (hy : T.Values h u y) (nn : ∀ a, 0 ≤ y a)
    (r : Reach T f g) : f.value h y ≤ g.value h y := by
  rcases r with sub | ⟨e, i, r, rfl, row, sub⟩
  · exact within_value f g h y hh nn sub
  · refine le_of_eq_of_le ?_ (within_value _ g h y hh nn sub)
    rw [value_times hh, value_pow, value_ofRow hy.1, value_one, List.map_singleton, List.prod_singleton,
      hy.2.2.2 i r row, Nat.cast_one, one_mul]

namespace Claims
variable {c : Claims B} {coord : Fin n → Index B} {v : Values B}

theorem value_guarded (A S : Forest) (f : Form) : (guarded A S f).value h y = permit A S * f.value h y := by
  unfold guarded permit
  split <;> simp [value_nil]

theorem value_back (A S : Forest) : (back A S).value h y = loop h A S := by
  unfold back
  by_cases s : S = []
  · simp [s, value_pow, loop]
  rw [ite_eq_right s]
  by_cases a : A = []
  · obtain ⟨b, S, rfl⟩ := List.exists_cons_of_ne_nil s
    rw [a, loop_idle]
    simp [value_nil]
  · have e : (∀ b ∈ S, children b = []) ↔ ∀ b ∈ S, half b = 1 :=
      forall₂_congr fun b _ => eq_comm.trans (child_empty b)
    rw [loop_active h a]
    simp only [ne_eq, a, not_false_eq_true, true_and, e]
    split
    · rw [value_pow, zpow_natCast]
    · exact value_nil

/-- What the recursion needs at one solution y of the rows. -/
structure Setting (L : ReadingMap B) (c : Claims B) (coord : Fin n → Index B) (h : ℝ) (T : Sheet n) (v : Values B)
    (y : ℕ → ℝ) : Prop where
  closed : c.Closed L coord h T
  injective : Function.Injective coord
  price : PriceOK h
  inside : Inside v
  values : T.Values h (v ∘ coord) y
  nonneg : ∀ a, 0 ≤ y a

variable (X : Setting L c coord h T v y)
include X

theorem Setting.lower {j : Task B} {f g : Form} (r : Reach T f g) {x : ℝ} (le : g.value h y ≤ x)
    (w : LowerRecipe L h v j x) : LowerRecipe L h v j (f.value h y) :=
  w.weaken (value_nonneg X.price.1 X.nonneg f) ((r.value X.price.1 X.values X.nonneg).trans le)

/-- The claims for all smaller states hold. -/
def Smaller (L : ReadingMap B) (c : Claims B) (h : ℝ) (v : Values B) (y : ℕ → ℝ) (A H : Forest) : Prop :=
  ∀ I K S p, size (I ++ K) < size (A ++ H) → LowerRecipe L h v (.rest I K S p) ((c.rest I K S p).value h y)

theorem Setting.opening {A H : Forest} (ih : Smaller L c h v y A H) (S : Forest) (p : Bool) :
    LowerRecipe L h v (.opening A H S p) ((c.opening A H S p).value h y) := by
  match A, H, p with
  | [], [], p => exact .zero _
  | [], a::H, p =>
    rw [Claims.opening, value_times X.price.1, value_pow, zpow_neg_one]
    refine .enter (ih _ _ _ _ ?_)
    have e := half_node (children a)
    rw [node_children] at e
    rw [size_append, List.nil_append, size_cons]
    omega
  | a::A, H, true =>
    rw [Claims.opening]
    refine .promoteRoot (ih _ _ _ _ ?_)
    have e := promote_size a A
    rw [size_append, size_append]
    omega
  | a::A, H, false => exact .zero _

theorem Setting.base {A H : Forest} (ih : Smaller L c h v y A H) (S : Forest) (p : Bool) :
    LowerRecipe L h v (.base A H S p) ((c.base A H S p).value h y) := by
  unfold Claims.base
  split
  · rename_i e
    obtain ⟨rfl, rfl⟩ := e
    split
    · rename_i e
      subst e
      rw [value_pow, zpow_zero]
      exact .terminal
    · exact .zero _
  · rename_i ne
    exact .proceed ne (X.opening ih S p)

theorem Setting.peel {A H : Forest} (ih : Smaller L c h v y A H) (S : Forest) :
    LowerRecipe L h v (.peel A H S) ((c.peel A H S).value h y) := by
  induction S with
  | nil => rw [X.closed.nil]; exact .zero _
  | cons a S is =>
    refine X.lower (X.closed.peel A H a S) (le_of_eq ?_) (.cons (X.base ih S true) is
      (.moves (c.shifts A H (children a)) (fun d => (c.rest d.val.active d.val.tail S true).value h y)
        (X.closed.child A H (children a)) fun d _ => ih _ _ _ _ (Segment.decreases d.property)))
    rw [value_times X.price.1, value_append, value_flatMap, Finset.sum_map_toList, value_pow]
    congr 1
    · unfold offset
      split <;> simp
    · congr 1
      split
      · rw [value_append, value_guarded]
      · exact value_nil

theorem Setting.restart {A H : Forest} (ih : Smaller L c h v y A H) :
    LowerRecipe L h v (.restart A H) ((c.restart A H).value h y) := by
  refine X.lower (X.closed.restart A H) ?_ (.restart (Finset.univ.image coord)
    (fun i => (c.peel A H (L.forest i.val)).value h y) fun i _ => X.peel ih _)
  have e (j : Fin n) : (times [(1, 0, [1 + j.val])] (c.peel A H (L.forest (coord j).val))).value h y =
      v (coord j) * (c.peel A H (L.forest (coord j).val)).value h y := by
    rw [value_times X.price.1, value_one, List.map_singleton, List.prod_singleton, X.values.2.1 j]
    simp
  rw [value_times X.price.1, value_flatMap, ← Fin.sum_univ_def, Finset.sum_congr rfl fun j _ => e j,
    Finset.sum_image fun i _ j _ g => X.injective g]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ =>
    mul_nonneg (X.inside.1 _) (value_nonneg X.price.1 X.nonneg _))
  split
  · rw [value_pow, zpow_zero]
  · exact (X.closed.inverse v X.inside y X.values).2

theorem Setting.close {A H : Forest} (ih : Smaller L c h v y A H) (S : Forest) :
    LowerRecipe L h v (.close A H S) ((c.close A H S).value h y) := by
  rw [Claims.close, value_append, value_times X.price.1, value_back]
  exact .close (X.peel ih S) (X.restart ih)

theorem Setting.rest (A H S : Forest) (p : Bool) :
    LowerRecipe L h v (.rest A H S p) ((c.rest A H S p).value h y) := by
  induction e : size (A ++ H) using Nat.strong_induction_on generalizing A H S p with
  | _ N ih =>
    have sm : Smaller L c h v y A H := fun I K R q lt => ih _ (lt.trans_eq e) I K R q rfl
    refine X.lower (X.closed.rest A H S p) (le_of_eq ?_) (.rest (X.base sm S p) (X.close sm S))
    rw [value_append, value_guarded]

theorem Setting.start (i : Index B) : LowerRecipe L h v (.start i) ((c.start i).value h y) := by
  have sm : Smaller L c h v y [] (L.forest i.val) := fun I K S p _ => X.rest I K S p
  refine X.lower (X.closed.start i) (le_of_eq ?_) (.start (X.opening sm [] false) (X.close sm []))
  rw [value_times X.price.1, value_pow, zpow_natCast, value_append]

end Claims
end
end Growth1324.Lower.TreeCoefficients

open Growth1324.Lower.TreeCoefficients
