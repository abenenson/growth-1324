module

public import Growth1324.Lower.Finite.Prices.Layout.ChartLayout
public import Growth1324.Lower.Finite.Prices.Chart.Tails.TailContractions

/-! # The walk over tails is the ordinary chart checker

For a `Good` chart and nonzero row and column in range, the coefficient is the coefficient at the tail
plus the step. This is an identity of natural numbers at each
endpoint. The proof uses addresses, bounds and comparisons of totals. It assumes neither the
recurrence nor the correctness of any stored entry. The bounds and
the comparison of totals come from the check of the whole chart.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart
open Finset

theorem hold_eq {α : Type} (b : Box) (f : Box → α) : hold b f = f b := by
  rcases b with ⟨l,u⟩
  cases l <;> cases u <;> rfl

private theorem box_ext {a b : Box} (l : a.lo = b.lo) (u : a.hi = b.hi) : a = b := by
  rcases a with ⟨_,_⟩
  rcases b with ⟨_,_⟩
  exact congrArg₂ Box.mk l u

private theorem trim_ok {f : ℕ → Box} {n k : ℕ} (b : Bound (f k)) : Bound (trim f n k) := by
  unfold trim
  split
  · exact b
  exact ⟨by decide,by decide⟩

/-- Unmask one term and split the second factor into an old and a new part. -/
private theorem peel {m n : ℕ} (hn : 0 < n) {A B C D E : ℕ → ℕ → ℕ}
    (hB : ∀ v < n, ∀ k ≤ m, B v k = C v k + D v k)
    (hE : ∀ v < n, ∀ k ≤ m, v ≠ 0 ∨ k ≠ m → E v k = A v k) (hz : E 0 m = 0) :
    ∑ v ∈ range n, ∑ k ∈ range (m+1), A v k * B v (m-k) =
      (∑ v ∈ range n, ∑ k ∈ range (m+1), E v k * C v (m-k)) + A 0 m * C 0 0 +
        ∑ v ∈ range n, ∑ k ∈ range (m+1), A v k * D v (m-k) := by
  have shown : ∑ v ∈ range n, ∑ k ∈ range (m+1), A v k * C v (m-k) =
      (∑ v ∈ range n, ∑ k ∈ range (m+1), E v k * C v (m-k)) + A 0 m * C 0 0 := by
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ n =>
      have l : ∑ v ∈ range (n+1), ∑ k ∈ range (m+1), A v k * C v (m-k) =
          (∑ v ∈ range n, ∑ k ∈ range (m+1), A (v+1) k * C (v+1) (m-k)) +
            ∑ k ∈ range (m+1), A 0 k * C 0 (m-k) := sum_range_succ' _ _
      have r : ∑ v ∈ range (n+1), ∑ k ∈ range (m+1), E v k * C v (m-k) =
          (∑ v ∈ range n, ∑ k ∈ range (m+1), E (v+1) k * C (v+1) (m-k)) +
            ∑ k ∈ range (m+1), E 0 k * C 0 (m-k) := sum_range_succ' _ _
      have t : ∑ v ∈ range n, ∑ k ∈ range (m+1), E (v+1) k * C (v+1) (m-k) =
          ∑ v ∈ range n, ∑ k ∈ range (m+1), A (v+1) k * C (v+1) (m-k) := by
        refine sum_congr rfl fun v hv ↦ sum_congr rfl fun k hk ↦ ?_
        rw [hE (v+1) (Nat.succ_lt_succ (mem_range.mp hv)) k
          (Nat.le_of_lt_succ (mem_range.mp hk)) (.inl (Nat.succ_ne_zero v))]
      have a : ∑ k ∈ range (m+1), A 0 k * C 0 (m-k) =
          (∑ k ∈ range m, A 0 k * C 0 (m-k)) + A 0 m * C 0 0 := by
        rw [sum_range_succ,Nat.sub_self]
      have b : ∑ k ∈ range (m+1), E 0 k * C 0 (m-k) =
          ∑ k ∈ range m, A 0 k * C 0 (m-k) := by
        rw [sum_range_succ,hz,zero_mul,add_zero]
        refine sum_congr rfl fun k hk ↦ ?_
        have lt := mem_range.mp hk
        rw [hE 0 hn k lt.le (.inr lt.ne)]
      rw [l,r,t,a,b]
      exact (Nat.add_assoc _ _ _).symm
  have both : ∑ v ∈ range n, ∑ k ∈ range (m+1), A v k * B v (m-k) =
      (∑ v ∈ range n, ∑ k ∈ range (m+1), A v k * C v (m-k)) +
        ∑ v ∈ range n, ∑ k ∈ range (m+1), A v k * D v (m-k) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v hv ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hB v (mem_range.mp hv) (m-k) (Nat.sub_le _ _),Nat.mul_add]
  rw [both,shown]

namespace Grid

variable {g : Grid} {h : Params} {kids : ℕ → List ℕ} {i j v k : ℕ}

theorem get_pos (ne : i ≠ 0) : g.get i j = g.data i j := by
  rw [get,ite_eq_right (by simpa using ne)]

theorem cell_iff : g.cell h i j = true ↔
    fits (g.data i j) = true ∧ agrees (g.data i j) (g.result h i j) = true :=
  Iff.of_eq (Bool.and_eq_true (fits (g.data i j)) (agrees (g.data i j) (g.result h i j)))

theorem result_eq : g.result h i j = g.settle h i j (g.coefficient i j) := rfl

theorem walk_iff {f : ℕ} {z : Box} : g.walk h kids i (f+1) j z = true ↔
    agrees (g.data i j) (g.settle h i j z) = true ∧
      ∀ c ∈ kids j, g.walk h kids i f c (z.add (g.step i c)) = true := by
  rw [walk,Bool.and_eq_true,List.all_eq_true]
  simp only [hold_eq]

/-- The facts used by the comparison. None of them mentions the recurrence. -/
structure Good (g : Grid) (kids : ℕ → List ℕ) : Prop where
  rows : ∀ i < g.height, (g.row i).key.length ≤ 18 ∧ ∀ k ≤ (g.row i).key.length,
    (g.row i).x k < g.height ∧ (g.row i).y k < g.height
  pos : ∀ i < g.height, i ≠ 0 → 0 < (g.row i).key.length
  cols : ∀ j < g.breadth, (g.col j).key.length ≤ 18 ∧ ∀ v ≤ (g.col j).key.length,
    (g.col j).x v < g.breadth ∧ (g.col j).y v < g.breadth
  nil : (g.col 0).key.length = 0
  breadth : 0 < g.breadth
  raw : ∀ i < g.height, ∀ j < g.breadth, fits (g.get i j) = true
  fit : ∀ i < g.height, ∀ j < g.breadth, Bound (g.get i j).total ∧ Bound (g.get i j).last
  mono : ∀ i < g.height, ∀ j < g.breadth, j ≠ 0 →
    (g.get i ((g.col j).x 1)).total.lo ≤ (g.get i j).total.lo ∧
      (g.get i ((g.col j).x 1)).total.hi ≤ (g.get i j).total.hi
  size : ∀ j < g.breadth, j ≠ 0 →
    (g.col ((g.col j).x 1)).key.length+1 = (g.col j).key.length
  right : ∀ j < g.breadth, j ≠ 0 → ∀ v < (g.col j).key.length,
    (g.col j).x (v+1) = (g.col ((g.col j).x 1)).x v
  bend : ∀ j < g.breadth, j ≠ 0 → ∀ v < (g.col j).key.length, g.turn j (v+1) = true →
    (g.col j).y (v+1) ≠ 0 ∧
      (g.col ((g.col j).y (v+1))).x 1 = (g.col ((g.col j).x 1)).y v
  flat : ∀ j < g.breadth, j ≠ 0 → ∀ v < (g.col j).key.length, ¬ g.turn j (v+1) = true →
    (g.col j).y (v+1) = (g.col ((g.col j).x 1)).y v
  parent : ∀ j < g.breadth, j ≠ 0 → j ∈ kids ((g.col j).x 1)
  child : ∀ j < g.breadth, ∀ c ∈ kids j, c < g.breadth ∧ c ≠ 0 ∧ (g.col c).x 1 = j

theorem good (lay : g.layout = true) (rdy : g.ready kids = true) : g.Good kids := by
  simp only [layout,Bool.and_eq_true,Nat.blt_eq,every_iff] at lay
  obtain ⟨⟨⟨⟨⟨_,hb⟩,_⟩,cz⟩,hr⟩,hc⟩ := lay
  simp only [ready,Bool.and_eq_true,every_iff] at rdy
  obtain ⟨ht,hk⟩ := rdy
  have tameness (i : ℕ) (hi : i < g.height) (j : ℕ) (hj : j < g.breadth) :
      (Bound (g.get i j).total ∧ Bound (g.get i j).last) ∧ (j ≠ 0 →
        (g.get i ((g.col j).x 1)).total.lo ≤ (g.get i j).total.lo ∧
          (g.get i ((g.col j).x 1)).total.hi ≤ (g.get i j).total.hi) := by
    have q := ht i hi j hj
    simp only [tame,fits,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at q
    exact ⟨⟨⟨q.1.1.1.1,q.1.1.1.2⟩,⟨q.1.1.2,q.1.2⟩⟩,fun ne ↦ q.2.resolve_left ne⟩
  have listed (j : ℕ) (hj : j < g.breadth) (ne : j ≠ 0) :
      g.linked j = true ∧ j ∈ kids ((g.col j).x 1) := by
    have q := (hk j hj).1
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,List.any_eq_true] at q
    obtain ⟨u,w,hw,e⟩ := q.resolve_left ne
    rw [← e] at hw
    exact ⟨u,hw⟩
  have links (j : ℕ) (hj : j < g.breadth) (ne : j ≠ 0) :
      (g.col ((g.col j).x 1)).key.length+1 = (g.col j).key.length ∧
      ∀ v < (g.col j).key.length,
        (g.col j).x (v+1) = (g.col ((g.col j).x 1)).x v ∧
        (g.turn j (v+1) = true → (g.col j).y (v+1) ≠ 0 ∧
          (g.col ((g.col j).y (v+1))).x 1 = (g.col ((g.col j).x 1)).y v) ∧
        (¬ g.turn j (v+1) = true →
          (g.col j).y (v+1) = (g.col ((g.col j).x 1)).y v) := by
    have q := (listed j hj ne).1
    simp only [linked,Bool.and_eq_true,Nat.beq_eq,every_iff] at q
    refine ⟨q.1,fun v hv ↦ ?_⟩
    obtain ⟨a,b⟩ := q.2 v hv
    refine ⟨a,fun t ↦ ?_,fun t ↦ ?_⟩
    · rw [ite_eq_left t,Bool.and_eq_true] at b
      refine ⟨fun e ↦ ?_,Nat.eq_of_beq_eq_true b.2⟩
      have w := b.1
      rw [e] at w
      exact absurd w (by decide)
    · rw [ite_eq_right t] at b
      exact Nat.eq_of_beq_eq_true b
  refine ⟨?_,?_,?_,List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp cz),hb,?_,
    fun i hi j hj ↦ (tameness i hi j hj).1,fun i hi j hj ↦ (tameness i hi j hj).2,
    fun j hj ne ↦ (links j hj ne).1,fun j hj ne v hv ↦ ((links j hj ne).2 v hv).1,
    fun j hj ne v hv ↦ ((links j hj ne).2 v hv).2.1,
    fun j hj ne v hv ↦ ((links j hj ne).2 v hv).2.2,
    fun j hj ne ↦ (listed j hj ne).2,?_⟩
  · intro i hi
    have q := (hr i hi).2
    simp only [rowOk,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,every_iff,Nat.lt_succ_iff] at q
    exact ⟨q.1.1,fun k le ↦ (q.2 k le).1.1⟩
  · intro i hi ne
    rcases Nat.eq_zero_or_pos (g.row i).key.length with z|z
    · have q := (hr i hi).1
      rw [List.length_eq_zero_iff.mp z] at q
      exact absurd (by simpa using q) ne
    · exact z
  · intro j hj
    have q := hc j hj
    simp only [colOk,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,every_iff,Nat.lt_succ_iff] at q
    exact ⟨q.1.1.1,fun v le ↦ (q.2 v le).1.1⟩
  · intro i hi j hj
    exact ((Bool.and_eq_true (fits (g.get i j)) _).mp (ht i hi j hj)).1
  · intro j hj c hc'
    have q := List.all_eq_true.mp (hk j hj).2 c hc'
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at q
    refine ⟨q.1.1,fun e ↦ ?_,q.2⟩
    have w := q.1.2
    rw [e] at w
    exact absurd w (by decide)

/-! ### Coefficients of the packed step -/

/-- The second factors of the step. Cuts that are not turns contribute zero. -/
def W (g : Grid) (i j : ℕ) : ℕ → ℕ → Box
  | 0 => g.Y i j 0
  | v+1 => if g.turn j (v+1) then
      trim (fun k ↦ g.gain ((g.row i).y k) ((g.col j).y (v+1)))
        (if width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
          v+1 == (g.col j).key.length then (g.row i).key.length else (g.row i).key.length+1)
    else fun _ ↦ ⟨0,0⟩

theorem W_turn (t : g.turn j (v+1) = true) : g.W i j (v+1) =
    trim (fun k ↦ g.gain ((g.row i).y k) ((g.col j).y (v+1)))
      (if width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
        v+1 == (g.col j).key.length then (g.row i).key.length else (g.row i).key.length+1) :=
  ite_eq_left t

theorem W_flat (t : ¬ g.turn j (v+1) = true) : g.W i j (v+1) = fun _ ↦ ⟨0,0⟩ :=
  ite_eq_right t

theorem X_succ : g.X i j (v+1) =
    trim (fun k ↦ (g.get ((g.row i).x k) ((g.col j).x (v+1))).last)
      ((g.row i).key.length+1) := by
  simp [X]

theorem X_at (hk : v ≠ 0 ∧ k ≤ (g.row i).key.length ∨ k < (g.row i).key.length) :
    g.X i j v k = (g.get ((g.row i).x k) ((g.col j).x v)).last := by
  have q : k < (if v == 0 then (g.row i).key.length else (g.row i).key.length+1) := by
    split
    · rename_i z
      have := beq_iff_eq.mp z
      omega
    · omega
  exact ite_eq_left q

variable {p : Box → ℕ}

theorem fresh_eq (hp : p = Box.lo ∨ p = Box.hi) (t : g.turn j (v+1) = true) :
    p (g.fresh i j v) =
      poly (g.row i).key.length (fun k ↦ p (g.X i j (v+1) k)) *
      poly (g.row i).key.length (fun k ↦ p (g.W i j (v+1) k)) := by
  have e (x y : Box) : p (x.mul y) = p x * p y := by rcases hp with rfl|rfl <;> rfl
  have s : g.fresh i j v =
      (vector (fun k ↦ (g.get ((g.row i).x k) ((g.col j).x (v+1))).last)
        ((g.row i).key.length+1)).mul
      (vector (fun k ↦ g.gain ((g.row i).y k) ((g.col j).y (v+1)))
        (if width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
          v+1 == (g.col j).key.length then (g.row i).key.length
          else (g.row i).key.length+1)) := by
    simp only [fresh,atNat_eq,xs,gains]
  rw [W_turn t,X_succ,s,e,vector_eq (m := (g.row i).key.length) _ le_rfl _ hp,
    vector_eq (m := (g.row i).key.length) _ (by split <;> omega) _ hp]

theorem turns_eq (hp : p = Box.lo ∨ p = Box.hi) (n : ℕ) :
    p (g.turns i j n) = ∑ v ∈ range (n+1),
      poly (g.row i).key.length (fun k ↦ p (g.X i j v k)) *
      poly (g.row i).key.length (fun k ↦ p (g.W i j v k)) := by
  induction n with
  | zero =>
    rw [sum_range_succ,sum_range_zero,zero_add]
    exact g.projected i j p hp 0
  | succ n ih =>
    rw [sum_range_succ,← ih]
    by_cases t : g.turn j (n+1) = true
    · have q : g.turns i j (n+1) = (g.turns i j n).add (g.fresh i j n) := ite_eq_left t
      rw [q,← fresh_eq (i := i) hp t]
      rcases hp with rfl|rfl <;> rfl
    · have q : g.turns i j (n+1) = g.turns i j n := ite_eq_right t
      have z : poly (g.row i).key.length (fun k ↦ p (g.W i j (n+1) k)) = 0 := by
        rw [W_flat t]
        refine sum_eq_zero fun k _ ↦ ?_
        rcases hp with rfl|rfl <;> exact Nat.zero_mul _
      rw [q,z,mul_zero,add_zero]

namespace Good

theorem x_bound (d : g.Good kids) (hi : i < g.height) (hj : j < g.breadth)
    (hv : v ≤ (g.col j).key.length) (hk : k ≤ (g.row i).key.length) :
    Bound (g.X i j v k) := by
  rw [X]
  apply trim_ok
  exact (d.fit _ ((d.rows i hi).2 k hk).1 _ ((d.cols j hj).2 v hv).1).2

theorem y_bound (d : g.Good kids) (hi : i < g.height) (hj : j < g.breadth)
    (hv : v ≤ (g.col j).key.length) (hk : k ≤ (g.row i).key.length) :
    Bound (g.Y i j v k) := by
  rw [Y]
  apply trim_ok
  exact (d.fit _ ((d.rows i hi).2 k hk).2 _ ((d.cols j hj).2 v hv).2).1

theorem w_bound (d : g.Good kids) (hi : i < g.height) (hj : j < g.breadth)
    (hv : v ≤ (g.col j).key.length) (hk : k ≤ (g.row i).key.length) :
    Bound (g.W i j v k) := by
  cases v with
  | zero => exact d.y_bound hi hj hv hk
  | succ v =>
    by_cases t : g.turn j (v+1) = true
    · rw [W_turn t]
      apply trim_ok
      have b := (d.fit _ ((d.rows i hi).2 k hk).2 _ ((d.cols j hj).2 (v+1) hv).2).1
      exact ⟨lt_of_le_of_lt (Nat.sub_le _ _) b.1,lt_of_le_of_lt (Nat.sub_le _ _) b.2⟩
    · rw [W_flat t]
      show Bound ⟨0,0⟩
      exact ⟨by decide,by decide⟩

theorem sum_form (d : g.Good kids) (hi : i < g.height) (hj : j < g.breadth)
    (hp : p = Box.lo ∨ p = Box.hi) :
    p (g.extracted i j) = ∑ v ∈ range ((g.col j).key.length+1),
      ∑ k ∈ range ((g.row i).key.length+1),
        p (g.X i j v k) * p (g.Y i j v ((g.row i).key.length-k)) :=
  g.extracted_ok i j (d.rows i hi).1 (d.cols j hj).1
    (fun _ hv _ hk ↦ d.x_bound hi hj hv hk) (fun _ hv _ hk ↦ d.y_bound hi hj hv hk) p hp

theorem packed_form (d : g.Good kids) (hi : i < g.height) (hj : j < g.breadth)
    (hp : p = Box.lo ∨ p = Box.hi) :
    Packed.digit base (g.row i).key.length (p (g.turns i j (g.col j).key.length)) =
      ∑ v ∈ range ((g.col j).key.length+1), ∑ k ∈ range ((g.row i).key.length+1),
        p (g.X i j v k) * p (g.W i j v ((g.row i).key.length-k)) := by
  rw [turns_eq hp]
  apply middle (d.rows i hi).1 (d.cols j hj).1
  · intro v hv k hk
    have b := d.x_bound hi hj hv hk
    rcases hp with rfl|rfl
    · exact b.1
    exact b.2
  intro v hv k hk
  have b := d.w_bound hi hj hv hk
  rcases hp with rfl|rfl
  · exact b.1
  exact b.2

/-- The left factor splits into its value at the tail and the new part. -/
theorem split_left (d : g.Good kids) (hi : i < g.height) (hj : j < g.breadth) (nz : j ≠ 0)
    (hp : p = Box.lo ∨ p = Box.hi) (hv : v < (g.col j).key.length)
    (hk : k ≤ (g.row i).key.length) :
    p (g.Y i j (v+1) k) = p (g.Y i ((g.col j).x 1) v k) + p (g.W i j (v+1) k) := by
  have c : (v == (g.col ((g.col j).x 1)).key.length) = (v+1 == (g.col j).key.length) := by
    rw [← d.size j hj nz]
    exact Bool.eq_iff_iff.mpr (by simp)
  have yj : g.Y i j (v+1) k =
      if k < (if width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
          v+1 == (g.col j).key.length then (g.row i).key.length else (g.row i).key.length+1)
        then (g.get ((g.row i).y k) ((g.col j).y (v+1))).total else ⟨0,0⟩ := rfl
  have yt : g.Y i ((g.col j).x 1) v k =
      if k < (if width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
          v == (g.col ((g.col j).x 1)).key.length then (g.row i).key.length
          else (g.row i).key.length+1)
        then (g.get ((g.row i).y k) ((g.col ((g.col j).x 1)).y v)).total else ⟨0,0⟩ := rfl
  rw [c] at yt
  by_cases t : g.turn j (v+1) = true
  · obtain ⟨ne,l⟩ := d.bend j hj nz v hv t
    have w : g.W i j (v+1) k =
        if k < (if width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
            v+1 == (g.col j).key.length then (g.row i).key.length else (g.row i).key.length+1)
          then g.gain ((g.row i).y k) ((g.col j).y (v+1)) else ⟨0,0⟩ :=
      (congrFun (W_turn t) k).trans rfl
    rw [yj,yt,w]
    by_cases q : k < (if width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
        v+1 == (g.col j).key.length then (g.row i).key.length else (g.row i).key.length+1)
    · rw [ite_eq_left q,ite_eq_left q,ite_eq_left q]
      have mo := d.mono _ ((d.rows i hi).2 k hk).2 _ ((d.cols j hj).2 (v+1) hv).2 ne
      have s : p (g.gain ((g.row i).y k) ((g.col j).y (v+1))) =
          p (g.get ((g.row i).y k) ((g.col j).y (v+1))).total -
            p (g.get ((g.row i).y k) ((g.col ((g.col j).y (v+1))).x 1)).total := by
        rcases hp with rfl|rfl <;> rfl
      rw [s,← l]
      rcases hp with rfl|rfl
      · exact (Nat.add_sub_of_le mo.1).symm
      exact (Nat.add_sub_of_le mo.2).symm
    · rw [ite_eq_right q,ite_eq_right q,ite_eq_right q]
      rcases hp with rfl|rfl <;> rfl
  · have w : g.W i j (v+1) k = ⟨0,0⟩ := congrFun (W_flat t) k
    rw [yj,yt,w,d.flat j hj nz v hv t]
    rcases hp with rfl|rfl <;> rfl

/-- Exact recurrence for the coefficient of a cell, separately at each endpoint. -/
theorem step_ok (d : g.Good kids) (hi : i < g.height) (ne : i ≠ 0)
    (hj : j < g.breadth) (nz : j ≠ 0) :
    g.coefficient i j = (g.coefficient i ((g.col j).x 1)).add (g.step i j) := by
  have sz := d.size j hj nz
  have hn : 0 < (g.col j).key.length := by omega
  have ht : (g.col j).x 1 < g.breadth := ((d.cols j hj).2 1 hn).1
  have mp := d.pos i hi ne
  have main (p : Box → ℕ) (hp : p = Box.lo ∨ p = Box.hi) :
      p (g.extracted i j) = p (g.extracted i ((g.col j).x 1)) + p (g.step i j) := by
    have f := d.sum_form hi ht hp
    rw [sz] at f
    have s : p (g.step i j) =
        Packed.digit base (g.row i).key.length (p (g.turns i j (g.col j).key.length)) +
          p (g.get ((g.row i).x (g.row i).key.length) ((g.col j).x 1)).last *
            p (g.get ((g.row i).y 0) ((g.col ((g.col j).x 1)).y 0)).total := by
      rcases hp with rfl|rfl <;> rfl
    have a : ∑ v ∈ range ((g.col j).key.length+1), ∑ k ∈ range ((g.row i).key.length+1),
          p (g.X i j v k) * p (g.Y i j v ((g.row i).key.length-k)) =
        (∑ v ∈ range (g.col j).key.length, ∑ k ∈ range ((g.row i).key.length+1),
          p (g.X i j (v+1) k) * p (g.Y i j (v+1) ((g.row i).key.length-k))) +
        ∑ k ∈ range ((g.row i).key.length+1),
          p (g.X i j 0 k) * p (g.Y i j 0 ((g.row i).key.length-k)) := sum_range_succ' _ _
    have b : ∑ v ∈ range ((g.col j).key.length+1), ∑ k ∈ range ((g.row i).key.length+1),
          p (g.X i j v k) * p (g.W i j v ((g.row i).key.length-k)) =
        (∑ v ∈ range (g.col j).key.length, ∑ k ∈ range ((g.row i).key.length+1),
          p (g.X i j (v+1) k) * p (g.W i j (v+1) ((g.row i).key.length-k))) +
        ∑ k ∈ range ((g.row i).key.length+1),
          p (g.X i j 0 k) * p (g.Y i j 0 ((g.row i).key.length-k)) := sum_range_succ' _ _
    have old (v : ℕ) (hv : v < (g.col j).key.length) (k : ℕ) (hk : k ≤ (g.row i).key.length)
        (o : v ≠ 0 ∨ k ≠ (g.row i).key.length) :
        p (g.X i ((g.col j).x 1) v k) = p (g.X i j (v+1) k) := by
      have x : g.X i ((g.col j).x 1) v k =
          (g.get ((g.row i).x k) ((g.col ((g.col j).x 1)).x v)).last := X_at (by omega)
      have y : g.X i j (v+1) k = (g.get ((g.row i).x k) ((g.col j).x (v+1))).last :=
        X_at (.inl ⟨Nat.succ_ne_zero v,hk⟩)
      rw [x,y,d.right j hj nz v hv]
    have masked : p (g.X i ((g.col j).x 1) 0 (g.row i).key.length) = 0 := by
      have q : ¬ (g.row i).key.length <
          (if (0:ℕ) == 0 then (g.row i).key.length else (g.row i).key.length+1) := by simp
      have x : g.X i ((g.col j).x 1) 0 (g.row i).key.length = ⟨0,0⟩ := ite_eq_right q
      rw [x]
      rcases hp with rfl|rfl <;> rfl
    have e : ∑ v ∈ range (g.col j).key.length, ∑ k ∈ range ((g.row i).key.length+1),
          p (g.X i j (v+1) k) * p (g.Y i j (v+1) ((g.row i).key.length-k)) =
        (∑ v ∈ range (g.col j).key.length, ∑ k ∈ range ((g.row i).key.length+1),
          p (g.X i ((g.col j).x 1) v k) *
            p (g.Y i ((g.col j).x 1) v ((g.row i).key.length-k))) +
        p (g.X i j (0+1) (g.row i).key.length) * p (g.Y i ((g.col j).x 1) 0 0) +
        ∑ v ∈ range (g.col j).key.length, ∑ k ∈ range ((g.row i).key.length+1),
          p (g.X i j (v+1) k) * p (g.W i j (v+1) ((g.row i).key.length-k)) :=
      peel (A := fun v k ↦ p (g.X i j (v+1) k)) (B := fun v k ↦ p (g.Y i j (v+1) k))
        (C := fun v k ↦ p (g.Y i ((g.col j).x 1) v k)) (D := fun v k ↦ p (g.W i j (v+1) k))
        (E := fun v k ↦ p (g.X i ((g.col j).x 1) v k)) hn
        (fun _ hv _ hk ↦ d.split_left hi hj nz hp hv hk) old masked
    have x : g.X i j (0+1) (g.row i).key.length =
        (g.get ((g.row i).x (g.row i).key.length) ((g.col j).x 1)).last :=
      X_at (.inl ⟨Nat.succ_ne_zero 0,le_rfl⟩)
    have y : g.Y i ((g.col j).x 1) 0 0 =
        (g.get ((g.row i).y 0) ((g.col ((g.col j).x 1)).y 0)).total := by
      have q : 0 < (if width (g.row i).key (g.row i).key.length == (g.row i).key.length &&
          0 == (g.col ((g.col j).x 1)).key.length then (g.row i).key.length
          else (g.row i).key.length+1) := by split <;> omega
      exact ite_eq_left q
    rw [d.sum_form hi hj hp,a,e,f,s,d.packed_form hi hj hp,b,x,y]
    ring
  exact box_ext (main Box.lo (.inl rfl)) (main Box.hi (.inr rfl))

/-- Every column is reached with its own coefficient. -/
theorem reach (d : g.Good kids) (hi : i < g.height) (ne : i ≠ 0)
    (ok : g.walk h kids i 19 0 (g.coefficient i 0) = true) (n : ℕ) :
    ∀ j < g.breadth, (g.col j).key.length = n →
      ∃ f, f+n = 18 ∧ g.walk h kids i (f+1) j (g.coefficient i j) = true := by
  induction n with
  | zero =>
    intro j hj z
    have e : j = 0 := by
      by_contra nz
      have := d.size j hj nz
      omega
    subst e
    exact ⟨18,rfl,ok⟩
  | succ n ih =>
    intro j hj z
    have nz : j ≠ 0 := by
      intro e
      rw [e,d.nil] at z
      omega
    have sz := d.size j hj nz
    have le := (d.cols j hj).1
    have ht : (g.col j).x 1 < g.breadth := ((d.cols j hj).2 1 (by omega)).1
    obtain ⟨f,hf,w⟩ := ih _ ht (by omega)
    cases f with
    | zero => omega
    | succ f =>
      refine ⟨f,by omega,?_⟩
      rw [d.step_ok hi ne hj nz]
      exact (walk_iff.mp w).2 j (d.parent j hj nz)

theorem cells (d : g.Good kids) (hi : i < g.height) (ne : i ≠ 0)
    (ok : g.walk h kids i 19 0 (g.coefficient i 0) = true) (hj : j < g.breadth) :
    agrees (g.data i j) (g.result h i j) = true := by
  obtain ⟨_,_,w⟩ := d.reach hi ne ok _ j hj rfl
  exact (walk_iff.mp w).1

theorem complete (d : g.Good kids) (hi : i < g.height) (ne : i ≠ 0)
    (ok : ∀ j < g.breadth, agrees (g.data i j) (g.result h i j) = true) (f : ℕ) :
    ∀ j < g.breadth, f+(g.col j).key.length = 19 →
      g.walk h kids i f j (g.coefficient i j) = true := by
  induction f with
  | zero =>
    intro j hj e
    have := (d.cols j hj).1
    omega
  | succ f ih =>
    intro j hj e
    refine walk_iff.mpr ⟨ok j hj,fun c hc ↦ ?_⟩
    obtain ⟨cb,cz,cj⟩ := d.child j hj c hc
    have s := d.step_ok hi ne cb cz
    have sz := d.size c cb cz
    rw [cj] at s sz
    rw [← s]
    exact ih c cb (by omega)

end Good

/-- When `ready` holds, the two checkers agree on accepted and rejected data. -/
theorem slim_eq (rdy : g.ready kids = true) : g.slim h kids = g.verify h := by
  by_cases lay : g.layout = true
  · have d := good lay rdy
    have e : every (g.height-1) (fun i ↦ atNat (i+1) fun a ↦
          hold (g.coefficient a 0) (g.walk h kids a 19 0)) =
        every (g.height-1) (fun i ↦ every g.breadth fun j ↦
          atNat (i+1) fun a ↦ atNat j fun b ↦ g.cell h a b) := by
      rw [Bool.eq_iff_iff]
      simp only [every_iff,atNat_eq,hold_eq]
      constructor
      · intro ok i hi j hj
        have hi' : i+1 < g.height := by omega
        have ne : i+1 ≠ 0 := Nat.succ_ne_zero i
        have b := d.raw _ hi' _ hj
        rw [get_pos ne] at b
        exact cell_iff.mpr ⟨b,d.cells hi' ne (ok i hi) hj⟩
      · intro ok i hi
        exact d.complete (by omega) (Nat.succ_ne_zero i)
          (fun j hj ↦ (cell_iff.mp (ok i hi j hj)).2) 19 0 d.breadth
          (by have := d.nil; omega)
    have s : g.slim h kids = (g.layout && fits (g.data 0 0) &&
        agrees (g.data 0 0) ⟨h.root,h.root⟩ && every (g.height-1) (fun i ↦
          atNat (i+1) fun a ↦ hold (g.coefficient a 0) (g.walk h kids a 19 0))) := rfl
    rw [s,e]
    rfl
  · have f : g.layout = false := by simpa using lay
    simp [slim,verify,f]

theorem factored_eq : g.factored h kids = (g.ready kids && g.verify h) := by
  unfold factored
  by_cases rdy : g.ready kids = true
  · rw [slim_eq rdy]
  · have f : g.ready kids = false := by simpa using rdy
    rw [f,Bool.false_and,Bool.false_and]

/-- Downstream proofs can keep using the ordinary checker. -/
theorem factored_sound (ok : g.factored h kids = true) : g.verify h = true := by
  rw [factored_eq,Bool.and_eq_true] at ok
  exact ok.2

end Grid
end Domino.Checker.Direct.Chart
