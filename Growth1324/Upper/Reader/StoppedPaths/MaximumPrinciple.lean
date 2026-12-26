import Init

/-! A signed maximum principle for finite, possibly killing, rational kernels.
The list of states witnesses coverage only. A row lists all its contributions,
including repeats if multiple paths have the same destination. -/
namespace Signed

variable {ι : Type}

abbrev Pay (ι : Type) := ι → Rat
abbrev Row (ι : Type) := List (ι × Rat)
abbrev Kernel (ι : Type) := ι → Row ι

def mass : Row ι → Rat
  | [] => 0
  | (_, w) :: t => w + mass t

def act (x : Pay ι) : Row ι → Rat
  | [] => 0
  | (j, w) :: t => w * x j + act x t

def step (α : Rat) (B : Kernel ι) (L x : Pay ι) (i : ι) : Rat :=
  α * L i + (1 - α) * act x (B i)

def Solves (α : Rat) (B : Kernel ι) (L x : Pay ι) : Prop :=
  ∀ i, x i = step α B L x i

def Super (α : Rat) (B : Kernel ι) (L y : Pay ι) : Prop :=
  ∀ i, step α B L y i ≤ y i

theorem addBound {a b c d : Rat} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d := by
  exact Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)

/-- No assumption about the sign of the close value or the loop value. -/
theorem saturated {q u y : Rat} (hq : q < 1)
    (h : u = q * u + (1 - q) * y) : u = y := by
  have pos := (Rat.lt_iff_sub_pos q 1).mp hq
  have split : q * u + (1 - q) * u = u := by
    rw [← Rat.add_mul, Rat.add_comm q, Rat.sub_add_cancel, Rat.one_mul]
  have eq := Rat.add_left_cancel (q * u) (split.trans h)
  have cancel := congrArg (fun x => (1 - q)⁻¹ * x) eq
  simpa only [← Rat.mul_assoc, Rat.inv_mul_cancel _ (Ne.symm (Rat.ne_of_lt pos)),
    Rat.one_mul] using cancel

/-- An initial index avoids any need for an inhabitant of the state space. -/
theorem peak (e : Pay ι) (seed : ι) (xs : List ι) :
    ∃ k, e seed ≤ e k ∧ ∀ i ∈ xs, e i ≤ e k := by
  induction xs with
  | nil => exact ⟨seed, Rat.le_refl, fun _ h => nomatch h⟩
  | cons a xs ih =>
    obtain ⟨k, hk, hall⟩ := ih
    rcases Rat.le_total (a := e a) (b := e k) with h | h
    · refine ⟨k, hk, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h
      · exact hall j hj
    · refine ⟨a, Rat.le_trans hk h, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Rat.le_refl
      · exact Rat.le_trans (hall j hj) h

/-- Preserve the actual mass until the sign of the excess is known. -/
theorem shift {x y : Pay ι} {m : Rat} (r : Row ι)
    (hw : ∀ p ∈ r, 0 ≤ p.2) (he : ∀ j, x j - y j ≤ m) :
    act x r ≤ mass r * m + act y r := by
  induction r with
  | nil =>
    rw [act, mass, Rat.zero_mul, Rat.zero_add]
    exact Rat.le_refl
  | cons p t ih =>
    obtain ⟨j, w⟩ := p
    have hpos : 0 ≤ w := hw (j, w) List.mem_cons_self
    have head := Rat.mul_le_mul_of_nonneg_left
      (Rat.sub_right_le_iff_le_add.mp (he j)) hpos
    rw [Rat.mul_add] at head
    have tail := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    rw [act, mass, act, Rat.add_mul, Rat.add_assoc (w * m) (mass t * m),
      Rat.add_left_comm (mass t * m) (w * y j), ← Rat.add_assoc (w * m)]
    exact addBound head tail

theorem rowBound {x y : Pay ι} {m : Rat} (r : Row ι)
    (hw : ∀ p ∈ r, 0 ≤ p.2) (hb : mass r ≤ 1)
    (hm : 0 ≤ m) (he : ∀ j, x j - y j ≤ m) :
    act x r ≤ m + act y r := by
  have h := Rat.mul_le_mul_of_nonneg_right hb hm
  rw [Rat.one_mul] at h
  exact Rat.le_trans (shift r hw he) (Rat.add_le_add_right.mpr h)

variable {α : Rat} {B : Kernel ι} {L U S Y T : Pay ι}

/-- A subsolution and a supersolution may use different stop payments.
Neither payments nor candidate values need be nonnegative. -/
theorem comparison (xs : List ι) (cover : ∀ i, i ∈ xs)
    (ha : 0 < α) (h1 : α ≤ 1)
    (hw : ∀ i, ∀ p ∈ B i, 0 ≤ p.2) (hb : ∀ i, mass (B i) ≤ 1)
    (hs : ∀ i, S i ≤ step α B L S i)
    (hl : ∀ i, L i ≤ U i) (hy : Super α B U Y) :
    ∀ i, S i ≤ Y i := by
  intro i
  apply Rat.not_lt.mp
  intro bad
  obtain ⟨k, hk, hall⟩ := peak (fun j => S j - Y j) i xs
  let m := S k - Y k
  have pos : 0 < m := Rat.not_le.mp fun hn =>
    Rat.not_le.mpr ((Rat.lt_iff_sub_pos _ _).mp bad) (Rat.le_trans hk hn)
  have row := rowBound (B k) (hw k) (hb k) (Rat.le_of_lt pos)
    (fun j => hall j (cover j))
  have cont := Rat.mul_le_mul_of_nonneg_left row ((Rat.le_iff_sub_nonneg _ _).mp h1)
  rw [Rat.mul_add] at cont
  have stop := Rat.mul_le_mul_of_nonneg_left (hl k) (Rat.le_of_lt ha)
  have bound := Rat.le_trans (hs k) (addBound stop cont)
  rw [Rat.add_left_comm] at bound
  have shrink : m ≤ (1 - α) * m :=
    Rat.sub_right_le_iff_le_add.mpr (Rat.le_trans bound (Rat.add_le_add_left.mpr (hy k)))
  have strict : 1 - α < 1 := Rat.sub_lt_iff.mpr (by
    have h := (Rat.add_lt_add_left (c := (1 : Rat))).mpr ha
    rw [Rat.add_zero] at h
    exact h)
  have decrease := Rat.mul_lt_mul_of_pos_right strict pos
  rw [Rat.one_mul] at decrease
  exact Rat.not_le.mpr decrease shrink

theorem unique (xs : List ι) (cover : ∀ i, i ∈ xs)
    (ha : 0 < α) (h1 : α ≤ 1)
    (hw : ∀ i, ∀ p ∈ B i, 0 ≤ p.2) (hb : ∀ i, mass (B i) ≤ 1)
    (hs : Solves α B L S) (ht : Solves α B L T) : S = T := by
  have direction : ∀ {x y : Pay ι}, Solves α B L x → Solves α B L y → ∀ i, x i ≤ y i := by
    intro x y hx hy
    exact comparison xs cover ha h1 hw hb
      (fun i => Rat.le_iff_lt_or_eq.mpr (.inr (hx i))) (fun _ => Rat.le_refl)
      (fun i => Rat.le_iff_lt_or_eq.mpr (.inr (hy i).symm))
  funext i
  exact Rat.le_antisymm (direction hs ht i) (direction ht hs i)

/-- Only components read later need an upper rounding guarantee. -/
theorem stored (xs : List ι) (cover : ∀ i, i ∈ xs)
    (ha : 0 < α) (h1 : α ≤ 1)
    (hw : ∀ i, ∀ p ∈ B i, 0 ≤ p.2) (hb : ∀ i, mass (B i) ≤ 1)
    (hs : Solves α B L S) (hl : ∀ i, L i ≤ U i) (hy : Super α B U Y)
    {κ : Type} (read : κ → ι) (out : Pay κ) (hr : ∀ j, Y (read j) ≤ out j) :
    ∀ j, S (read j) ≤ out j := by
  have h := comparison xs cover ha h1 hw hb
    (S := S) (fun i => Rat.le_iff_lt_or_eq.mpr (.inr (hs i))) hl hy
  exact fun j => Rat.le_trans (h (read j)) (hr j)

abbrev Boundary (n : Nat) := Fin n
abbrev Reserve (n : Nat) := Fin 8 × Boundary n

variable {n : Nat}

def states (n : Nat) : List (Reserve n) :=
  (List.finRange 8).flatMap fun r => (List.finRange n).map (Prod.mk r)

theorem covered (z : Reserve n) : z ∈ states n := by
  exact List.mem_flatMap.mpr ⟨z.1, List.mem_finRange _, List.mem_map.mpr
    ⟨z.2, List.mem_finRange _, rfl⟩⟩

/-- The hypotheses cover all eight reserve slices, even if the consumer saves only one. -/
theorem reserve {K : Kernel (Reserve n)} {l u s y : Pay (Reserve n)}
    (ha : 0 < α) (h1 : α ≤ 1)
    (hw : ∀ i, ∀ p ∈ K i, 0 ≤ p.2) (hb : ∀ i, mass (K i) ≤ 1)
    (hs : Solves α K l s) (hl : ∀ i, l i ≤ u i) (hy : Super α K u y)
    (r : Fin 8) (d : Pay (Boundary n)) (hr : ∀ i, y (r, i) ≤ d i) :
    ∀ i, s (r, i) ≤ d i := by
  exact stored (states n) covered ha h1 hw hb hs hl hy (Prod.mk r) d hr

/-- A free gap has just the saturated slice, indexed by its boundary. -/
theorem free {K : Kernel (Boundary n)} {l d s y f : Pay (Boundary n)}
    (ha : 0 < α) (h1 : α ≤ 1)
    (hw : ∀ i, ∀ p ∈ K i, 0 ≤ p.2) (hb : ∀ i, mass (K i) ≤ 1)
    (hs : Solves α K l s) (hl : ∀ i, l i ≤ d i) (hy : Super α K d y)
    (hr : ∀ i, y i ≤ f i) : ∀ i, s i ≤ f i := by
  exact stored (List.finRange n) List.mem_finRange ha h1 hw hb hs hl hy id f hr

/-- Feed the rounded reserve-zero row into the free gap as a stop bound. -/
theorem entrance {K : Kernel (Reserve n)} {l u s y : Pay (Reserve n)}
    {G : Kernel (Boundary n)} {d t z f : Pay (Boundary n)}
    (ha : 0 < α) (h1 : α ≤ 1)
    (hw : ∀ i, ∀ p ∈ K i, 0 ≤ p.2) (hb : ∀ i, mass (K i) ≤ 1)
    (hs : Solves α K l s) (hl : ∀ i, l i ≤ u i) (hy : Super α K u y)
    (hd : ∀ i, y (0, i) ≤ d i)
    (gw : ∀ i, ∀ p ∈ G i, 0 ≤ p.2) (gb : ∀ i, mass (G i) ≤ 1)
    (ht : Solves α G (fun i => s (0, i)) t) (hz : Super α G d z)
    (hf : ∀ i, z i ≤ f i) :
    (∀ i, s (0, i) ≤ d i) ∧ (∀ i, t i ≤ f i) := by
  have stop := reserve ha h1 hw hb hs hl hy 0 d hd
  exact ⟨stop, free ha h1 gw gb ht stop hz hf⟩

end Signed
