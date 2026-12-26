import Growth1324.Upper.Reader.Reserve

open Function Signed Signed.Gap Signed.Gap.RealGap ScanToken Contour
namespace Scan

structure Bias where
  q : State → ℚ
  lo : ∀ i, 0 ≤ q i
  hi : ∀ i, q i < 1

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias)

def freeMachine : Machine State (Fin n) where
  q := b.q
  up := advance
  dest s := some (e (finish s))
  lo := b.lo
  hi := b.hi

def reserveMachine : Machine (Floor.R × State) (Reserve n) where
  q s := b.q s.2
  up s := (Floor.inc s.1, advance s.2)
  dest s := (Floor.dec s.1).map fun r ↦ (r, e (finish s.2))
  lo s := b.lo s.2
  hi s := b.hi s.2

def init (i : Fin n) : State := enter (e.symm i)

def G : Kernel (Fin n) := fun i ↦ edges (freeMachine e b) 10 (init e i)

def B : Kernel (Reserve n) := fun i ↦ edges (reserveMachine e b) 10 (i.1, init e i.2)

theorem runOpens (r : Floor.R) (s : State) (t : ℕ) :
    (reserveMachine e b).up^[t] (r,s) = (Floor.inc^[t] r, advance^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply' Floor.inc, iterate_succ_apply' advance]
    rfl

theorem endToken (r : Floor.R) (s : State) (t : ℕ) :
    (reserveMachine e b).dest ((reserveMachine e b).up^[t] (r,s)) =
      (Floor.token r t).map (fun x ↦ (x, e (finish (advance^[t] s)))) := by
  rw [runOpens]
  rfl

theorem combined (z : Floor.R × State) : Stable (reserveMachine e b) 10 z := by
  obtain ⟨r,s⟩ := z
  unfold Stable
  rw [runOpens, (Floor.saturated r 10 (by omega)).1]
  exact Prod.ext (by rfl) (stable s)
/-- For 0 < α ≤ 1 the free kernel satisfies the gap law. -/
theorem freeLaw {α : ℚ} (ha : 0 < α) (hb : α ≤ 1) : Law α (G e b) := by
  exact law (freeMachine e b) ha hb 10 (init e)
/-- For 0 < α ≤ 1 the kernel with reserve satisfies the gap law. -/
theorem reserveLaw {α : ℚ} (ha : 0 < α) (hb : α ≤ 1) : Law α (B e b) := by
  exact law (reserveMachine e b) ha hb 10 (fun i ↦ (i.1, init e i.2))

def weight (s : State) (t : ℕ) : ℚ :=
  (∏ k ∈ Finset.range t, b.q (advance^[k] s)) * (1 - b.q (advance^[t] s))

theorem freeWeight (s : State) (t : ℕ) :
    first (freeMachine e b) s t = weight b s t := by
  rw [first, product]
  rfl

theorem reserveWeight (r : Floor.R) (s : State) (t : ℕ) :
    first (reserveMachine e b) (r,s) t = weight b s t := by
  rw [first, product]
  simp only [runOpens]
  rfl

def arrive (i : Fin n) (t : ℕ) := e (finish (advance^[t] (init e i)))

def target (r : Floor.R) (i : Fin n) (t : ℕ) : Option (Reserve n) :=
  (Floor.token r t).map (fun x ↦ (x, arrive e i t))

theorem freeEntry (i j : Fin n) :
    HasSum (fun t ↦ if arrive e i t = j then (weight b (init e i) t : ℝ) else 0)
      (entry (G e b i) j : ℝ) := by
  refine (fiber (freeMachine e b) (init e i) (n := 10) (stable _) j).congr_fun ?_
  intro t
  rw [freeWeight]
  by_cases h : e (finish (advance^[t] (init e i))) = j <;> simp [freeMachine, arrive, h]

theorem reserveEntry (r : Floor.R) (i : Fin n) (j : Reserve n) :
    HasSum (fun t ↦ if target e r i t = some j then (weight b (init e i) t : ℝ) else 0)
      (entry (B e b (r,i)) j : ℝ) := by
  refine (fiber _ _ (combined e b (r, init e i)) j).congr_fun ?_
  intro t
  rw [reserveWeight, endToken]
  rfl

theorem sameFree (X : Reserve n → ℝ) (i : Fin n) :
    row X (B e b (7,i)) = row (fun j ↦ X (7,j)) (G e b i) := by
  refine (histories _ X _ (combined e b (7, init e i))).unique ?_
  refine (histories (freeMachine e b) (fun j ↦ X (7,j)) (init e i) (n := 10)
    (stable _)).congr_fun ?_
  intro t
  rw [term, term, reserveWeight, freeWeight, endToken,
    (Floor.saturated 7 t (by simp)).2]
  rfl

theorem fullMass {S I : Type} (m : Machine S I) (k : ℕ) (s : S)
    (h : ∀ t : ℕ, ∃ j, m.dest (m.up^[t] s) = some j) :
    mass (edges m k s) = 1 := by
  induction k generalizing s with
  | zero =>
    obtain ⟨j,hj⟩ := h 0
    change m.dest s = some j at hj
    simp [edges, hj, put, mass]
  | succ k ih =>
    obtain ⟨j,hj⟩ := h 0
    change m.dest s = some j at hj
    rw [edges, hj, put, mass, scaleMass, ih _ (fun t ↦ h (t+1)), mul_one, sub_add_cancel]

theorem freeMass (i : Fin n) : mass (G e b i) = 1 := by
  exact fullMass (freeMachine e b) 10 (init e i) (fun _ ↦ ⟨_,rfl⟩)

theorem positiveMass (k : ℕ) (s : State) (r : Floor.R) (hr : 0 < r.val) :
    mass (edges (reserveMachine e b) k (r,s)) = 1 := by
  apply fullMass
  intro t
  rw [endToken]
  have hn : Floor.token r t ≠ none := mt (Floor.forbidden r t).mp (by omega)
  cases h : Floor.token r t with
  | none => contradiction
  | some x => exact ⟨_, rfl⟩

theorem killedMass (i : Fin n) : mass (B e b (0,i)) = b.q (init e i) := by
  change mass (edges (reserveMachine e b) (9+1) (0,init e i)) = _
  rw [edges]
  change mass (scale (b.q (init e i)) (edges (reserveMachine e b) 9
    (1, advance (init e i)))) = _
  rw [scaleMass, positiveMass _ _ _ _ _ (by decide), mul_one]

/-- Weight of a history before floor and final tests, with the probability interpretation for 0 ≤ α ≤ 1. -/
def probability (α : ℚ) : List Floor.Event → Fin n → ℚ
  | [], _ => 1
  | .emit t :: es, i => (1-α) * weight b (init e i) t * probability α es (arrive e i t)
  | .stop :: es, i => α * probability α es i
  | .back :: es, i => probability α es i

def retained (test : Prop) [Decidable test] (p : ℚ) := if test then p else 0

/-- Pointwise equality on every accepted word. The final predicate may depend on
the whole trace, including the contour and true stack. -/
theorem relaxation (α : ℚ) (i : Fin n) (m : ℕ) (es : List Floor.Event)
    (complete : List ℕ → Prop)
    (truePath : ∃ z, Floor.TrueRun [m] es z ∧ complete z)
    [Decidable (∃ z, Floor.TrueRun [m] es z ∧ complete z)]
    [Decidable (∃ z, Floor.Allowed [7] es z)] :
    retained (∃ z, Floor.TrueRun [m] es z ∧ complete z) (probability e b α es i) =
    retained (∃ z, Floor.Allowed [7] es z) (probability e b α es i) := by
  have h := truePath
  obtain ⟨_,run,_⟩ := h
  rw [retained, retained, ite_eq_left truePath, ite_eq_left (Floor.relax run)]

end Scan
