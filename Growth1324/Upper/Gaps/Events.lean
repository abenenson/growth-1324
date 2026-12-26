import Growth1324.Upper.Gaps.Continuations
import Growth1324.Upper.Reader.Invariant

open Filter Topology Signed Signed.Gap Signed.Gap.RealGap ScanToken Contour Scan Bridge GapHistory
noncomputable section
namespace ScanHistory

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) {α : ℚ}

def free : Engine State (Fin n) :=
  ⟨freeMachine e b,init e,10,fun _ ↦ stable _⟩

def reserve : Engine (Floor.R × State) (Reserve n) :=
  ⟨reserveMachine e b,fun i ↦ (i.1,init e i.2),10,fun _ ↦ combined e b _⟩

theorem freeKernel : kernel (free e b) = G e b := rfl
theorem reserveKernel : kernel (reserve e b) = B e b := rfl

def finalSite : List ℕ → Fin n → Fin n
  | [],i => i
  | t::w,i => finalSite w (arrive e i t)

def finalFloor : List ℕ → Floor.R → Option Floor.R
  | [],r => some r
  | t::w,r => (Floor.token r t).bind (finalFloor w)

def events (w : List ℕ) := w.map Floor.Event.emit ++ [.stop]

theorem faithful : Function.Injective events := by
  intro u v h
  have a : Function.Injective Floor.Event.emit := fun _ _ k ↦ Floor.Event.emit.inj k
  exact List.map_injective_iff.mpr a (List.append_cancel_right h)

theorem runFree (w : List ℕ) (i : Fin n) :
    endpoint (free e b) w i = some (finalSite e w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons t w ih => exact ih (arrive e i t)

theorem runReserve (w : List ℕ) (r : Floor.R) (i : Fin n) :
    endpoint (reserve e b) w (r,i) =
      (finalFloor w r).map (fun x ↦ (x,finalSite e w i)) := by
  induction w generalizing r i with
  | nil => rfl
  | cons t w ih =>
    rw [endpoint,finalFloor,finalSite,dest]
    change ((reserveMachine e b).dest ((reserveMachine e b).up^[t] (r,init e i))).bind _ = _
    rw [endToken]
    cases Floor.token r t with
    | none => rfl
    | some x => exact ih x (arrive e i t)

theorem floors (w : List ℕ) (r : Floor.R) (rs z : List Floor.R) :
    Floor.Allowed (r::rs) (events w) z ↔
      ∃ x, finalFloor w r = some x ∧ z = 0::x::rs := by
  induction w generalizing r with
  | nil =>
    constructor
    · intro h
      cases h with | stop h => cases h; exact ⟨_,rfl,rfl⟩
    · rintro ⟨x,h,rfl⟩
      cases Option.some.inj h
      exact .stop .nil
  | cons t w ih =>
    constructor
    · intro h
      cases h with
      | emit a t =>
        rw [finalFloor,a,Option.bind_some]
        exact (ih _).mp t
    · rw [finalFloor]
      cases h : Floor.token r t with
      | none => simp
      | some y => exact fun p ↦ .emit h ((ih y).mpr p)

theorem freePayment (α : ℚ) (X : Fin n → ℝ) (i : Fin n) (w : List ℕ) :
    stopped (free e b) α X i w =
      (probability e b α (events w) i : ℝ) * X (finalSite e w i) := by
  unfold stopped
  induction w generalizing i with
  | nil => simp [events,probability,walk,GapHistory.stop,finalSite]
  | cons t w ih =>
    rw [walk,term]
    change (1-(α : ℝ)) * ((first (freeMachine e b) (init e i) t : ℝ) *
      walk (free e b) α (GapHistory.stop α X) w (arrive e i t)) = _
    rw [freeWeight,ih,show events (t::w) = .emit t :: events w from rfl,
      probability,finalSite,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    ac_rfl

theorem reservePayment (α : ℚ) (X : Reserve n → ℝ) (r : Floor.R) (i : Fin n) (w : List ℕ) :
    stopped (reserve e b) α X (r,i) w = (probability e b α (events w) i : ℝ) *
      (finalFloor w r).elim 0 (fun x ↦ X (x,finalSite e w i)) := by
  unfold stopped
  induction w generalizing r i with
  | nil => simp [events,probability,walk,GapHistory.stop,finalFloor,finalSite]
  | cons t w ih =>
    rw [walk,term,pay]
    change (1-(α : ℝ)) * ((first (reserveMachine e b) (r,init e i) t : ℝ) *
      ((reserveMachine e b).dest ((reserveMachine e b).up^[t] (r,init e i))).elim 0
        (walk (reserve e b) α (GapHistory.stop α X) w)) = _
    rw [reserveWeight,endToken,show events (t::w) = .emit t :: events w from rfl,
      probability,finalSite,finalFloor,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    cases Floor.token r t with
    | none => simp
    | some x =>
      simp only [Option.map_some,Option.elim_some,Option.bind_some,ih,arrive]
      ac_rfl

/-- Includes arbitrary further events. A stop saves the current reserve and starts
the next level at zero, with no dependency on the older levels during the gap. -/
theorem executeSuffix (α : ℚ) (es : List Floor.Event) (rs : List Floor.R)
    (r : Floor.R) (i : Fin n) (w : List ℕ) :
    stopped (reserve e b) α
      (fun j ↦ (execute e b α es (0::j.1::rs) j.2 : ℝ)) (r,i) w =
      (execute e b α (events w ++ es) (r::rs) i : ℝ) := by
  unfold stopped
  induction w generalizing i r with
  | nil => simp [walk,GapHistory.stop,events,execute]
  | cons t w ih =>
    rw [walk,term,pay,show events (t::w) = .emit t :: events w from rfl,
      List.cons_append,execute]
    simp only [reserve,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    cases (reserveMachine e b).dest ((reserveMachine e b).up^[t] (r,init e i)) with
    | none => simp
    | some j =>
      rw [Option.elim_some,Option.elim_some,mul_assoc]
      exact congrArg (fun y ↦ (1-(α : ℝ)) *
        ((first (reserveMachine e b) (r,init e i) t : ℝ) * y)) (ih j.1 j.2)
/-- For `0 < α ≤ 1`, the sum of the free gap probabilities times the final-site payoff is the value for `G`. -/
theorem freeSum (ha : 0 < α) (hb : α ≤ 1) (X : Fin n → ℝ) (i : Fin n) :
    HasSum (fun w ↦ (probability e b α (events w) i : ℝ) * X (finalSite e w i))
      (value α (G e b) X i) :=
  (GapHistory.all (free e b) ha hb X i).congr_fun fun w ↦ (freePayment e b α X i w).symm
/-- For `0 < α ≤ 1`, the analogous sum for `B` pays zero on failure and otherwise uses the final reserve and site. -/
theorem reserveSum (ha : 0 < α) (hb : α ≤ 1) (X : Reserve n → ℝ) (r : Floor.R) (i : Fin n) :
    HasSum (fun w ↦ (probability e b α (events w) i : ℝ) *
      (finalFloor w r).elim 0 (fun x ↦ X (x,finalSite e w i)))
      (value α (B e b) X (r,i)) :=
  (GapHistory.all (reserve e b) ha hb X (r,i)).congr_fun fun w ↦
    (reservePayment e b α X r i w).symm

theorem suffixSum (ha : 0 < α) (hb : α ≤ 1) (es : List Floor.Event) (rs : List Floor.R)
    (r : Floor.R) (i : Fin n) :
    HasSum (fun w ↦ (execute e b α (events w ++ es) (r::rs) i : ℝ))
      (value α (B e b) (fun j ↦ (execute e b α es (0::j.1::rs) j.2 : ℝ)) (r,i)) :=
  (GapHistory.all (reserve e b) ha hb _ (r,i)).congr_fun fun w ↦
    (executeSuffix e b α es rs r i w).symm

end ScanHistory
