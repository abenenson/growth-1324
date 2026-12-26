import Growth1324.Upper.Reader.History
import Growth1324.Upper.Reader.ForestCharges

open Function Filter Topology Signed Signed.Gap Signed.Gap.RealGap ScanToken Contour Scan
namespace Bridge

variable {S I : Type} (M : Machine S I) (Y : Pay I)

def closedValue (s : S) : ℚ := (M.dest s).elim 0 Y

def evalRow (k : ℕ) (s : S) : ℚ := act Y (edges M k s)

/-- The local equations, including the killed branch. -/
def Local (u : Pay S) : Prop := ∀ s, u s =
  M.q s * u (M.up s) + (1 - M.q s) * closedValue M Y s

theorem solvesLocal (k : ℕ) (h : ∀ s, Stable M k s) : Local M Y (evalRow M Y k) := by
  intro s
  have p : pay (liftPay Y) (M.dest s) = (closedValue M Y s : ℝ) := by
    unfold closedValue
    cases M.dest s <;> simp [pay,liftPay]
  apply (Rat.cast_injective (α := ℝ))
  simp only [evalRow,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,castAct]
  rw [ScanToken.unroll M _ k h s, p, add_comm]

theorem determined {u v : Pay S} (a : Local M Y u) (c : Local M Y v)
    (s : S) {k} (h : Stable M k s) : u s = v s := by
  induction k generalizing s with
  | zero =>
    change M.up s = s at h
    have x := a s
    have y := c s
    rw [h] at x y
    exact (Signed.saturated (M.hi s) x).trans (Signed.saturated (M.hi s) y).symm
  | succ k ih =>
    rw [a s, c s, ih (M.up s) h]

theorem uniqueLocal (k : ℕ) (h : ∀ s, Stable M k s) :
    ∃! u, Local M Y u := by
  have a := solvesLocal M Y k h
  exact ⟨_, a, fun _ c ↦ funext fun s ↦ determined M Y c a s (h s)⟩

noncomputable def count : ℕ := Classical.choose Sites.numbering

noncomputable def numbering : Site ≃ Fin count :=
  Classical.choice (Classical.choose_spec Sites.numbering)

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias)

theorem allOpen (s : State) :
    Tendsto (fun t : ℕ ↦ ((∏ k ∈ Finset.range t, b.q (advance^[k] s) : ℚ) : ℝ))
      atTop (𝓝 0) := by
  have h := vanishing (freeMachine numbering b) s (n := 10) (stable s)
  simp only [product] at h
  exact h

theorem reserveEquation (X : Pay (Reserve n)) :
    Local (reserveMachine e b) X (evalRow (reserveMachine e b) X 10) := by
  exact solvesLocal _ _ _ (combined e b)

theorem freeEquation (X : Pay (Fin n)) :
    Local (freeMachine e b) X (evalRow (freeMachine e b) X 10) := by
  exact solvesLocal _ _ _ stable

theorem exactLoop (s : State) (r : Floor.R) :
    (reserveMachine e b).up (r,s) = (r,s) ↔ r = 7 ∧ s.val = loop := by
  change (Floor.inc r,advance s) = (r,s) ↔ _
  constructor
  · intro h
    obtain ⟨x,y⟩ := Prod.mk.inj h
    have v := congrArg Fin.val x
    change min (r.val + 1) 7 = r.val at v
    refine ⟨?_,onlyLoop (congrArg (fun i : State ↦ i.val) y)⟩
    apply Fin.ext
    change r.val = 7
    omega
  rintro ⟨rfl,h⟩
  refine Prod.ext rfl (Subtype.ext ?_)
  change O s.val = s.val
  rw [h,loopFixed]

theorem loopValue (s : State) (h : s.val = loop) (X : Pay (Reserve n)) :
    evalRow (reserveMachine e b) X 10 (7,s) = X (7,e (finish s)) := by
  have a := reserveEquation e b X (7,s)
  rw [(exactLoop e b s 7).mpr ⟨rfl,h⟩] at a
  exact Signed.saturated ((reserveMachine e b).hi _) a

/-- Execute the same trace using open histories, with a separate saved stack.
Malformed or forbidden transitions get zero. The unused final stack is dropped. -/
def execute (α : ℚ) : List Floor.Event → List Floor.R → Fin n → ℚ
  | [], _, _ => 1
  | .emit t :: es, r::rs, i =>
    let M := reserveMachine e b
    let z := (r,init e i)
    (1-α) * first M z t *
      (M.dest (M.up^[t] z)).elim 0 (fun d ↦ execute α es (d.1::rs) d.2)
  | .stop :: es, r::rs, i => α * execute α es (0::r::rs) i
  | .back :: es, x::r::rs, i => execute α es (Floor.join r x::rs) i
  | _, _, _ => 0

theorem trace (α : ℚ) {es rs z} (a : Floor.Allowed rs es z) (i : Fin n) :
    execute e b α es rs i = probability e b α es i := by
  induction a generalizing i with
  | nil => rfl
  | emit h _ ih =>
    rw [execute,probability]
    simp only [reserveWeight,endToken,h,Option.map_some,Option.elim_some,ih,arrive]
  | stop _ ih => rw [execute,probability,ih]
  | back _ ih => rw [execute,probability,ih]

theorem saved (α : ℚ) {ns es ns' rs} (a : Floor.TrueRun ns es ns')
    (f : List.Forall₂ Floor.Tracks ns rs) (i : Fin n) :
    execute e b α es rs i = probability e b α es i := by
  obtain ⟨_,g,_⟩ := Floor.simulate a f
  exact trace e b α g i

theorem freeRoots (α : ℚ) {m es z} (a : Floor.TrueRun [m] es z) (i : Fin n) :
    execute e b α es [7] i = probability e b α es i := by
  exact saved e b α a (.cons (Or.inl rfl) .nil) i

end Bridge
