import Growth1324.Upper.Check.Packet.CoefficientPacket

open Graph.Binding
namespace Sharded

variable {n j : ℕ}

def width (n j : ℕ) := min 4096 (n - Mask.start j)

def leaf (f : Fin n → Bool) (i : ℕ) :=
  if h : i < n then f ⟨i,h⟩ else false

/-- No caller-supplied endpoint, padding, or empty shard. -/
def window (f : Fin n → Bool) (j : ℕ) :=
  decide (Mask.start j < n) && checkRange (leaf f) 12 (Mask.start j) (width n j)

theorem ownership {i : ℕ} :
    (Mask.start j ≤ i ∧ i < Mask.start j + width n j) ↔
      i < n ∧ i / 4096 = j := by
  unfold width Mask.start
  omega
/-- A window passes exactly when it starts in range and all indices in its group of 4096 pass. -/
theorem window_iff (f : Fin n → Bool) :
    window f j = true ↔ Mask.start j < n ∧ ∀ i : Fin n, i.val / 4096 = j → f i = true := by
  rw [window, Bool.and_eq_true, decide_eq_true_eq, checkRange_iff]
  constructor
  · rintro ⟨valid, _, all⟩
    refine ⟨valid, ?_⟩
    intro i hi
    obtain ⟨l,u⟩ := ownership.mpr ⟨i.isLt,hi⟩
    have hit := all i.val l u
    rw [leaf,dite_eq_left i.isLt] at hit
    exact hit
  rintro ⟨valid,all⟩
  refine ⟨valid,min_le_left _ _,?_⟩
  intro i l u
  obtain ⟨lt,atIndex⟩ := ownership.mp ⟨l,u⟩
  rw [leaf,dite_eq_left lt]
  exact all ⟨i,lt⟩ atIndex

theorem windows_iff (k : ℕ) (f : Fin n → Bool)
    (size : ∀ a, Mask.start a < n ↔ a < k) :
    (∀ a, a < k → window f a = true) ↔ PayCheck.every f = true := by
  rw [PayCheck.all_sites]
  constructor
  · intro h i
    have valid : Mask.start (i.val / 4096) < n := by
      unfold Mask.start
      omega
    exact (window_iff f |>.mp (h _ ((size _).mp valid))).2 i rfl
  intro h a ha
  exact (window_iff f).mpr ⟨(size a).mpr ha,fun i _ => h i⟩

theorem blocks (f : Fin 392348 → Bool) :
    (∀ a, a < 96 → window f a = true) ↔ PayCheck.every f = true := by
  apply windows_iff
  intro a
  unfold Mask.start
  omega

theorem labels (f : Fin 6919 → Bool) :
    (∀ a, a < 2 → window f a = true) ↔ PayCheck.every f = true := by
  apply windows_iff
  intro a
  unfold Mask.start
  omega

theorem aligned (f : Fin 392348 → Bool) :
    window f j = (decide (j < 96) &&
      checkRange (leaf f) 12 (Mask.start j) (Mask.count j)) := by
  have h : Mask.start j < 392348 ↔ j < 96 := by
    unfold Mask.start
    omega
  simp only [window,h,width,Mask.count]

theorem boundaries :
    Mask.start 95 = 389120 ∧ Mask.count 95 = 3228 ∧ Mask.start 95 + width 392348 95 = 392348 ∧
    Mask.start 1 = 4096 ∧ width 6919 1 = 2823 ∧ Mask.start 1 + width 6919 1 = 6919 ∧
    lo 127 = 516255 ∧ len 127 = 3943 ∧ lo 127 + len 127 = 520198 := by
  decide

end Sharded
