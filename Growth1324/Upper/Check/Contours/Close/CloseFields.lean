import Growth1324.Upper.Check.Contours.Tiers.TierWalk
import Growth1324.Upper.Keys.Scan.Fields

/-! The tests of the packed and extra columns (`Assembly.packedOK`) compare all selected close lanes
of a state with one land and one equality. The right side depends only on the finish site. -/
namespace Fused
open Contour Folded Folded.Order Folded.Order.Arithmetic Signed Assembly Word22
open Packed (digits)

variable {n : ℕ} (P : Plan) (e : Site ≃ Fin n) (B : Book) (sel : ℕ → Bool)
  (F : ℕ → Reserve n → ℤ) (s : State) (v W : ℕ)

def fieldAt (v j : ℕ) : ℕ := (v >>> ((30+P.a)*j)) % 2^(30+P.a)

/-- One literal per tier. -/
def laneMask : ℕ := digits (30+P.a) (P.w*7) fun j =>
  if sel (j % P.w) = true then 2^(30+P.a)-1 else 0

/-- The value required at position `j`. It mentions the state only through its site. -/
def closeAt (j : ℕ) : ℤ := F (j % P.w) (closeSource (j / P.w),e (finish s))

variable {v W}

theorem fieldAt_lt (v j : ℕ) : fieldAt P v j < 2^(30+P.a) := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem word_self {k : ℕ} (h : v < 2^((30+P.a)*k)) :
    digits (30+P.a) k (fieldAt P v) = v := by
  have a : digits (30+P.a) k (fieldAt P v) =
      digits (30+P.a) k (fun j => v / 2^((30+P.a)*j) % 2^(30+P.a)) :=
    digits_congr fun j _ => by rw [fieldAt,Nat.shiftRight_eq_div_pow]
  exact a.trans ((digits_fields _ k v).trans (Nat.mod_eq_of_lt h))

theorem digit_field (v j : ℕ) : digit P v j = (fieldAt P v j : ℤ) - P.bias := rfl

/-- All selected channels at one state, as one bounded family of digit equations. -/
theorem lanes_iff :
    (∀ l, l < P.w → sel l = true → closeOK P e l (F l) s (expected B s) v = true) ↔
      ∀ j, j < P.w*7 → sel (j % P.w) = true → digit P v j = closeAt P e F s j := by
  constructor
  · intro h j hj hs
    have pos : 0 < P.w := by
      rcases Nat.eq_zero_or_pos P.w with z | z
      · rw [z] at hj; omega
      · exact z
    have ht : j / P.w < 7 := Nat.div_lt_of_lt_mul hj
    have ok := h _ (Nat.mod_lt j pos) hs
    rw [closeOK,decide_eq_true_eq] at ok
    have r := ok ⟨j / P.w,ht⟩
    change digit P v (P.w*(j/P.w) + j % P.w) =
      F (j % P.w) (source (expected B s) (j/P.w),e (finish s)) at r
    rw [Nat.div_add_mod,source_eq B s _ ht] at r
    exact r
  · intro h l hl hs
    have pos : 0 < P.w := by omega
    rw [closeOK,decide_eq_true_eq]
    intro t
    have m : (P.w*t.val+l) % P.w = l := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hl]
    have d : (P.w*t.val+l) / P.w = t.val := by
      rw [Nat.mul_add_div pos,Nat.div_eq_of_lt hl,Nat.add_zero]
    have lt : P.w*t.val+l < P.w*7 := by
      have a := Nat.mul_le_mul_left P.w (show t.val+1 ≤ 7 from t.isLt)
      rw [Nat.mul_succ] at a
      omega
    have r := h _ lt (by rw [m]; exact hs)
    rw [closeAt,m,d] at r
    rw [r,Y8,source_eq B s _ t.isLt]

/-- The shared form. `W` is the packed row of the finish site, already bounded.
`view` says that the channel values are the fields of that row. -/
theorem close_shared (hv : v < 2^((30+P.a)*(P.w*7))) (hW : W < 2^((30+P.a)*(P.w*7)))
    (view : ∀ j, j < P.w*7 → sel (j % P.w) = true → closeAt P e F s j = digit P W j) :
    (∀ l, l < P.w → sel l = true → closeOK P e l (F l) s (expected B s) v = true) ↔
      (v &&& laneMask P sel) = (W &&& laneMask P sel) := by
  have a := selected_iff (s := 30+P.a) (n := P.w*7) (f := fieldAt P W) (g := fieldAt P v)
    (fun j => sel (j % P.w)) (fun j _ => fieldAt_lt P v j) (fun j _ _ => fieldAt_lt P W j)
  have b := (selected_iff (s := 30+P.a) (n := P.w*7) (f := fieldAt P W) (g := fieldAt P W)
    (fun j => sel (j % P.w)) (fun j _ => fieldAt_lt P W j)
    (fun j _ _ => fieldAt_lt P W j)).mpr fun _ _ _ => rfl
  rw [word_self P hv] at a
  rw [word_self P hW] at b
  rw [lanes_iff,laneMask,b,a]
  constructor <;> intro h j hj hs
  · have r := h j hj hs
    rw [view j hj hs,digit_field,digit_field] at r
    omega
  · rw [view j hj hs,digit_field,digit_field,h j hj hs]

/-- The form for channel values given as integers. The range test is one Boolean per
site. It is necessary: a value outside the field range could never have matched. -/
def rangeOK : Bool := decide (∀ j : Fin (P.w*7), sel (j.val % P.w) = true →
  0 ≤ closeAt P e F s j.val + P.bias ∧ closeAt P e F s j.val + P.bias < (2^(30+P.a) : ℕ))

def siteWord : ℕ := digits (30+P.a) (P.w*7) fun j =>
  if sel (j % P.w) = true then (closeAt P e F s j + P.bias).toNat else 0

theorem close_word (hv : v < 2^((30+P.a)*(P.w*7))) :
    (∀ l, l < P.w → sel l = true → closeOK P e l (F l) s (expected B s) v = true) ↔
      rangeOK P e sel F s = true ∧ (v &&& laneMask P sel) = siteWord P e sel F s := by
  rw [lanes_iff,rangeOK,decide_eq_true_eq]
  have key (range : ∀ j : Fin (P.w*7), sel (j.val % P.w) = true →
      0 ≤ closeAt P e F s j.val + P.bias ∧
        closeAt P e F s j.val + P.bias < (2^(30+P.a) : ℕ)) :
      (v &&& laneMask P sel) = siteWord P e sel F s ↔ ∀ j, j < P.w*7 →
        sel (j % P.w) = true → fieldAt P v j = (closeAt P e F s j + P.bias).toNat := by
    have a := selected_iff (s := 30+P.a) (n := P.w*7)
      (f := fun j => (closeAt P e F s j + P.bias).toNat) (g := fieldAt P v)
      (fun j => sel (j % P.w)) (fun j _ => fieldAt_lt P v j) (fun j hj hs => by
        have r := range ⟨j,hj⟩ hs
        dsimp only at r ⊢
        omega)
    rw [word_self P hv] at a
    exact a
  constructor
  · intro h
    have range : ∀ j : Fin (P.w*7), sel (j.val % P.w) = true →
        0 ≤ closeAt P e F s j.val + P.bias ∧
          closeAt P e F s j.val + P.bias < (2^(30+P.a) : ℕ) := by
      intro j hs
      have r := h j.val j.isLt hs
      have lt := fieldAt_lt P v j.val
      rw [digit_field] at r
      omega
    refine ⟨range,(key range).mpr fun j hj hs => ?_⟩
    have r := h j hj hs
    rw [digit_field] at r
    omega
  · rintro ⟨range,eq⟩ j hj hs
    have r := (key range).mp eq j hj hs
    have g := range ⟨j,hj⟩ hs
    rw [digit_field]
    dsimp only at g
    omega

/-- Two states with the same finish site have the same required word. -/
theorem site_shared {t : State} (h : finish s = finish t) :
    siteWord P e sel F s = siteWord P e sel F t ∧ rangeOK P e sel F s = rangeOK P e sel F t := by
  have c : closeAt P e F s = closeAt P e F t := by
    funext j
    rw [closeAt,closeAt,h]
  exact ⟨by rw [siteWord,siteWord,c],by rw [rangeOK,rangeOK,c]⟩

/-! ### The state test of the current walk -/

variable (D : Tier n)

/-- Nearest lanes come first. The upward lane sits at `2*D.m`. -/
def laneF (l : ℕ) : Reserve n → ℤ :=
  if h : l < D.m then fun z => result (D.R (D.idx ⟨l,h⟩) z) 60
  else fun z => amount D.t (D.rows z)

def laneSel (l : ℕ) : Bool := decide (l < D.m ∨ l = 2*D.m)

theorem state_lanes (hw : 2*D.m < D.pack.w) (x : Literal) :
    ((∀ k, atLane e D k s x v = true) ∧ atUp e D s x v = true) ↔
      ∀ l, l < D.pack.w → laneSel D l = true →
        closeOK D.pack e l (laneF D l) s x v = true := by
  constructor
  · rintro ⟨hk,hu⟩ l _ hs
    rcases of_decide_eq_true hs with h | rfl
    · have r := hk (D.idx ⟨l,h⟩)
      rw [atLane,Equiv.symm_apply_apply] at r
      rw [laneF,dite_eq_left h]
      exact r
    · rw [laneF,dite_eq_right (show ¬ 2*D.m < D.m by omega)]
      exact hu
  · intro h
    refine ⟨fun k => ?_,?_⟩
    · have lt := (D.idx.symm k).isLt
      have r := h (D.idx.symm k).val (by omega) (decide_eq_true (.inl lt))
      rw [laneF,dite_eq_left lt] at r
      change closeOK D.pack e (D.idx.symm k).val
        (fun z => result (D.R (D.idx (D.idx.symm k)) z) 60) s x v = true at r
      rw [Equiv.apply_symm_apply] at r
      exact r
    · have r := h (2*D.m) hw (decide_eq_true (.inr rfl))
      rw [laneF,dite_eq_right (show ¬ 2*D.m < D.m by omega)] at r
      exact r

/-- One bound, one padding test and one selected-word equality for each state. -/
def stateFast (mask : ℕ) (site : Fin n → ℕ) (top padding : ℕ) (s : State) : Bool :=
  let v := D.pack.close s (expected B s)
  decide (v < top ∧ (v &&& padding) = 0) && decide ((v &&& mask) = site (e (finish s)))

/-- Exact replacement. The three premises are one tier test and two tests per site.
The range premise is implied by the old test at any state that finishes there. -/
theorem state_fast (hw : 2*D.m < D.pack.w) (padding : ℕ) {site : Fin n → ℕ}
    (hs : site (e (finish s)) = siteWord D.pack e (laneSel D) (laneF D) s)
    (hr : rangeOK D.pack e (laneSel D) (laneF D) s = true) :
    stateWith e B D (limit D.pack.a (D.pack.w*7)) padding s =
      stateFast e B D (laneMask D.pack (laneSel D)) site
        (limit D.pack.a (D.pack.w*7)) padding s := by
  rw [Bool.eq_iff_iff]
  simp only [stateWith,stateFast,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hv,hk⟩,hu⟩
    have all := (state_lanes e s D hw _).mp ⟨hk,hu⟩
    exact ⟨hv,((close_word D.pack e B (laneSel D) (laneF D) s hv.1).mp all).2.trans hs.symm⟩
  · rintro ⟨hv,eq⟩
    have all := (close_word D.pack e B (laneSel D) (laneF D) s hv.1).mpr ⟨hr,eq.trans hs⟩
    obtain ⟨hk,hu⟩ := (state_lanes e s D hw _).mpr all
    exact ⟨⟨hv,hk⟩,hu⟩

end Fused
