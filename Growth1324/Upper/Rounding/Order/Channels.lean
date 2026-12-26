import Growth1324.Upper.Rounding.Order.FieldBudgets

/-! Per-channel input tests and the resulting integer Token laws. -/
noncomputable section
namespace Folded.Order
open Contour Error Signed Packed

/-- At the fixed open, start with the unrounded copy. Compute six down to zero in turn. -/
def descend (m : Mode) (q : ℕ) (Y : Fin 8 → ℤ) : ℕ → ℤ
  | 0 => Y 7
  | k+1 => rd 30 m (mix q (descend m q Y k) (takeClose Y (Floor.cap (6-k))))

def initial (m : Mode) (q : ℕ) (Y : Fin 8 → ℤ) (r : Fin 8) :=
  descend m q Y (7-r.val)

theorem initial_step (m : Mode) (q : ℕ) (Y : Fin 8 → ℤ) (r : Fin 8) (hr : r ≠ 7) :
    initial m q Y r = rd 30 m (mix q (initial m q Y (Floor.inc r)) (takeClose Y r)) := by
  have h : r.val < 7 := by omega
  have hi : 7 - (Floor.inc r).val = 6 - r.val := by
    simp only [Floor.inc, Floor.cap]
    omega
  have hc : Floor.cap (6 - (6 - r.val)) = r := by
    apply Fin.ext
    simp only [Floor.cap]
    omega
  unfold initial
  rw [hi, show 7 - r.val = 6 - r.val + 1 by omega, descend, hc]

variable {n : ℕ} {T : Tree} {B : Book} {b : Scan.Bias}
    (P : Plan) (e : Site ≃ Fin n)

def Y8 (F : Reserve n → ℤ) (s : State) (r : Fin 8) := F (r,e (finish s))

/-- The test uses only input digits, mode bits, and the single root word. -/
def channel8 (B : Book) (T : Tree) (l : ℕ) (m : Mode) (F : Reserve n → ℤ) : Bool :=
  decide (l < P.w ∧ (∀ r, P.modes (index P l r) = m) ∧
    (∀ r, digit P P.root (index P l r) = initial m (B.q ao) (Y8 e F ao) r) ∧
    ∀ s ∈ order T, ∀ t : Fin 7,
      digit P (P.close s (expected B s)) (P.w*t.val+l) =
        Y8 e F s (source (expected B s) t.val))

def channel1 (B : Book) (T : Tree) (l : ℕ) (m : Mode) (F : Fin n → ℤ) : Bool :=
  decide (l < P.w ∧ P.modes l = m ∧ digit P P.root l = F (e (finish ao)) ∧
    ∀ s ∈ order T, digit P (P.close s (expected B s)) l = F (e (finish s)))

def out8 (h : check B T = true) (l : ℕ) (r : Fin 8) (s : State) :=
  digit P (words P h (next8 P) s) (index P l r)

def out1 (h : check B T = true) (l : ℕ) (s : State) :=
  digit P (words P h (next1 P) s) l

def Law (m : Mode) (fixed : Prop) (q : ℕ) (up close out : ℤ) : Prop :=
  (fixed → out = close) ∧ (¬ fixed → out = rd 30 m (mix q up close))

theorem route8 (h : check B T = true) (hw : Parsed b B.q) (room : Room8 P B)
    {l : ℕ} {m : Mode} {F : Reserve n → ℤ} (test : channel8 P e B T l m F = true)
    (r : Fin 8) (s : State) :
    Law m (r = 7 ∧ advance s = s) (B.q s) (out8 P h l (Floor.inc r) (advance s))
      (takeClose (Y8 e F s) r) (out8 P h l r s) := by
  unfold channel8 at test
  obtain ⟨hl,hm,hr,hc⟩ := of_decide_eq_true test
  have root (j : Fin 8) : out8 P h l j ao = initial m (B.q ao) (Y8 e F ao) j := by
    unfold out8
    rw [(read_words P h (next8 P) ao).2, ite_eq_left rfl, hr]
  by_cases hs : advance s = s
  · obtain rfl := (fixed_iff s).mp hs
    rw [hs, root, root]
    constructor
    · rintro ⟨rfl,_⟩
      rfl
    exact fun hn => initial_step _ _ _ _ (fun he => hn ⟨he,hs⟩)
  refine ⟨fun he => False.elim (hs he.2),fun _ => ?_⟩
  have bind (t : ℕ) (ht : t < 7) :
      digit P (P.close s (expected B s)) (P.w*t+l) = Y8 e F s (source (expected B s) t) :=
    hc s (cover h s) ⟨t,ht⟩
  have eq := read8 P s hw room (safe8 P h hw room (advance s)) hl (Y8 e F s) bind r
  rw [hm] at eq
  unfold out8
  rw [(read_words P h (next8 P) s).2, ite_eq_right (mt (fixed_iff s).mpr hs)]
  exact eq

theorem route1 (h : check B T = true) (hw : Parsed b B.q) (room : Room1 P B)
    {l : ℕ} {m : Mode} {F : Fin n → ℤ} (test : channel1 P e B T l m F = true) (s : State) :
    Law m (advance s = s) (B.q s) (out1 P h l (advance s)) (F (e (finish s))) (out1 P h l s) := by
  unfold channel1 at test
  obtain ⟨hl,hm,hr,hc⟩ := of_decide_eq_true test
  constructor
  · intro hs
    obtain rfl := (fixed_iff s).mp hs
    unfold out1
    rw [(read_words P h (next1 P) ao).2, ite_eq_left rfl, hr]
  intro hs
  have eq := read1 P s hw room (safe1 P h hw room (advance s)) hl
  rw [hm, hc s (cover h s)] at eq
  unfold out1
  rw [(read_words P h (next1 P) s).2, ite_eq_right (mt (fixed_iff s).mpr hs)]
  exact eq
/-- Given a checked tree, parsed weights and packing bounds, a passing nearest channel supplies the update rule at every reserve and state. -/
theorem eight (h : check B T = true) (hw : Parsed b B.q) (room : Room8 P B)
    {l : ℕ} {F : Reserve n → ℤ} (test : channel8 P e B T l .nearest F = true) :
    Eight e B.q F (out8 P h l) := by
  exact route8 P e h hw room test
/-- Given a checked tree, parsed weights and packing bounds, a passing nearest free channel supplies the update rule at every state. -/
theorem single (h : check B T = true) (hw : Parsed b B.q) (room : Room1 P B)
    {l : ℕ} {F : Fin n → ℤ} (test : channel1 P e B T l .nearest F = true) :
    Free e B.q F (out1 P h l) := by
  exact route1 P e h hw room test

theorem fixed_pair (b : Scan.Bias) (r : Fin 8) (s : State) :
    (Scan.reserveMachine e b).up (r,s) = (r,s) ↔ r = 7 ∧ advance s = s := by
  change (Floor.inc r, advance s) = (r,s) ↔ _
  have hi : Floor.inc r = r ↔ r = 7 := by
    rw [Fin.ext_iff, Fin.ext_iff]
    simp only [Floor.inc, Floor.cap]
    omega
  rw [Prod.mk.injEq, hi]
/-- Under the tree, weight and packing hypotheses, the upward reserve channel test gives the ceiling rule for the reserve machine. -/
theorem upper8 (h : check B T = true) (hw : Parsed b B.q) (room : Room8 P B)
    {l : ℕ} {Y : Reserve n → ℤ} (test : channel8 P e B T l .up Y = true) :
    Upper (Scan.reserveMachine e b) Y (fun z => out8 P h l z.1 z.2) (fun z => B.q z.2) := by
  rintro ⟨r,s⟩
  have hd : closeInt (Scan.reserveMachine e b) Y (r,s) = takeClose (Y8 e Y s) r := by
    change ((Floor.dec r).map (fun t => (t,e (finish s)))).elim 0 Y = _
    unfold takeClose
    cases Floor.dec r <;> rfl
  simp only [hd, ne_eq, fixed_pair]
  exact route8 P e h hw room test r s
/-- Under the tree, weight and packing hypotheses, the upward free channel test gives the ceiling rule for the free machine. -/
theorem upper1 (h : check B T = true) (hw : Parsed b B.q) (room : Room1 P B)
    {l : ℕ} {Y : Fin n → ℤ} (test : channel1 P e B T l .up Y = true) :
    Upper (Scan.freeMachine e b) Y (out1 P h l) B.q := by
  exact route1 P e h hw room test

end Folded.Order
