module

public import Growth1324.Lower.Finite.Pages.Shards.GuardedShards
public import Growth1324.Lower.JoiningCell.Integers.ScoreTest

/-! # The cover of a quote tie, read from stored positions

`QuoteTie.cover` asks for one stored lane for each pair of rows. A search over every lane for
every pair costs about the fourth power of the number of rows. Here the producer stores where
each lane is. The check finds one column for each row and tests one lane for each pair.

Positions are untrusted. A wrong one can only refuse, since every accepted list proves `Covers`.
The cap reads the unrounded credit of the page, never the divided credit of a stored row.
No quote module is imported here.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.Cover
open Domino.Matched Domino.Tier
open Axes (S)
open Domino.Checker (Mark dot)
noncomputable section

/-! ## What has to be covered -/

/-- One stored lane is the comparison of `a` and `b`, capped by the quote `f`. -/
def LaneIs (a b : Mark) (f d : ℕ) (c : Column) (p : Page) (k : ℕ) : Prop :=
  c.budget = a.budget ∧ field p.budget 64 k = b.budget ∧ p.score c k = dot a b ∧
    p.credit d c k ≤ f*(D^3*S*B*d) + p.debit k

/-- The field `QuoteTie.cover` with `Code` written as `List ℕ` and `Quote` as `ℕ → ℕ → ℕ`. -/
def Covers (ps : List (List ℕ × Mark)) (f : ℕ → ℕ → ℕ) (F : List Shard) : Prop :=
  ∀ i j : Fin ps.length, j ≤ i → ∃ s ∈ F, ∃ c ∈ s.cols, ∃ p ∈ c.pages, ∃ k < p.n,
    c.budget = (ps.get i).2.budget ∧ field p.budget 64 k = (ps.get j).2.budget ∧
    p.score c k = dot (ps.get i).2 (ps.get j).2 ∧
    p.credit s.den c k ≤ f i.val j.val*(D^3*S*B*s.den) + p.debit k

/-! ## Stored positions -/

/-- Where one lane is stored inside a column. -/
structure Spot where
  page : ℕ
  lane : ℕ

/-- Where row `i` is stored: its shard, its column, and one spot for each partner `0, …, i`. -/
structure Line where
  shard : ℕ
  col : ℕ
  spots : List Spot

/-- The lane test of the search, with the raw credit in the cap. -/
def laneOk (a b : Mark) (f d : ℕ) (c : Column) (p : Page) (k : ℕ) : Bool :=
  c.budget == a.budget && field p.budget 64 k == b.budget && p.score c k == dot a b &&
    Nat.ble (p.credit d c k) (f*(D^3*S*B*d) + p.debit k)

/-- The page must exist and must claim the lane. -/
def spotOk (a b : Mark) (f d : ℕ) (c : Column) (q : Spot) : Bool :=
  match c.pages[q.page]? with
  | none => false
  | some p => Nat.blt q.lane p.n && laneOk a b f d c p q.lane

/-- One spot for each partner, in order. `j` is the position of the first partner. -/
def spotsOk (a : Mark) (g : ℕ → ℕ) (d : ℕ) (c : Column) : ℕ → List Mark → List Spot → Bool
  | _,[],[] => true
  | j,b::bs,q::qs => spotOk a b (g j) d c q && force (j+1) fun k ↦ spotsOk a g d c k bs qs
  | _,_,_ => false

/-- The shard and the column are found once for the whole row. -/
def lineOk (a : Mark) (g : ℕ → ℕ) (F : List Shard) (bs : List Mark) (l : Line) : Bool :=
  match F[l.shard]? with
  | none => false
  | some s => match s.cols[l.col]? with
    | none => false
    | some c => spotsOk a g s.den c 0 bs l.spots

/-- One line for each row, in order. Row `i` has the partners `0, …, i` of `ms`. -/
def linesOk (f : ℕ → ℕ → ℕ) (F : List Shard) (ms : List Mark) : ℕ → List Mark → List Line → Bool
  | _,[],[] => true
  | i,a::as,l::ls => lineOk a (f i) F (ms.take (i+1)) l &&
      force (i+1) fun k ↦ linesOk f F ms k as ls
  | _,_,_ => false

def coverOk (ps : List (List ℕ × Mark)) (f : ℕ → ℕ → ℕ) (F : List Shard) (ls : List Line) : Bool :=
  linesOk f F (ps.map Prod.snd) 0 (ps.map Prod.snd) ls

/-! ## Accepted positions prove the cover -/

theorem laneOk_iff {a b : Mark} {f d : ℕ} {c : Column} {p : Page} {k : ℕ} :
    laneOk a b f d c p k = true ↔ LaneIs a b f d c p k := by
  simp only [laneOk,LaneIs,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq,and_assoc]

theorem spotOk_elim {a b : Mark} {f d : ℕ} {c : Column} {q : Spot}
    (ok : spotOk a b f d c q = true) : ∃ p ∈ c.pages, ∃ k < p.n, LaneIs a b f d c p k := by
  unfold spotOk at ok
  split at ok
  · exact absurd ok Bool.false_ne_true
  · next p hp =>
    obtain ⟨lt,lane⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨p,List.mem_of_getElem? hp,q.lane,Nat.le_of_ble_eq_true lt,laneOk_iff.mp lane⟩

theorem spotsOk_get {a : Mark} {g : ℕ → ℕ} {d : ℕ} {c : Column} {bs : List Mark}
    {qs : List Spot} {j : ℕ} (ok : spotsOk a g d c j bs qs = true) {k : ℕ} {b : Mark}
    (hb : bs[k]? = some b) : ∃ p ∈ c.pages, ∃ m < p.n, LaneIs a b (g (j+k)) d c p m := by
  induction bs generalizing qs j k with
  | nil => simp at hb
  | cons e bs ih =>
    cases qs with
    | nil => simp [spotsOk] at ok
    | cons q qs =>
      simp only [spotsOk,force_eq,Bool.and_eq_true] at ok
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hb
        subst hb
        exact spotOk_elim ok.1
      | succ k =>
        rw [List.getElem?_cons_succ] at hb
        have h := ih ok.2 hb
        rw [Nat.add_assoc,Nat.add_comm 1 k] at h
        exact h

theorem lineOk_elim {a : Mark} {g : ℕ → ℕ} {F : List Shard} {bs : List Mark} {l : Line}
    (ok : lineOk a g F bs l = true) :
    ∃ s ∈ F, ∃ c ∈ s.cols, spotsOk a g s.den c 0 bs l.spots = true := by
  unfold lineOk at ok
  split at ok
  · exact absurd ok Bool.false_ne_true
  · next s hs =>
    split at ok
    · exact absurd ok Bool.false_ne_true
    · next c hc => exact ⟨s,List.mem_of_getElem? hs,c,List.mem_of_getElem? hc,ok⟩

theorem linesOk_get {f : ℕ → ℕ → ℕ} {F : List Shard} {ms as : List Mark} {ls : List Line}
    {i : ℕ} (ok : linesOk f F ms i as ls = true) {k : ℕ} {a : Mark} (ha : as[k]? = some a) :
    ∃ l, lineOk a (f (i+k)) F (ms.take (i+k+1)) l = true := by
  induction as generalizing ls i k with
  | nil => simp at ha
  | cons e as ih =>
    cases ls with
    | nil => simp [linesOk] at ok
    | cons l ls =>
      simp only [linesOk,force_eq,Bool.and_eq_true] at ok
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at ha
        subst ha
        exact ⟨l,ok.1⟩
      | succ k =>
        rw [List.getElem?_cons_succ] at ha
        have h := ih ok.2 ha
        rw [Nat.add_assoc i 1 k,Nat.add_comm 1 k] at h
        exact h

/-- Any accepted list of positions proves the cover. Nothing is assumed about the list. -/
theorem covers_of_lines {ps : List (List ℕ × Mark)} {f : ℕ → ℕ → ℕ} {F : List Shard}
    {ls : List Line} (ok : coverOk ps f F ls = true) : Covers ps f F := by
  intro i j le
  have get (k : Fin ps.length) : (ps.map Prod.snd)[k.val]? = some (ps.get k).2 := by
    rw [List.getElem?_map,List.getElem?_eq_getElem k.isLt]
    rfl
  obtain ⟨l,h⟩ := linesOk_get ok (get i)
  rw [Nat.zero_add] at h
  obtain ⟨s,hs,c,hc,spots⟩ := lineOk_elim h
  have hb : ((ps.map Prod.snd).take (i.val+1))[j.val]? = some (ps.get j).2 := by
    rw [List.getElem?_take_of_lt (Nat.lt_succ_of_le le)]
    exact get j
  obtain ⟨p,hp,k,hk,lane⟩ := spotsOk_get spots hb
  rw [Nat.zero_add] at lane
  exact ⟨s,hs,c,hc,p,hp,k,hk,lane⟩

/-! ## The guard and the cover together, over the reals -/

theorem S_pos : (0:ℝ) < (S:ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos 37)
theorem B_pos : (0:ℝ) < (B:ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos 52)

/-- The real step, over variables. The cap has no divisor. -/
theorem cap_step {b c u t g d e f q s : ℝ} (hu : 0 < u) (hk : 0 < u^2*t*g*d)
    (paid : b*c*u*t*g*d*u*e + q ≤ s) (cap : s ≤ f*(u^3*t*g*d) + q) :
    b/u*(c/u)*e ≤ f/u := by
  have l : b*c*u*t*g*d*u*e = b*c*e*(u^2*t*g*d) := by ring
  have r : f*(u^3*t*g*d) = f*u*(u^2*t*g*d) := by ring
  rw [l] at paid
  rw [r] at cap
  have h : b*c*e*(u^2*t*g*d) ≤ f*u*(u^2*t*g*d) := by linarith
  have m := div_le_div_of_nonneg_right (le_of_mul_le_mul_right h hk) (mul_pos hu hu).le
  rw [mul_div_mul_right f u hu.ne'] at m
  rw [div_mul_div_comm,div_mul_eq_mul_div]
  exact m

/-- A paid lane whose raw net credit is capped by the quote. -/
theorem capped_real {s : Shard} {c : Column} {p : Page} {k f : ℕ} (hd : 0 < s.den)
    (paid : Paid (p.rate s.den c k) (p.debit k) (p.credit s.den c k) (p.score c k))
    (cap : p.credit s.den c k ≤ f*(D^3*S*B*s.den) + p.debit k) :
    (c.budget:ℝ)/D * (((field p.budget 64 k : ℕ):ℝ)/D) * Real.exp ((p.score c k:ℝ)/D) ≤
      (f:ℝ)/D := by
  have e : p.rate s.den c k = c.budget*field p.budget 64 k*D*S*B*s.den := by
    rw [Page.rate]
    ring
  rw [e] at paid
  unfold Paid at paid
  push_cast at paid
  have raw : (p.credit s.den c k:ℝ) ≤ (f:ℝ)*((D:ℝ)^3*S*B*s.den) + p.debit k := by
    exact_mod_cast cap
  exact cap_step D_pos (mul_pos (mul_pos (mul_pos (pow_pos D_pos 2) S_pos) B_pos)
    (Nat.cast_pos.mpr hd)) paid raw

/-- Each pair with `j ≤ i` costs at most its quote, from two finite checks on one list of shards and the two
checks of the bank. -/
theorem guarded_real {Cs Fs : ℕ} {w : Wide} {l : Ladder} (bank : w.check l = true)
    (short : (Cost.shortBank Cs Fs).check w = true) {K : List Pack}
    (ok : packsOk Cs Fs K = true) {ps : List (List ℕ × Mark)} {f : ℕ → ℕ → ℕ} {ls : List Line}
    (cover : coverOk ps f (K.map Pack.shard) ls = true) {i j : Fin ps.length} (le : j ≤ i) :
    ((ps.get i).2.budget:ℝ)/D * (((ps.get j).2.budget:ℝ)/D) *
      Real.exp ((dot (ps.get i).2 (ps.get j).2:ℝ)/D) ≤ (f i.val j.val:ℝ)/D := by
  obtain ⟨s,hs,c,hc,p,hp,k,hk,bi,bj,z,cap⟩ := covers_of_lines cover i j le
  obtain ⟨den,m,hm⟩ := packs_paid bank short ok s hs
  have lane := capped_real den (((hm.2 c hc).2 p hp).2 k hk) cap
  rw [bi,bj,z] at lane
  exact lane

end
end Domino.Shard.Cut.Cover
