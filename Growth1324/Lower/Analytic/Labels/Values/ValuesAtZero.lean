module

public import Growth1324.Lower.Analytic.Labels.Slices.ExactLabels

/-! # Promoted rows from the zeros of the two site divisors

`Turn.end_cancel` gives a promoted anchor at a zero of its site divisor, without a division by it.
* At a zero of `siteDiv none` the smaller promoted labels are quotients of the form zero by zero. Taylor
  cells resolve them, and one order is lost for each step.
* At a zero of `siteDiv (some 0)`, which serves every depth, the smaller labels are ordinary quotients by
  `siteDiv none`, so cells of values are enough.
The zeros are found by a sign change between two integer markers. Integers enter only through Booleans. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The block as a germ -/

theorem solve_ev (b : Anchors ℝ) (y : ℝ) (k : Option ℕ) {S : Vec (ℝ → ℝ)} {B : Six}
    (e : ev S y = vec B) (x : ℝ → ℝ) :
    ev ((blockOf (siteF b) k).solve (siteF b).K S x) y =
      vec ((siteBlock k τ y).solve B (x y)) := by
  have h : ev ((blockOf (siteF b) k).solve (siteF b).K S x) y =
      (Promoted.blockVec (siteBlock k τ y)).solve coefR (ev S y) (x y) := by
    cases k <;> rfl
  rw [h,e]
  rfl

theorem div_ev (b : Anchors ℝ) (k : Option ℕ) :
    (blockOf (siteF b) k).divisor (siteF b).K (siteF b).red = siteDiv k τ := by
  funext y
  cases k <;> rfl

theorem siteDiv_analytic {s : ℝ} (hs : s ∈ Ioo 0 actual.marker) (k : Option ℕ) :
    AnalyticAt ℝ (siteDiv k τ) s :=
  (redDiv_analytic τ hs.1).sub (analytic_J
    ((actual.cert.turn.end_block actual.cert.off hs k).solve (pivots_below hs k) zeroSix 1) τ)

/-- Smaller promoted labels, as a premise and as a conclusion. -/
def parentF (u : Forest) : Vec (ℝ → ℝ) := lift fun y ↦ stateK none true u y τ

/-- Near the marker the red divisor stays nonzero. -/
theorem near_red {s : ℝ} (hs : s ∈ Ioo 0 actual.marker) (nz : redDiv τ s ≠ 0) :
    ∀ᶠ y in 𝓝 s, y ∈ Ioo 0 actual.marker ∧ redDiv τ y ≠ 0 := by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2,
    (redDiv_analytic τ hs.1).continuousAt.eventually_ne nz] with y a b
  exact ⟨a,b⟩

section Step
variable {β : Type} [Ops β]

/-- Three pivots of a block. The determinant is not tested. -/
def pivotTest (test : β → Bool) (z : Site β) (k : Option ℕ) : Bool :=
  test ((blockOf z k).den z.K (blockOf z k).R.empty) && (test ((blockOf z k).valDen z.K) &&
    test ((blockOf z k).den z.K (blockOf z k).R.val))

/-- `J` of the solution with value zero. At a zero of the divisor this is `cs * anchor`. -/
def topOf (z : Site β) (k : Option ℕ) (S : Vec β) : β := z.red.J ((blockOf z k).solve z.K S 0)

/-- The promoted parent from its source `S` and its value `x`. -/
def parentOf (z : Site β) (a c : Forest) (S : Vec β) (x : β) : Vec β :=
  upOf z.K z.t ((blockOf z none).solve z.K S x)
    (((((blockOf z none).solve z.K S x).restore z.K.y z.t x).cat (lastOf z.K z.plain z.shapes)).plus
      (known z none a c))

variable {con : Num → β} {var : β} {test : β → Bool} {rel : β → (ℝ → ℝ) → Prop} {safe : β → Prop}
  {s : ℝ} (G : Germ s con var test rel safe) (hs : s ∈ Ioo 0 actual.marker)
  {N : Finset Forest} {z : Site β} {B : Anchors ℝ} (h : SiteRel (rel := rel) N z (siteF B))
  (hB : Exact B) (red : safe z.red.div) (nz : redDiv τ s ≠ 0)
include G h

theorem div_rel {k : Option ℕ} (g : pivotTest test z k = true) :
    rel ((blockOf z k).divisor z.K z.red) (siteDiv k τ) := by
  simp only [pivotTest,Bool.and_eq_true] at g
  rw [← div_ev B k]
  exact Promoted.divisorRel G.sound h.K (G.sound.blockRel h k) h.red (G.test g.1) (G.test g.2.1)
    (G.test g.2.2)

theorem solve_rel {k : Option ℕ} (g : pivotTest test z k = true) {S : Vec β} {R : ℝ → Six}
    (hS : VecRel rel S (lift R)) {x : β} {X : ℝ → ℝ} (hx : rel x X) :
    VecRel rel ((blockOf z k).solve z.K S x)
      (lift fun y ↦ (siteBlock k τ y).solve (R y) (X y)) := by
  simp only [pivotTest,Bool.and_eq_true] at g
  refine G.move (Promoted.solveRel G.sound h.K (G.sound.blockRel h k) (G.test g.1) (G.test g.2.1)
    (G.test g.2.2) hS hx) (.of_forall fun y ↦ ?_)
  exact solve_ev B y k rfl X

theorem top_rel {k : Option ℕ} (g : pivotTest test z k = true) {S : Vec β} {R : ℝ → Six}
    (hS : VecRel rel S (lift R)) :
    rel (topOf z k S) (fun y ↦ chosen.J y τ ((siteBlock k τ y).solve (R y) 0)) :=
  G.sound.jRel h.red (solve_rel G h g hS G.sound.zero)

include hs hB red nz

theorem source_rel {k : Option ℕ} (n : Near k) {a c : Forest} (hu : .node c a ∈ N)
    {p : Forest → Vec β} (hp : ∀ q ∈ others k (.node c a), VecRel rel (p q.1) (parentF q.1)) :
    VecRel rel (source z k a c p) (lift fun y ↦ sourceVector k a c y τ) := by
  have H := G.sound
  have e : VecRel rel (source z k a c p) (source (siteF B) k a c parentF) := by
    refine H.vplus (H.vplus (H.exactRel h red _ hu k n).W (H.vscale h.t (H.vsum _ fun q hq ↦ ?_)))
      (H.vcat (H.feedbackRel h k) (H.vscale h.t (H.knownRel h red n hu)))
    exact H.vcat (H.exactRel h red q.2 (h.needs.parts _ hu q (Sound.others_mem hq)).2 k n).A
      (hp q hq)
  refine G.move e ?_
  filter_upwards [near_red hs nz] with y hy
  exact (source_ev B y k a c parentF).trans (source_real hB hy.1 hy.2 n a c)

/-- The parent of a promoted label, once its value coordinate is known. -/
theorem parent_rel (g : pivotTest test z none = true) {a c : Forest} (hu : .node c a ∈ N)
    {S : Vec β} (hS : VecRel rel S (lift fun y ↦ sourceVector none a c y τ)) {x : β}
    (hx : rel x (fun y ↦ (stateA none true (.node c a) y τ).val)) :
    VecRel rel (parentOf z a c S x) (parentF (.node c a)) := by
  have H := G.sound
  have t := actual.cert.turn
  have o := actual.cert.off
  have W := solve_rel G h g hS hx
  have e := H.upRel h.K h.t W (H.vplus (H.vcat (H.vrestore h.K.y h.t hx W)
    (H.lastRel h.K h.plain h.shapes)) (H.knownRel h red (k := none) trivial hu))
  refine G.move e ?_
  filter_upwards [near_red hs nz] with y hy
  have r := t.end_red o hy.1 none true (.node c a)
  have w : stateW none true (.node c a) y (size8 actual.curve actual.marker) =
      (siteBlock none τ y).solve (sourceVector none a c y τ) (stateA none true (.node c a) y τ).val :=
    (siteBlock none τ y).recover (pivots_below hy.1 none) r (t.end_transfer o hy.1 none a c)
  have k : ev (known (siteF B) none a c) y = vec (knownVector none a c y τ) :=
    (known_ev B y none a c).trans (known_real hB hy.1 hy.2 (show Near none from trivial) a c)
  have p := congrArg vec (t.end_promoted_parent o hy.1 none a c)
  rw [r.restore_eq,w] at p
  refine Eq.trans ?_ p.symm
  exact congrArg (fun q : Vec ℝ ↦ upOf coefR τ (vec ((siteBlock none τ y).solve
    (sourceVector none a c y τ) (stateA none true (.node c a) y τ).val))
      ((((vec ((siteBlock none τ y).solve (sourceVector none a c y τ)
        (stateA none true (.node c a) y τ).val)).restore chosen.y τ
          (stateA none true (.node c a) y τ).val).cat (lastOf coefR (localR chosen) (shapesR y τ))).plus
            q)) k
end Step

/-! ## 2. Undepthed promoted rows at a zero of `siteDiv none` -/

section Zero
variable {n : ℕ}

/-- `cs * anchor` over `cs` at the marker. -/
def markOf (z : Site (Ser n Num)) (k : Option ℕ) (S : Vec (Ser n Num)) : Num :=
  (topOf z k S).co 0/z.red.cs.co 0

/-- Promoted parents. The quotient uses cancellation at a simple zero of the denominator. -/
def promZ (z : Site (Ser n Num)) : ℕ → Forest → Vec (Ser n Num)
  | 0, _ => Vec.zero
  | _+1, .nil => Vec.zero
  | f+1, .node c a =>
    let S := source z none a c (promZ z f)
    parentOf z a c S (zeroDiv (topOf z none S-z.red.cs*Det.con (markOf z none S))
      ((blockOf z none).divisor z.K z.red))

/-- THE CELL of `(none, true, u)`. -/
def zeroCell (z : Site (Ser n Num)) : Forest → Num
  | .nil => 0
  | .node c a => markOf z none (source z none a c (promZ z (nodes (.node c a))))

/-- The tests at a marker, for any label set. -/
def zeroTest (z : Site (Ser n Num)) : Bool :=
  pivotTest serTest z none && (safeB (z.red.div.co 0) && (safeB (z.red.cs.co 0) &&
    safeB (((blockOf z none).divisor z.K z.red).co 1)))

theorem nil_parent {β : Type} [Ops β] {con : Num → β} {var : β} {test : β → Bool}
    {rel : β → (ℝ → ℝ) → Prop} {safe : β → Prop} {s : ℝ} (G : Germ s con var test rel safe) :
    VecRel rel (Vec.zero : Vec β) (parentF .nil) := by
  refine G.move G.sound.vzero (.of_forall fun y ↦ ?_)
  rw [empty_promoted]
  rfl

/-- The anchor of a promoted label at a zero of its divisor. -/
theorem mark_sound' {k : Option ℕ} {s : ℝ} {a : Num} (ha : Holds a s) (hs : s ∈ Ioo 0 actual.marker)
    (zero : siteDiv k τ s = 0) {m : ℕ} (pos : 0 < m) (le : m ≤ n) {N : Finset Forest}
    {z : Site (Ser n Num)} {B : Anchors ℝ} (h : SiteRel (rel := Taylor (n := n) m s) N z (siteF B))
    (g : pivotTest serTest z k = true) (gc : safeB (z.red.cs.co 0) = true) {f c : Forest}
    {S : Vec (Ser n Num)}
    (hS : VecRel (Taylor m s) S (lift fun y ↦ sourceVector k f c y τ)) :
    Holds (markOf z k S) (anchored k true (.node c f) τ) := by
  rw [show anchored k true (.node c f) τ = _ from
    actual.cert.turn.end_cancel actual.cert.off hs k f c (pivots_below hs k) zero]
  exact (cellSound 31).div (safeB_iff.mp gc)
    ((top_rel (serGerm le pos ha) h g hS).head pos) (h.red.cs.head pos)

variable {s : ℝ} {a : Num} (ha : Holds a s) (hs : s ∈ Ioo 0 actual.marker)
  (zero : siteDiv none τ s = 0) {L : ℕ} {z : Site (Ser n Num)} {B : Anchors ℝ} (hB : Exact B)
  (h : ∀ m, 0 < m → m ≤ n → SiteRel (rel := Taylor (n := n) m s) (level L) z (siteF B))
  (ok : zeroTest z = true)
include ha hs zero hB h ok

theorem promZ_rel (f : ℕ) : ∀ u, nodes u ≤ f → nodes u ≤ L → ∀ m, 0 < m → m+nodes u ≤ n →
    VecRel (Taylor m s) (promZ z f u) (parentF u) := by
  have ok' := ok
  simp only [zeroTest,Bool.and_eq_true] at ok
  obtain ⟨gp,gr,gc,gd⟩ := ok
  induction f with
  | zero =>
    intro u hu _ m pos le
    cases u with
    | nil => exact nil_parent (serGerm (show m ≤ n by omega) pos ha)
    | node c b => simp [nodes] at hu
  | succ f ih =>
    intro u hu hL m pos le
    cases u with
    | nil => exact nil_parent (serGerm (show m ≤ n by omega) pos ha)
    | node c b =>
      have hn : nodes (.node c b) = nodes c+nodes b+1 := rfl
      have le₁ : m+1 ≤ n := by omega
      have G₁ := serGerm (n := n) le₁ (Nat.succ_pos m) ha
      have G := serGerm (n := n) (Nat.le_of_succ_le le₁) pos ha
      have h₁ := h (m+1) (Nat.succ_pos m) le₁
      have h₀ := h m pos (Nat.le_of_succ_le le₁)
      have nz : redDiv τ s ≠ 0 := Promoted.guard_ne (safeB_iff.mp gr) (h₀.red.div.head pos)
      have mem : Forest.node c b ∈ level L := mem_level.mpr hL
      have S : VecRel (Taylor (m+1) s) (source z none b c (promZ z f))
          (lift fun y ↦ sourceVector none b c y τ) := by
        refine source_rel G₁ hs h₁ hB (safeB_iff.mp gr) nz (k := none) trivial mem fun q hq ↦ ?_
        have l : nodes q.1 < nodes (.node c b) := by
          refine other_smaller (r := q.2) ?_
          rw [(Promoted.cutsList none (.node c b)).1]
          exact List.mem_toFinset.mpr hq
        exact ih q.1 (by omega) (by omega) (m+1) (Nat.succ_pos m) (by omega)
      have J := top_rel G₁ h₁ gp S
      have b' := mark_sound' ha hs zero (Nat.succ_pos m) le₁ h₁ gp gc S
      have D := div_rel G₁ h₁ gp
      have x : Taylor m s (zeroDiv (topOf z none (source z none b c (promZ z f))-
          z.red.cs*Det.con (markOf z none (source z none b c (promZ z f))))
            ((blockOf z none).divisor z.K z.red))
          (fun y ↦ (stateA none true (.node c b) y τ).val) := by
        refine zeroDiv_sound (Nat.le_of_succ_le le₁)
          (G₁.sound.sub J (G₁.sound.mul h₁.red.cs (con_sound b'))) D zero
          (actual.cert.turn.end_six actual.cert.off hs le_rfl
            (label_bound none true (.node c b))).val ?_ (safeB_iff.mp gd)
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
        exact (siteBlock none τ y).residual (pivots_below hy none)
          (actual.cert.turn.end_red actual.cert.off hy none true (.node c b))
          (actual.cert.turn.end_transfer actual.cert.off hy none b c)
      have S₀ : VecRel (Taylor m s) (source z none b c (promZ z f))
          (lift fun y ↦ sourceVector none b c y τ) := VecRel.weaken S (Nat.le_succ m)
      exact parent_rel G hs h₀ hB (safeB_iff.mp gr) nz gp mem S₀ x

theorem zero_sound (u : Forest) (hL : nodes u ≤ L) (hn : nodes u ≤ n) (pos : 0 < n) :
    Holds (zeroCell z u) (anchored none true u τ) := by
  cases u with
  | nil =>
    rw [anchor_blank]
    exact (cellSound 31).zero
  | node c b =>
    have P := promZ_rel ha hs zero hB h ok (nodes (.node c b))
    have ok' := ok
    simp only [zeroTest,Bool.and_eq_true] at ok
    obtain ⟨gp,gr,gc,_⟩ := ok
    have h₁ := h 1 one_pos pos
    have nz : redDiv τ s ≠ 0 := Promoted.guard_ne (safeB_iff.mp gr) (h₁.red.div.head one_pos)
    refine mark_sound' ha hs zero one_pos pos h₁ gp gc ?_
    refine source_rel (serGerm pos one_pos ha) hs h₁ hB (safeB_iff.mp gr) nz (k := none) trivial
      (mem_level.mpr hL) fun q hq ↦ ?_
    have l : nodes q.1 < nodes (.node c b) := by
      refine other_smaller (r := q.2) ?_
      rw [(Promoted.cutsList none (.node c b)).1]
      exact List.mem_toFinset.mpr hq
    exact P q.1 l.le (by omega) 1 one_pos (by omega)
end Zero

/-! ## 3. Depthed promoted rows at a zero of `siteDiv (some 0)` -/

section Deep

/-- Promoted parents by ordinary division, at a marker where `siteDiv none` is not zero. -/
def promY (z : Site (Ser 1 Num)) : ℕ → Forest → Vec (Ser 1 Num)
  | 0, _ => Vec.zero
  | _+1, .nil => Vec.zero
  | f+1, .node c a =>
    let S := source z none a c (promY z f)
    parentOf z a c S ((topOf z none S-z.red.cs*z.anchor none true (.node c a))/
      (blockOf z none).divisor z.K z.red)

/-- THE CELL of `(some d, true, u)`. -/
def deepCell (z : Site (Ser 1 Num)) (d : ℕ) : Forest → Num
  | .nil => 0
  | .node c a => markOf z (some d) (source z (some d) a c (promY z (nodes (.node c a))))

def deepTest (z : Site (Ser 1 Num)) : Bool :=
  pivotTest serTest z none && (pivotTest serTest z (some 0) && (safeB (z.red.div.co 0) &&
    (safeB (z.red.cs.co 0) && serTest ((blockOf z none).divisor z.K z.red))))

variable {s : ℝ} {a : Num} (ha : Holds a s) (hs : s ∈ Ioo 0 actual.marker)
  (zero : siteDiv (some 0) τ s = 0) {L : ℕ} {z : Site (Ser 1 Num)} {B : Anchors ℝ} (hB : Exact B)
  (hU : ∀ u, B none true u = anchored none true u τ)
  (h : SiteRel (rel := Taylor (n := 1) 1 s) (level L) z (siteF B)) (ok : deepTest z = true)
include ha hs hB hU h ok

theorem promY_rel (f : ℕ) : ∀ u, nodes u ≤ f → nodes u ≤ L →
    VecRel (Taylor 1 s) (promY z f u) (parentF u) := by
  simp only [deepTest,Bool.and_eq_true] at ok
  obtain ⟨gp,_,gr,gc,gd⟩ := ok
  have G := serGerm (n := 1) le_rfl one_pos ha
  have nz : redDiv τ s ≠ 0 := Promoted.guard_ne (safeB_iff.mp gr) (h.red.div.head one_pos)
  have D := div_rel G h gp
  have nd : siteDiv none τ s ≠ 0 := Promoted.guard_ne (safeB_iff.mp gd) (D.head one_pos)
  induction f with
  | zero =>
    intro u hu _
    cases u with
    | nil => exact nil_parent G
    | node c b => simp [nodes] at hu
  | succ f ih =>
    intro u hu hL
    cases u with
    | nil => exact nil_parent G
    | node c b =>
      have mem : Forest.node c b ∈ level L := mem_level.mpr hL
      have S : VecRel (Taylor 1 s) (source z none b c (promY z f))
          (lift fun y ↦ sourceVector none b c y τ) := by
        refine source_rel G hs h hB (safeB_iff.mp gr) nz (k := none) trivial mem fun q hq ↦ ?_
        have l : nodes q.1 < nodes (.node c b) := by
          refine other_smaller (r := q.2) ?_
          rw [(Promoted.cutsList none (.node c b)).1]
          exact List.mem_toFinset.mpr hq
        exact ih q.1 (by omega) (by omega)
      have J := top_rel G h gp S
      have A : Taylor 1 s (z.anchor none true (.node c b))
          (fun _ ↦ anchored none true (.node c b) τ) := by
        have q := h.anchor none trivial true _ mem
        have e : (siteF B).anchor none true (.node c b) =
            fun _ ↦ anchored none true (.node c b) τ := funext fun _ ↦ hU _
        exact e ▸ q
      have x : Taylor 1 s ((topOf z none (source z none b c (promY z f))-
          z.red.cs*z.anchor none true (.node c b))/(blockOf z none).divisor z.K z.red)
          (fun y ↦ (stateA none true (.node c b) y τ).val) := by
        refine G.congr (G.sound.div (safeB_iff.mp gd) (G.sound.sub J
          (G.sound.mul h.red.cs A)) D) ?_
        filter_upwards [Ioo_mem_nhds hs.1 hs.2,
          (siteDiv_analytic hs none).continuousAt.eventually_ne nd] with y hy ny
        exact (SliceReal.valueAt actual.cert.turn actual.cert.off hy none b c
          (pivots_below hy none) ny).symm
      exact parent_rel G hs h hB (safeB_iff.mp gr) nz gp mem S x

include zero in
/-- The same zero serves all five depths `d < 5`, since the block is independent of `d`. -/
theorem deep_sound {d : ℕ} (hd : d < 5) (u : Forest) (hL : nodes u ≤ L) :
    Holds (deepCell z d u) (anchored (some d) true u τ) := by
  cases u with
  | nil =>
    rw [anchor_blank]
    exact (cellSound 31).zero
  | node c b =>
    have P := promY_rel ha hs hB hU h ok (nodes (.node c b))
    simp only [deepTest,Bool.and_eq_true] at ok
    obtain ⟨_,gs,gr,gc,_⟩ := ok
    have nz : redDiv τ s ≠ 0 := Promoted.guard_ne (safeB_iff.mp gr) (h.red.div.head one_pos)
    have z' : siteDiv (some d) τ s = 0 := zero
    refine mark_sound' ha hs z' one_pos le_rfl h (k := some d) gs gc ?_
    refine source_rel (serGerm le_rfl one_pos ha) hs h hB (safeB_iff.mp gr) nz (k := some d) hd
      (mem_level.mpr hL) fun q hq ↦ ?_
    have l : nodes q.1 ≤ nodes (.node c b) := by
      have e := (split_iff _ q.1 q.2).mp hq
      rw [← e,nodes_join]
      omega
    exact P q.1 l (l.trans hL)
end Deep

/-! ## 4. A zero between two integer markers -/

/-- A value bracket at an integer marker or in a marker cell. -/
abbrev Pairs := ℤ × ℤ
def hull (y : Pairs) : Num := ⟨⟨y.1,y.2,true⟩⟩

/-- The site of a marker cell at order zero. Its anchors are never read here. -/
def flatSite (a : Num) (y : Pairs) : Site (Ser 1 Num) :=
  (frameOf (β := Ser 1 Num) Det.con (Det.var a)).site Det.con (Det.con (hull y)) fun _ _ _ ↦ 0

def frameOk {n : ℕ} (a : Num) (v : Ser n Num) : Bool :=
  frameTest Det.con (Det.var (n := n) a) serTest &&
    (frameOf (β := Ser n Num) Det.con (Det.var a)).solves serTest v

/-- Divisor cell at a marker cell. `signTest` checks the guards separately. -/
def signCell (k : Option ℕ) (a : Num) (y : Pairs) : Num :=
  ((blockOf (flatSite a y) k).divisor (flatSite a y).K (flatSite a y).red).co 0
def signTest (k : Option ℕ) (a : Num) (y : Pairs) : Bool :=
  valueCheck a baseLow y.1 y.2 && (frameOk (n := 1) a (Det.con (hull y)) &&
    pivotTest serTest (flatSite a y) k)

theorem sign_sound {k : Option ℕ} {a : Num} {y : Pairs} {s : ℝ} (ha : Holds a s)
    (hs : s ∈ Ioo 0 actual.marker) (ok : signTest k a y = true) :
    Holds (signCell k a y) (siteDiv k τ s) := by
  simp only [signTest,frameOk,Bool.and_eq_true] at ok
  obtain ⟨vc,⟨ft,sv⟩,pt⟩ := ok
  have V := value_at ha hs (known_low hs) vc
  have G := serGerm (n := 1) le_rfl one_pos ha
  have v : Taylor 1 s (Det.con (hull y) : Ser 1 Num) (markerValue τ) := jet_sound ha hs V 0 rfl
  have h := site_rel G (frame_rel G hs ft) v sv hs (level_needs 0) (b := fun _ _ _ ↦ 0)
    (B := fun _ _ _ ↦ 0) fun _ _ _ _ _ ↦ (cellSound 31).zero
  exact (div_rel G h pt).head one_pos

/-- Two markers with opposite signs, and value brackets at both and on the cell between them. -/
structure Crossing where
  lo : ℤ
  hi : ℤ
  left : Pairs
  right : Pairs
  mid : Pairs

def Crossing.cell (Z : Crossing) : Num := ⟨⟨Z.lo,Z.hi,true⟩⟩

def Crossing.check (k : Option ℕ) (Z : Crossing) : Bool :=
  decide (0 < Z.lo ∧ Z.lo < Z.hi ∧ 1000*Z.hi ≤ 487*S31) && (signTest k (pt Z.lo) Z.left &&
    (signTest k (pt Z.hi) Z.right && (decide ((signCell k (pt Z.lo) Z.left).cell.hi < 0) &&
      (decide (0 < (signCell k (pt Z.hi) Z.right).cell.lo) &&
        valueCheck Z.cell baseLow Z.mid.1 Z.mid.2))))

/-- THE ZERO, by the intermediate value theorem. No uniqueness is claimed. -/
theorem Crossing.sound {k : Option ℕ} {Z : Crossing} (ok : Z.check k = true) :
    ∃ s ∈ Ioo 0 actual.marker, Holds Z.cell s ∧ siteDiv k τ s = 0 ∧
      Holds (hull Z.mid) (markerValue τ s) := by
  simp only [Crossing.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨pos,lt,top⟩,tl,tr,sl,sr,vc⟩ := ok
  have P : (0:ℝ) < ((S31 : ℤ):ℝ) := Compact.Cell.pos 31
  have p : 0 < at31 Z.lo := div_pos (Int.cast_pos.mpr pos) P
  have l : at31 Z.lo < at31 Z.hi := div_lt_div_of_pos_right (Int.cast_lt.mpr lt) P
  have u : at31 Z.hi ≤ 487/1000 := by
    have i : (1000:ℝ)*Z.hi ≤ 487*((S31 : ℤ):ℝ) := by exact_mod_cast top
    refine (div_le_iff₀ P).mpr ?_
    linarith only [i]
  have sub (s : ℝ) (hs : s ∈ Icc (at31 Z.lo) (at31 Z.hi)) : s ∈ Ioo 0 actual.marker :=
    ⟨p.trans_le hs.1,(hs.2.trans u).trans_lt Bind.slices_inside.2.2.2⟩
  have low := Promoted.guard_neg (sign_sound (pt_sound Z.lo) (sub _ ⟨le_rfl,l.le⟩) tl) sl
  have high := Promoted.guard_pos (sign_sound (pt_sound Z.hi) (sub _ ⟨l.le,le_rfl⟩) tr) sr
  have ct : ContinuousOn (siteDiv k τ) (Icc (at31 Z.lo) (at31 Z.hi)) := fun s hs ↦
    (siteDiv_analytic (sub s hs) k).continuousAt.continuousWithinAt
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc l.le ct ⟨low.le,high.le⟩
  have c : Holds Z.cell s := ⟨rfl,(div_le_iff₀ P).mp hs.1,(le_div_iff₀ P).mp hs.2⟩
  exact ⟨s,sub s hs,c,e,value_at c (sub s hs) (known_low (sub s hs)) vc⟩

/-! ## 5. All rows -/

/-- The proof data: a value bracket at the red root, and the two zeros. Thirteen pairs of integers at
most. `Data.check` is the only way in which they count. -/
structure Data where
  root : Pairs
  flat : Crossing
  deep : Crossing

variable (j : ℕ) (D : Data)

def rootJet : Ser (j+1) Num := jet rootC (hull D.root) j
def flatJet : Ser (j+1) Num := jet D.flat.cell (hull D.flat.mid) j

/-- Cells of the unpromoted rows. The promoted rows of this table are zero on both sides. -/
def exactRows : Anchors Num := fun k c u ↦ if c = true then 0 else rootCell (j+1) (rootJet j D) k u
def exactReal : Anchors ℝ := fun k c u ↦ if c = true then 0 else anchored k c u τ

def flatZero : Site (Ser (j+1) Num) :=
  (frameOf (β := Ser (j+1) Num) Det.con (Det.var D.flat.cell)).site Det.con (flatJet j D)
    (exactRows j D)

/-- The undepthed promoted rows are added. The depthed promoted rows stay zero on both sides. -/
def nearRows : Anchors Num := fun k c u ↦
  if c = true then (if k = none then zeroCell (flatZero j D) u else 0)
  else rootCell (j+1) (rootJet j D) k u
def nearReal : Anchors ℝ := fun k c u ↦
  if c = true then (if k = none then anchored k c u τ else 0) else anchored k c u τ

def deepZero : Site (Ser 1 Num) :=
  (frameOf (β := Ser 1 Num) Det.con (Det.var D.deep.cell)).site Det.con (Det.con (hull D.deep.mid))
    (nearRows j D)

/-- One Boolean for all integers and all guards. No label occurs in it. -/
def Data.check : Bool :=
  valueCheck rootC baseLow D.root.1 D.root.2 && (jetTest rootC (hull D.root) j &&
    (rootTest (j+1) (rootJet j D) && (D.flat.check none &&
      (jetTest D.flat.cell (hull D.flat.mid) j && (frameOk D.flat.cell (flatJet j D) &&
        (zeroTest (flatZero j D) && (D.deep.check (some 0) &&
          (frameOk (n := 1) D.deep.cell (Det.con (hull D.deep.mid)) && deepTest (deepZero j D)))))))))

/-- THE CELL OF EVERY NEAR ROW. -/
def cellOf (k : Option ℕ) (c : Bool) (u : Forest) : Num :=
  match k, c with
  | k, false => rootCell (j+1) (rootJet j D) k u
  | none, true => zeroCell (flatZero j D) u
  | some d, true => deepCell (deepZero j D) d u

variable {j : ℕ} {D : Data}

/-- ALL ROWS. Every near anchor of a label with at most `j` vertices. -/
theorem cell_sound (ok : D.check j = true) {k : Option ℕ} (n : Near k) (c : Bool) (u : Forest)
    (hu : nodes u ≤ j) : Holds (cellOf j D k c u) (anchored k c u τ) := by
  simp only [Data.check,Bool.and_eq_true] at ok
  obtain ⟨vr,jr,rt,zf,jf,ff,tf,zd,fd,td⟩ := ok
  have VR := value_at rootC_sound redAt_mem (known_low redAt_mem) vr
  have JR : Taylor (j+1) redAt (rootJet j D) (markerValue τ) :=
    jet_sound rootC_sound redAt_mem VR j jr
  have E (k : Option ℕ) (u : Forest) (hu : nodes u ≤ j) :
      Holds (rootCell (j+1) (rootJet j D) k u) (anchored k false u τ) :=
    root_sound JR rt k u (Nat.lt_succ_of_le hu)
  obtain ⟨s,hs,cs,zs,ms⟩ := D.flat.sound zf
  have JF : Taylor (j+1) s (flatJet j D) (markerValue τ) := jet_sound cs hs ms j jf
  simp only [frameOk,Bool.and_eq_true] at ff fd
  have bF : Exact exactReal := fun k u ↦ by simp [exactReal]
  have F (m : ℕ) (pos : 0 < m) (le : m ≤ j+1) :
      SiteRel (rel := Taylor (n := j+1) m s) (level j) (flatZero j D) (siteF exactReal) := by
    have G := serGerm (n := j+1) le pos cs
    refine site_rel G (frame_rel G hs ff.1) (JF.weaken le) ff.2 hs (level_needs j) ?_
    intro k _ c u hu
    cases c with
    | false => exact E k u (mem_level.mp hu)
    | true => exact (cellSound 31).zero
  have U (u : Forest) (hu : nodes u ≤ j) :
      Holds (zeroCell (flatZero j D) u) (anchored none true u τ) :=
    zero_sound cs hs zs bF F tf u hu (hu.trans (Nat.le_succ j)) (Nat.succ_pos j)
  match k, c with
  | none, false => exact E none u hu
  | some d, false => exact E (some d) u hu
  | none, true => exact U u hu
  | some d, true =>
    obtain ⟨r,hr,cr,zr,mr⟩ := D.deep.sound zd
    have G := serGerm (n := 1) le_rfl one_pos cr
    have v : Taylor 1 r (Det.con (hull D.deep.mid) : Ser 1 Num) (markerValue τ) :=
      jet_sound cr hr mr 0 rfl
    have bN : Exact nearReal := fun k u ↦ by simp [nearReal]
    have bU (u : Forest) : nearReal none true u = anchored none true u τ := by simp [nearReal]
    have S : SiteRel (rel := Taylor (n := 1) 1 r) (level j) (deepZero j D) (siteF nearReal) := by
      refine site_rel G (frame_rel G hr fd.1) v fd.2 hr (level_needs j) ?_
      intro k _ c u hu
      match k, c with
      | none, false => exact E none u (mem_level.mp hu)
      | some d, false => exact E (some d) u (mem_level.mp hu)
      | none, true => exact U u (mem_level.mp hu)
      | some d, true => exact (cellSound 31).zero
    exact deep_sound cr hr zr bN bU S td n u hu

end
end Domino.Motif.Eight.Arith.Det
