module

public import Growth1324.Lower.Analytic.Labels.Values.ValueSeries

/-! # The site of a marker as a germ, and its exact rows at the red root

`siteF` is the slice site as a function of the marker. At every marker it is `sliceSite` with
the actual vectors, except for the anchor slot, which is a parameter. The generic lemmas then give
Taylor cells for all of its states. Section 4 evaluates every unpromoted row, at every depth, at the red
root. For `nodes u < n` the anchor enclosure uses both a Taylor enclosure of the value and a passing `rootTest`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Functions of the marker, read at one marker -/

abbrev Anchors (α : Type) := Option ℕ → Bool → Forest → α

def ev (V : Vec (ℝ → ℝ)) (y : ℝ) : Vec ℝ := ⟨V.empty y,V.single y,V.val y,V.l y,V.tree y,V.ll y⟩
def evT (p : Trip (ℝ → ℝ)) (y : ℝ) : Trip ℝ := ⟨ev p.A y,ev p.W y,ev p.K y⟩

def siteF (b : Anchors ℝ) : Site (ℝ → ℝ) where
  K := coefF
  s := fun y ↦ y
  t := fun _ ↦ τ
  red := redF
  shapes := shapesF
  fullA := lift fullAt
  fullQ := lift blueAt
  anchor k c u := fun _ ↦ b k c u
  lastTest c u := localF (localR (lastPrices (uEvent c u)))
  gateTest d := localF (localR (lastPrices (gate d)))
  wholeTest k c u := localF (localR (wholePrices (labelObs k c u)))
  plain := localF (localR chosen)

/-- The slice site with another anchor slot. -/
def siteP (b : Anchors ℝ) (y : ℝ) : Site ℝ := {Promoted.blueSite y (fullAt y) with anchor := b}

theorem states_ev (b : Anchors ℝ) (y : ℝ) (u : Forest) :
    ∀ k, evT (states (siteF b) u k) y = states (siteP b y) u k := by
  induction u with
  | nil =>
    intro k
    cases k with
    | none => rfl
    | some d =>
      change evT (depth (siteF b) d) y = depth (siteP b y) d
      induction d with
      | zero => rfl
      | succ d ih =>
        change depthStep (siteP b y) (d+1) (evT (depth (siteF b) d) y).K = _
        rw [ih]
        rfl
  | node c a ic ia =>
    intro k
    change joinStep (siteP b y) k (.node c a)
      (((evT (states (siteF b) a k) y).A.cat (evT (states (siteF b) c none) y).K).scale τ)
      (((evT (states (siteF b) a k) y).A.cat
        (lastOf coefR (localR (lastPrices (uEvent false c))) (shapesR y τ))).plus
          (wholeOf coefR (localR (wholePrices (labelObs k false (.node c a)))) (shapesR y τ))) = _
    rw [ia k,ic none]
    rfl

theorem ev_sum {ι : Type} (L : List ι) (V : ι → Vec (ℝ → ℝ)) (y : ℝ) :
    ev (Vec.sum L V) y = Vec.sum L fun i ↦ ev (V i) y := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change (ev (V i) y).plus (ev (Vec.sum L V) y) = _
    rw [ih]
    rfl

theorem known_ev (b : Anchors ℝ) (y : ℝ) (k : Option ℕ) (a c : Forest) :
    ev (known (siteF b) k a c) y = known (siteP b y) k a c := by
  have A : ev (states (siteF b) a k).A y = (states (siteP b y) a k).A :=
    congrArg Trip.A (states_ev b y a k)
  have S : ev (Vec.sum (splits (.node c a)) fun q ↦ (states (siteF b) q.2 k).A.cat
      (lastOf (siteF b).K ((siteF b).lastTest true q.1) (siteF b).shapes)) y =
      Vec.sum (splits (.node c a)) fun q ↦ (states (siteP b y) q.2 k).A.cat
        (lastOf (siteP b y).K ((siteP b y).lastTest true q.1) (siteP b y).shapes) := by
    rw [ev_sum]
    refine Promoted.sumCongr _ fun q _ ↦ ?_
    exact congrArg (fun v : Trip ℝ ↦ v.A.cat
      (lastOf coefR (localR (lastPrices (uEvent true q.1))) (shapesR y τ))) (states_ev b y q.2 k)
  exact congrArg₂ (fun v w : Vec ℝ ↦
    ((v.cat (lastOf coefR (localR (lastPrices (uEvent false c))) (shapesR y τ))).plus w).plus
      (wholeOf coefR (localR (wholePrices (labelObs k true (.node c a)))) (shapesR y τ))) A S

theorem source_ev (b : Anchors ℝ) (y : ℝ) (k : Option ℕ) (a c : Forest)
    (P : Forest → Vec (ℝ → ℝ)) :
    ev (source (siteF b) k a c P) y = source (siteP b y) k a c fun u ↦ ev (P u) y := by
  have W : ev (states (siteF b) (.node c a) k).W y = (states (siteP b y) (.node c a) k).W :=
    congrArg Trip.W (states_ev b y (.node c a) k)
  have S : ev (Vec.sum (others k (.node c a)) fun q ↦ (states (siteF b) q.2 k).A.cat (P q.1)) y =
      Vec.sum (others k (.node c a)) fun q ↦ (states (siteP b y) q.2 k).A.cat (ev (P q.1) y) := by
    rw [ev_sum]
    refine Promoted.sumCongr _ fun q _ ↦ ?_
    exact congrArg (fun v : Trip ℝ ↦ v.A.cat (ev (P q.1) y)) (states_ev b y q.2 k)
  have F : ev (feedback (siteF b) k) y = feedback (siteP b y) k := by cases k <;> rfl
  have K := known_ev b y k a c
  change (((ev (states (siteF b) (.node c a) k).W y).plus ((ev (Vec.sum (others k (.node c a)) fun q ↦
    (states (siteF b) q.2 k).A.cat (P q.1)) y).scale τ))).plus
      ((ev (feedback (siteF b) k) y).cat ((ev (known (siteF b) k a c) y).scale τ)) = _
  rw [W,S,F,K]
  rfl

/-! ## 2. The anchor slot is read at exact rows only -/

section Swap
variable (Z : Site ℝ) (b : Anchors ℝ) (h : ∀ k u, b k false u = Z.anchor k false u)
include h

theorem states_swap (u : Forest) : ∀ k, states {Z with anchor := b} u k = states Z u k := by
  induction u with
  | nil =>
    intro k
    cases k with
    | none => rfl
    | some d =>
      change depth {Z with anchor := b} d = depth Z d
      induction d with
      | zero => simp only [depth,depthStep,joinStep,h]
      | succ d ih => simp only [depth,depthStep,joinStep,h,ih]
  | node c a ic ia =>
    intro k
    simp only [states,joinStep,h,ic,ia]

theorem known_swap (k : Option ℕ) (a c : Forest) :
    known {Z with anchor := b} k a c = known Z k a c := by
  simp only [known,states_swap Z b h]

theorem source_swap (k : Option ℕ) (a c : Forest) (P : Forest → Vec ℝ) :
    source {Z with anchor := b} k a c P = source Z k a c P := by
  have f : feedback {Z with anchor := b} k = feedback Z k := by cases k <;> rfl
  simp only [source,states_swap Z b h,known_swap Z b h,f]
end Swap

/-- `b` agrees with the true anchors at the exact rows. Its promoted rows are free. -/
def Exact (b : Anchors ℝ) : Prop := ∀ k u, b k false u = anchored k false u τ

section Real
variable {b : Anchors ℝ} (hb : Exact b) {y : ℝ} (hy : y ∈ Ioo 0 actual.marker) (nz : redDiv τ y ≠ 0)
include hb hy nz

theorem states_real (u : Forest) {k : Option ℕ} (n : Near k) :
    states (siteP b y) u k = statesAt y u k :=
  (states_swap (Promoted.blueSite y (fullAt y)) b hb u k).trans
    (exact_states hy nz (base_exact hy nz) u k n)

theorem known_real {k : Option ℕ} (n : Near k) (a c : Forest) :
    known (siteP b y) k a c = vec (knownVector k a c y τ) :=
  (known_swap (Promoted.blueSite y (fullAt y)) b hb k a c).trans
    (Promoted.knownAt (fun u ↦ exact_states hy nz (base_exact hy nz) u k n) a c)

theorem source_real {k : Option ℕ} (n : Near k) (a c : Forest) :
    source (siteP b y) k a c (fun u ↦ vec (stateK none true u y τ)) =
      vec (sourceVector k a c y τ) :=
  (source_swap (Promoted.blueSite y (fullAt y)) b hb k a c _).trans
    (Promoted.sourceAt (fun u ↦ exact_states hy nz (base_exact hy nz) u k n) a c fun _ _ ↦ rfl)
end Real

/-! ## 3. Cells of the site, over any germ arithmetic -/

theorem small_finite (n : ℕ) : {v : Forest | nodes v ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton Forest.nil).subset fun v h ↦ ?_
    cases v with
    | nil => rfl
    | node c a => simp [nodes] at h
  | succ n ih =>
    refine ((Set.finite_singleton Forest.nil).union (ih.image2 Forest.node ih)).subset fun v h ↦ ?_
    cases v with
    | nil => exact .inl rfl
    | node c a =>
      have e : nodes c+nodes a+1 ≤ n+1 := h
      exact .inr ⟨c,show nodes c ≤ n by omega,a,show nodes a ≤ n by omega,rfl⟩

/-- All labels with at most `n` vertices. Used in proofs only. -/
def level (n : ℕ) : Finset Forest := (small_finite n).toFinset

theorem mem_level {n : ℕ} {v : Forest} : v ∈ level n ↔ nodes v ≤ n := by
  simp [level]

theorem level_needs (n : ℕ) : Needs (level n) where
  empty := mem_level.mpr (Nat.zero_le _)
  kids u hu x hx := by
    have h := mem_level.mp hu
    cases u with
    | nil => simp [pairOf] at hx
    | node c a =>
      have e : nodes c+nodes a+1 ≤ n := h
      simp only [pairOf,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact mem_level.mpr (by omega)
      exact mem_level.mpr (by omega)
  parts u hu x hx := by
    have h := mem_level.mp hu
    have e := (split_iff u x.1 x.2).mp hx
    have s : nodes x.1+nodes x.2 = nodes u := by rw [← nodes_join,e]
    exact ⟨mem_level.mpr (by omega),mem_level.mpr (by omega)⟩

section Cells
variable {β : Type} [Ops β] {con : Num → β} {var : β} {test : β → Bool}
  {rel : β → (ℝ → ℝ) → Prop} {safe : β → Prop} {s : ℝ}

/-- The site of a frame, a value and a table of anchor cells. -/
def Frame.site (F : Frame β) (con : Num → β) (v : β) (b : Anchors Num) : Site β where
  K := F.K
  s := F.t
  t := F.t
  red := F.red
  shapes := F.shapes
  fullA := F.fullA v
  fullQ := F.fullQ v
  anchor k c u := con (b k c u)
  lastTest c u := F.put (lastCells (uFour c u))
  gateTest d := F.put (lastCells (gateFour d))
  wholeTest k c u := F.put (wholeCells (labelFour k c u))
  plain := F.put plainC

variable (G : Germ s con var test rel safe) {F : Frame β} (f : FrameRel rel F) {v : β}
  (hv : rel v (markerValue τ)) (g : F.solves test v = true) (hs : s ∈ Ioo 0 actual.marker)
include G f hv g hs

theorem site_rel {N : Finset Forest} (n : Needs N) {b : Anchors Num} {B : Anchors ℝ}
    (hb : ∀ k, Near k → ∀ c, ∀ u ∈ N, Holds (b k c u) (B k c u)) :
    SiteRel (rel := rel) N (F.site con v b) (siteF B) where
  needs := n
  K := f.K
  t := f.t
  red := f.red
  shapes := f.shapes
  fullA := (full_rel G f hv g hs).2
  fullQ := (full_rel G f hv g hs).1
  anchor k n c u hu := G.con (hb k n c u hu)
  lastTest c u _ := f.put (last_sound (u_reads c u))
  gateTest d _ := f.put (last_sound (gate_reads d))
  wholeTest k _ c u _ := f.put (whole_sound (label_reads k c u))
  plain := f.put plain_sound
end Cells

/-- A relation to a function vector moves to a curve of six-vectors that agrees near the marker. -/
theorem Germ.move {β : Type} [Ops β] {con : Num → β} {var : β} {test : β → Bool}
    {rel : β → (ℝ → ℝ) → Prop} {safe : β → Prop} {s : ℝ} (G : Germ s con var test rel safe)
    {a : Vec β} {V : Vec (ℝ → ℝ)} {A : ℝ → Six} (h : VecRel rel a V)
    (e : ∀ᶠ y in 𝓝 s, ev V y = vec (A y)) : VecRel rel a (lift A) :=
  ⟨G.congr h.empty (e.mono fun _ x ↦ congrArg Vec.empty x),
    G.congr h.single (e.mono fun _ x ↦ congrArg Vec.single x),
    G.congr h.val (e.mono fun _ x ↦ congrArg Vec.val x),
    G.congr h.l (e.mono fun _ x ↦ congrArg Vec.l x),
    G.congr h.tree (e.mono fun _ x ↦ congrArg Vec.tree x),
    G.congr h.ll (e.mono fun _ x ↦ congrArg Vec.ll x)⟩

/-! ## 4. Every unpromoted row at the red root -/

section Root
variable {n : ℕ}

/-- `cs * anchor = J W` at the red root. -/
def Frame.first (F : Frame (Ser n Num)) (W : Vec (Ser n Num)) : Num :=
  (F.red.J W).co 0/F.red.cs.co 0

/-- The red completion at the red root, by division at the simple zero. One order is lost. -/
def Frame.fill (F : Frame (Ser n Num)) (W : Vec (Ser n Num)) : Vec (Ser n Num) :=
  W.restore F.K.y F.t (zeroDiv (F.red.J W-F.red.cs*Det.con (F.first W)) F.red.div)

def Frame.join (F : Frame (Ser n Num)) (W A : Vec (Ser n Num)) (l w : Local Num) :
    Trip (Ser n Num) :=
  ⟨F.fill W,W,upOf F.K F.t W ((A.cat (lastOf F.K (F.put l) F.shapes)).plus
    (wholeOf F.K (F.put w) F.shapes))⟩

/-- Depth zero starts from `fullQ`. Depth `d+1` uses the parent at depth `d`, preserving the order. -/
def Frame.deep (F : Frame (Ser n Num)) (v : Ser n Num) : ℕ → Trip (Ser n Num)
  | 0 => F.join (((F.fullA v).cat (F.fullQ v)).scale F.t) (F.fullA v) (lastCells (gateFour 0))
      (wholeCells (labelFour (some 0) false .nil))
  | d+1 => F.join (((F.fullA v).cat (F.deep v d).K).scale F.t) (F.fullA v)
      (lastCells (gateFour (d+1))) (wholeCells (labelFour (some (d+1)) false .nil))

def Frame.row (F : Frame (Ser n Num)) (v : Ser n Num) : Forest → Option ℕ → Trip (Ser n Num)
  | .nil, none => ⟨F.shapes.pure,Vec.unit,Vec.unit⟩
  | .nil, some d => F.deep v d
  | .node c a, k => F.join (((F.row v a k).A.cat (F.row v c none).K).scale F.t) (F.row v a k).A
      (lastCells (uFour false c)) (wholeCells (labelFour k false (.node c a)))

def rootFrame (n : ℕ) : Frame (Ser n Num) := frameOf Det.con (Det.var rootC)

/-- Label-free tests at the red root. `v` is a series for the value coordinate. -/
def rootTest (n : ℕ) (v : Ser n Num) : Bool :=
  frameTest Det.con (Det.var (n := n) rootC) serTest && ((rootFrame n).solves serTest v &&
    (safeB ((rootFrame n).red.cs.co 0) && safeB ((rootFrame n).red.div.co 1)))

/-- THE CELL of `(k, false, u)`. -/
def rootCell (n : ℕ) (v : Ser n Num) (k : Option ℕ) (u : Forest) : Num :=
  (rootFrame n).first ((rootFrame n).row v u k).W


variable {v : Ser n Num} (hv : Taylor n redAt v (markerValue τ)) (ok : rootTest n v = true)

theorem root_frame (ok : rootTest n v = true) {m : ℕ} (pos : 0 < m) (le : m ≤ n) :
    FrameRel (Taylor (n := n) m redAt) (rootFrame n) := by
  simp only [rootTest,Bool.and_eq_true] at ok
  exact frame_rel (serGerm le pos rootC_sound) redAt_mem ok.1

theorem root_fill (ok : rootTest n v = true) {m : ℕ} (pos : 0 < m) (le : m+1 ≤ n) {k : Option ℕ}
    {u : Forest} {W : Vec (Ser n Num)}
    (hW : VecRel (Taylor (m+1) redAt) W (lift fun y ↦ stateW k false u y τ)) :
    VecRel (Taylor m redAt) ((rootFrame n).fill W) (lift fun y ↦ stateA k false u y τ) := by
  have R := root_frame ok (Nat.succ_pos m) le
  have R₀ := root_frame ok pos (Nat.le_of_succ_le le)
  simp only [rootTest,Bool.and_eq_true] at ok
  obtain ⟨_,_,gc,gd⟩ := ok
  have t := actual.cert.turn
  have o := actual.cert.off
  have H₁ := taylorSound (n := n) le (Nat.succ_pos m) redAt
  have H := taylorSound (n := n) (Nat.le_of_succ_le le) pos redAt
  have near : ∀ᶠ y in 𝓝 redAt, y ∈ Ioo 0 actual.marker := Ioo_mem_nhds redAt_mem.1 redAt_mem.2
  have J := H₁.jRel R.red hW
  rw [lift_J] at J
  have b : Holds ((rootFrame n).first W) (anchored k false u τ) := by
    rw [show anchored k false u τ = _ from t.end_exact o k u]
    exact (cellSound 31).div (safeB_iff.mp gc) (J.head (Nat.succ_pos m))
      (R.red.cs.head (Nat.succ_pos m))
  have x : Taylor m redAt (zeroDiv ((rootFrame n).red.J W-
      (rootFrame n).red.cs*Det.con ((rootFrame n).first W)) (rootFrame n).red.div)
      (fun y ↦ (stateA k false u y τ).val) := by
    refine zeroDiv_sound (Nat.le_of_succ_le le) (H₁.sub J (H₁.mul R.red.cs (con_sound b))) R.red.div
      (sub_eq_zero.mpr (small_zero t.size_pos t.upper))
      (t.end_six o redAt_mem le_rfl (label_bound k false u)).val ?_ (safeB_iff.mp gd)
    filter_upwards [near] with y hy
    exact (t.end_red o hy k false u).value.symm
  have r := H.vrestore R₀.K.y R₀.t x (VecRel.weaken hW (Nat.le_succ m))
  rw [lift_restore] at r
  refine VecRel.near r ?_
  filter_upwards [near] with y hy
  exact (t.end_red o hy k false u).restore_eq.symm

include hv ok in
theorem root_full {m : ℕ} (pos : 0 < m) (le : m ≤ n) :
    VecRel (Taylor m redAt) ((rootFrame n).fullQ v) (lift blueAt) ∧
      VecRel (Taylor m redAt) ((rootFrame n).fullA v) (lift fullAt) := by
  have R := root_frame ok pos le
  simp only [rootTest,Bool.and_eq_true] at ok
  exact full_rel (serGerm le pos rootC_sound) R (hv.weaken le) ok.2.1 redAt_mem

/-- What is known about a computed row. `W` and `K` hold to order `M`, and `A` to one order less. -/
structure RowRel (M : ℕ) (T : Trip (Ser n Num)) (k : Option ℕ) (u : Forest) : Prop where
  A : ∀ l, 0 < l → l+1 ≤ M → VecRel (Taylor l redAt) T.A (lift fun y ↦ stateA k false u y τ)
  W : ∀ l, 0 < l → l ≤ M → VecRel (Taylor l redAt) T.W (lift fun y ↦ stateW k false u y τ)
  K : ∀ l, 0 < l → l ≤ M → VecRel (Taylor l redAt) T.K (lift fun y ↦ stateK k false u y τ)

include hv ok in
/-- No order is lost in the depth. -/
theorem deep_rel (d : ℕ) : RowRel n ((rootFrame n).deep v d) (some d) .nil := by
  have t := actual.cert.turn
  have o := actual.cert.off
  have near : ∀ᶠ y in 𝓝 redAt, y ∈ Ioo 0 actual.marker := Ioo_mem_nhds redAt_mem.1 redAt_mem.2
  have step (d : ℕ) {Q : Vec (Ser n Num)} (hQ : ∀ l, 0 < l → l ≤ n → VecRel (Taylor l redAt) Q
      (lift fun y ↦ six blueCount (priced (gate d)) y τ)) : RowRel n ((rootFrame n).join
        ((((rootFrame n).fullA v).cat Q).scale (rootFrame n).t) ((rootFrame n).fullA v)
          (lastCells (gateFour d)) (wholeCells (labelFour (some d) false .nil))) (some d) .nil := by
    have W (l : ℕ) (pl : 0 < l) (hl : l ≤ n) : VecRel (Taylor l redAt)
        ((((rootFrame n).fullA v).cat Q).scale (rootFrame n).t)
          (lift fun y ↦ stateW (some d) false .nil y τ) := by
      have H := taylorSound (n := n) hl pl redAt
      have R := root_frame ok pl hl
      have r := H.vscale R.t (H.vcat (root_full hv ok pl hl).2 (hQ l pl hl))
      rw [lift_cat,lift_scale] at r
      refine VecRel.near r ?_
      filter_upwards [near] with y hy
      exact (t.end_initial_state o hy d).symm
    refine ⟨fun l pl hl ↦ root_fill ok pl hl (W (l+1) (Nat.succ_pos l) hl),W,fun l pl hl ↦ ?_⟩
    have H := taylorSound (n := n) hl pl redAt
    have R := root_frame ok pl hl
    have e := H.upRel R.K R.t (W l pl hl) (H.vplus (H.vcat (root_full hv ok pl hl).2
      (H.lastRel R.K (R.put (last_sound (gate_reads d))) R.shapes))
        (H.wholeRel R.K (R.put (whole_sound (label_reads (some d) false .nil))) R.shapes))
    rw [lift_last,lift_whole,lift_cat,lift_plus,lift_up] at e
    refine VecRel.near e ?_
    filter_upwards [near] with y hy
    exact (t.end_initial_parent o hy d).symm
  induction d with
  | zero =>
    refine step 0 fun l pl hl ↦ ?_
    rw [gate_zero,priced_one]
    exact (root_full hv ok pl hl).1
  | succ d ih =>
    refine step (d+1) fun l pl hl ↦ ?_
    have e : (fun y ↦ six blueCount (priced (gate (d+1))) y τ) =
        fun y ↦ stateK (some d) false .nil y τ := by
      funext y
      rw [stateK,gate_step]
    rw [e]
    exact ih.K l pl hl

include hv ok in
/-- Every unpromoted row. A vertex costs one order. -/
theorem row_rel (u : Forest) :
    ∀ k, RowRel (n-nodes u) ((rootFrame n).row v u k) k u := by
  have t := actual.cert.turn
  have o := actual.cert.off
  have near : ∀ᶠ y in 𝓝 redAt, y ∈ Ioo 0 actual.marker := Ioo_mem_nhds redAt_mem.1 redAt_mem.2
  induction u with
  | nil =>
    intro k
    cases k with
    | none =>
      have un {l : ℕ} (pl : 0 < l) (hl : l ≤ n) :
          VecRel (Taylor l redAt) (Vec.unit : Vec (Ser n Num)) (lift fun _ ↦ unitSix) :=
        (taylorSound (n := n) hl pl redAt).vunit
      refine ⟨fun l pl hl ↦ ?_,fun l pl hl ↦ ?_,fun l pl hl ↦ ?_⟩
      · have hl' : l ≤ n := by omega
        refine VecRel.near (A := fun y ↦ pureSix y τ) (root_frame ok pl hl').shapes.pure ?_
        filter_upwards [near] with y hy
        exact (t.end_blank o hy).symm
      · exact VecRel.near (un pl (hl.trans (Nat.sub_le _ _)))
          (.of_eq (funext fun y ↦ (blank_blue y τ).symm))
      exact VecRel.near (un pl (hl.trans (Nat.sub_le _ _)))
        (.of_eq (funext fun y ↦ (blank_parent y τ).symm))
    | some d => exact deep_rel hv ok d
  | node c a ic ia =>
    intro k
    have hn : nodes (.node c a) = nodes c+nodes a+1 := rfl
    have A := (ia k).A
    have C := (ic none).K
    have W (l : ℕ) (pl : 0 < l) (hl : l ≤ n-nodes (.node c a)) : VecRel (Taylor l redAt)
        ((((rootFrame n).row v a k).A.cat ((rootFrame n).row v c none).K).scale (rootFrame n).t)
          (lift fun y ↦ stateW k false (.node c a) y τ) := by
      have hl' : l ≤ n := by omega
      have H := taylorSound (n := n) hl' pl redAt
      have r := H.vscale (root_frame ok pl hl').t (H.vcat (A l pl (by omega)) (C l pl (by omega)))
      rw [lift_cat,lift_scale] at r
      refine VecRel.near r ?_
      filter_upwards [near] with y hy
      have e := t.end_exact_state o hy k a c
      rw [scale_eq] at e
      exact e.symm
    refine ⟨fun l pl hl ↦ root_fill ok pl (by omega) (W (l+1) (Nat.succ_pos l) hl),W,
      fun l pl hl ↦ ?_⟩
    have hl' : l ≤ n := by omega
    have H := taylorSound (n := n) hl' pl redAt
    have R := root_frame ok pl hl'
    have e := H.upRel R.K R.t (W l pl hl) (H.vplus (H.vcat (A l pl (by omega))
      (H.lastRel R.K (R.put (last_sound (u_reads false c))) R.shapes))
        (H.wholeRel R.K (R.put (whole_sound (label_reads k false (.node c a)))) R.shapes))
    rw [lift_last,lift_whole,lift_cat,lift_plus,lift_up] at e
    refine VecRel.near e ?_
    filter_upwards [near] with y hy
    exact (t.end_exact_parent o hy k a c).symm

include hv ok in
/-- EVERY ROW `(k, false, u)` with fewer than `n` vertices, at every depth. -/
theorem root_sound (k : Option ℕ) (u : Forest) (h : nodes u < n) :
    Holds (rootCell n v k u) (anchored k false u τ) := by
  have R := root_frame ok (m := 1) one_pos (by omega)
  have W := (row_rel hv ok u k).W 1 one_pos (by omega)
  simp only [rootTest,Bool.and_eq_true] at ok
  rw [show anchored k false u τ = _ from actual.cert.turn.end_exact actual.cert.off k u]
  exact (cellSound 31).div (safeB_iff.mp ok.2.2.1)
    (((taylorSound (n := n) (by omega) one_pos redAt).jRel R.red W).head one_pos)
      (R.red.cs.head one_pos)
end Root

end
end Domino.Motif.Eight.Arith.Det
