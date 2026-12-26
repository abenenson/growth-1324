module

public import Growth1324.Lower.Finite.Sites.Walks.PackedWalk
public import Growth1324.Lower.Finite.Sites.SiteTests

/-! # The packed tables, and the floor tests of eighty sites at once

`Columns` are the stored words of all sites: for each place the two slacks at depth zero and the sum `keep + due`, and
for each kept row its five floors. `Reads` relates the chain, slacks and floors to `D i`. The charges are separate.

`floorP` is `SiteRecord.floorOk` over packed words. At a nonempty place `floorP_sound` gives the site tests and
slacks through depth four. `table_agrees` supplies the table premise of `walkP_sound` for the real sites. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes
open Checker Checker.Direct Checker.Direct.Cuts

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-- A shared divisor that the reciprocals allow. -/
def fair (u : ℕ) : Bool := Nat.ble unit u && Nat.ble u (2^55)

theorem fair_iff {u : ℕ} : fair u = true ↔ unit ≤ u ∧ u ≤ 2^55 := by rw [fair,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]

/-! ## Slacks along the depths -/

def fillP (a b : ℕ) (q : ℕ → ℕ) (s d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) s (fun d r ↦ Nat.sub (stepP a b (q (Nat.succ d)) r) units) d

theorem fillP_succ (a b : ℕ) (q : ℕ → ℕ) (s d : ℕ) :
    fillP a b q s (d+1) = Nat.sub (stepP a b (q (d+1)) (fillP a b q s d)) units := rfl

theorem fillN_succ (a b : ℕ) (q : ℕ → ℕ) (s d : ℕ) :
    fillN a b q s (d+1) = Nat.sub (stepN a b (q (d+1)) (fillN a b q s d)) unit := rfl

theorem next_is {a b q s : ℕ} (ha : Fits (2^54) a) (hb : b ≤ 2^54) (hq : fair q = true) (hs : Fits (2^56-1) s)
    (ok : within units (stepP a b q s) = true) (thin : narrow 56 (Nat.sub (stepP a b q s) units) = true) :
    Fits (2^56-1) (Nat.sub (stepP a b q s) units) ∧ ∀ i < 80, unit ≤ stepN (lane 192 a i) b q (lane 192 s i) ∧
      lane 192 (Nat.sub (stepP a b q s) units) i = Nat.sub (stepN (lane 192 a i) b q (lane 192 s i)) unit := by
  obtain ⟨low,high⟩ := fair_iff.mp hq
  have v := stepP_is ha hb low high hs
  have le := within_sound (Is.const unit) v (by unfold unit; norm_num) (by norm_num) ok
  have d := v.sub (Is.const unit) le
  have e := d.narrow (m := 56) (by norm_num) (by norm_num) thin
  exact ⟨e.fits (by norm_num),fun i hi ↦ ⟨le i hi,e.lane (by norm_num) hi⟩⟩

/-- `along` over packed words, with a test that the divisors and the results stay in their bounds. -/
def alongP (a b : ℕ) (p q : ℕ → ℕ) (k : ℕ → ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool) k (fun _ ih d x y ↦ k d x y && Matched.force (Nat.succ d) fun d ↦
    (fair (p d) && fair (q d)) && Matched.force (stepP a b (p d) x) fun x ↦ Matched.force (stepP a b (q d) y) fun y ↦
      (within units x && within units y) && Matched.force (Nat.sub x units) fun x ↦ Matched.force (Nat.sub y units) fun y ↦
        (narrow 56 x && narrow 56 y) && ih d x y) n

/-- The packed slack at depth `d` is present in every lane. -/
def Filled (a b : ℕ) (q : ℕ → ℕ) (s d : ℕ) : Prop := Fits (2^56-1) (fillP a b q s d) ∧
  ∀ i < 80, fillN (lane 192 a i) b q (lane 192 s i) d = lane 192 (fillP a b q s d) i

theorem alongP_sound {a b : ℕ} (ha : Fits (2^54) a) (hb : b ≤ 2^54) {p q : ℕ → ℕ} {k : ℕ → ℕ → ℕ → Bool}
    {kn : ℕ → ℕ → ℕ → ℕ → Bool} (cell : ∀ d ≤ 4, ∀ x y, Fits (2^56-1) x → Fits (2^56-1) y → k d x y = true →
      ∀ i < 80, kn i d (lane 192 x i) (lane 192 y i) = true) {s u : ℕ} {n d : ℕ} (deep : d+n ≤ 4)
    (hx : Filled a b p s d) (hy : Filled a b q u d) (h : alongP a b p q k n d (fillP a b p s d) (fillP a b q u d) = true) :
    (∀ i < 80, along (lane 192 a i) b p q (kn i) n d (lane 192 (fillP a b p s d) i) (lane 192 (fillP a b q u d) i) = true) ∧
      ∀ e, d ≤ e → e ≤ d+n → Filled a b p s e ∧ Filled a b q u e := by
  induction n generalizing d with
  | zero =>
    refine ⟨cell d deep _ _ hx.1 hy.1 h,fun e l r ↦ ?_⟩
    obtain rfl : e = d := by omega
    exact ⟨hx,hy⟩
  | succ n ih =>
    change (k d _ _ && Matched.force (d+1) fun d ↦ (fair (p d) && fair (q d)) && Matched.force (stepP a b (p d) _) fun x ↦
      Matched.force (stepP a b (q d) _) fun y ↦ (within units x && within units y) &&
        Matched.force (Nat.sub x units) fun x ↦ Matched.force (Nat.sub y units) fun y ↦
          (narrow 56 x && narrow 56 y) && alongP a b p q k n d x y) = true at h
    simp only [force_eq,Bool.and_eq_true] at h
    obtain ⟨now,⟨fp,fq⟩,⟨lx,ly⟩,⟨nx,ny⟩,rest⟩ := h
    have x := next_is ha hb fp hx.1 lx nx
    have y := next_is ha hb fq hy.1 ly ny
    have hx' : Filled a b p s (d+1) := by
      rw [Filled,fillP_succ]
      exact ⟨x.1,fun i hi ↦ by rw [fillN_succ,hx.2 i hi,(x.2 i hi).2]⟩
    have hy' : Filled a b q u (d+1) := by
      rw [Filled,fillP_succ]
      exact ⟨y.1,fun i hi ↦ by rw [fillN_succ,hy.2 i hi,(y.2 i hi).2]⟩
    obtain ⟨t,all⟩ := ih (by omega) hx' hy' rest
    refine ⟨fun i hi ↦ ?_,fun e l r ↦ ?_⟩
    · change (kn i d _ _ && Matched.force (d+1) fun d ↦ Matched.force (stepN _ b (p d) _) fun x ↦
        Matched.force (stepN _ b (q d) _) fun y ↦ Nat.ble 10000000000000000 x && Nat.ble 10000000000000000 y &&
          along _ b p q (kn i) n d (Nat.sub x 10000000000000000) (Nat.sub y 10000000000000000)) = true
      simp only [force_eq,Bool.and_eq_true,Nat.ble_eq]
      refine ⟨cell d (by omega) _ _ hx.1 hy.1 now i hi,⟨(x.2 i hi).1,(y.2 i hi).1⟩,?_⟩
      have g := t i hi
      rwa [fillP_succ,fillP_succ,(x.2 i hi).2,(y.2 i hi).2] at g
    rcases Nat.eq_or_lt_of_le l with rfl|lt
    · exact ⟨hx,hy⟩
    exact all e lt (by omega)

/-! ## Charges -/

theorem suffixesN_lanes {a b : ℕ} (ha : Fits (2^54) a) (hb : b ≤ 2^54) {keep own drop : ℕ → ℕ} {size : ℕ}
    (hk : ∀ p < size, keep p ≤ 2^55) (ho : ∀ p < size, Fits (2^60) (own p)) (inside : ∀ p, 0 < p → p < size → drop p < size)
    (n : ℕ) {p : ℕ} (hp : p < size) {acc : Pairs} (fit : ChargesFit acc) :
    ChargesFit (suffixesN a b keep own drop n p acc) ∧ (suffixesN a b keep own drop n p acc).length ≤ n+acc.length ∧
      ∀ i < 80, suffixesN (lane 192 a i) b keep (fun p ↦ lane 192 (own p) i) drop n p (pairs i acc) =
        pairs i (suffixesN a b keep own drop n p acc) := by
  induction n generalizing p acc with
  | zero => exact ⟨fit,(Nat.zero_add _).ge,fun _ _ ↦ rfl⟩
  | succ n ih =>
    have open_one (a : ℕ) (own : ℕ → ℕ) (acc : Pairs) : suffixesN a b keep own drop (n+1) p acc =
        bif Nat.beq p 0 then acc else suffixesN a b keep own drop n (drop p)
          (chargeN a b keep own (Nat.beq (drop p) 0) p::acc) := by
      change (bif Nat.beq p 0 then acc else Matched.force (drop p) _) = _
      rw [force_eq]
      rfl
    simp only [open_one]
    cases z : Nat.beq p 0 with
    | true => exact ⟨fit,Nat.le_add_left _ _,fun _ _ ↦ rfl⟩
    | false =>
      have pos : 0 < p := Nat.pos_of_ne_zero fun e ↦ by rw [e] at z; exact absurd z (by decide)
      simp only [Bool.cond_false]
      have k := hk p hp
      have w := ho p hp
      have one : (chargeN a b keep own (Nat.beq (drop p) 0) p).1 ≤ 2^56 ∧
          Fits (2^61) (chargeN a b keep own (Nat.beq (drop p) 0) p).2 ∧ ∀ i < 80,
            chargeN (lane 192 a i) b keep (fun p ↦ lane 192 (own p) i) (Nat.beq (drop p) 0) p =
              ((chargeN a b keep own (Nat.beq (drop p) 0) p).1,lane 192 (chargeN a b keep own (Nat.beq (drop p) 0) p).2 i) := by
        cases Nat.beq (drop p) 0 with
        | true =>
          have s := ha.add w
          exact ⟨show b+keep p ≤ 2^56 by omega,(s.mono (by norm_num)).fits (by norm_num),
            fun i hi ↦ Prod.ext rfl (s.lane (by norm_num) hi).symm⟩
        | false => exact ⟨show keep p ≤ 2^56 by omega,w.mono (by norm_num),fun i _ ↦ rfl⟩
      obtain ⟨x,y,l⟩ := ih (inside p pos hp) (acc := chargeN a b keep own (Nat.beq (drop p) 0) p::acc) fun e he ↦ by
        rcases List.mem_cons.mp he with rfl|he
        exacts [⟨one.1,one.2.1⟩,fit e he]
      refine ⟨x,y.trans (by rw [List.length_cons]; omega),fun i hi ↦ ?_⟩
      rw [one.2.2 i hi]
      exact l i hi

/-! ## The columns -/

structure Columns where
  a : ℕ
  b : ℕ
  z : ℕ → ℕ
  /-- The caps of the empty label. -/
  cap : ℕ → ℕ
  /-- The slacks at depth zero in the masked (`true`) and in the exact mode. -/
  slack : Bool → ℕ → ℕ
  /-- `keep + due`. -/
  own : ℕ → ℕ
  /-- Word `5*k+d` is the floor at depth `d` in kept row `k`. -/
  word : ℕ → ℕ

namespace Columns
variable (K : Columns) (t : KeptIndex) (rate : Bool → ℕ → ℕ → ℕ) (upper : ℕ → ℕ → ℕ) (keep : ℕ → ℕ) (m : ℕ)

def slackAt (b : Bool) (p d : ℕ) : ℕ := bif Nat.beq p 0 then K.word d else fillP K.a K.b (rate b p) (K.slack b p) d

def table : NatTable where
  a := K.a
  b := K.b
  z := K.z
  cap := K.cap
  empty := K.word 0
  rate := rate
  upper := upper
  slack := K.slackAt rate
  lower p d := bif Nat.beq p 0 then K.word d else Nat.casesOn (motive := fun _ ↦ ℕ) (t.slot p)
    (smaller (K.slackAt rate false p d) (K.slackAt rate true p d)) fun k ↦ K.word (Nat.add (Nat.mul 5 k) d)
  charge p := suffixesN K.a K.b keep K.own t.drop m p []

/-- `cellOk` in every lane. -/
def cellP (s r d x y : ℕ) : Bool := Matched.force (K.word (Nat.add r d)) fun f ↦
  Nat.casesOn (motive := fun _ ↦ Bool) s (within f x && within f y) fun k ↦
    Matched.force (K.word (Nat.add (Nat.mul 5 k) d)) fun w ↦ within w x && within w y && within f w

/-- `SiteRecord.floorOk` in every lane. -/
def floorP (p : ℕ) : Bool :=
  Matched.force (t.slot p) fun s ↦ Matched.force (Nat.mul 5 (Nat.pred (t.slot (t.drop p)))) fun r ↦
    alongP K.a K.b (rate false p) (rate true p) (K.cellP s r) 4 0 (K.slack false p) (K.slack true p)

/-- The records of the sites hold the lanes of the columns. -/
structure Reads {rows n : ℕ} (D : ℕ → SiteRecord t rows n) : Prop where
  a : Fits (2^54) K.a ∧ ∀ i < 80, (D i).chain.a.toNat = lane 192 K.a i
  b : K.b ≤ 2^54 ∧ ∀ i < 80, (D i).chain.b.toNat = K.b
  z : ∀ d ≤ 4, Fits (2^56-1) (K.z d) ∧ ∀ i < 80, ((D i).chain.z d).toNat = lane 192 (K.z d) i
  slack : ∀ b, ∀ p < t.size, Fits (2^56-1) (K.slack b p) ∧
    ∀ i < 80, (bif b then (D i).masked.word p else (D i).exact.word p) = lane 192 (K.slack b p) i
  word : ∀ j < 5*rows, Fits (2^56-1) (K.word j) ∧ ∀ i < 80, (D i).kept.word j = lane 192 (K.word j) i

variable {K t rate upper keep m} {rows n : ℕ} {D : ℕ → SiteRecord t rows n}

private theorem slot_le (law : t.Law rows) {j : ℕ} (hj : j < t.size) (ne : t.slot j ≠ 0) : t.slot j ≤ rows := by
  have h := (List.getElem?_eq_some_iff.mp (law.position hj ne)).1
  rw [law.length] at h
  omega

/-- With matching records and a valid index, a packed pass at a nonempty place gives each site's floor test there and slack agreement through depth four. -/
theorem floorP_sound (R : K.Reads t D) (law : t.Law rows) {p : ℕ} (pos : 0 < p) (hp : p < t.size)
    (h : K.floorP t rate p = true) : (∀ i < 80, (D i).floorOk rate p = true) ∧ ∀ b, ∀ d ≤ 4,
      Fits (2^56-1) (K.slackAt rate b p d) ∧ ∀ i < 80, (D i).natSlack rate b p d = lane 192 (K.slackAt rate b p d) i := by
  rw [floorP,force_eq,force_eq] at h
  have down := law.inside p pos hp
  have some_row : t.slot (t.drop p) ≠ 0 := (law.exact _ down).mpr (.inr ⟨p,pos,hp,rfl⟩)
  have r := slot_le law down some_row
  have cell : ∀ d ≤ 4, ∀ x y, Fits (2^56-1) x → Fits (2^56-1) y →
      K.cellP (t.slot p) (Nat.mul 5 (Nat.pred (t.slot (t.drop p)))) d x y = true → ∀ i < 80,
        cellOk (t.slot p) (Nat.mul 5 (Nat.pred (t.slot (t.drop p)))) (D i).kept.word d (lane 192 x i) (lane 192 y i) = true := by
    intro d hd x y hx hy ok i hi
    have small : (2^56-1 : ℕ) < 2^191 := by norm_num
    have f := R.word (Nat.add (Nat.mul 5 (Nat.pred (t.slot (t.drop p)))) d) (by
      change 5*(t.slot (t.drop p)-1)+d < _
      omega)
    rw [cellP,force_eq] at ok
    rw [cellOk,force_eq,f.2 i hi]
    cases e : t.slot p with
    | zero =>
      rw [e] at ok
      change (within _ x && within _ y) = true at ok
      rw [Bool.and_eq_true] at ok
      change (Nat.ble _ _ && Nat.ble _ _) = true
      rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
      exact ⟨within_sound f.1 hx small small ok.1 i hi,within_sound f.1 hy small small ok.2 i hi⟩
    | succ k =>
      have l := slot_le law hp (by rw [e]; exact k.succ_ne_zero)
      have w := R.word (Nat.add (Nat.mul 5 k) d) (by change 5*k+d < _; omega)
      rw [e] at ok
      change (Matched.force (K.word (Nat.add (Nat.mul 5 k) d)) fun w ↦ within w x && within w y && within _ w) = true at ok
      rw [force_eq,Bool.and_eq_true,Bool.and_eq_true] at ok
      change (Matched.force ((D i).kept.word (Nat.add (Nat.mul 5 k) d)) fun w ↦ Nat.ble w _ && Nat.ble w _ && Nat.ble _ w) = true
      rw [force_eq,w.2 i hi,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq,Nat.ble_eq]
      exact ⟨⟨within_sound w.1 hx small small ok.1.1 i hi,within_sound w.1 hy small small ok.1.2 i hi⟩,
        within_sound f.1 w.1 small small ok.2 i hi⟩
  have sf := R.slack false p hp
  have st := R.slack true p hp
  obtain ⟨tests,all⟩ := alongP_sound (kn := fun i ↦ cellOk (t.slot p) (Nat.mul 5 (Nat.pred (t.slot (t.drop p))))
    (D i).kept.word) R.a.1 R.b.1 cell (n := 4) (d := 0) le_rfl (p := rate false p) (q := rate true p)
      (s := K.slack false p) (u := K.slack true p) ⟨sf.1,fun _ _ ↦ rfl⟩ ⟨st.1,fun _ _ ↦ rfl⟩ h
  have ne : Nat.beq p 0 = false := Bool.eq_false_iff.mpr fun e ↦ pos.ne' (Nat.beq_eq.mp e)
  refine ⟨fun i hi ↦ ?_,fun b d hd ↦ ?_⟩
  · rw [SiteRecord.floorOk,force_eq,force_eq,R.a.2 i hi,R.b.2 i hi]
    have x := sf.2 i hi
    have y := st.2 i hi
    simp only [Bool.cond_false,Bool.cond_true] at x y
    rw [x,y]
    exact tests i hi
  simp only [slackAt,SiteRecord.natSlack,ne,Bool.cond_false]
  have both := all d (Nat.zero_le d) (by omega)
  have mine : Filled K.a K.b (rate b p) (K.slack b p) d := by
    cases b
    exacts [both.1,both.2]
  refine ⟨mine.1,fun i hi ↦ ?_⟩
  rw [R.a.2 i hi,R.b.2 i hi,(R.slack b p hp).2 i hi]
  exact mine.2 i hi

/-- Given matching records, a valid index with rows, bounded charges and `m ≤ 32`, packed floor tests yield table agreement. -/
theorem table_agrees (R : K.Reads t D) (law : t.Law rows) (some_row : 0 < rows)
    (hk : ∀ p < t.size, keep p ≤ 2^55) (ho : ∀ p < t.size, Fits (2^60) (K.own p)) (hm : m ≤ 32)
    (tests : ∀ p, 0 < p → p < t.size → K.floorP t rate p = true) :
    Agrees (K.table t rate upper keep m)
      (fun i ↦ (D i).natTable rate upper keep (fun p ↦ lane 192 (K.own p) i) K.cap m) t.size := by
  have slack (b : Bool) (p : ℕ) (hp : p < t.size) (d : ℕ) (hd : d ≤ 4) : Fits (2^56-1) (K.slackAt rate b p d) ∧
      ∀ i < 80, (D i).natSlack rate b p d = lane 192 (K.slackAt rate b p d) i := by
    rcases Nat.eq_zero_or_pos p with rfl|pos
    · exact R.word d (by omega)
    exact (floorP_sound R law pos hp (tests p pos hp)).2 b d hd
  refine ⟨R.a,R.b,R.z,fun _ _ _ _ ↦ rfl,R.word 0 (by omega),fun _ _ _ _ _ _ _ ↦ rfl,fun _ _ _ _ _ _ ↦ rfl,slack,
    fun p hp d hd ↦ ?_,fun p hp ↦ ?_⟩
  · change Fits _ (bif Nat.beq p 0 then K.word d else Nat.casesOn (motive := fun _ ↦ ℕ) (t.slot p)
        (smaller (K.slackAt rate false p d) (K.slackAt rate true p d)) fun k ↦ K.word (Nat.add (Nat.mul 5 k) d)) ∧
      ∀ i < 80, (bif Nat.beq p 0 then (D i).kept.word d else Nat.casesOn (motive := fun _ ↦ ℕ) (t.slot p)
        (minN ((D i).natSlack rate false p d) ((D i).natSlack rate true p d)) fun k ↦
          (D i).kept.word (Nat.add (Nat.mul 5 k) d)) = lane 192 (bif Nat.beq p 0 then K.word d else
            Nat.casesOn (motive := fun _ ↦ ℕ) (t.slot p) (smaller (K.slackAt rate false p d) (K.slackAt rate true p d))
              fun k ↦ K.word (Nat.add (Nat.mul 5 k) d)) i
    cases Nat.beq p 0 with
    | true => exact R.word d (by omega)
    | false =>
      simp only [Bool.cond_false]
      cases e : t.slot p with
      | zero =>
        have x := slack false p hp d hd
        have y := slack true p hp d hd
        have s := x.1.smaller y.1 (by norm_num)
        refine ⟨s.fits (by norm_num),fun i hi ↦ ?_⟩
        change minN _ _ = lane 192 (smaller _ _) i
        rw [s.lane (by norm_num) hi,minN_eq,x.2 i hi,y.2 i hi]
      | succ k =>
        have l := slot_le law hp (by rw [e]; exact k.succ_ne_zero)
        exact R.word (Nat.add (Nat.mul 5 k) d) (by change 5*k+d < _; omega)
  obtain ⟨x,y,l⟩ := suffixesN_lanes R.a.1 R.b.1 hk ho (drop := t.drop) law.inside m hp (acc := [])
    fun _ h ↦ absurd h List.not_mem_nil
  refine ⟨x,y.trans (by simpa using hm),fun i hi ↦ ?_⟩
  change suffixesN (D i).chain.a.toNat (D i).chain.b.toNat keep _ t.drop m p [] = _
  rw [R.a.2 i hi,R.b.2 i hi]
  exact l i hi

end Columns

end Domino.Motif.Bind.Rule.Lanes
