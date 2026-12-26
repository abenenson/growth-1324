module

public import Growth1324.Lower.Finite.Sites.RecordFromSites
public import Growth1324.Lower.Finite.Walks.NaturalWalk

/-! # The tests of one site by places, in natural numbers

`finite80_of_records` takes `safe` at nonempty labels, `kept` and `falls` at every label of the menu, and the walks of
tree in parts. The first three are stated over forests, so an evaluation would search the place of every label
again, and all of them compute with integers.

* `SiteRecord.floorOk` makes the three tests at one place, with each slack computed once. `SiteRecord.floors_ok`
  gives the three premises from it. A site is tested in ranges, which are joined by `rangeOk_trans`.
* `SiteRecord.natTable` is the table that `Plot.walkN` reads. `SiteRecord.nat_agrees` shows that it has the numbers
  of the integer table, and `SiteRecord.walks_ok` gives the two premises about walks. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Rule
open Finset Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-! ## Ranges -/

/-- The test `p` at the `n` places from `i` on. -/
def rangeOk (p : ℕ → Bool) (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun _ ih i ↦ p i && Matched.force (Nat.succ i) ih) n

theorem rangeOk_succ (p : ℕ → Bool) (n i : ℕ) : rangeOk p (n+1) i = (p i && rangeOk p n (i+1)) := by
  change (p i && Matched.force (i+1) (rangeOk p n)) = _
  rw [force_eq]

theorem rangeOk_at {p : ℕ → Bool} {n i : ℕ} (h : rangeOk p n i = true) {j : ℕ} (low : i ≤ j) (high : j < i+n) :
    p j = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [rangeOk_succ,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le low with rfl | lt
    · exact h.1
    exact ih h.2 lt (by omega)

/-- Two ranges, one after the other. -/
theorem rangeOk_trans {p : ℕ → Bool} {a b i : ℕ} (h : rangeOk p a i = true) (u : rangeOk p b (i+a) = true) :
    rangeOk p (a+b) i = true := by
  induction a generalizing i with
  | zero => simpa using u
  | succ a ih =>
    rw [rangeOk_succ,Bool.and_eq_true] at h
    rw [Nat.succ_add,rangeOk_succ,Bool.and_eq_true]
    exact ⟨h.1,ih h.2 (by rwa [Nat.add_assoc,Nat.add_comm 1 a])⟩

/-! ## One place -/

/-- A test of both slacks at `n+1` depths from `d` on. Each slack comes from the one before, and one that would be
negative is refused. -/
def along (a b : ℕ) (p q : ℕ → ℕ) (k : ℕ → ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool) k (fun _ ih d x y ↦ k d x y && Matched.force (Nat.succ d) fun d ↦
    Matched.force (stepN a b (p d) x) fun x ↦ Matched.force (stepN a b (q d) y) fun y ↦
      Nat.ble 10000000000000000 x && Nat.ble 10000000000000000 y &&
        ih d (Nat.sub x 10000000000000000) (Nat.sub y 10000000000000000)) n

theorem along_at {C : ChainTable} {a b : ℕ} (ha : C.a = a) (hb : C.b = b) {p q : ℕ → ℕ} {k : ℕ → ℕ → ℕ → Bool}
    {x₀ y₀ : ℤ} {n d x y : ℕ} (h : along a b p q k n d x y = true) (hx : fill C (fun d ↦ (p d : ℤ)) x₀ d = x)
    (hy : fill C (fun d ↦ (q d : ℤ)) y₀ d = y) {e : ℕ} (low : d ≤ e) (high : e ≤ d+n) :
    ∃ u v : ℕ, k e u v = true ∧ fill C (fun d ↦ (p d : ℤ)) x₀ e = u ∧ fill C (fun d ↦ (q d : ℤ)) y₀ e = v := by
  induction n generalizing d x y with
  | zero =>
    obtain rfl : d = e := by omega
    exact ⟨x,y,h,hx,hy⟩
  | succ n ih =>
    have next (r : ℕ → ℕ) (z : ℤ) (s : ℕ) (hs : fill C (fun d ↦ (r d : ℤ)) z d = s)
        (le : 10000000000000000 ≤ stepN a b (r (d+1)) s) : fill C (fun d ↦ (r d : ℤ)) z (d+1) =
          ((stepN a b (r (d+1)) s-10000000000000000 : ℕ) : ℤ) := by
      rw [fill,hs,stepN_eq ha hb]
      omega
    change (k d x y && Matched.force (d+1) fun d ↦ Matched.force (stepN a b (p d) x) fun x ↦
      Matched.force (stepN a b (q d) y) fun y ↦ Nat.ble 10000000000000000 x && Nat.ble 10000000000000000 y &&
        along a b p q k n d (Nat.sub x 10000000000000000) (Nat.sub y 10000000000000000)) = true at h
    rw [Bool.and_eq_true,force_eq,force_eq,force_eq,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
    rcases Nat.eq_or_lt_of_le low with rfl | lt
    · exact ⟨x,y,h.1,hx,hy⟩
    exact ih h.2.2 (next p x₀ x hx h.2.1.1) (next q y₀ y hy h.2.1.2) lt (by omega)

/-- The tests at one depth. `s` is the slot of the place, `r` the first word of the row of its promotion, and `x`
and `y` are its two slacks. A place without a kept row has the smaller slack as its floor. -/
def cellOk (s r : ℕ) (word : ℕ → ℕ) (d x y : ℕ) : Bool := Matched.force (word (Nat.add r d)) fun f ↦
  Nat.casesOn (motive := fun _ ↦ Bool) s (Nat.ble f x && Nat.ble f y) fun k ↦
    Matched.force (word (Nat.add (Nat.mul 5 k) d)) fun w ↦ Nat.ble w x && Nat.ble w y && Nat.ble f w

/-- `StartLaw` gives the signs of the chain. -/
theorem StartLaw.nat {C : ChainTable} {e : ℕ → ℤ} (h : StartLaw C e) :
    C.a = C.a.toNat ∧ C.b = C.b.toNat ∧ ∀ d ≤ 4, C.z d = (C.z d).toNat := by
  obtain ⟨⟨b0,b1,_,z4⟩,nn,_⟩ := h
  have pos : 0 ≤ C.z 4*(baseN-C.b) := mul_nonneg (nn 4 (by simp)) (sub_nonneg.mpr b1.le)
  have a0 : 0 ≤ C.a-baseN := nonneg_of_mul_nonneg_left (pos.trans z4) (by norm_num [unit16])
  have base : (0:ℤ) ≤ baseN := by decide
  exact ⟨(Int.toNat_of_nonneg (by omega)).symm,(Int.toNat_of_nonneg b0).symm,
    fun d hd ↦ (Int.toNat_of_nonneg (nn d (mem_range.mpr (by omega)))).symm⟩

/-- The floor of a place with a kept row is that row. For the empty label it is the first one. -/
theorem KeptIndex.Law.lowerAt_kept {t : KeptIndex} {rows : ℕ} (law : t.Law rows) {C : ChainTable}
    {rate : Bool → ℕ → ℕ → ℤ} {col : Bool → ℕ → ℤ} {word : ℕ → ℤ} {j : ℕ} (hj : j < t.size) (ht : t.slot j ≠ 0) (d : ℕ) :
    lowerAt C rate col t word j d = word (5*(t.slot j-1)+d) := by
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · rw [law.order 0 hj ht]
    change word d = word (5*(0+1-1)+d)
    rw [show 5*(0+1-1)+d = d by omega]
  rw [lowerAt,show Nat.beq j 0 = false from Bool.eq_false_iff.mpr fun e ↦ pos.ne' (Nat.beq_eq.mp e),Bool.cond_false]
  cases e : t.slot j with
  | zero => exact absurd e ht
  | succ k => rfl

namespace SiteRecord
variable {t : KeptIndex} {rows n : ℕ} (D : SiteRecord t rows n)

/-- All tests of the slacks and of the floor row at place `i`. -/
def floorOk (rate : Bool → ℕ → ℕ → ℕ) (i : ℕ) : Bool :=
  Matched.force (t.slot i) fun s ↦ Matched.force (Nat.mul 5 (Nat.pred (t.slot (t.drop i)))) fun r ↦
    along D.chain.a.toNat D.chain.b.toNat (rate false i) (rate true i) (cellOk s r D.kept.word) 4 0
      (D.exact.word i) (D.masked.word i)

variable {place : Forest → Option ℕ} {label : ℕ → Forest} {m : ℕ} {R : RateTable} {rate : Bool → ℕ → ℕ → ℕ}

/-- What the test at one place says of the tables by places. -/
theorem floorOk_at (law : t.Law rows) (start : StartLaw D.chain D.kept.value) {i : ℕ} (hi : 0 < i) (lt : i < t.size)
    (h : D.floorOk rate i = true) {d : ℕ} (hd : d ≤ 4) :
    (∀ b, 0 ≤ slackAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero D.kept.value b i d ∧
      lowerAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero t D.kept.value i d ≤
        slackAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero D.kept.value b i d) ∧
    lowerAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero t D.kept.value (t.drop i) d ≤
      lowerAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero t D.kept.value i d := by
  have ne : Nat.beq i 0 = false := Bool.eq_false_iff.mpr fun e ↦ hi.ne' (Nat.beq_eq.mp e)
  have own (b : Bool) : slackAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero D.kept.value b i d =
      fill D.chain (fun d ↦ (rate b i d : ℤ)) (D.zero b i) d := by
    rw [slackAt,ne,Bool.cond_false]
  have fall := law.lowerAt_kept (C := D.chain) (rate := fun b i d ↦ (rate b i d : ℤ)) (col := D.zero)
    (word := D.kept.value) (law.inside i hi lt)
    ((law.exact _ (law.inside i hi lt)).mpr (.inr ⟨i,hi,lt,rfl⟩)) d
  rw [floorOk,force_eq,force_eq] at h
  obtain ⟨x,y,g,hx,hy⟩ := along_at start.nat.1 start.nat.2.1 (x₀ := D.zero false i) (y₀ := D.zero true i) h rfl rfl
    (Nat.zero_le d) (by omega)
  rw [← own] at hx hy
  rw [cellOk,force_eq] at g
  have low : lowerAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero t D.kept.value i d = match t.slot i with
      | 0 => min (x : ℤ) y
      | k+1 => D.kept.value (5*k+d) := by
    rw [lowerAt,ne,Bool.cond_false,hx,hy]
    cases t.slot i <;> rfl
  have fall' : lowerAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero t D.kept.value (t.drop i) d =
      (D.kept.word (Nat.add (Nat.mul 5 (Nat.pred (t.slot (t.drop i)))) d) : ℤ) := fall
  rw [low,fall']
  generalize D.kept.word (Nat.add (Nat.mul 5 (Nat.pred (t.slot (t.drop i)))) d) = f at g ⊢
  have nn (b : Bool) : 0 ≤ slackAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero D.kept.value b i d := by
    cases b
    exacts [hx ▸ Int.natCast_nonneg x,hy ▸ Int.natCast_nonneg y]
  cases e : t.slot i with
  | zero =>
    rw [e] at g
    change (Nat.ble f x && Nat.ble f y) = true at g
    rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at g
    refine ⟨fun b ↦ ⟨nn b,?_⟩,le_min (Int.ofNat_le.mpr g.1) (Int.ofNat_le.mpr g.2)⟩
    cases b
    exacts [hx ▸ min_le_left _ _,hy ▸ min_le_right _ _]
  | succ k =>
    rw [e] at g
    change (Matched.force (D.kept.word (5*k+d)) fun w ↦ Nat.ble w x && Nat.ble w y && Nat.ble f w) = true at g
    rw [force_eq,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq,Nat.ble_eq] at g
    refine ⟨fun b ↦ ⟨nn b,?_⟩,Int.ofNat_le.mpr g.2⟩
    cases b
    exacts [hx ▸ Int.ofNat_le.mpr g.1.1,hy ▸ Int.ofNat_le.mpr g.1.2]

/-- **The premises `safe`, `kept` and `falls` of `finite80_of_records`** from the tests at the nonempty places. -/
theorem floors_ok {M : Menu} (law : t.Law rows) (names : Suffixes label t.drop t.size m)
    (found : ∀ i < t.size, place (label i) = some i) (every : ∀ f ∈ M.labels, ∃ i < t.size, label i = f)
    (rates : ∀ b, ∀ i < t.size, ∀ d ≤ 4, (rate b i d : ℤ) = R.rate b (label i) d)
    (start : StartLaw D.chain D.kept.value) (tests : ∀ i, 0 < i → i < t.size → D.floorOk rate i = true) :
    (∀ f ∈ M.labels, f ≠ .nil → ∀ mode : Bool, ∀ d ∈ range 5, 0 ≤ ((D.data place).floors R).slack mode f d) ∧
    (∀ f ∈ M.labels, rowOk ((D.data place).floors R) (D.data place).kept f = true) ∧
    ∀ f ∈ M.labels, fallOk ((D.data place).floors R) f = true := by
  have col (b : Bool) (i : ℕ) (hi : i < t.size) (_ : 0 < i) : D.zero b i = D.slack place b (label i) :=
    (D.slack_label (found i hi) b).symm
  have slack (b : Bool) {i : ℕ} (hi : i < t.size) {d : ℕ} (hd : d ≤ 4) :
      ((D.data place).floors R).slack b (label i) d =
        slackAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero D.kept.value b i d :=
    (slackAt_eq names rates col _ b hi hd).symm
  have lower {i : ℕ} (hi : i < t.size) {d : ℕ} (hd : d ≤ 4) :
      ((D.data place).floors R).lower (label i) d =
        lowerAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero t D.kept.value i d :=
    (lowerAt_eq names rates col found hi hd).symm
  have word (i : ℕ) : 0 ≤ D.kept.value i := Int.natCast_nonneg _
  refine ⟨fun f hf ne b d hd ↦ ?_,fun f hf ↦ ?_,fun f hf ↦ ?_⟩ <;> obtain ⟨i,hi,rfl⟩ := every f hf
  · have pos : 0 < i := Nat.pos_of_ne_zero fun e ↦ ne (by rw [e,names.zero])
    have hd := Nat.lt_succ_iff.mp (mem_range.mp hd)
    rw [slack b hi hd]
    exact ((D.floorOk_at law start pos hi (tests i pos hi) hd).1 b).1
  · have row : (D.data place).kept (label i) = match t.slot i with
        | 0 => none
        | k+1 => some fun d ↦ D.kept.value (5*k+d) := by
      change t.rowAt place D.kept.value (label i) = _
      simp only [KeptIndex.rowAt,found i hi]
      cases t.slot i <;> rfl
    unfold rowOk
    rw [row]
    cases e : t.slot i with
    | zero => rfl
    | succ k =>
      simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
      refine ⟨word _,fun d hd ↦ ?_⟩
      have hd := Nat.lt_succ_iff.mp hd
      rw [slack false hi hd,slack true hi hd]
      rcases Nat.eq_zero_or_pos i with rfl | pos
      · have first : t.slot 0 = 1 := law.order 0 hi (by rw [e]; exact k.succ_ne_zero)
        obtain rfl : k = 0 := by omega
        rw [show 5*0+d = d by omega]
        exact ⟨le_rfl,le_rfl⟩
      have h := (D.floorOk_at law start pos hi (tests i pos hi) hd).1
      rw [law.lowerAt_kept hi (by rw [e]; exact k.succ_ne_zero),e,Nat.succ_sub_one] at h
      exact ⟨(h false).2,(h true).2⟩
  · simp only [fallOk,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    intro d hd
    have hd := Nat.lt_succ_iff.mp hd
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · rw [names.zero]
      exact le_rfl
    obtain ⟨small,e⟩ := names.down i pos hi
    rw [e,lower small hd,lower hi hd]
    exact (D.floorOk_at law start pos hi (tests i pos hi) hd).2

/-! ## The table of the walk -/

def natSlack (rate : Bool → ℕ → ℕ → ℕ) (b : Bool) (i d : ℕ) : ℕ := bif Nat.beq i 0 then D.kept.word d else
  fillN D.chain.a.toNat D.chain.b.toNat (rate b i) (bif b then D.masked.word i else D.exact.word i) d

/-- The tables of the site in natural numbers. `own` is the column of the sums `keep + due`, and `cap` that of the
caps of the empty label. -/
def natTable (rate : Bool → ℕ → ℕ → ℕ) (upper : ℕ → ℕ → ℕ) (keep own cap : ℕ → ℕ) (m : ℕ) : NatTable where
  a := D.chain.a.toNat
  b := D.chain.b.toNat
  z d := (D.chain.z d).toNat
  cap := cap
  empty := D.kept.word 0
  rate := rate
  upper := upper
  slack := D.natSlack rate
  lower i d := bif Nat.beq i 0 then D.kept.word d else Nat.casesOn (motive := fun _ ↦ ℕ) (t.slot i)
    (minN (D.natSlack rate false i d) (D.natSlack rate true i d)) fun k ↦ D.kept.word (Nat.add (Nat.mul 5 k) d)
  charge i := suffixesN D.chain.a.toNat D.chain.b.toNat keep own t.drop m i []

/-- The natural and integer tables agree given the index and start laws, floor tests, matching caps and `own = keep + due`. -/
theorem nat_agrees (law : t.Law rows) (start : StartLaw D.chain D.kept.value)
    (tests : ∀ i, 0 < i → i < t.size → D.floorOk rate i = true) {upper : ℕ → ℕ → ℕ} {keep own cap : ℕ → ℕ}
    (caps : ∀ d ≤ 4, R.cap .nil d = cap d) {due : ℕ → ℤ} (owns : ∀ i, (keep i : ℤ)+due i = own i) :
    (D.natTable rate upper keep own cap m).Agrees t.size R ((D.data place).floors R) D.chain
      (D.table (fun b i d ↦ (rate b i d : ℤ)) (fun i d ↦ (upper i d : ℤ)) (fun i ↦ (keep i : ℤ)) due m) := by
  have slack (b : Bool) (i : ℕ) (hi : i < t.size) (d : ℕ) (hd : d ≤ 4) :
      slackAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero D.kept.value b i d = (D.natSlack rate b i d : ℕ) := by
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · rfl
    have ne : Nat.beq i 0 = false := Bool.eq_false_iff.mpr fun e ↦ pos.ne' (Nat.beq_eq.mp e)
    have z : D.zero b i = ((bif b then D.masked.word i else D.exact.word i : ℕ) : ℤ) := by cases b <;> rfl
    have nn (e : ℕ) (he : e ≤ 4) := ((D.floorOk_at law start pos hi (tests i pos hi) he).1 b).1
    simp only [slackAt,ne,Bool.cond_false,z] at nn
    rw [slackAt,natSlack,ne,Bool.cond_false,Bool.cond_false,z]
    exact fillN_eq start.nat.1 start.nat.2.1 _ _ fun e he ↦ nn e (he.trans hd)
  refine ⟨start.nat.1,start.nat.2.1,start.nat.2.2,caps,rfl,fun _ _ _ _ _ ↦ rfl,fun _ _ _ _ ↦ rfl,slack,
    fun i hi d hd ↦ ?_,fun i _ ↦ ?_⟩
  · change lowerAt D.chain (fun b i d ↦ (rate b i d : ℤ)) D.zero t D.kept.value i d =
      ((bif Nat.beq i 0 then D.kept.word d else Nat.casesOn (motive := fun _ ↦ ℕ) (t.slot i)
        (minN (D.natSlack rate false i d) (D.natSlack rate true i d)) fun k ↦ D.kept.word (Nat.add (Nat.mul 5 k) d) : ℕ) : ℤ)
    rw [lowerAt,slack false i hi d hd,slack true i hi d hd]
    cases Nat.beq i 0 with
    | true => rfl
    | false => cases t.slot i with
      | zero =>
        change min _ _ = ((minN _ _ : ℕ) : ℤ)
        rw [minN_eq,Nat.cast_min]
      | succ k => rfl
  exact suffixesN_eq start.nat.1 start.nat.2.1 owns t.drop m i []

/-- **The premises `tops` and `parts` of `finite80_of_records`** for one site and mode, from walks in natural
numbers. -/
theorem walks_ok (law : t.Law rows) (names : Suffixes label t.drop t.size m)
    (found : ∀ i < t.size, place (label i) = some i)
    (rates : ∀ b, ∀ i < t.size, ∀ d ≤ 4, (rate b i d : ℤ) = R.rate b (label i) d) {upper : ℕ → ℕ → ℕ}
    (uppers : ∀ i < t.size, ∀ d ≤ 4, (upper i d : ℤ) = R.upper (label i) d)
    (start : StartLaw D.chain D.kept.value) (tests : ∀ i, 0 < i → i < t.size → D.floorOk rate i = true)
    {keep own cap : ℕ → ℕ} (caps : ∀ d ≤ 4, R.cap .nil d = cap d) {due : ℕ → ℤ}
    (owns : ∀ i, (keep i : ℤ)+due i = own i) {codes : Forest → Code} {picks : PickTable ℕ} {T : RunTable}
    (dues : Dues label t.size codes picks.paid T D.bills (fun i ↦ (keep i : ℤ)) due) {top : Plot} {part : ℕ → Plot}
    (up : top.inside t.size = true) (down : ∀ i ∈ top.cuts, (part i).inside t.size = true) {mode : Bool}
    {entry : ℕ → NatState} (first : top.walkN (D.natTable rate upper keep own cap m) mode entry (none,[]) = true)
    (rest : ∀ i ∈ top.cuts, (part i).walkN (D.natTable rate upper keep own cap m) mode entry (entry i) = true) :
    top.walk R ((D.data place).floors R) D.chain
        (D.table (fun b i d ↦ (rate b i d : ℤ)) (fun i d ↦ (upper i d : ℤ)) (fun i ↦ (keep i : ℤ)) due m) mode
        (fun i ↦ (entry i).int) (none,[]) = true ∧
      ∀ i ∈ top.cuts, (part i).walk R ((D.data place).floors R) D.chain
        (D.table (fun b i d ↦ (rate b i d : ℤ)) (fun i d ↦ (upper i d : ℤ)) (fun i ↦ (keep i : ℤ)) due m) mode
        (fun i ↦ (entry i).int) (entry i).int = true :=
  Plot.walkN_parts names (D.table_agrees names found rates uppers dues)
    (D.nat_agrees law start tests caps owns) up down first rest

end SiteRecord

end Domino.Motif.Bind.Rule
