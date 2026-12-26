module

public import Growth1324.Lower.Finite.Sites.Packing.PackedArithmetic

/-! # Eighty lanes of 192 bits

`Is B x f` says `x = pack 192 80 f` with entries at most `B`. They read back if `B < 2^192`. Every operation of
the packed walk has one lemma here that gives the new lanes and a new bound. The bounds keep each lane inside its
192 bits, so no lane reaches into the next one. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes

private theorem land_eq (x y : ℕ) : Nat.land x y = x &&& y := rfl
private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-- One in each of the 80 lanes. -/
def ones : ℕ := Nat.div (Nat.sub (2^15360) 1) (Nat.sub (2^192) 1)
/-- The first of each two lanes is full, the second empty. -/
def evens : ℕ := Nat.mul (Nat.div (Nat.sub (2^15360) 1) (Nat.sub (2^384) 1)) (Nat.sub (2^192) 1)
/-- Repeat `c` in every lane when `c < 2^192`. -/
def all (c : ℕ) : ℕ := Nat.mul ones c

theorem ones_eq : ones = pack 192 80 fun _ ↦ 1 := by decide +kernel
theorem evens_eq : evens = pack 384 40 fun _ ↦ 2^192-1 := by decide +kernel

theorem all_eq (c : ℕ) : all c = pack 192 80 fun _ ↦ c := by
  change ones*c = _
  rw [ones_eq,← pack_mul]
  exact pack_congr fun _ _ ↦ Nat.one_mul c

structure Is (B x : ℕ) (f : ℕ → ℕ) : Prop where
  eq : x = pack 192 80 f
  small : ∀ i < 80, f i ≤ B

/-- The word has nothing past its lanes, and no lane is above `B`. -/
abbrev Fits (B x : ℕ) : Prop := Is B x (lane 192 x)

namespace Is
variable {A B x y : ℕ} {f g : ℕ → ℕ}

theorem mono (h : Is A x f) (le : A ≤ B) : Is B x f := ⟨h.eq,fun i hi ↦ (h.small i hi).trans le⟩

theorem congr (h : Is A x f) (e : ∀ i < 80, f i = g i) : Is A x g :=
  ⟨h.eq.trans (pack_congr e),fun i hi ↦ e i hi ▸ h.small i hi⟩

theorem lt (h : Is A x f) (hA : A < 2^192) : ∀ i < 80, f i < 2^192 := fun i hi ↦ (h.small i hi).trans_lt hA

/-- The lanes are what `lane` reads. -/
theorem lane (h : Is A x f) (hA : A < 2^192) {i : ℕ} (hi : i < 80) : lane 192 x i = f i := by
  rw [h.eq,lane_pack (h.lt hA) hi]

theorem fits (h : Is A x f) (hA : A < 2^192) : Fits A x := h.congr fun _ hi ↦ (h.lane hA hi).symm

theorem const (c : ℕ) : Is c (all c) fun _ ↦ c := ⟨all_eq c,fun _ _ ↦ le_rfl⟩

theorem add (h : Is A x f) (u : Is B y g) : Is (A+B) (Nat.add x y) fun i ↦ f i+g i :=
  ⟨by rw [pack_add,← h.eq,← u.eq]; rfl,fun i hi ↦ Nat.add_le_add (h.small i hi) (u.small i hi)⟩

theorem mul (h : Is A x f) (c : ℕ) : Is (A*c) (Nat.mul x c) fun i ↦ f i*c :=
  ⟨by rw [pack_mul,← h.eq]; rfl,fun i hi ↦ Nat.mul_le_mul_right c (h.small i hi)⟩

theorem sub (h : Is A x f) (u : Is B y g) (le : ∀ i < 80, g i ≤ f i) : Is A (Nat.sub x y) fun i ↦ f i-g i :=
  ⟨by rw [pack_sub le,← h.eq,← u.eq]; rfl,fun i hi ↦ (Nat.sub_le _ _).trans (h.small i hi)⟩

end Is

/-! ## Fields -/

/-- The bits `s, …, s+m-1` of every lane when `s + m ≤ 192`. -/
def field (x s m : ℕ) : ℕ := Nat.land (Nat.shiftRight x s) (all (2^m-1))

theorem Is.field {A x : ℕ} {f : ℕ → ℕ} (h : Is A x f) (hA : A < 2^192) {s m : ℕ} (hm : s+m ≤ 192) :
    Is (2^m-1) (field x s m) fun i ↦ f i/2^s%2^m := by
  refine ⟨?_,fun i _ ↦ Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos m))⟩
  change (x >>> s) &&& all (2^m-1) = _
  rw [all_eq,h.eq,pack_field hm (h.lt hA)]

/-- No lane has a bit from `m` on. -/
def narrow (m x : ℕ) : Bool := Nat.beq (Nat.land x (all (2^m-1))) x

theorem Is.narrow {A m x : ℕ} {f : ℕ → ℕ} (h : Is A x f) (hA : A < 2^192) (hm : m ≤ 192) (ok : narrow m x = true) :
    Is (2^m-1) x f := by
  have e : Lanes.field x 0 m = x := by
    refine Eq.trans ?_ (Nat.eq_of_beq_eq_true ok)
    rw [Lanes.field,show Nat.shiftRight x 0 = x from Nat.shiftRight_zero]
  have a := h.field hA (s := 0) (m := m) (by omega)
  rw [e] at a
  exact a.congr fun i hi ↦ (a.lane (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos)
    (Nat.pow_le_pow_right Nat.two_pos hm)) hi).symm.trans (h.lane hA hi)

/-! ## Comparisons of packed words with every input lane below `2^191` -/

def top : ℕ := all (2^191)

private theorem top_bit {v : ℕ} (h : v < 2^192) : v &&& 2^191 = if 2^191 ≤ v then 2^191 else 0 := by
  rw [Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
  by_cases c : 2^191 ≤ v
  · rw [ite_eq_left c,show v/2^191 = 1 by omega]
    decide
  rw [ite_eq_right c,show v/2^191 = 0 by omega]
  decide

private theorem gap {A B x y : ℕ} {f g : ℕ → ℕ} (h : Is A x f) (u : Is B y g) (hA : A < 2^191) :
    Is (B+2^191) (Nat.sub (Nat.add y top) x) (fun i ↦ g i+2^191-f i) :=
  (u.add (Is.const (2^191))).sub h fun i hi ↦ by
    have := h.small i hi
    omega

/-- Every lane of `x` is at most that of `y`. -/
def within (x y : ℕ) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add y top) x) top) top

theorem within_sound {A B x y : ℕ} {f g : ℕ → ℕ} (h : Is A x f) (u : Is B y g) (hA : A < 2^191) (hB : B < 2^191)
    (ok : within x y = true) : ∀ i < 80, f i ≤ g i := by
  have d := gap h u hA
  have e : Nat.sub (Nat.add y top) x &&& top = top := Nat.eq_of_beq_eq_true ok
  have lt := d.lt (by omega)
  have two : ∀ i < 80, (2^191 : ℕ) < 2^192 := fun _ _ ↦ by decide
  rw [d.eq,top,all_eq,pack_and lt two] at e
  intro i hi
  have t := pack_inj (fun i hi ↦ Nat.and_lt_two_pow _ (two i hi)) two e i hi
  simp only [top_bit (lt i hi)] at t
  have := h.small i hi
  split at t <;> omega

/-- What `y` has more than `x` in each lane, or zero. -/
def above (x y : ℕ) : ℕ := Matched.force (Nat.sub (Nat.add y top) x) fun d ↦
  Nat.land d (Nat.mul (Nat.shiftRight (Nat.land d top) 191) (2^191-1))

theorem Is.above {A B x y : ℕ} {f g : ℕ → ℕ} (h : Is A x f) (u : Is B y g) (hA : A < 2^191) (hB : B < 2^191) :
    Is B (above x y) fun i ↦ g i-f i := by
  have d := gap h u hA
  have lt := d.lt (by omega)
  have two : ∀ i < 80, (2^191 : ℕ) < 2^192 := fun _ _ ↦ by decide
  have bits : Is (2^191) (Nat.land (Nat.sub (Nat.add y top) x) top) fun i ↦ if 2^191 ≤ g i+2^191-f i then 2^191 else 0 := by
    refine ⟨?_,fun i _ ↦ by split <;> omega⟩
    rw [land_eq,d.eq,top,all_eq,pack_and lt two]
    exact pack_congr fun i hi ↦ top_bit (lt i hi)
  have flags : Is 1 (Nat.shiftRight (Nat.land (Nat.sub (Nat.add y top) x) top) 191)
      fun i ↦ if 2^191 ≤ g i+2^191-f i then 1 else 0 := by
    refine ⟨?_,fun i _ ↦ by split <;> omega⟩
    have e : Nat.land (Nat.sub (Nat.add y top) x) top =
        pack 192 80 (fun i ↦ if 2^191 ≤ g i+2^191-f i then 1 else 0)*2^191 := by
      rw [← pack_mul,bits.eq]
      exact pack_congr fun i _ ↦ by split <;> omega
    change _ >>> 191 = _
    rw [Nat.shiftRight_eq_div_pow,e,Nat.mul_div_cancel _ (Nat.two_pow_pos 191)]
  have full := flags.mul (2^191-1)
  refine ⟨?_,fun i hi ↦ (Nat.sub_le _ _).trans (u.small i hi)⟩
  rw [Lanes.above,force_eq,land_eq,full.eq,d.eq,pack_and lt (full.lt (by decide))]
  refine pack_congr fun i hi ↦ ?_
  have a := h.small i hi
  have b := u.small i hi
  split
  · rw [Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [Nat.zero_mul,Nat.and_zero]
  omega

/-- The larger number in each lane. -/
def larger (x y : ℕ) : ℕ := Matched.force x fun x ↦ Nat.add x (above x y)
/-- The smaller number in each lane. -/
def smaller (x y : ℕ) : ℕ := Matched.force y fun y ↦ Nat.sub y (above x y)

theorem Is.larger {A x y : ℕ} {f g : ℕ → ℕ} (h : Is A x f) (u : Is A y g) (hA : A < 2^191) :
    Is A (larger x y) fun i ↦ max (f i) (g i) := by
  rw [Lanes.larger,force_eq]
  have e := (h.add (h.above u hA hA)).congr (g := fun i ↦ max (f i) (g i)) fun i _ ↦ by omega
  exact ⟨e.eq,fun i hi ↦ max_le (h.small i hi) (u.small i hi)⟩

theorem Is.smaller {A x y : ℕ} {f g : ℕ → ℕ} (h : Is A x f) (u : Is A y g) (hA : A < 2^191) :
    Is A (smaller x y) fun i ↦ min (f i) (g i) := by
  rw [Lanes.smaller,force_eq]
  exact (u.sub (h.above u hA hA) fun i _ ↦ Nat.sub_le _ _).congr fun i _ ↦ by omega

/-! ## Quotients by a number that all lanes share -/

/-- For `r = recip 124 c u`, recover `x*c/u` lane by lane under the bounds in `Is.share`. -/
def share (r x : ℕ) : ℕ := field (Nat.mul x r) 124 68

theorem Is.share {A Q c u x : ℕ} {f : ℕ → ℕ} (h : Is A x f) (hu : 0 < u) (fine : A*u < 2^124)
    (room : A*recip 124 c u < 2^192) (hQ : A*c ≤ Q*u) : Is Q (share (recip 124 c u) x) fun i ↦ f i*c/u := by
  have p := h.mul (recip 124 c u)
  have q := (p.field room (s := 124) (m := 68) (by decide)).congr (g := fun i ↦ f i*c/u) fun i hi ↦ by
    have a := p.small i hi
    rw [divide_exact hu ((Nat.mul_le_mul_right u (h.small i hi)).trans_lt fine),Nat.mod_eq_of_lt]
    rw [← divide_exact hu ((Nat.mul_le_mul_right u (h.small i hi)).trans_lt fine),
      Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 124)]
    exact (a.trans_lt room).trans_eq (by decide)
  refine ⟨q.eq,fun i hi ↦ Nat.div_le_of_le_mul ?_⟩
  rw [Nat.mul_comm u]
  exact (Nat.mul_le_mul_right c (h.small i hi)).trans hQ

/-- For `r = recip 172 1 u`, recover `x/u` using double-width products under the bounds in `Is.divide`. -/
def divide (r x : ℕ) : ℕ := Nat.add
  (Nat.land (Nat.shiftRight (Nat.mul (Nat.land x evens) r) 172) evens)
  (Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight x 192) evens) r) 172) evens) 192)

theorem Is.divide {A Q u x : ℕ} {f : ℕ → ℕ} (h : Is A x f) (hA : A < 2^192) (hu : 0 < u) (fine : A*u < 2^172)
    (room : A*recip 172 1 u < 2^384) (hQ : A ≤ Q*u) (small : Q < 2^192) :
    Is Q (divide (recip 172 1 u) x) fun i ↦ f i/u := by
  have lt := h.lt hA
  have quot : ∀ i < 80, f i/u ≤ Q := fun i hi ↦ Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm u]
    exact (h.small i hi).trans hQ)
  have wide : ∀ i < 40, f (2*i)+2^192*f (2*i+1) < 2^384 := fun i hi ↦ by
    have a := lt (2*i) (by omega)
    have b := lt (2*i+1) (by omega)
    omega
  have part (g : ℕ → ℕ) (hg : ∀ i < 40, g i ≤ A) (q : ∀ i < 40, g i/u ≤ Q) :
      (pack 384 40 g*recip 172 1 u) >>> 172 &&& evens = pack 384 40 fun i ↦ g i/u := by
    rw [evens_eq,← pack_mul,pack_field (by decide)
      fun i hi ↦ (Nat.mul_le_mul_right _ (hg i hi)).trans_lt room]
    refine pack_congr fun i hi ↦ ?_
    rw [divide_exact hu ((Nat.mul_le_mul_right u (hg i hi)).trans_lt fine),Nat.mul_one,Nat.mod_eq_of_lt]
    exact (q i hi).trans_lt small
  have first : x &&& evens = pack 384 40 fun i ↦ f (2*i) := by
    have e := pack_field (w := 384) (n := 40) (s := 0) (m := 192) (by decide) wide
    rw [Nat.shiftRight_zero,← evens_eq,← pack_pair (w := 192) (n := 40) (f := f),← h.eq] at e
    rw [e]
    refine pack_congr fun i hi ↦ ?_
    rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lt _ (by omega))]
  have second : (x >>> 192) &&& evens = pack 384 40 fun i ↦ f (2*i+1) := by
    have e := pack_field (w := 384) (n := 40) (s := 192) (m := 192) (by decide) wide
    rw [← evens_eq,← pack_pair (w := 192) (n := 40) (f := f),← h.eq] at e
    rw [e]
    refine pack_congr fun i hi ↦ ?_
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 192),Nat.div_eq_of_lt (lt _ (by omega)),Nat.zero_add,
      Nat.mod_eq_of_lt (lt _ (by omega))]
  refine ⟨?_,quot⟩
  change (((x &&& evens)*recip 172 1 u) >>> 172 &&& evens)+
    ((((x >>> 192) &&& evens)*recip 172 1 u) >>> 172 &&& evens) <<< 192 = _
  rw [first,second,part _ (fun i hi ↦ h.small _ (by omega)) fun i hi ↦ quot _ (by omega),
    part _ (fun i hi ↦ h.small _ (by omega)) fun i hi ↦ quot _ (by omega),Nat.shiftLeft_eq,
    pack_pair (w := 192) (n := 40) (f := fun i ↦ f i/u),← pack_mul,← pack_add]
  exact pack_congr fun i _ ↦ by ring

end Domino.Motif.Bind.Rule.Lanes
