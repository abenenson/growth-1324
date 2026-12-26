import Growth1324.Upper.Check.Production.Premises.Lookups

/-! `Ready` for the packet, and the tests of presence.

The feature rows of the cache and of the packet are one table, so the row half of `Ready` holds
for all tables. The matrix half is `Cells`, a finite check of 27840 and 7360 cells. It stays a
premise.

`Tab.get`, `File.get` and `Bank.nat` return a default for an absent record. The tests below ask
for the record itself. A stored feature is at least 1, so a feature that is absent is a zero
field, and `filled` finds one with a few operations on the whole part. -/

namespace PacketJoin
open Assembly Sharded PayTab Packed Graph.Binding.KeyPack Word22

variable (X : Tables)

/-! ### Ready -/

/-- Both sides read `features X`. -/
theorem raw_row (i : Fin 16796) : (bank X).rowOK i = true := by
  refine decide_eq_true ?_
  change (Tab.fill (features X) 15 0).get [] 15 i.val = features X i.val
  rw [Tab.read,ite_eq_left (by have := i.isLt; omega),Nat.zero_add]

theorem raw_rows (j : Fin 5) : window (bank X).rowOK j.val = true :=
  (window_iff _).mpr ⟨by have := j.isLt; unfold Graph.Binding.Mask.start; omega,
    fun i _ => raw_row X i⟩

/-- Every row has 26 entries. The bank has no way to hold another length. -/
theorem row_length (i : ℕ) : (features X i).length = 26 := by
  unfold features TableCodec.natRow
  rw [List.length_map,List.length_range]

/-- **The matrix half of `Ready`.** Weights against `H`, `Z` and `eta` of the coefficient file,
close and direct products against the weights. -/
def Cells : Prop := ∀ t, SliceGuard.Runs (matOK (core X t).tier (mat X t))

variable {X}

theorem raw_ready (c : Cells X) : RawJoin.RawReady (bank X) := ⟨raw_rows X,c⟩

/-- **`Ready` for the packet.** The only premise is `Cells`. -/
theorem ready (c : Cells X) : Ready (input X) (cache X) :=
  ⟨Base.five_shared _ (Decode.index_ok X.files (rest X)) (cache X)
    fun i => of_decide_eq_true (raw_row X i),fun t => c t⟩

/-- Nothing weaker is enough. -/
theorem ready_iff : Ready (input X) (cache X) ↔ Cells X := ⟨Ready.cells,ready⟩

/-! ### Stored features -/

/-- No field of `w` among the first `n` of 44 bits is zero, and their top bits are free. -/
def filled (n w : ℕ) : Bool :=
  strict (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 44 n)) 1) (Nat.sub (Nat.pow 2 44) 1)) fun r =>
    strict (Nat.mul (Nat.pow 2 43) r) fun t => strict (Nat.mod w (Nat.pow 2 (Nat.mul 44 n))) fun v =>
      and (Nat.beq (Nat.land v t) 0) (Nat.beq (Nat.land (Nat.sub (Nat.add v t) r) t) t)

theorem digits_add (s n : ℕ) (f g : ℕ → ℕ) :
    digits s n f + digits s n g = digits s n fun i => f i + g i := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [digits]
    rw [← ih]
    ring

theorem top_bit {n j : ℕ} {g : ℕ → ℕ} (h : ∀ i, i < n → g i < 2^44) (hj : j < n) :
    (digits 44 n g).testBit (44*j+43) = (g j).testBit 43 := by
  rw [← digits_read h hj,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  rfl

theorem filled_iff {n w : ℕ} (ok : filled n w = true) {j : ℕ} (hj : j < n) :
    (w >>> (44*j)) % 2^44 ≠ 0 := by
  have geo : (2^(44*n)-1) / (2^44-1) = digits 44 n fun _ => 1 := by
    refine Nat.div_eq_of_eq_mul_left (by norm_num) ?_
    exact ((Fused.geometric 44 1 n).trans (Nat.mul_one _)).symm
  have tops : 2^43 * (digits 44 n fun _ => 1) = digits 44 n fun _ => 2^43 :=
    (digits_const 44 n (2^43)).symm
  unfold filled at ok
  rw [strict_eq,strict_eq,strict_eq] at ok
  change ((Nat.beq ((w % 2^(44*n)) &&& (2^43 * ((2^(44*n)-1) / (2^44-1)))) 0) &&
    Nat.beq (((w % 2^(44*n)) + 2^43 * ((2^(44*n)-1) / (2^44-1)) - (2^(44*n)-1) / (2^44-1)) &&&
      (2^43 * ((2^(44*n)-1) / (2^44-1)))) (2^43 * ((2^(44*n)-1) / (2^44-1)))) = true at ok
  rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq,geo,tops,← digits_fields] at ok
  obtain ⟨low,high⟩ := ok
  have small : ∀ i, i < n → w / 2^(44*i) % 2^44 < 2^44 := fun _ _ => Nat.mod_lt _ (by norm_num)
  have flat : ∀ i, i < n → (fun _ => 2^43 : ℕ → ℕ) i < 2^44 := fun _ _ => by norm_num
  have free : ∀ i, i < n → w / 2^(44*i) % 2^44 < 2^43 := by
    intro i hi
    have b := congrArg (fun v => v.testBit (44*i+43)) low
    simp only [Nat.testBit_and,Nat.zero_testBit] at b
    rw [top_bit small hi,top_bit flat hi,Nat.testBit_two_pow_self,Bool.and_true] at b
    have lt := small i hi
    generalize w / 2^(44*i) % 2^44 = v at b lt ⊢
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at b
    omega
  have sum : (digits 44 n fun i => w / 2^(44*i) % 2^44) + (digits 44 n fun _ => 2^43) -
      (digits 44 n fun _ => 1) = digits 44 n fun i => w / 2^(44*i) % 2^44 + (2^43 - 1) := by
    refine Nat.sub_eq_of_eq_add ?_
    rw [digits_add,digits_add]
    exact digits_congr fun i _ => by omega
  rw [sum] at high
  have b := congrArg (fun v => v.testBit (44*j+43)) high
  simp only [Nat.testBit_and] at b
  rw [top_bit (fun i hi => by have := free i hi; omega) hj,top_bit flat hj,
    Nat.testBit_two_pow_self,Bool.and_true] at b
  have lt := free j hj
  rw [Nat.shiftRight_eq_div_pow]
  generalize w / 2^(44*j) % 2^44 = v at b lt ⊢
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at b
  omega

/-- **All 16796 rows of 26 stored features.** A short bank, a missing part or an absent row
leaves a zero field and is refused. -/
def featuresHere (φ : TableCodec.Bank) : Bool :=
  decide (φ.stride = 44 ∧ φ.total = 26*16796 ∧ 0 < φ.per) &&
    (List.range ((φ.total-1) / φ.per + 1)).all fun p =>
      filled (min φ.per (φ.total - φ.per*p)) (φ.parts.get 0 φ.depth p)

theorem features_here {φ : TableCodec.Bank} (ok : featuresHere φ = true) {i j : ℕ}
    (hi : i < 16796) (hj : j < 26) : φ.nat (26*i+j) ≠ 0 := by
  unfold featuresHere at ok
  rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨s,n,pos⟩,all⟩ := ok
  have lt : 26*i+j < φ.total := by omega
  have div := Nat.div_add_mod (26*i+j) φ.per
  have rem := Nat.mod_lt (26*i+j) pos
  have part : (26*i+j) / φ.per ∈ List.range ((φ.total-1) / φ.per + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have f := filled_iff (all _ part) (j := (26*i+j) % φ.per) (lt_min rem (by omega))
  unfold TableCodec.Bank.nat TableCodec.Bank.part
  rw [ite_eq_left lt,s]
  exact f

/-- So no entry of a feature row is the default 0. -/
theorem entry_here (ok : featuresHere X.φ = true) {i j : ℕ} (hi : i < 16796) (hj : j < 26) :
    ∃ v, (features X i)[j]? = some v ∧ v ≠ 0 := by
  refine ⟨X.φ.nat (26*i+j),?_,features_here ok hi hj⟩
  unfold features TableCodec.natRow
  rw [List.getElem?_map,List.getElem?_range hj]
  rfl

/-! ### Stored walks -/

/-- `Tab.get` without a default. -/
def find {α : Type} : Tab α → ℕ → ℕ → Option α
  | .leaf a, 0, i => if i = 0 then some a else none
  | .node l r, h+1, i => if i < 2^h then find l h i else find r h (i-2^h)
  | _, _, _ => none

/-- The walk of state `i` is stored, under the key `i`. The default walk of an absent record is
well formed, so `walkOK` alone does not ask this. -/
def walkHere {n : ℕ} (t : Tab (PayWalk.Walk n)) (h : ℕ) (i : Fin n) : Bool :=
  match find t h i.val with
  | some w => decide (w.origin = i)
  | none => false

theorem get_find {α : Type} (d : α) (t : Tab α) (h i : ℕ) :
    t.get d h i = (find t h i).getD d := by
  induction t generalizing h i with
  | leaf a =>
    cases h with
    | zero => by_cases z : i = 0 <;> simp [Tab.get,find,z]
    | succ h => rfl
  | node l r left right =>
    cases h with
    | zero => rfl
    | succ h =>
      change (if i < 2^h then l.get d h i else r.get d h (i-2^h)) =
        (if i < 2^h then find l h i else find r h (i-2^h)).getD d
      by_cases z : i < 2^h
      · rw [ite_eq_left z,ite_eq_left z]
        exact left h i
      · rw [ite_eq_right z,ite_eq_right z]
        exact right h (i-2^h)

/-- With both tests, the walk that the payment reads is the stored one. -/
theorem walk_stored {i : Fin 16796} (ok : walkHere X.walks 15 i = true) :
    ∃ w, find X.walks 15 i.val = some w ∧ w.origin = i ∧ walkAt (input X) (cache X) i = w := by
  unfold walkHere at ok
  cases z : find X.walks 15 i.val with
  | none =>
    rw [z] at ok
    exact absurd ok Bool.false_ne_true
  | some w =>
    rw [z] at ok
    have g := fun d => get_find d X.walks 15 i.val
    simp only [z,Option.getD_some] at g
    exact ⟨w,rfl,of_decide_eq_true ok,g _⟩

end PacketJoin
