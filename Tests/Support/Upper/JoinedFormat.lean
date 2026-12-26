import Growth1324.Upper.Check.Keys.JoinedReceipts

/-! No accepted packet is lost by the joined format.

`attach` puts the plan masks and an owner next to the blocks of a packed store. If the store passes
the original key check (`Graph.Binding.check`) and graph row check (`Mask.blocksOK`), the attached
words pass the joined scan, the owner count is exact, and the unused rows pass their own test. -/
namespace Word22
open Packed (digits)

theorem field_bit {w j i : Nat} (hi : i < 22) :
    (field w j).testBit i = w.testBit (22*j+i) := by
  rw [field,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hi,Bool.true_and]

/-- The block fields do not see bits above 175. -/
theorem field_mod {w j : Nat} (hj : j < 8) : field (w % 2^176) j = field w j := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 22
  · rw [field_bit hi,field_bit hi,Nat.testBit_mod_two_pow,
      decide_eq_true (show 22*j+i < 176 by omega),Bool.true_and]
  · have p : 2^22 ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le field_lt p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le field_lt p)]

theorem slide_mod (s w : Nat) : slide s (w % 2^176) = slide s w := by
  rw [slide,slide,Nat.mod_mod,field_mod (by decide)]

variable {x y m o j : Nat}

theorem put_low (hx : x < 2^176) : (x + 2^176*y) % 2^176 = x := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

theorem put_high (hx : x < 2^176) : (x + 2^176*y) >>> 176 = y := by
  rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos 176),
    Nat.div_eq_of_lt hx,Nat.zero_add]

theorem put_tag (hx : x < 2^176) :
    tagBits (x + 2^176*y) j = (y >>> (17*j)) % 2^17 := by
  rw [tagBits,Nat.shiftRight_add,put_high hx]

theorem put_lane {f : Nat → Nat} (hx : x < 2^176) (hf : ∀ i, i < 8 → f i < 2^17) (hj : j < 8) :
    tagBits (x + 2^176 * digits 17 8 f) j = f j := by
  rw [put_tag hx,Nat.shiftRight_eq_div_pow]
  exact digits_read hf hj

/-- The three parts of a row word. -/
theorem put_row (hx : x < 2^176) (hm : m < 2^17) :
    tagBits (x + 2^176*(m + 2^17*o)) 0 = m ∧ (x + 2^176*(m + 2^17*o)) >>> 193 = o := by
  constructor
  · rw [put_tag hx,Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hm]
  · change (x + 2^176*(m + 2^17*o)) >>> (176+17) = o
    rw [Nat.shiftRight_add,put_high hx,Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos 17),Nat.div_eq_of_lt hm,Nat.zero_add]

end Word22

namespace Graph.Binding.KeyPack
open Forest Word22
open Packed (digits)
open Tile (extent census census_add canon canon_extent canon_laid)

variable {S : Store} {p : Mask.Plan} {own : Nat → Nat} {t : Key} {b i : Nat}

/-! ### The mask of a block as 17 bits -/

def maskOf (p : Mask.Plan) (b : Nat) : Nat :=
  p.use b + 2^8 * (p.usc b + 2^8 * (if p.coarse b = true then 1 else 0))

theorem maskOf_spec (hu : p.use b < 256) (hv : p.usc b < 256) :
    maskOf p b < 2^17 ∧ maskOf p b % 2^8 = p.use b ∧ (maskOf p b >>> 8) % 2^8 = p.usc b ∧
      (maskOf p b).testBit 16 = p.coarse b := by
  unfold maskOf
  rw [Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  generalize p.use b = u at hu ⊢
  generalize p.usc b = v at hv ⊢
  cases p.coarse b with
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact ⟨by omega,by omega,by omega,decide_eq_false (by omega)⟩
  | true =>
    rw [ite_eq_left rfl]
    exact ⟨by omega,by omega,by omega,decide_eq_true (by omega)⟩

/-! ### The attached words -/

def attach (S : Store) (p : Mask.Plan) (own : Nat → Nat) : Joint where
  one := fun i => S.one i + 2^176 * maskOf p (S.one i)
  oct := fun a => S.oct a % 2^176 + 2^176 * digits 17 8 fun j => maskOf p (field (S.oct a) j)
  row := fun b => S.row b + 2^176 * (maskOf p b + 2^17 * own b)

/-- What the original receipts say about the store and the plan. -/
structure Passed (S : Store) (p : Mask.Plan) : Prop where
  keys : check (tables S) = true
  rows : Mask.blocksOK (tables S) p false = true

theorem Passed.block (h : Passed S p) (hi : i < 520198) : blk S i < 392348 :=
  (check_words.mp h.keys i hi).1

theorem Passed.masks (h : Passed S p) (hb : b < 392348) :
    0 < p.use b ∧ p.use b < 256 ∧ p.usc b < 256 ∧ S.row b < 2^176 := by
  obtain ⟨_,pos,hu,hv,row,hr,_⟩ := Mask.block_specification (Mask.blocks_iff.mp h.rows b hb)
  refine ⟨pos,hu,hv,?_⟩
  change rowList (S.row b) = some row at hr
  unfold rowList at hr
  split at hr
  next lt => exact lt
  next => contradiction

/-- Reading back the block and the mask of a valid key. -/
theorem attach_key (h : Passed S p) (own : Nat → Nat) (ht : Valid t) :
    tagAt (attach S p own).store t.saved (rank t) = tagAt S t.saved (rank t) ∧
      laneTag (attach S p own) t = maskOf p (blk S (rank t)) := by
  have at' := blk_rank (S := S) ht
  have lt := h.block (rank_lt ht)
  rcases t with ⟨l,x,st⟩
  rcases st with _ | ⟨⟨y,r⟩,st⟩
  · change blk S (rank ⟨l,x,[]⟩) = S.one (rank ⟨l,x,[]⟩) at at'
    rw [at'] at lt ⊢
    have fit : S.one (rank ⟨l,x,[]⟩) < 2^176 := Nat.lt_trans lt (by decide)
    have m := h.masks lt
    have small := (maskOf_spec m.2.1 m.2.2.1).1
    constructor
    · change field (S.one _ + 2^176 * maskOf p (S.one _)) 0 = S.one _
      rw [← field_mod (by decide),put_low fit,field,Nat.mul_zero,Nat.shiftRight_zero,
        Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide))]
    · change tagBits (S.one _ + 2^176 * maskOf p (S.one _)) 0 = maskOf p (S.one _)
      rw [put_tag fit,Nat.mul_zero,Nat.shiftRight_zero,Nat.mod_eq_of_lt small]
  · have hr : r < 8 := ht.1.2.1
    have low : S.oct (rank ⟨l,x,(y,0)::st⟩) % 2^176 < 2^176 := Nat.mod_lt _ (Nat.two_pow_pos 176)
    have lane (j : Nat) (hj : j < 8) :
        maskOf p (field (S.oct (rank ⟨l,x,(y,0)::st⟩)) j) < 2^17 := by
      have v : Valid ⟨l,x,(y,j)::st⟩ := (vary_digit ht ⟨j,hj⟩).1
      have lt := h.block (rank_lt v)
      rw [blk_rank v,tagAt_digit] at lt
      have m := h.masks lt
      exact (maskOf_spec m.2.1 m.2.2.1).1
    constructor
    · change tagAt (attach S p own).store ((y,r)::st) _ = tagAt S ((y,r)::st) _
      rw [tagAt_digit,tagAt_digit]
      change field (S.oct _ % 2^176 + 2^176 * _) r = _
      rw [← field_mod hr,put_low low,field_mod hr]
    · rw [at',laneTag_digit]
      change _ = maskOf p (tagAt S ((y,r)::st) _)
      rw [tagAt_digit]
      exact put_lane low lane hr

theorem attach_blk (h : Passed S p) (own : Nat → Nat) (hi : i < 520198) :
    blk (attach S p own).store i = blk S i := by
  obtain ⟨hk,eq⟩ := rank_unrank hi
  rw [← eq,blk_rank hk,blk_rank hk]
  exact (attach_key h own hk).1

theorem attach_row (h : Passed S p) (own : Nat → Nat) (hb : b < 392348) :
    (attach S p own).row b % 2^176 = S.row b ∧
      tagBits ((attach S p own).row b) 0 = maskOf p b ∧
      (attach S p own).row b >>> 193 = own b := by
  have m := h.masks hb
  have r := put_row (o := own b) m.2.2.2 (maskOf_spec m.2.1 m.2.2.1).1
  exact ⟨put_low m.2.2.2,r.1,r.2⟩

theorem attach_linked (h : Passed S p) (own : Nat → Nat) : Linked p (attach S p own) := by
  have spec (b : Nat) (hb : b < 392348) := maskOf_spec (h.masks hb).2.1 (h.masks hb).2.2.1
  refine ⟨fun b hb => ?_,fun b hb => ?_,fun b hb => ?_⟩
  · rw [(attach_row h own hb).2.1]
    exact (spec b hb).2.1.symm
  · rw [(attach_row h own hb).2.1]
    exact (spec b hb).2.2.1.symm
  · rw [(attach_row h own hb).2.1]
    exact (spec b hb).2.2.2.symm

/-- The tables agree on every checked address, so `hd` moves to the attached store. -/
theorem attach_agree (h : Passed S p) (own : Nat → Nat) :
    Agree (tables S) (tables (attach S p own).store) := by
  refine ⟨fun i hi => ?_,fun b hb => ?_⟩
  · exact congrArg some (attach_blk h own hi).symm
  · change rowList (S.row b) = rowList ((attach S p own).row b % 2^176)
    rw [(attach_row h own hb).1]

/-- The attached store passes the original checks too. -/
theorem attach_passed (h : Passed S p) (own : Nat → Nat) : Passed (attach S p own).store p := by
  have a := attach_agree h own
  exact ⟨a.check_eq.symm.trans h.keys,a.blocksOK_eq.symm.trans h.rows⟩

theorem attach_all (h : Passed S p) (own : Nat → Nat) (hi : i < 520198) :
    JoinAt (attach S p own) p.labc i := by
  have h' := attach_passed h own
  have small : Small (attach S p own).store := fun _ hj => h'.block hj
  have tag (j : Nat) (hj : j < 520198) : laneTag (attach S p own) (unrank j) =
      maskOf p (blk (attach S p own).store j) := by
    obtain ⟨hk,eq⟩ := rank_unrank hj
    have e := (attach_key h own hk).2
    rw [eq] at e
    rw [e,attach_blk h own hj]
  have cp : Copied (attach S p own) := fun j hj =>
    (attach_row h own (small j hj)).2.1.trans (tag j hj).symm
  have word := check_words.mp h'.keys i hi
  obtain ⟨hk,eq⟩ := rank_unrank hi
  have m := h.masks (small i hi)
  have spec := maskOf_spec m.2.1 m.2.2.1
  refine ⟨word,cp i hi,?_,?_⟩
  · rw [tag i hi,spec.2.1]
    exact m.1
  · refine (demand_iff (attach_linked h own) cp small hk word.2.1).mpr fun q => ?_
    have bind := binding h'.keys hk q
    have addr : Bv (tables (attach S p own).store) (rank (unrank i)) =
        blk (attach S p own).store i := congrArg (blk (attach S p own).store) eq
    rw [addr] at bind
    have r := (Mask.slot_checked (Mask.blocks_iff.mp h'.rows _ (small i hi)) bind).1
    rw [tag i hi,spec.2.2.2]
    exact r

/-! ### Owners -/

/-- `own b` is a rank with block `b` when there is one, and at least 520198 otherwise. -/
structure Names (S : Store) (own : Nat → Nat) : Prop where
  hit : ∀ b, own b < 520198 → blk S (own b) = b
  all : ∀ i, i < 520198 → own (blk S i) < 520198

open Classical in
noncomputable def pick (S : Store) (b : Nat) : Nat :=
  if h : ∃ i, i < 520198 ∧ blk S i = b then Classical.choose h else 520198

theorem names_pick (S : Store) : Names S (pick S) := by
  constructor
  · intro b lt
    unfold pick at lt ⊢
    split at lt
    next h =>
      rw [dite_eq_left h]
      exact (Classical.choose_spec h).2
    next => exact absurd lt (Nat.lt_irrefl _)
  · intro i hi
    have h : ∃ j, j < 520198 ∧ blk S j = blk S i := ⟨i,hi,rfl⟩
    unfold pick
    rw [dite_eq_left h]
    exact (Classical.choose_spec h).1

def spareB (own : Nat → Nat) (b : Nat) : Bool := Nat.ble 520198 (own b)

/-- The unused rows, in increasing order. -/
def spare (own : Nat → Nat) (n : Nat) : List Nat := (List.range' 0 n).filter (spareB own)

theorem rising_mono {ys : List Nat} {a c : Nat} (le : a ≤ c) (h : rising c ys = true) :
    rising a ys = true := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    rw [rising,Bool.and_eq_true,Nat.ble_eq] at h ⊢
    exact ⟨Nat.le_trans le h.1,h.2⟩

theorem filter_rising (f : Nat → Bool) (a n : Nat) :
    rising a ((List.range' a n).filter f) = true ∧
      ((List.range' a n).filter f).length = census f a n := by
  induction n generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨up,len⟩ := ih (a+1)
    have cut : census f a (n+1) = census f a 1 + census f (a+1) n := by
      rw [Nat.add_comm n 1,census_add]
    have one : census f a 1 = if f a = true then 1 else 0 := by
      change 0 + (if f (a+0) = true then 1 else 0) = _
      rw [Nat.zero_add,Nat.add_zero]
    have step : List.range' a (n+1) = a :: List.range' (a+1) n := rfl
    rw [step,cut,one]
    cases e : f a with
    | true =>
      rw [List.filter_cons_of_pos e,List.length_cons,len,rising,Bool.and_eq_true,Nat.ble_eq,
        ite_eq_left rfl]
      exact ⟨⟨Nat.le_refl _,up⟩,Nat.add_comm _ _⟩
    | false =>
      rw [List.filter_cons_of_neg (Bool.eq_false_iff.mp e),len,
        ite_eq_right Bool.false_ne_true,Nat.zero_add]
      exact ⟨rising_mono (Nat.le_succ a) up,rfl⟩

theorem census_not (f g : Nat → Bool) (h : ∀ i, f i = !g i) (n : Nat) :
    census f 0 n + census g 0 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tile.census_succ,Tile.census_succ,Nat.zero_add,h n]
    cases g n <;> simp <;> omega

/-- The owners are as many as the used rows. -/
theorem owner_count {J : Joint} (small : Small J.store) (n : Names J.store own)
    (at' : ∀ b, b < 392348 → J.row b >>> 193 = own b)
    (range : ∀ b, own b < 520198 → b < 392348) :
    census (ownB J) 0 520198 = census (fun b => !spareB own b) 0 392348 := by
  let F := (List.range 392348).filter fun b => !spareB own b
  have memF (b : Nat) : b ∈ F ↔ b < 392348 ∧ own b < 520198 := by
    change b ∈ (List.range 392348).filter _ ↔ _
    rw [List.mem_filter,List.mem_range,spareB,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      Nat.ble_eq,Nat.not_le]
  have ownI (i : Nat) (hi : i < 520198) : ownB J i = true ↔ own (blk J.store i) = i := by
    rw [ownB,Nat.beq_eq,at' _ (small i hi)]
  have left : ((owners J 520198).map (blk J.store)).length ≤ F.length := by
    have inj : ∀ x ∈ owners J 520198, ∀ y ∈ owners J 520198,
        blk J.store x = blk J.store y → x = y :=
      fun x hx y hy e => owner_inj (mem_owners.mp hx).2 (mem_owners.mp hy).2 e
    have nd := List.Nodup.map_on inj (List.nodup_range.filter _)
    refine (List.Nodup.subperm nd fun x hx => ?_).length_le
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hi,o⟩ := mem_owners.mp mi
    exact (memF _).mpr ⟨range _ (n.all i hi),n.all i hi⟩
  have right : (F.map own).length ≤ (owners J 520198).length := by
    have inj : ∀ x ∈ F, ∀ y ∈ F, own x = own y → x = y := by
      intro x hx y hy e
      rw [← n.hit x ((memF x).mp hx).2,e]
      exact n.hit y ((memF y).mp hy).2
    have nd := List.Nodup.map_on inj (List.nodup_range.filter _)
    refine (List.Nodup.subperm nd fun x hx => ?_).length_le
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hx
    have lt := ((memF b).mp mb).2
    exact mem_owners.mpr ⟨lt,(ownI _ lt).mpr (congrArg own (n.hit b lt))⟩
  rw [List.length_map] at left right
  have same : (owners J 520198).length = F.length := Nat.le_antisymm left right
  rw [← owners_length,same,Tile.census_range,List.countP_eq_length_filter]

/-- Every accepted pair of graph tables and masks has joined words that pass the scan as
one canonical piece, with an exact count and accepted unused rows. -/
theorem attach_receipts (h : Passed S p) :
    ∃ (J : Joint) (N : Nat) (ys : List Nat), Agree (tables S) (tables J.store) ∧ Linked p J ∧
      joinScan J p.labc 0 canon = some N ∧ chainJ 0 [⟨0,canon,N⟩] 520198 N = true ∧
      N + ys.length = 392348 ∧ rising 0 ys = true ∧ ys.all (restOK J p) = true := by
  have n0 := names_pick S
  have blkJ (i : Nat) (hi : i < 520198) :
      blk (attach S p (pick S)).store i = blk S i := attach_blk h _ hi
  have small : Small (attach S p (pick S)).store :=
    fun _ hi => (attach_passed h (pick S)).block hi
  have n : Names (attach S p (pick S)).store (pick S) := by
    refine ⟨fun b lt => (blkJ _ lt).trans (n0.hit b lt),fun i hi => ?_⟩
    rw [blkJ i hi]
    exact n0.all i hi
  have range (b : Nat) (lt : pick S b < 520198) : b < 392348 := by
    rw [← n0.hit b lt]
    exact h.block lt
  have list := filter_rising (spareB (pick S)) 0 392348
  refine ⟨attach S p (pick S),census (ownB (attach S p (pick S))) 0 520198,
    spare (pick S) 392348,attach_agree h _,attach_linked h _,?_,?_,?_,list.1,?_⟩
  · rw [joinScan_eq]
    refine (planJ_iff Tile.canon_le _).mpr
      ⟨⟨canon_laid.starts,fun i _ u => attach_all h _ (by rw [canon_extent] at u; omega)⟩,?_⟩
    rw [canon_extent]
  · simp only [chainJ,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,canon_extent,Nat.zero_add,
      Nat.sub_self,Nat.le_refl,and_self]
  · rw [owner_count small n (fun b hb => (attach_row h _ hb).2.2) range,spare,list.2]
    exact census_not _ _ (fun _ => rfl) 392348
  · refine List.all_eq_true.mpr fun y hy => ?_
    obtain ⟨hr,hs⟩ := List.mem_filter.mp hy
    have lt : y < 392348 := by
      have g := (List.mem_range'_1.mp hr).2
      omega
    rw [restOK,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,packed_eq,
      (attach_row h (pick S) lt).2.2]
    exact ⟨lt,hs,Mask.blocks_iff.mp (attach_passed h (pick S)).rows y lt⟩

end Graph.Binding.KeyPack

namespace GlobalCheck
open Graph.Binding Graph.Binding.KeyPack

/-- Every accepted packet, without its optional order test, has joined tables that meet
the premises `hd` and `Linked` and all joined receipts. So `Joint` restricts no producer
that the original check accepts. -/
theorem join_lossless (s : Packet) (ok : accept s = true) :
    accept (loosen s) = true ∧ ∃ (J : Joint) (N : ℕ) (ys : List ℕ),
      Agree (loosen s).d (tables J.store) ∧ Linked (loosen s).p J ∧
      joinScan J (loosen s).p.labc 0 Tile.canon = some N ∧
      chainJ 0 [⟨0,Tile.canon,N⟩] 520198 N = true ∧ N + ys.length = 392348 ∧
      rising 0 ys = true ∧ ys.all (restOK J (loosen s).p) = true := by
  have soft := loosen_accept ok
  obtain ⟨_,_,rows⟩ := Mask.split_checks (graph (loosen s) soft)
  have a : Agree s.d (tables (encode s.d)) := encode_agree s ok
  have passed : Passed (encode s.d) s.p :=
    ⟨(accept_packs s ok).1,a.blocksOK_eq.symm.trans rows⟩
  obtain ⟨J,N,ys,b,rest⟩ := attach_receipts passed
  exact ⟨soft,J,N,ys,⟨fun i hi => (a.blocks i hi).trans (b.blocks i hi),
    fun c hc => (a.rows c hc).trans (b.rows c hc)⟩,rest⟩

end GlobalCheck
