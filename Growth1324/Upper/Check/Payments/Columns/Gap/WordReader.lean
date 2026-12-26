import Growth1324.Upper.Check.Payments.Columns.Gap.GapPresence
import Growth1324.Upper.Check.Production.TableReaders
import Growth1324.Upper.Check.Rows.Decode.Bytes

/-! Free-gap columns checked on the packed words themselves.

`GapRow.rowOK` needs a stored row of 26 entries at each site. Here that row is read from the 26
packed columns, so no second copy of the entries is stored. An entry is then a field of its word by
definition. Repacking the first `n` fields recovers the low `480*n` bits. The recorded size of a column then needs two facts:
no entry is larger than the recorded size, and one entry has that size.

A block of sites first cuts its own fields out of each long word and reads only these cuts. No
table occurs in this file and no table is evaluated. -/

namespace GapColumns
open PayWalk PayPack PayBlocks GapRow
open P9Leaf (force field)

noncomputable section

/-! ### The check -/

/-- Reduce every number of a list once and hand the numerals on. -/
def forces {α : Type} : List ℕ → (List ℕ → α) → α
  | [], f => f []
  | x::xs, f => force x fun x => forces xs fun xs => f (x::xs)

/-- The stored row of site `i`: field `i` of each word. -/
def stored (W : List ℕ) (i : ℕ) : List ℕ := W.map fun w => field 480 w i

/-- Every entry of `G` differs from `β` by at most the recorded size of its column. -/
def within (β : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | s::S, g::G => Nat.ble β (Nat.add g s) && (Nat.ble g (Nat.add β s) && within β S G)
  | _, _ => false

/-- `gapOffset` as a natural. -/
def bias : ℕ := Nat.pow 2 374

variable {n : ℕ} (row : Fin n → List ℕ) (walk : Fin n → Walk n) (S W : List ℕ)

/-- One site. `cs` are the cuts of the block and `k` is the place of the site in them. -/
def site (cs : List ℕ) (i : Fin n) (k : ℕ) : Bool :=
  forces (cs.map fun c => field 480 c k) fun g => rowOK row i (walk i) g && within bias S g

/-- The first `r` sites of cut `c`, where a cut has `m` sites. A site past the last one is
refused. -/
def block (m c r : ℕ) : Bool :=
  forces (W.map fun w => field (480*m) w c) fun cs => (List.range r).all fun k =>
    if h : m*c+k < n then site row walk S cs ⟨m*c+k,h⟩ k else false

/-- What the blocks prove for the sites from `a` to `b-1`. -/
def Good (a b : ℕ) : Prop := ∀ i : Fin n, a ≤ i.val → i.val < b →
  rowOK row i (walk i) (stored W i.val) = true ∧ within bias S (stored W i.val) = true

variable {row walk S W}

theorem forces_eq {α : Type} (l : List ℕ) (f : List ℕ → α) : forces l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => rw [forces,Decode.force_eq,ih]

theorem good_of_block {m c r a b : ℕ} (ok : block row walk S W m c r = true) (hr : r ≤ m)
    (ha : m*c = a) (hb : a+r = b) : Good row walk S W a b := by
  intro i lo hi
  rw [block,forces_eq,List.all_eq_true] at ok
  have z := ok (i.val-a) (List.mem_range.mpr (by omega))
  have e : m*c+(i.val-a) = i.val := by omega
  have lt : m*c+(i.val-a) < n := by omega
  have q : (⟨m*c+(i.val-a),lt⟩ : Fin n) = i := Fin.ext e
  have g : ((W.map fun w => field (480*m) w c).map fun c => field 480 c (i.val-a)) =
      stored W i.val := by
    rw [List.map_map]
    refine List.map_congr_left fun w _ => ?_
    have h : 480*(i.val-a)+480 ≤ 480*m := by omega
    change field 480 (field (480*m) w c) (i.val-a) = field 480 w i.val
    rw [Decode.nested h,Decode.field_def,Nat.mul_assoc,← Nat.mul_add,e]
  rw [dite_eq_left lt,q,site,forces_eq,g,Bool.and_eq_true] at z
  exact z

theorem Good.append {a b c : ℕ} (l : Good row walk S W a b) (r : Good row walk S W b c) :
    Good row walk S W a c := fun i lo hi =>
  if h : i.val < b then l i lo h else r i (Nat.le_of_not_lt h) hi

/-! ### Words and sizes -/

theorem word_mod (s n w : ℕ) : w % 2^(s*(n+1)) = w % 2^s + 2^s * ((w >>> s) % 2^(s*n)) := by
  rw [Nat.mul_succ,Nat.add_comm (s*n) s,pow_add,Nat.mod_mul,Nat.shiftRight_eq_div_pow]

/-- Packing the first `n` fields of `w` gives `w` modulo `2^(s*n)`. -/
theorem pack_fields (s n w : ℕ) :
    Packed.pack s n (fun i => ((field s w i : ℕ) : ℤ)) = ((w % 2^(s*n) : ℕ) : ℤ) := by
  induction n generalizing w with
  | zero =>
    rw [Nat.mul_zero,pow_zero,Nat.mod_one]
    rfl
  | succ n ih =>
    have e : (fun i => ((field s w (i+1) : ℕ) : ℤ)) =
        fun i => ((field s (w >>> s) i : ℕ) : ℤ) := by
      funext i
      rw [Decode.field_def,Decode.field_def,← Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm s]
    have z : field s w 0 = w % 2^s := by
      rw [Decode.field_def,Nat.mul_zero,Nat.shiftRight_zero]
    rw [Packed.pack,e,ih,z,word_mod,Nat.cast_add,Nat.cast_mul]

theorem peak_le {f : Packed.Vec} {n : ℕ} {s : ℤ} (h0 : 0 ≤ s) (h : ∀ i, i < n → |f i| ≤ s) :
    peak n f ≤ s := by
  induction n generalizing f with
  | zero => exact h0
  | succ n ih => exact max_le (h 0 (by omega)) (ih fun i hi => h (i+1) (by omega))

theorem le_peak {f : Packed.Vec} {n i : ℕ} (hi : i < n) : |f i| ≤ peak n f := by
  induction n generalizing f i with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rcases i with _|i
    · exact le_max_left _ _
    · exact (ih (f := fun i => f (i+1)) (Nat.lt_of_succ_lt_succ hi)).trans (le_max_right _ _)

theorem peak_eq {f : Packed.Vec} {n i : ℕ} {s : ℤ} (h : ∀ i, i < n → |f i| ≤ s) (hi : i < n)
    (e : |f i| = s) : peak n f = s :=
  le_antisymm (peak_le (e ▸ abs_nonneg (f i)) h) (e ▸ le_peak hi)

theorem cast_bias : ((bias : ℕ) : ℤ) = gapOffset := by decide +kernel

theorem within_get {β : ℕ} {S G : List ℕ} (h : within β S G = true) {j s g : ℕ}
    (hs : S[j]? = some s) (hg : G[j]? = some g) : |(g : ℤ) - (β : ℤ)| ≤ s := by
  induction S generalizing G j with
  | nil => simp at hs
  | cons t S ih =>
    rcases G with _|⟨x,G⟩
    · simp at hg
    have z : (Nat.ble β (Nat.add x t) && (Nat.ble x (Nat.add β t) && within β S G)) = true := h
    rw [Bool.and_eq_true,Bool.and_eq_true] at z
    rcases j with _|j
    · rw [List.getElem?_cons_zero] at hs hg
      obtain rfl := Option.some.inj hs
      obtain rfl := Option.some.inj hg
      have lo : β ≤ x+t := Nat.le_of_ble_eq_true z.1
      have hi : x ≤ β+t := Nat.le_of_ble_eq_true z.2.1
      exact abs_le.mpr ⟨by omega,by omega⟩
    · rw [List.getElem?_cons_succ] at hs hg
      exact ih z.2.2 hs hg

/-! ### One column -/

/-- The 26 words and the 26 sizes of packed columns. -/
def words (C : PayPack.Row) : List ℕ := (List.finRange 26).map fun j => (C j).1.toNat
def sizes (C : PayPack.Row) : List ℕ := (List.finRange 26).map fun j => (C j).2.toNat

theorem fin_get {α : Type} (f : Fin 26 → α) (j : Fin 26) :
    ((List.finRange 26).map f)[j.val]? = some (f j) := by
  rw [List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_finRange]; exact j.isLt),
    List.getElem_finRange]
  rfl

/-- Entry `i` has the recorded size. -/
def hits (β : ℕ) (C : PayPack.Row) (j : Fin 26) (i : ℕ) : Bool :=
  force (field 480 (C j).1.toNat i) fun g => force (C j).2.toNat fun s =>
    Nat.beq g (Nat.add β s) || Nat.beq (Nat.add g s) β

theorem hits_sound {β : ℕ} {C : PayPack.Row} {j : Fin 26} {i : ℕ} (h : hits β C j i = true) :
    |((field 480 (C j).1.toNat i : ℕ) : ℤ) - (β : ℤ)| = ((C j).2.toNat : ℤ) := by
  rw [hits,Decode.force_eq,Decode.force_eq,Bool.or_eq_true] at h
  generalize field 480 (C j).1.toNat i = g at h ⊢
  generalize (C j).2.toNat = s at h ⊢
  rcases h with h | h
  · have e : g = β+s := Nat.eq_of_beq_eq_true h
    rw [show (g : ℤ)-(β : ℤ) = (s : ℤ) by omega]
    exact abs_of_nonneg (Int.natCast_nonneg _)
  · have e : g+s = β := Nat.eq_of_beq_eq_true h
    rw [show (g : ℤ)-(β : ℤ) = -(s : ℤ) by omega,abs_neg]
    exact abs_of_nonneg (Int.natCast_nonneg _)

/-- One entry of a stored row, without its bias. -/
theorem gap_stored (C : PayPack.Row) (j : Fin 26) (i : ℕ) :
    gap (stored (words C)) j.val i = ((field 480 (C j).1.toNat i : ℕ) : ℤ) - (bias : ℤ) := by
  rw [gap,stored,words,List.map_map,fin_get,cast_bias]
  rfl

/-- The whole column is one block of its own fields. -/
theorem parts_of_good {C : PayPack.Row} {j : Fin 26} {k : ℕ}
    (good : Good row walk (sizes C) (words C) 0 n) (hk : k < n) (hit : hits bias C j k = true)
    (pos : 0 ≤ (C j).2) :
    Parts 480 gapOffset (gap (stored (words C)) j.val) (C j).1 0 [(n,(C j).2)] := by
  refine ⟨?_,trivial⟩
  have size : (((C j).2.toNat : ℕ) : ℤ) = (C j).2 := Int.toNat_of_nonneg pos
  have bound (i : ℕ) (hi : i < n) : |gap (stored (words C)) j.val i| ≤ (C j).2 := by
    have z := (good ⟨i,hi⟩ (Nat.zero_le _) hi).2
    rw [gap_stored,← size]
    refine within_get z (j := j.val) (fin_get _ j) ?_
    rw [stored,words,List.map_map]
    exact fin_get _ j
  have top : |gap (stored (words C)) j.val k| = (C j).2 := by
    rw [gap_stored,hits_sound hit,size]
  rw [part,decide_eq_true_eq,build_spec]
  refine Prod.ext ?_ ?_
  · have e : (fun i => gap (stored (words C)) j.val (0+i) + gapOffset) =
        fun i => ((field 480 (C j).1.toNat i : ℕ) : ℤ) := by
      funext i
      rw [Nat.zero_add,gap_stored,cast_bias,sub_add_cancel]
    change Packed.pack 480 n (fun i => gap (stored (words C)) j.val (0+i) + gapOffset) =
      (((C j).1.toNat >>> (480*0) % 2^(480*n) : ℕ) : ℤ)
    rw [e,pack_fields,Nat.mul_zero,Nat.shiftRight_zero]
  · change (peak n fun i => gap (stored (words C)) j.val (0+i)) = (C j).2
    simp only [Nat.zero_add]
    exact peak_eq bound hk top

/-! ### Equal feature rows -/

/-- The first `k` fields of `v`, at `s` bits, are exactly the entries of a row. -/
def same (s : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, 0 => true
  | x::xs, v, k+1 => Nat.beq x (Nat.mod v (Nat.pow 2 s)) && same s xs (Nat.shiftRight v s) k
  | _, _, _ => false

theorem same_sound {s : ℕ} {xs : List ℕ} {v k : ℕ} (h : same s xs v k = true) :
    xs = (List.range k).map fun j => field s v j := by
  induction k generalizing xs v with
  | zero =>
    rcases xs with _|⟨x,xs⟩
    · rfl
    · exact absurd h Bool.false_ne_true
  | succ k ih =>
    rcases xs with _|⟨x,xs⟩
    · exact absurd h Bool.false_ne_true
    have z : (Nat.beq x (v % 2^s) && same s xs (v >>> s) k) = true := h
    rw [Bool.and_eq_true] at z
    have head : field s v 0 = v % 2^s := by
      rw [Decode.field_def,Nat.mul_zero,Nat.shiftRight_zero]
    have tail : ((fun j => field s v j) ∘ Nat.succ) = fun j => field s (v >>> s) j := by
      funext j
      change field s v (j+1) = field s (v >>> s) j
      rw [Decode.field_def,Decode.field_def,← Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm s]
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,head,tail,← ih z.2,
      Nat.eq_of_beq_eq_true z.1]

/-- Cuts `c` to `c+q-1` of the feature word `w`, 64 sites each, against the feature rows. -/
def rowsSame (row : Fin n → List ℕ) (w c q : ℕ) : Bool := (List.range q).all fun d =>
  force (field (1144*64) w (c+d)) fun v => (List.range 64).all fun k =>
    if h : 64*(c+d)+k < n then force (field 1144 v k) fun u => same 44 (row ⟨64*(c+d)+k,h⟩) u 26
      else true

theorem rowsSame_sound {w c q : ℕ} (ok : rowsSame row w c q = true) (i : Fin n)
    (lo : 64*c ≤ i.val) (hi : i.val < 64*(c+q)) :
    row i = (List.range 26).map fun j => field 44 w (26*i.val+j) := by
  have a := List.all_eq_true.mp ok (i.val/64-c) (List.mem_range.mpr (by omega))
  have e : c+(i.val/64-c) = i.val/64 := by omega
  rw [e,Decode.force_eq,List.all_eq_true] at a
  have b := a (i.val%64) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have f : 64*(i.val/64)+i.val%64 = i.val := Nat.div_add_mod _ _
  have lt : 64*(i.val/64)+i.val%64 < n := by omega
  have q : (⟨64*(i.val/64)+i.val%64,lt⟩ : Fin n) = i := Fin.ext f
  rw [dite_eq_left lt,Decode.force_eq,q] at b
  rw [same_sound b]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  have hk : i.val%64 < 64 := Nat.mod_lt _ (by omega)
  have u : 1144*(i.val%64)+44*j = 44*(26*(i.val%64)+j) := by omega
  rw [Decode.nested (by omega : 44*j+44 ≤ 1144),u,← Decode.field_def,
    Decode.nested (by omega : 44*(26*(i.val%64)+j)+44 ≤ 1144*64),Decode.field_def]
  exact congrArg (fun x => (w >>> x) % 2^44) (by omega)

theorem field_low {s m p q i : ℕ} (hp : p < 2^(s*m)) (hi : i < m) :
    field s (p + 2^(s*m) * q) i = field s p i := by
  rw [Decode.field_def,Decode.field_def,Nat.add_comm]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_mul_add q hp]
  by_cases hk : k < s
  · have a : s*i+s ≤ s*m := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left s hi
    rw [ite_eq_left (by omega : s*i+k < s*m)]
  · simp only [decide_eq_false hk,Bool.false_and]

theorem field_high {s m p q i : ℕ} (hp : p < 2^(s*m)) :
    field s (p + 2^(s*m) * q) (m+i) = field s q i := by
  rw [Decode.field_def,Decode.field_def,Nat.mul_add,Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow _ (s*m),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hp,Nat.zero_add]

/-- Three parts of a bank as one word, `m` fields of 44 bits to a part. -/
def joined (m p0 p1 p2 : ℕ) : ℕ :=
  let b := Nat.pow 2 (Nat.mul 44 m)
  Nat.add p0 (Nat.mul b (Nat.add p1 (Nat.mul b p2)))

theorem joined_eq (m p0 p1 p2 : ℕ) :
    joined m p0 p1 p2 = p0 + 2^(44*m) * (p1 + 2^(44*m) * p2) := rfl

/-- A part has no bits past its last field. -/
def short (m p : ℕ) : Bool := Nat.ble (Nat.succ p) (Nat.pow 2 (Nat.mul 44 m))

theorem short_sound {m p : ℕ} (h : short m p = true) : p < 2^(44*m) := Nat.le_of_ble_eq_true h

/-- The bank reads the fields of the joined word. -/
theorem bank_nat {m t p0 p1 p2 i : ℕ} (h0 : short m p0 = true) (h1 : short m p1 = true)
    (hi : i < t) (ht : t ≤ 3*m) :
    TableCodec.Bank.nat ⟨44,m,t,0,2,.node (.node (.leaf p0) (.leaf p1))
      (.node (.leaf p2) (.leaf 0))⟩ i = field 44 (joined m p0 p1 p2) i := by
  have hm : 0 < m := by omega
  rw [joined_eq,TableCodec.Bank.nat,ite_eq_left hi,TableCodec.Bank.part]
  dsimp only
  rcases Nat.lt_or_ge i m with a | a
  · rw [Nat.div_eq_of_lt a,Nat.mod_eq_of_lt a,field_low (short_sound h0) a]
    rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [field_high (short_sound h0),Nat.add_div_left _ hm,Nat.add_mod_left]
  rcases Nat.lt_or_ge k m with b | b
  · rw [Nat.div_eq_of_lt b,Nat.mod_eq_of_lt b,field_low (short_sound h1) b]
    rfl
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le b
  have c : l < m := by omega
  rw [field_high (short_sound h1),Nat.add_div_left _ hm,Nat.add_mod_left,Nat.div_eq_of_lt c,
    Nat.mod_eq_of_lt c]
  rfl

end
end GapColumns
