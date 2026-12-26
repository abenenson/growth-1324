import Growth1324.Upper.Keys.Masks.KeySpecification
import Growth1324.Upper.Keys.Scan.Fields

/-! The key check (`Graph.Binding.check`) with one decode for each group of eight keys that differ
only in the nearest reserve. The block table is stored as one word per group. Each row is one word.
`check_words` is an equivalence with the existing `check`.

With `Small S` and in-range ranks, `key_iff` compares the two tests at one key. They agree
on one interval with the same verdict. -/
namespace Graph.Binding.KeyPack
open Forest Word22
open Packed (digits digits_lt)

/-- `one` holds the block of a key with an empty stack. `oct a` holds the eight
blocks at ranks `a … a+7`. `row b` holds the eight shifted entries of row `b`. -/
structure Store where
  one : Nat → Nat
  oct : Nat → Nat
  row : Nat → Nat

variable {S : Store} {k t : Key} {a b i l r s : Nat}

def tagAt (S : Store) (st : Stack) (i : Nat) : Nat :=
  match st with
  | [] => S.one i
  | (_,r)::_ => field (S.oct (i-r)) r

def blk (S : Store) (i : Nat) : Nat := tagAt S (operands i).saved i

def rowList (w : Nat) : Option (List Int) :=
  if w < 2^176 then some (List.ofFn fun j : Fin 8 => ((field w j.val : Nat) : Int) - 6918)
  else none

/-- The unchanged table interface, for the unchanged specification. -/
def tables (S : Store) : Tables := ⟨fun i => some (blk S i),fun b => rowList (S.row b)⟩

theorem blk_rank (h : Valid k) : blk S (rank k) = tagAt S k.saved (rank k) := by
  rw [blk,shape_unrank,unrank_rank h]
  rfl

theorem tagAt_digit (l : Nat) (x y : Forest) (st : Stack) (r : Nat) :
    tagAt S ((y,r)::st) (rank ⟨l,x,(y,r)::st⟩) =
      field (S.oct (rank ⟨l,x,(y,0)::st⟩)) r := by
  rw [tagAt,rank_digit l x y st r,Nat.add_sub_cancel]

/-! ### Expected rows -/

def num (S : Store) : Next → Nat
  | .done l => 6918 - l
  | .go t s => 6919 + 8 * tagAt S t.saved (rank t) + s

def want (S : Store) (w : Window) (r : Nat) : Nat :=
  match w with
  | .finish l => 6918 - l
  | .fixed t => 6919 + 8 * tagAt S t.saved (rank t)
  | .entry t s => 6919 + 8 * tagAt S t.saved (rank t) + min 7 (s+r)
  | .digit l x y st s => 6919 + 8 * field (S.oct (rank ⟨l,x,(y,0)::st⟩)) (min 7 (s+r))

theorem want_num (w : Window) (r : Fin 8) : want S w r.val = num S (w.atReserve r) := by
  cases w with
  | digit l x y st s => simp only [want,Window.atReserve,num,tagAt_digit,Nat.add_zero]
  | finish l => rfl
  | fixed t => rfl
  | entry t s => rfl

def tgt (S : Store) : Window → Nat
  | .finish l => (6918 - l) * ones
  | .fixed t => (6919 + 8 * tagAt S t.saved (rank t)) * ones
  | .entry t s => (6919 + 8 * tagAt S t.saved (rank t)) * ones + ramp s
  | .digit l x y st s => 6919 * ones + 8 * slide s (S.oct (rank ⟨l,x,(y,0)::st⟩))

theorem tgt_digits (w : Window) (h : w.base < 8) : tgt S w = digits 22 8 (want S w) := by
  cases w with
  | finish l => exact (digits_const 22 8 _).symm
  | fixed t => exact (digits_const 22 8 _).symm
  | entry t s =>
    have e := digits_affine 22 8 (6919 + 8 * tagAt S t.saved (rank t)) 1 (fun r => min 7 (s+r))
    simp only [Nat.one_mul] at e
    exact e.symm
  | digit l x y st s =>
    change s < 8 at h
    rw [tgt,slide_eq h]
    exact (digits_affine 22 8 6919 8 (fun r =>
      field (S.oct (rank ⟨l,x,(y,0)::st⟩)) (min 7 (s+r)))).symm

def EndOK : Window → Prop
  | .finish l => l ≤ 6918
  | _ => True

theorem end_done {w : Window} {q : Fin 8} (h : EndOK w) (e : w.atReserve q = .done l) :
    l ≤ 6918 := by
  cases w <;> cases e
  exact h

theorem end_of {w : Window} (h : ∀ (q : Fin 8) l, w.atReserve q = .done l → l ≤ 6918) :
    EndOK w := by
  cases w with
  | finish l => exact h 0 l rfl
  | fixed t => trivial
  | entry t s => trivial
  | digit l x y st s => trivial

/-- The local law. It bounds the source block only. A target block may be
unbounded here, because every target is itself a source elsewhere. -/
def WordAt (S : Store) (i : Nat) : Prop :=
  blk S i < 392348 ∧ EndOK (window (unrank i)) ∧
    S.row (blk S i) = tgt S (window (unrank i))

def Small (S : Store) : Prop := ∀ i, i < 520198 → blk S i < 392348

/-- The clause of `Conforms` at one key. -/
def KeyLaw (d : Tables) (k : Key) : Prop :=
  HasBlock d (rank k) ∧
    ∃ row, d.rows (Bv d (rank k)) = some row ∧ row.length = 8 ∧
      ∀ r : Fin 8, let dest := stop k r.val
        row[r.val]? = some (code d dest) ∧ Backed d dest ∧
          -6918 ≤ code d dest ∧ code d dest ≤ 3138784

theorem target_value (small : Small S) {e : Next} (step : StepSpec k e)
    (fin : ∀ l, e = .done l → l ≤ 6918) :
    num S e ≤ 3145702 ∧ ((num S e : Nat) : Int) - 6918 = code (tables S) e ∧
      Backed (tables S) e ∧ -6918 ≤ code (tables S) e ∧ code (tables S) e ≤ 3138784 := by
  cases e with
  | done l =>
    have h := fin l rfl
    simp only [num,code,finish,Backed]
    omega
  | go t s =>
    obtain ⟨ht,_,hs,_⟩ := step
    have lt := small _ (rank_lt ht)
    have eq : Bv (tables S) (rank t) = blk S (rank t) := rfl
    have back : Backed (tables S) (.go t s) := ⟨ht,⟨rank_lt ht,rfl,lt⟩,hs⟩
    have val : code (tables S) (.go t s) = ((1 + 8 * blk S (rank t) + s : Nat) : Int) := by
      rw [code,eq,jump]
    have n : num S (.go t s) = 6919 + 8 * blk S (rank t) + s := by rw [num,blk_rank ht]
    rw [val,n]
    exact ⟨by omega,by omega,back,by omega,by omega⟩

theorem read_row {w : Nat} {f : Nat → Nat} (hf : ∀ i, i < 8 → f i < 2^22)
    (e : w = digits 22 8 f) :
    ∃ row, rowList w = some row ∧ row.length = 8 ∧
      ∀ q : Fin 8, row[q.val]? = some (((f q.val : Nat) : Int) - 6918) := by
  subst e
  have lt : digits 22 8 f < 2^176 := digits_lt hf
  refine ⟨List.ofFn fun j : Fin 8 => ((field (digits 22 8 f) j.val : Nat) : Int) - 6918,
    by rw [rowList,ite_eq_left lt],List.length_ofFn,fun q => ?_⟩
  rw [List.getElem?_ofFn,dite_eq_left q.isLt]
  exact congrArg (fun z : Nat => some ((z : Int) - 6918)) (field_digits hf q.isLt)

/-! ### One key, both formats -/

theorem law_of_word (small : Small S) (hk : Valid k) (w : WordAt S (rank k)) :
    KeyLaw (tables S) k := by
  obtain ⟨hb,he,hw⟩ := w
  rw [unrank_rank hk] at he hw
  have wb := window_bound hk
  have good (q : Fin 8) := target_value small (wb.2 q) fun _ e => end_done he e
  have fit (j : Nat) (hj : j < 8) : want S (window k) j < 2^22 := by
    have g := (good ⟨j,hj⟩).1
    rw [← want_num] at g
    change want S (window k) j ≤ 3145702 at g
    omega
  obtain ⟨row,e,len,get⟩ := read_row fit (hw.trans (tgt_digits _ wb.1))
  refine ⟨⟨rank_lt hk,rfl,hb⟩,row,e,len,fun q => ?_⟩
  obtain ⟨_,val,back,lo,up⟩ := good q
  rw [← want_num] at val
  rw [window_stop] at val back lo up
  exact ⟨(get q).trans (congrArg some val),back,lo,up⟩

theorem word_of_law (small : Small S) (hi : i < 520198)
    (law : KeyLaw (tables S) (unrank i)) : WordAt S i := by
  obtain ⟨hk,eq⟩ := rank_unrank hi
  have wb := window_bound hk
  obtain ⟨_,row,hr,_,ok⟩ := law
  rw [eq] at hr
  change rowList (S.row (blk S i)) = some row at hr
  have fin : EndOK (window (unrank i)) := by
    refine end_of fun q l e => ?_
    rw [window_stop] at e
    have back := (ok q).2.1
    rw [e] at back
    exact back
  refine ⟨small i hi,fin,?_⟩
  unfold rowList at hr
  split at hr
  next lt =>
    have er := Option.some.inj hr
    have same (j : Nat) (hj : j < 8) :
        field (S.row (blk S i)) j = want S (window (unrank i)) j := by
      have read := (ok ⟨j,hj⟩).1
      have val := (target_value small (wb.2 ⟨j,hj⟩) fun _ e => end_done fin e).2.1
      rw [window_stop] at val
      rw [← er,List.getElem?_ofFn,dite_eq_left hj,Option.some.injEq,← val,
        ← window_stop,← want_num] at read
      change ((field (S.row (blk S i)) j : Nat) : Int) - 6918 =
        ((want S (window (unrank i)) j : Nat) : Int) - 6918 at read
      omega
    exact (Nat.mod_eq_of_lt lt).symm.trans ((word_fields _).symm.trans
      ((digits_congr same).trans (tgt_digits _ wb.1).symm))
  next => contradiction

theorem word_conforms (all : ∀ i, i < 520198 → WordAt S i) : Conforms (tables S) := by
  intro k hk
  exact law_of_word (fun i hi => (all i hi).1) hk (all _ (rank_lt hk))

theorem conforms_word (good : Conforms (tables S)) (hi : i < 520198) : WordAt S i := by
  exact word_of_law (fun _ h => (all_blocks good h).2.2) hi (good _ (rank_unrank hi).1)

/-- The packed law is the old global check, for every store. -/
theorem check_words : check (tables S) = true ↔ ∀ i, i < 520198 → WordAt S i := by
  exact check_iff.trans ⟨fun g _ hi => conforms_word g hi,word_conforms⟩

theorem span_reads {d : Tables} (blocks : ∀ i, i < 520198 → HasBlock d i) {a n : Nat}
    (ha : a+n ≤ 520198) : ∃ xs, readSpan d a n = some xs := by
  induction n generalizing a with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨hi,e,lt⟩ := blocks a (by omega)
    obtain ⟨ys,hy⟩ := ih (a := a+1) (by omega)
    refine ⟨Bv d a :: ys,?_⟩
    simp only [readSpan,fetchBlock,hi,e,lt,hy,ite_true]

/-- Completeness of the old test at one key. Only the blocks must be total. -/
theorem law_accepts {d : Tables} (blocks : ∀ i, i < 520198 → HasBlock d i) (hk : Valid k)
    (law : KeyLaw d k) : keyOK d (rank k) = true := by
  obtain ⟨⟨hr,hb,lt⟩,row,he,size,ok⟩ := law
  have src : fetchBlock d (rank k) = some (Bv d (rank k)) := by
    simp only [fetchBlock,hr,hb,lt,ite_true]
  have dest : fetchRow d (Bv d (rank k)) = some row := by
    simp only [fetchRow,lt,he,size,ite_true]
  obtain ⟨xs,hxs⟩ := span_reads blocks (window_range hk)
  have hw : fetchWindow d (win (rank k)) = some xs := by
    rw [fetchWindow,ite_eq_left ⟨window_width hk,window_range hk⟩,hxs]
  simp only [keyOK,src,dest,hw,choices,List.all_eq_true]
  intro r _
  obtain ⟨e,_,l,u⟩ := ok r
  unfold compareAt
  rw [(predict_spec hk hw r).1,e]
  exact decide_eq_true ⟨l,u,rfl⟩

/-- With every block bounded, the old key test and the packed law agree at each key.
Without `Small` they can differ, because the old test also bounds the targets. -/
theorem key_iff (small : Small S) (hi : i < 520198) :
    keyOK (tables S) i = true ↔ WordAt S i := by
  obtain ⟨hk,eq⟩ := rank_unrank hi
  have move : keyOK (tables S) (rank (unrank i)) = keyOK (tables S) i :=
    congrArg (keyOK (tables S)) eq
  constructor
  · intro h
    exact word_of_law small hi (keyOK_sound hk (move.trans h))
  · intro w
    have w' : WordAt S (rank (unrank i)) := by
      rw [eq]
      exact w
    exact move.symm.trans
      (law_accepts (fun j hj => ⟨hj,rfl,small j hj⟩) hk (law_of_word small hk w'))

/-! ### Executable tests

`D` and `R` stand for `operands` and `within`. `Growth1324.Upper.Keys.Scan.RankMemo` supplies table
versions with proved function equalities, so each result transfers by rewriting. -/

variable (D : Nat → Key) (R : Key → Nat)

def put (S : Store) (start : Nat) (t : Key) : Nat := tagAt S t.saved (start + R t)

def fast (S : Store) (i start : Nat) : Window → Nat
  | .finish _ => (6918 - (unrank i).label) * ones
  | .fixed t => (6919 + 8 * put R S start t) * ones
  | .entry t s => (6919 + 8 * put R S start t) * ones + ramp s
  | .digit l x y st s => 6919 * ones + 8 * slide s (S.oct (start + R ⟨l,x,(y,0)::st⟩))

def endB (i : Nat) : Window → Bool
  | .finish _ => Nat.ble (unrank i).label 6918
  | _ => true

/-- The canonical plan uses this test on the 30,630 bare ranks. It also works at any in-range rank. -/
def single (S : Store) (i : Nat) : Bool :=
  let k := D i
  strict (i - R k) fun start => strict (tagAt S k.saved i) fun b =>
    Nat.blt b 392348 && (endB i (window k) && Nat.beq (S.row b) (fast R S i start (window k)))

theorem within_kind (l : Nat) (x : Forest) (st : Stack) :
    within ⟨kind l,x,st⟩ = within ⟨l,x,st⟩ := shape_within ⟨l,x,st⟩

theorem fast_key (h : Valid k) (e : unrank i = k) :
    fast within S i (offset k.label) (window (shape k)) = tgt S (window k) ∧
      (endB i (window (shape k)) = true ↔ EndOK (window k)) := by
  rcases k with ⟨l,f,st⟩
  cases f with
  | z => exact absurd rfl (proper_active h.1)
  | n x y =>
    cases y with
    | n a b => cases x <;> simp [shape,window,fast,put,tgt,within_kind,rank,endB,EndOK]
    | z =>
      cases st with
      | nil => cases x <;> simp [shape,window,fast,put,tgt,within_kind,rank,endB,EndOK,e]
      | cons fr st =>
        obtain ⟨y,s⟩ := fr
        cases x <;> simp [shape,window,fast,put,tgt,within_kind,rank,endB,EndOK]

theorem single_iff (hi : i < 520198) : single operands within S i = true ↔ WordAt S i := by
  obtain ⟨hk,eq⟩ := rank_unrank hi
  have start : i - within (shape (unrank i)) = offset (unrank i).label := by
    rw [shape_within]
    change offset (unrank i).label + within (unrank i) = i at eq
    omega
  obtain ⟨val,fin⟩ := fast_key (S := S) (i := i) hk rfl
  have tag : tagAt S (shape (unrank i)).saved i = blk S i := by rw [blk,shape_unrank]
  simp only [single,strict_eq,shape_unrank,start,tag,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,
    val,fin,WordAt]

/-! ### One decode for eight keys -/

theorem low_local (l : Nat) (x y : Forest) (st : Stack) (r : Nat) :
    localRank l x ((y,r)::st) = localRank l x ((y,0)::st) + r := by
  simp only [localRank,Nat.add_zero,Nat.add_assoc]

/-- The rank of a key with a nonempty stack, one level unfolded. -/
theorem rank_cons (l : Nat) (x y : Forest) (st : Stack) (r : Nat) :
    rank ⟨l,x,(y,r)::st⟩ =
      offset l + total (layer (kind l)) (weight ⟨l,x,(y,r)::st⟩) +
        catalan (vertices x + weight ⟨l,y,st⟩ + 1 - kind l) +
        total (widths (layer (kind l)) (vertices x + weight ⟨l,y,st⟩)) (vertices x - 1) +
        (localRank l y st * catalan (vertices x) + rankF x) * 8 + r := by
  simp only [rank,within,localRank]
  omega

/-- Changing the reserve one frame deeper moves the rank by a fixed stride. -/
theorem stride (l : Nat) (p q y : Forest) (st : Stack) (r : Nat) :
    rank ⟨l,p,(q,0)::(y,r)::st⟩ =
      rank ⟨l,p,(q,0)::(y,0)::st⟩ + 8 * catalan (vertices p) * r := by
  have inner : weight ⟨l,q,(y,r)::st⟩ = weight ⟨l,q,(y,0)::st⟩ := rfl
  have outer : weight ⟨l,p,(q,0)::(y,r)::st⟩ = weight ⟨l,p,(q,0)::(y,0)::st⟩ := rfl
  rw [rank_cons l p q ((y,r)::st) 0,rank_cons l p q ((y,0)::st) 0,low_local l q y st r,
    inner,outer]
  ring

/-- The four shapes of an octet. Every shared value is reduced once, before the
continuation sees it. -/
def lanes (S : Store) (start l : Nat) (y : Forest) (st : Stack) (f : Forest)
    (K : (Nat → Nat) → Bool) : Bool :=
  match f with
  | .z => false
  | .n .z .z => strict (put R S start ⟨l,y,st⟩) fun b =>
      K fun r => (6919 + 8 * b) * ones + ramp r
  | .n .z (.n c d) => strict (S.oct (start + R ⟨l,.n c d,(y,0)::st⟩)) fun g =>
      K fun r => (6919 + 8 * field g r) * ones + ramp 0
  | .n (.n a b) .z => strict (S.oct (start + R ⟨l,.n a b,(y,0)::st⟩)) fun g =>
      K fun r => 6919 * ones + 8 * slide r g
  | .n (.n a b) (.n c d) =>
      strict (start + R ⟨l,.n a b,(.n c d,0)::(y,0)::st⟩) fun T =>
        strict (8 * catalan (vertices (.n a b))) fun h =>
          K fun r => 6919 * ones + 8 * slide 0 (S.oct (T + h * r))

theorem lanes_eq (L : Nat) (y : Forest) (st : Stack) {x : Forest} (hx : x ≠ .z)
    (K : (Nat → Nat) → Bool) :
    lanes within S (offset L) (kind L) y st x K =
      K fun r => tgt S (window ⟨L,x,(y,r)::st⟩) := by
  cases x with
  | z => exact absurd rfl hx
  | n p q =>
    cases p with
    | z =>
      cases q with
      | z => simp only [lanes,strict_eq,window,tgt,put,within_kind,rank]
      | n c d =>
        simp only [lanes,strict_eq,window,tgt,within_kind]
        refine congrArg K (funext fun r => ?_)
        rw [tagAt_digit]
        rfl
    | n a b =>
      cases q with
      | z => simp only [lanes,strict_eq,window,tgt,within_kind,rank]
      | n c d =>
        simp only [lanes,strict_eq,window,tgt,within_kind]
        refine congrArg K (funext fun r => ?_)
        rw [stride]
        rfl

/-- A head that is not at reserve zero is rejected. -/
def octet (S : Store) (a : Nat) : Bool :=
  match D a with
  | ⟨l,x,(y,0)::st⟩ =>
    strict (a - R ⟨l,x,(y,0)::st⟩) fun start => strict (S.oct a) fun g =>
      lanes R S start l y st x fun f => each (fun r => strict (field g r) fun b =>
        Nat.blt b 392348 && Nat.beq (S.row b) (f r)) 8
  | _ => false

def Head (a : Nat) : Prop := ∃ l x y st, unrank a = ⟨l,x,(y,0)::st⟩

theorem end_frame {x : Forest} (hx : x ≠ .z) (l r : Nat) (y : Forest) (st : Stack) :
    EndOK (window ⟨l,x,(y,r)::st⟩) := by
  cases x with
  | z => exact absurd rfl hx
  | n p q => cases p <;> cases q <;> trivial

theorem octet_iff (ha : a < 520198) : octet operands within S a = true ↔
    Head a ∧ ∀ r, r < 8 → WordAt S (a+r) := by
  obtain ⟨hk,eq⟩ := rank_unrank ha
  obtain ⟨k,e⟩ : ∃ k, unrank a = k := ⟨_,rfl⟩
  rw [e] at hk eq
  rw [octet,shape_unrank,e,Head,e]
  rcases k with ⟨L,x,st⟩
  cases st with
  | nil => simp [shape]
  | cons fr st =>
    obtain ⟨y,s⟩ := fr
    cases s with
    | succ s => simp [shape]
    | zero =>
      have hx : x ≠ .z := proper_active hk.1
      have start : a - within ⟨kind L,x,(y,0)::st⟩ = offset L := by
        have h := eq
        change offset L + within ⟨L,x,(y,0)::st⟩ = a at h
        rw [within_kind]
        omega
      have key (r : Nat) (hr : r < 8) : unrank (a+r) = ⟨L,x,(y,r)::st⟩ := by
        have v : Valid ⟨L,x,(y,r)::st⟩ := (vary_digit hk ⟨r,hr⟩).1
        have u := unrank_rank v
        rw [rank_digit,eq] at u
        exact u
      have tag (r : Nat) (hr : r < 8) : blk S (a+r) = field (S.oct a) r := by
        rw [blk,shape_unrank,key r hr]
        change field (S.oct (a+r-r)) r = _
        rw [Nat.add_sub_cancel]
      change (strict (a - within ⟨kind L,x,(y,0)::st⟩) fun start => strict (S.oct a) fun g =>
        lanes within S start (kind L) y st x fun f => each (fun r =>
          strict (field g r) fun b => Nat.blt b 392348 && Nat.beq (S.row b) (f r)) 8) = true ↔ _
      simp only [strict_eq,start,lanes_eq L y st hx,each_iff,Bool.and_eq_true,Nat.blt_eq,
        Nat.beq_eq]
      constructor
      · intro h
        refine ⟨⟨L,x,y,st,rfl⟩,fun r hr => ?_⟩
        obtain ⟨hb,hw⟩ := h r hr
        unfold WordAt
        rw [tag r hr,key r hr]
        exact ⟨hb,end_frame hx L r y st,hw⟩
      · rintro ⟨_,h⟩ r hr
        have w := h r hr
        unfold WordAt at w
        rw [tag r hr,key r hr] at w
        exact ⟨w.1,w.2.2⟩

/-! ### Shard summaries

A summary is an interval for a fixed store `S`. It needs no plan or order argument, so shards can
be cut anywhere between octets and joined without data. -/

def Span (S : Store) (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → WordAt S i

theorem Span.join {c : Nat} (h : Span S a b) (g : Span S b c) : Span S a c := by
  intro i l u
  by_cases e : i < b
  · exact h i l e
  · exact g i (by omega) u

variable {D R} {f n : Nat}

theorem singles_iff (hD : D = operands) (hR : R = within) (fuel : n ≤ 2^f)
    (le : a+n ≤ 520198) :
    checkRange (fun i => strict i (single D R S)) f a n = true ↔ Span S a (a+n) := by
  subst hD
  subst hR
  simp only [checkRange_iff,strict_eq]
  exact ⟨fun h i l u => (single_iff (by omega)).mp (h.2 i l u),
    fun h => ⟨fuel,fun i l u => (single_iff (by omega)).mpr (h i l u)⟩⟩

theorem octets_iff (hD : D = operands) (hR : R = within) (fuel : n ≤ 2^f)
    (le : a+8*n ≤ 520198) :
    checkRange (fun j => strict (a+8*j) (octet D R S)) f 0 n = true ↔
      (∀ j, j < n → Head (a+8*j)) ∧ Span S a (a+8*n) := by
  subst hD
  subst hR
  simp only [checkRange_iff,strict_eq]
  constructor
  · rintro ⟨_,h⟩
    have here (j : Nat) (hj : j < n) :=
      (octet_iff (S := S) (a := a+8*j) (by omega)).mp (h j (Nat.zero_le _) (by omega))
    refine ⟨fun j hj => (here j hj).1,fun i l u => ?_⟩
    have w := (here ((i-a)/8) (by omega)).2 ((i-a)%8) (by omega)
    rw [show a + 8*((i-a)/8) + (i-a)%8 = i by omega] at w
    exact w
  · rintro ⟨hh,hs⟩
    exact ⟨fuel,fun j _ hj => (octet_iff (by omega)).mpr
      ⟨hh j (by omega),fun r hr => hs _ (by omega) (by omega)⟩⟩

/-- The old scan of one interval, for a store with bounded blocks. -/
theorem keys_iff (small : Small S) (fuel : n ≤ 2^f) (le : a+n ≤ 520198) :
    checkRange (keyOK (tables S)) f a n = true ↔ Span S a (a+n) := by
  rw [checkRange_iff]
  exact ⟨fun h i l u => (key_iff small (by omega)).mp (h.2 i l u),
    fun h => ⟨fuel,fun i l u => (key_iff small (by omega)).mpr (h i l u)⟩⟩

theorem span_check : check (tables S) = true ↔ Span S 0 520198 := by
  rw [check_words]
  exact ⟨fun h i _ u => h i u,fun h i u => h i (Nat.zero_le _) u⟩

/-- An accepted store passes every shard whose octets start at reserve zero.
The plan of cuts therefore depends only on the key numbering. -/
theorem shard_complete (ok : check (tables S) = true) (fuel : n ≤ 2^f)
    (le : a+8*n ≤ 520198) (heads : ∀ j, j < n → Head (a+8*j)) :
    checkRange (fun j => strict (a+8*j) (octet operands within S)) f 0 n = true := by
  exact (octets_iff rfl rfl fuel le).mpr
    ⟨heads,fun i _ u => span_check.mp ok i (Nat.zero_le _) (by omega)⟩

/-! ### No accepted table is lost -/

/-- Blocks from `β` and rows from `ρ`, in the packed layout. -/
def lay (β ρ : Nat → Nat) : Store := ⟨β,fun a => digits 22 8 fun r => β (a+r),ρ⟩

/-- Assume `β j < 2^22` throughout the domain. For a stacked key the proof uses the bound at
the addresses of one octet only. -/
theorem lay_blk {β ρ : Nat → Nat} (fit : ∀ j, j < 520198 → β j < 2^22) (hi : i < 520198) :
    blk (lay β ρ) i = β i := by
  obtain ⟨hk,eq⟩ := rank_unrank hi
  obtain ⟨k,e⟩ : ∃ k, unrank i = k := ⟨_,rfl⟩
  rw [e] at hk eq
  rw [← eq,blk_rank hk]
  rcases k with ⟨L,x,st⟩
  rcases st with _ | ⟨⟨y,s⟩,st⟩
  · rfl
  · have hs : s < 8 := hk.1.2.1
    have lane (r : Nat) (hr : r < 8) : β (rank ⟨L,x,(y,0)::st⟩ + r) < 2^22 := by
      have v : Valid ⟨L,x,(y,r)::st⟩ := (vary_digit hk ⟨r,hr⟩).1
      rw [← rank_digit L x y st r]
      exact fit _ (rank_lt v)
    change tagAt (lay β ρ) ((y,s)::st) (rank ⟨L,x,(y,s)::st⟩) = _
    rw [tagAt_digit]
    exact (field_digits lane hs).trans (congrArg β (rank_digit L x y st s).symm)

def encode (d : Tables) : Store := lay (Bv d) fun b => digits 22 8 fun r =>
  ((((d.rows b).bind fun row => row[r]?).getD 0) + 6918).toNat

variable {d : Tables}

theorem encode_blk (good : Conforms d) (hi : i < 520198) : blk (encode d) i = Bv d i := by
  refine lay_blk (fun j hj => ?_) hi
  have lt := (all_blocks good hj).2.2
  omega

/-- Every row of eight entries in the declared range survives packing. -/
theorem row_back {row : List Int} (len : row.length = 8)
    (range : ∀ q : Fin 8, ∃ z, row[q.val]? = some z ∧ -6918 ≤ z ∧ z ≤ 3138784) :
    rowList (digits 22 8 fun r => ((row[r]?.getD 0) + 6918).toNat) = some row := by
  let g : Nat → Nat := fun r => ((row[r]?.getD 0) + 6918).toNat
  have val (q : Fin 8) : row[q.val]? = some (((g q.val : Nat) : Int) - 6918) := by
    obtain ⟨z,e,lo,_⟩ := range q
    have eq : ((g q.val : Nat) : Int) - 6918 = z := by
      change (((row[q.val]?.getD 0 + 6918).toNat : Nat) : Int) - 6918 = z
      rw [e,Option.getD_some]
      omega
    rw [eq]
    exact e
  have fit (j : Nat) (hj : j < 8) : g j < 2^22 := by
    obtain ⟨z,e,lo,up⟩ := range ⟨j,hj⟩
    change row[j]? = some z at e
    change (row[j]?.getD 0 + 6918).toNat < 2^22
    rw [e,Option.getD_some]
    omega
  obtain ⟨out,he,hl,get⟩ := read_row fit rfl
  refine he.trans (congrArg some (List.ext_getElem? fun j => ?_))
  by_cases hj : j < 8
  · exact (get ⟨j,hj⟩).trans (val ⟨j,hj⟩).symm
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem encode_rows {b : Nat} {row : List Int} (hr : d.rows b = some row)
    (len : row.length = 8)
    (range : ∀ q : Fin 8, ∃ z, row[q.val]? = some z ∧ -6918 ≤ z ∧ z ≤ 3138784) :
    (tables (encode d)).rows b = d.rows b := by
  simp only [tables,encode,lay,hr,Option.bind]
  exact row_back len range

/-- Rows that some key uses are stored without loss. -/
theorem encode_row (good : Conforms d) (hk : Valid k) :
    (tables (encode d)).rows (Bv d (rank k)) = d.rows (Bv d (rank k)) := by
  obtain ⟨_,row,hr,len,ok⟩ := good k hk
  exact encode_rows hr len fun q => ⟨_,(ok q).1,(ok q).2.2⟩
/-- If the key check passes on `d`, it also passes after encoding and reading the packed tables. -/
theorem encode_accepts (ok : check d = true) : check (tables (encode d)) = true := by
  have good := global_sound ok
  have same {j : Nat} (hj : j < 520198) : Bv (tables (encode d)) j = Bv d j :=
    encode_blk good hj
  have block {j : Nat} (hj : j < 520198) : HasBlock (tables (encode d)) j := by
    refine ⟨hj,rfl,?_⟩
    rw [same hj]
    exact (all_blocks good hj).2.2
  apply complete
  intro k hk
  obtain ⟨hb,row,hr,len,here⟩ := good k hk
  refine ⟨block hb.1,row,?_,len,fun q => ?_⟩
  · rw [same hb.1,encode_row good hk,hr]
  obtain ⟨read,back,lo,up⟩ := here q
  have eq : code (tables (encode d)) (stop k q.val) = code d (stop k q.val) := by
    cases e : stop k q.val with
    | done l => rfl
    | go t s => rw [code,code,same (rank_lt (next_valid hk q e).1)]
  refine ⟨by rw [eq]; exact read,?_,by rw [eq]; exact lo,by rw [eq]; exact up⟩
  cases e : stop k q.val with
  | done l => rw [e] at back; exact back
  | go t s =>
    rw [e] at back
    obtain ⟨ht,hb,hs⟩ := back
    exact ⟨ht,block hb.1,hs⟩

end Graph.Binding.KeyPack
