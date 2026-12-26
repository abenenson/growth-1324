import Growth1324.Upper.Check.Rows.Decode.RowDecoder

/-! What one shard needs. Core Lean only.

A shard holds the chunks that its rows read and the tier tables as numerals. `shard_ok` then
gives the row test for each passing shard row when file sizes, chunk sizes, listed chunks and tier tables agree. So the shards do not
import the whole layout, and none of them depends on another.

`covers` walks the row in the shard's own files and asks for each chunk that the row test
reads. A chunk that is not listed is refused, whatever the shard holds at its place. -/
namespace Decode
open P9Leaf (force each sumZ field fld used Slot)
open RowLeaf (Tier Rows Size before leaf rowOf slotOf wordAt widthAt readOne norm allow bowl
  slopeAt forceZ)

/-! ### Tables as data -/

/-- The parts of a tier that come from the coefficient file. -/
structure Tables where
  A : Nat → Nat → Nat
  c : Nat → Nat
  R : Nat → Nat → Nat
  H : Nat → Int
  a : Nat → Int

noncomputable section

def tierWith (t : Bool) (X : Tables) : Tier where
  z := sizeOf t
  t := rowDigit
  cap := valueCap
  cx := fun _ => valueCap
  cg := valueCap
  cb := fun _ => valueCap
  u := squareScale
  h := squareRoom
  m := rankOf t
  e := inputScale
  a := X.a
  H := X.H
  sh := readShift
  tv := readDigit
  cv := valueCap
  Vx := readX
  Vb := readB
  A := X.A
  c := X.c
  R := X.R

def tablesOf (F : Files) (t : Bool) : Tables :=
  ⟨(tierOf F t).A,(tierOf F t).c,(tierOf F t).R,(tierOf F t).H,(tierOf F t).a⟩

theorem tier_with (F : Files) (t : Bool) : tierWith t (tablesOf F t) = tierOf F t := by
  unfold tierWith tablesOf tierOf
  dsimp only

/-- Equality at the indices that a row reads. -/
def alike (t : Bool) (X Y : Tables) : Bool :=
  and (each (fun s => each (fun j => Nat.beq (X.A s j) (Y.A s j)) (colsOf t)) 8)
    (and (each (fun s => Nat.beq (X.c s) (Y.c s)) 8)
      (and (each (fun s => each (fun l => Nat.beq (X.R s l) (Y.R s l)) 48) 8)
        (and (each (fun c => decide (X.H c = Y.H c)) (Nat.mul 8 (colsOf t)))
          (each (fun c => decide (X.a c = Y.a c)) (Nat.mul 8 (colsOf t))))))

structure Alike (t : Bool) (X Y : Tables) : Prop where
  A : ∀ s, s < 8 → ∀ j, j < colsOf t → X.A s j = Y.A s j
  c : ∀ s, s < 8 → X.c s = Y.c s
  R : ∀ s, s < 8 → ∀ l, l < 48 → X.R s l = Y.R s l
  H : ∀ c, c < Nat.mul 8 (colsOf t) → X.H c = Y.H c
  a : ∀ c, c < Nat.mul 8 (colsOf t) → X.a c = Y.a c

theorem alike_iff {t : Bool} {X Y : Tables} : alike t X Y = true ↔ Alike t X Y := by
  unfold alike
  simp only [Bool.and_eq_true,each_iff,Nat.beq_eq,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.A,h.c,h.R,h.H,h.a⟩⟩

/-- Both halves of the row test, for any tables and any readers. -/
def leafRow (t : Bool) (X : Tables) (R : Rows) (b : Nat) : Bool :=
  and (before (tierWith t X) R b (R.row b))
    (leaf (sizeOf t) (lanesOf t) (rowOf (tierWith t X) R b))

theorem rowOK_eq (F : Files) (b : Nat) : rowOK F b = and (served F b)
    (leafRow (tierE (edge F b)) (tablesOf F (tierE (edge F b))) (rowsOf F) b) := by
  rw [rowOK,force_eq,force_eq,leafRow,tier_with]
  rfl

/-! ### Congruence -/

theorem each_congr {p q : Nat → Bool} : ∀ {n : Nat}, (∀ i, i < n → p i = q i) →
    each p n = each q n
  | 0, _ => rfl
  | n+1, h => by
      change (p n && each p n) = (q n && each q n)
      rw [h n (Nat.lt_succ_self n),each_congr fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem sumZ_congr {f g : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) →
    sumZ f n = sumZ g n
  | 0, _ => rfl
  | n+1, h => by
      have a : sumZ f n = sumZ g n := sumZ_congr fun i hi => h i (Nat.lt_succ_of_lt hi)
      have b := h n (Nat.lt_succ_self n)
      change Int.add (sumZ f n) (f n) = Int.add (sumZ g n) (g n)
      rw [a,b]

theorem join_congr {b : Nat} {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) →
    join b f n = join b g n
  | 0, _ => rfl
  | n+1, h => by
      rw [join_succ,join_succ,join_congr fun i hi => h i (Nat.lt_succ_of_lt hi),
        h n (Nat.lt_succ_self n)]

/-- What row `i` reads from its readers. -/
structure Same (R Q : Rows) (i : Nat) : Prop where
  x : R.x i = Q.x i
  g : R.g i = Q.g i
  b : R.b i = Q.b i
  row : R.row i = Q.row i
  use : R.use i = Q.use i
  up : R.up i = Q.up i
  out : ∀ s, s < 8 → R.out (8*i+s) = Q.out (8*i+s)
  width : ∀ s, s < 8 → widthAt R (R.up i) (RowLeaf.code (R.row i) s) =
    widthAt Q (R.up i) (RowLeaf.code (R.row i) s)
  word : ∀ s, s < 8 → RowLeaf.code (R.row i) s ≠ 6918 →
    wordAt R (R.up i) (RowLeaf.code (R.row i) s) =
      wordAt Q (R.up i) (RowLeaf.code (R.row i) s)

theorem read_congr {T : Tier} {R Q : Rows} {c : Bool} {x b s f : Nat}
    (width : widthAt R c f = widthAt Q c f) (word : f ≠ 6918 → wordAt R c f = wordAt Q c f) :
    readOne T R c x b s f = readOne T Q c x b s f := by
  unfold readOne
  rw [width]
  cases e : Nat.beq f 6918 with
  | true => rfl
  | false => rw [word fun h => by rw [h] at e; exact absurd e (by decide)]

theorem first_congr {t : Bool} {X Y : Tables} (h : Alike t X Y) (R : Rows) (i w : Nat) :
    before (tierWith t X) R i w = before (tierWith t Y) R i w := by
  have slope (x : Nat) : ∀ c, c < Nat.mul 8 (colsOf t) →
      slopeAt (tierWith t X) x c = slopeAt (tierWith t Y) x c := fun c hc => by
    unfold slopeAt
    exact congrArg (fun p => Int.mul p _) (h.a c hc)
  have al (x : Nat) (g : Int) : allow (tierWith t X) x g = allow (tierWith t Y) x g := by
    unfold allow
    refine congrArg (Int.sub _) (sumZ_congr fun c hc => ?_)
    rw [slope x c hc]
  have bo (x : Nat) : bowl (tierWith t X) x = bowl (tierWith t Y) x := by
    unfold bowl
    refine sumZ_congr fun c hc => ?_
    exact congrArg (Int.mul _) (h.H c hc)
  have no (x : Nat) (g : Int) (b : Nat) :
      norm (tierWith t X) x g b = norm (tierWith t Y) x g b := by
    unfold norm
    rw [al,bo]
    rfl
  unfold before
  simp only [no]
  rfl

theorem before_congr {T : Tier} {R Q : Rows} {b : Nat} (h : Same R Q b) :
    before T R b (R.row b) = before T Q b (Q.row b) := by
  unfold before
  rw [← h.x,← h.g,← h.b,← h.row,← h.up]
  simp only [force_eq]
  refine congrArg (fun f => forceZ (R.g b) f) (funext fun g => ?_)
  refine congrArg (and _) (each_congr fun s hs => ?_)
  exact read_congr (h.width s hs) (h.word s hs)

theorem slots_congr {t : Bool} {X Y : Tables} (a : Alike t X Y) {R Q : Rows} {b s : Nat}
    (hs : s < 8) (out : R.out (8*b+s) = Q.out (8*b+s)) :
    slotOf (tierWith t X) R b s = slotOf (tierWith t Y) Q b s := by
  have A : (List.range (colsOf t)).map (X.A s) = (List.range (colsOf t)).map (Y.A s) :=
    List.map_congr_left fun j hj => a.A s hs j (List.mem_range.mp hj)
  have L : (List.range 48).map (X.R s) = (List.range 48).map (Y.R s) :=
    List.map_congr_left fun l hl => a.R s hs l (List.mem_range.mp hl)
  change (⟨(List.range (colsOf t)).map (X.A s),X.c s,(List.range 48).map (X.R s),
      R.out (8*b+s)⟩ : Slot) =
    ⟨(List.range (colsOf t)).map (Y.A s),Y.c s,(List.range 48).map (Y.R s),Q.out (8*b+s)⟩
  rw [A,L,a.c s hs,out]

theorem row_congr {t : Bool} {X Y : Tables} (a : Alike t X Y) {R Q : Rows} {b : Nat}
    (h : Same R Q b) : rowOf (tierWith t X) R b = rowOf (tierWith t Y) Q b := by
  have e : (List.range 8).map (slotOf (tierWith t X) R b) =
      (List.range 8).map (slotOf (tierWith t Y) Q b) :=
    List.map_congr_left fun s hs =>
      slots_congr a (List.mem_range.mp hs) (h.out s (List.mem_range.mp hs))
  unfold rowOf
  rw [h.x,h.g,h.b,h.use,e]
  rfl

theorem leaf_congr {t : Bool} {X Y : Tables} (a : Alike t X Y) {R Q : Rows} {b : Nat}
    (h : Same R Q b) : leafRow t X R b = leafRow t Y Q b := by
  unfold leafRow
  rw [row_congr a h,before_congr h,first_congr a]

/-! ### Chunks -/

/-- The nine files by number, in the order of `Files`. -/
def part (F : Files) (i : Nat) : File :=
  match i with
  | 0 => F.edge
  | 1 => F.gauge
  | 2 => F.start
  | 3 => F.out
  | 4 => F.cstart
  | 5 => F.copy
  | 6 => F.label
  | 7 => F.labc
  | _ => F.maps

/-- `F` and `G` have the same sizes and the same listed chunks. -/
structure Shares (F G : Files) (ks : Nat → List Nat) : Prop where
  n : ∀ i, (part F i).n = (part G i).n
  per : ∀ i, (part F i).per = (part G i).per
  chunk : ∀ i, ∀ k ∈ ks i, (part F i).chunk k = (part G i).chunk k

def member (k : Nat) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ r => or (Nat.beq x k) r) xs

theorem member_mem {k : Nat} : ∀ {xs : List Nat}, member k xs = true → k ∈ xs
  | [], h => absurd h Bool.false_ne_true
  | x :: xs, h => by
      change (Nat.beq x k || member k xs) = true at h
      rw [Bool.or_eq_true,Nat.beq_eq] at h
      rcases h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (member_mem h)

variable (G : Files) (ks : Nat → List Nat)

/-- Record `a` of file `i` exists and lies in a listed chunk. -/
def has (i a : Nat) : Bool :=
  and (Nat.blt a (part G i).n) (member (Nat.div a (part G i).per) (ks i))

/-- The output record of slot `s` of row `b`, with its indexes. -/
def hasOut (b s : Nat) : Bool :=
  and (has G ks 0 b) (cond (used (useE (edge G b)) s)
    (and (has G ks 2 b) (has G ks 3 (Nat.add (startAt G b) (low (useE (edge G b)) s)))) true)

def hasCopy (b s : Nat) : Bool :=
  and (has G ks 0 b) (cond (used (copyE (edge G b)) s)
    (and (has G ks 4 b) (has G ks 5 (Nat.add (cstartAt G b) (low (copyE (edge G b)) s)))) true)

/-- Everything that a row of tier `c` reads at field value `f`. -/
def hasRead (c : Bool) (f : Nat) : Bool :=
  cond (Nat.blt f 6918) (or c (has G ks 6 (Nat.pred (Nat.sub 6918 f))))
    (cond (Nat.beq f 6918) (or (Bool.not c) (has G ks 7 0))
      (and (has G ks 0 (rowAt f))
        (cond (crosses G c f) (hasCopy G ks (rowAt f) (slotAt f))
          (hasOut G ks (rowAt f) (slotAt f)))))

/-- Everything that row `b` reads, apart from the tables of its tier. -/
def covers (b : Nat) : Bool :=
  and (and (has G ks 0 b) (has G ks 1 b))
    (and (each (hasOut G ks b) 8)
      (each (fun s => hasRead G ks (tierE (edge G b)) (laneE (edge G b) s)) 8))

/-- **What a shard evaluates for row `b`:** tier, chunks, `served`, then both halves. -/
def shardRow (t : Bool) (X : Tables) (b : Nat) : Bool :=
  and (cond t (tierE (edge G b)) (Bool.not (tierE (edge G b))))
    (and (and (covers G ks b) (served G b)) (leafRow t X (rowsOf G) b))

end

variable {F G : Files} {ks : Nat → List Nat}

theorem get_same (h : Shares F G ks) {i a : Nat} (c : has G ks i a = true) (bytes : Nat) :
    (part F i).get bytes a = (part G i).get bytes a := by
  unfold has at c
  rw [Bool.and_eq_true] at c
  have k : (part F i).chunk (Nat.div a (part G i).per) =
      (part G i).chunk (Nat.div a (part G i).per) := h.chunk i _ (member_mem c.2)
  unfold File.get
  rw [h.n,h.per,k]

theorem edge_same (h : Shares F G ks) {b : Nat} (c : has G ks 0 b = true) :
    edge F b = edge G b := get_same (i := 0) h c edgeBytes

theorem out_same (h : Shares F G ks) {b s : Nat} (c : hasOut G ks b s = true) :
    outW F b s = outW G b s := by
  unfold hasOut at c
  rw [Bool.and_eq_true] at c
  rw [outW,outW,force_eq,force_eq,edge_same h c.1]
  have d := c.2
  cases u : used (useE (edge G b)) s with
  | false => rfl
  | true =>
    rw [u,Bool.cond_true,Bool.and_eq_true] at d
    have e : startAt F b = startAt G b :=
      congrArg (fun w => field 32 w 0) (get_same (i := 2) h d.1 indexBytes)
    rw [e]
    exact get_same (i := 3) h d.2 outBytes

theorem copy_same (h : Shares F G ks) {b s : Nat} (c : hasCopy G ks b s = true) :
    copyR F b s = copyR G b s := by
  unfold hasCopy at c
  rw [Bool.and_eq_true] at c
  rw [copyR,copyR,force_eq,force_eq,edge_same h c.1]
  have d := c.2
  cases u : used (copyE (edge G b)) s with
  | false => rfl
  | true =>
    rw [u,Bool.cond_true,Bool.and_eq_true] at d
    have e : cstartAt F b = cstartAt G b :=
      congrArg (fun w => field 32 w 0) (get_same (i := 4) h d.1 indexBytes)
    rw [e]
    exact get_same (i := 5) h d.2 copyBytes

theorem cross_same (h : Shares F G ks) {c : Bool} {f : Nat} (k : has G ks 0 (rowAt f) = true) :
    crosses F c f = crosses G c f := by
  rw [crosses,crosses,edge_same h k]

theorem label_same (h : Shares F G ks) {l : Nat} (c : has G ks 6 (Nat.pred l) = true) :
    labelW F l = labelW G l := by
  unfold labelW
  rw [show F.label.get labelBytes (Nat.pred l) = G.label.get labelBytes (Nat.pred l) from
    get_same (i := 6) h c labelBytes]

/-- The biased word used by wordAt. At the unit, readOne bypasses this lookup and fetchW returns unitW. -/
def lookW (F : Files) (c : Bool) (f : Nat) : Nat :=
  cond (Nat.blt f 6918) (cond c 0 (bias (labelW F (Nat.sub 6918 f))))
    (cond (crosses F c f) (cond (copied F (rowAt f) (slotAt f))
      (bias (copyW F (rowAt f) (slotAt f))) 0) (bias (outW F (rowAt f) (slotAt f))))

theorem copy_def (F : Files) (a : Nat) : (rowsOf F).copy a =
    cond (copied F (Nat.div a 8) (Nat.mod a 8)) (bias (copyW F (Nat.div a 8) (Nat.mod a 8))) 0 := rfl
theorem out_def (F : Files) (a : Nat) :
    (rowsOf F).out a = bias (outW F (Nat.div a 8) (Nat.mod a 8)) := rfl
theorem label_def (F : Files) (l : Nat) : (rowsOf F).label l = bias (labelW F l) := rfl
theorem tag_def (F : Files) (l : Nat) : (rowsOf F).tag l = 0 := rfl
theorem up_def (F : Files) (b : Nat) : (rowsOf F).up b = tierE (edge F b) := rfl
theorem width_def (F : Files) (t : Bool) : (rowsOf F).width t = colsOf t := rfl

theorem look_eq (F : Files) (c : Bool) (f : Nat) : wordAt (rowsOf F) c f = lookW F c f := by
  unfold wordAt RowLeaf.goal lookW crosses rowAt slotAt
  rw [copy_def,out_def,label_def,tag_def,up_def]

theorem width_eq (F : Files) (c : Bool) (f : Nat) : widthAt (rowsOf F) c f =
    colsOf (or c (and (Nat.blt 6918 f) (tierE (edge F (rowAt f))))) := by
  unfold widthAt RowLeaf.goal rowAt
  rw [width_def,up_def]

/-- The four cases of a covered read. -/
theorem read_cases {c : Bool} {f : Nat} (k : hasRead G ks c f = true) :
    Nat.blt f 6918 = true ∧ (c = true ∨ has G ks 6 (Nat.pred (Nat.sub 6918 f)) = true) ∨
    Nat.blt f 6918 = false ∧ (Nat.beq f 6918 = true ∧ (c = false ∨ has G ks 7 0 = true) ∨
      Nat.beq f 6918 = false ∧
      has G ks 0 (rowAt f) = true ∧
      (crosses G c f = true ∧ hasCopy G ks (rowAt f) (slotAt f) = true ∨
        crosses G c f = false ∧ hasOut G ks (rowAt f) (slotAt f) = true)) := by
  unfold hasRead at k
  generalize Nat.pred (Nat.sub 6918 f) = l at k ⊢
  generalize rowAt f = q at k ⊢
  generalize slotAt f = s at k ⊢
  generalize crosses G c f = e at k ⊢
  generalize Nat.blt f 6918 = u at k ⊢
  generalize Nat.beq f 6918 = v at k ⊢
  generalize has G ks 7 0 = w at k ⊢
  cases u <;> cases v <;> cases e <;> cases c <;> simp_all

theorem fetch_same (h : Shares F G ks) {c : Bool} {f : Nat} (k : hasRead G ks c f = true) :
    fetchW F c f = fetchW G c f := by
  unfold fetchW
  rcases read_cases k with ⟨a,d⟩ | ⟨a,⟨b,_⟩ | ⟨b,g,d⟩⟩
  · rw [a,Bool.cond_true,Bool.cond_true]
    rcases d with d | d
    · rw [d,Bool.cond_true,Bool.cond_true]
    · rw [label_same h d]
  · rw [a,b,Bool.cond_false,Bool.cond_false,Bool.cond_true,Bool.cond_true]
  · rw [a,b,Bool.cond_false,Bool.cond_false,Bool.cond_false,Bool.cond_false,cross_same h g]
    rcases d with ⟨e,d⟩ | ⟨e,d⟩
    · rw [e,Bool.cond_true,Bool.cond_true,copyW,copyW,copy_same h d]
    · rw [e,Bool.cond_false,Bool.cond_false,out_same h d]

/-- The word behind a read, for the readers of the row test. -/
theorem word_same (h : Shares F G ks) {c : Bool} {f : Nat} (k : hasRead G ks c f = true)
    (ne : f ≠ 6918) : wordAt (rowsOf F) c f = wordAt (rowsOf G) c f := by
  rw [look_eq,look_eq]
  unfold lookW
  rcases read_cases k with ⟨a,d⟩ | ⟨a,⟨b,_⟩ | ⟨b,g,d⟩⟩
  · rw [a,Bool.cond_true,Bool.cond_true]
    rcases d with d | d
    · rw [d,Bool.cond_true,Bool.cond_true]
    · rw [label_same h d]
  · exact absurd (Nat.eq_of_beq_eq_true b) ne
  · rw [a,Bool.cond_false,Bool.cond_false,cross_same h g]
    rcases d with ⟨e,d⟩ | ⟨e,d⟩
    · rw [e,Bool.cond_true,Bool.cond_true,copyW,copyW,copy_same h d,copied,copied,
        edge_same h g]
    · rw [e,Bool.cond_false,Bool.cond_false,out_same h d]

theorem width_same (h : Shares F G ks) {c : Bool} {f : Nat} (k : hasRead G ks c f = true) :
    widthAt (rowsOf F) c f = widthAt (rowsOf G) c f := by
  rw [width_eq,width_eq]
  rcases read_cases k with ⟨a,_⟩ | ⟨_,⟨b,_⟩ | ⟨_,g,_⟩⟩
  · have e : Nat.blt 6918 f = false := by
      rw [Nat.blt_eq] at a
      rw [← Bool.not_eq_true,Nat.blt_eq]
      omega
    rw [e,Bool.false_and,Bool.false_and]
  · have e : Nat.blt 6918 f = false := by
      rw [Nat.beq_eq] at b
      rw [← Bool.not_eq_true,Nat.blt_eq]
      omega
    rw [e,Bool.false_and,Bool.false_and]
  · rw [edge_same h g]

theorem input_same {b : Nat} (r : ∀ s, s < 8 → readW F b s = readW G b s) :
    bWord F b = bWord G b :=
  join_congr (f := fun s => Nat.mod (Nat.shiftRight (bias (readW F b s)) 1280) (Nat.pow 2 384))
    (g := fun s => Nat.mod (Nat.shiftRight (bias (readW G b s)) 1280) (Nat.pow 2 384))
    fun s hs => congrArg (fun w => Nat.mod (Nat.shiftRight (bias w) 1280) (Nat.pow 2 384)) (r s hs)

/-- **The listed chunks decide the row.** -/
theorem rows_same (h : Shares F G ks) {b : Nat} (c : covers G ks b = true) :
    Same (rowsOf F) (rowsOf G) b := by
  unfold covers at c
  simp only [Bool.and_eq_true,each_iff] at c
  obtain ⟨⟨ce,cg⟩,co,cr⟩ := c
  have e := edge_same h ce
  have r : ∀ s, s < 8 → readW F b s = readW G b s := fun s hs => by
    rw [read_eq,read_eq,e]
    exact fetch_same h (cr s hs)
  have w : rowWord F b = rowWord G b := by
    rw [rowWord,rowWord,e]
  have f : ∀ s, s < 8 → RowLeaf.code ((rowsOf F).row b) s = laneE (edge G b) s := fun s hs => by
    have g : RowLeaf.code (rowWord G b) s = laneE (edge G b) s := row_field hs
    rw [← g,← w]
    rfl
  have u : (rowsOf F).up b = tierE (edge G b) := congrArg tierE e
  constructor
  · change xWord F b = xWord G b
    rw [xWord,xWord,e,force_eq,force_eq,force_eq,force_eq]
    exact join_congr fun s hs => by rw [r s hs]
  · have q : F.gauge.get gaugeBytes b = G.gauge.get gaugeBytes b :=
      get_same (i := 1) h cg gaugeBytes
    change gaugeZ F b = gaugeZ G b
    rw [gaugeZ,gaugeZ,q]
  · dsimp only [rowsOf]
    exact input_same r
  · exact w
  · exact congrArg useE e
  · exact u
  · intro s hs
    have a : (8*b+s)/8 = b := by omega
    have d : (8*b+s)%8 = s := by omega
    have a' : Nat.div (8*b+s) 8 = b := a
    have d' : Nat.mod (8*b+s) 8 = s := d
    rw [out_def,out_def,a',d',out_same h (co s hs)]
  · intro s hs
    rw [u,f s hs]
    exact width_same h (cr s hs)
  · intro s hs ne
    rw [f s hs] at ne
    rw [u,f s hs]
    exact word_same h (cr s hs) ne

/-! ### The index tests are decided by the listed chunks too -/

theorem header_same (h : Shares F G ks) {b : Nat} (c : has G ks 0 b = true) :
    header F b = header G b := by
  have n : F.edge.n = G.edge.n := h.n 0
  rw [header,header,edge_same h c,n]

theorem outStored_same (h : Shares F G ks) {b s : Nat} (c : hasOut G ks b s = true) :
    outStored F b s = outStored G b s := by
  unfold hasOut at c
  rw [Bool.and_eq_true] at c
  have d := c.2
  rw [outStored,outStored,edge_same h c.1]
  cases u : used (useE (edge G b)) s with
  | false => rw [Bool.false_and,Bool.false_and]
  | true =>
    rw [u,Bool.cond_true,Bool.and_eq_true] at d
    have e : startAt F b = startAt G b :=
      congrArg (fun w => field 32 w 0) (get_same (i := 2) h d.1 indexBytes)
    have n : F.start.n = G.start.n := h.n 2
    have m : F.out.n = G.out.n := h.n 3
    rw [e,n,m]

theorem copyStored_same (h : Shares F G ks) {b s : Nat} (c : hasCopy G ks b s = true) :
    copyStored F b s = copyStored G b s := by
  unfold hasCopy at c
  rw [Bool.and_eq_true] at c
  have d := c.2
  rw [copyStored,copyStored,edge_same h c.1]
  cases u : used (copyE (edge G b)) s with
  | false => rw [Bool.false_and,Bool.false_and]
  | true =>
    rw [u,Bool.cond_true,Bool.and_eq_true] at d
    have e : cstartAt F b = cstartAt G b :=
      congrArg (fun w => field 32 w 0) (get_same (i := 4) h d.1 indexBytes)
    have n : F.cstart.n = G.cstart.n := h.n 4
    have m : F.copy.n = G.copy.n := h.n 5
    rw [e,n,m]

theorem present_same (h : Shares F G ks) {c : Bool} {f : Nat} (k : hasRead G ks c f = true) :
    present F c f = present G c f := by
  have n : F.label.n = G.label.n := h.n 6
  unfold present
  rcases read_cases k with ⟨a,_⟩ | ⟨a,⟨b,d⟩ | ⟨b,g,d⟩⟩
  · rw [a,Bool.cond_true,Bool.cond_true,n]
  · rw [a,b,Bool.cond_false,Bool.cond_false,Bool.cond_true,Bool.cond_true]
    rcases d with d | d
    · rw [d,Bool.not_false,Bool.true_or,Bool.true_or]
    · have m : labcAt F 0 = labcAt G 0 :=
        congrArg (fun w => Nat.beq (field 32 w 0) 1) (get_same (i := 7) h d indexBytes)
      rw [m]
  · rw [a,b,Bool.cond_false,Bool.cond_false,Bool.cond_false,Bool.cond_false,cross_same h g,
      header_same h g]
    rcases d with ⟨e,d⟩ | ⟨e,d⟩
    · rw [e,Bool.cond_true,Bool.cond_true,copyStored_same h d]
    · rw [e,Bool.cond_false,Bool.cond_false,outStored_same h d]

theorem served_same (h : Shares F G ks) {b : Nat} (c : covers G ks b = true) :
    served F b = served G b := by
  unfold covers at c
  simp only [Bool.and_eq_true,each_iff] at c
  obtain ⟨⟨ce,_⟩,co,cr⟩ := c
  have n : F.gauge.n = G.gauge.n := h.n 1
  have o : own F b = own G b := by
    unfold own
    rw [header_same h ce,edge_same h ce,n]
    refine congrArg (and _) (each_congr fun s hs => ?_)
    rw [outStored_same h (co s hs)]
  unfold served
  rw [o,edge_same h ce,force_eq,force_eq]
  refine congrArg (and _) (each_congr fun s hs => ?_)
  rw [present_same h (cr s hs)]

/-- **One row of a shard, for every layout with its chunks and tables.** -/
theorem shard_ok (h : Shares F G ks) {t : Bool} {X : Tables} (a : Alike t (tablesOf F t) X)
    {b : Nat} (ok : shardRow G ks t X b = true) : rowOK F b = true := by
  unfold shardRow at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨tier,⟨cov,sv⟩,pass⟩ := ok
  have c := cov
  unfold covers at c
  simp only [Bool.and_eq_true] at c
  have e : tierE (edge F b) = t := by
    rw [edge_same h c.1.1]
    cases t with
    | true => exact tier
    | false =>
      change (!tierE (edge G b)) = true at tier
      rwa [Bool.not_eq_true'] at tier
  rw [rowOK_eq,e,leaf_congr a (rows_same h cov),served_same h cov,sv,pass]
  rfl

/-- **The same for any other readers,** such as keyed banks. They have to agree with the files
at row `b`, and `served` is asked of the files. -/
theorem reader_ok {t : Bool} {X : Tables} (a : Alike t (tablesOf F t) X) {R : Rows} {b : Nat}
    (tier : tierE (edge F b) = t) (sv : served F b = true) (h : Same (rowsOf F) R b)
    (ok : leafRow t X R b = true) : rowOK F b = true := by
  rw [rowOK_eq,tier,leaf_congr a h,sv,ok]
  rfl

/-- All tables of one tier depend on the coefficient file alone. -/
theorem tables_same (e : F.maps = G.maps) (t : Bool) : tablesOf F t = tablesOf G t := by
  unfold tablesOf tierOf mirrorH gaugeS gaugeH tableU constU extraU embed mapZ mapU
  rw [e]

end Decode
