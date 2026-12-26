import Growth1324.Upper.Check.Payments.Codes.SharedReads
import Growth1324.Upper.Check.Production.Premises.Evidence

/-! From the test on the shared tables to the field `runs` of `PacketJoin.Checks`.

`Held X` says where the tables stand in a packet `X`. Nothing else about `X` is used. A code reads its
block at a bare key, so the eight-block words of the packet do not occur. -/

namespace PayCodes
open Graph Graph.Binding Graph.Binding.KeyPack

/-! ### The key of a code is bare -/

/-- The graph of the packet reads one word at the key of a code. -/
theorem blk_code (S : Store) {w : Graph.Word} (hw : w ∈ codes) (ne : w ≠ []) :
    blk S (PayOrig.key w) = S.one (PayOrig.key w) := by
  rcases codes_mem.mp hw with hs | hl
  · obtain ⟨f,rfl,lt,hp⟩ := short_form hs
    have nz : f ≠ .z := by rintro rfl; exact ne rfl
    have e : PayOrig.key (spell f) = rank (shortKey f) := by
      simp only [PayOrig.key,hp,ite_eq_left hs.2.2,rank_unit (k := shortKey f) rfl]
    rw [e,blk_rank (root_valid (short_root nz lt))]
    rfl
  · obtain ⟨p,u,rfl,hu,he,hp⟩ := long_form hl
    have high := Nat.not_lt.mpr (Nat.le_of_eq hl.2.2.symm)
    have e : PayOrig.key (spell p ++ false :: u) = rank (longKey p u) := by
      simp only [PayOrig.key,hp,ite_eq_right high,Option.getD_some,PayShard.markedEq p hu]
    rw [e,blk_rank (root_valid (long_root hu he))]
    rfl

/-- The empty word reads no graph. Stated for every graph, so two graphs are never compared. -/
theorem direct_empty (d : Graph.Binding.Tables) :
    PayShard.direct d [] = some (Graph.Binding.finish 0) := by
  unfold PayShard.direct
  exact ite_eq_left rfl

/-! ### Where the tables stand -/

/-- The tables of the packet that a code reads. The premise on `one` is what `PriceKey.Placed` gives:
a stored word of `J7.one` is the word of the packet. -/
structure Held (X : PacketJoin.Tables) : Prop where
  one : ∀ i, J7.one.get 0 19 i = 0 ∨ J7.one.get 0 19 i = X.one.get (2^193-1) 19 i
  edge : X.files.edge = Growth1324.Upper.Data.Decode.Edges.file
  start : X.files.start = Growth1324.Upper.Data.Decode.OutputStarts.file
  out : X.files.out = Growth1324.Upper.Data.Decode.Outputs.file
  label : X.files.label = Growth1324.Upper.Data.Decode.Labels.file
  maps : X.files.maps = PacketJoin.mapsFile
  price : ∀ i : Fin 23714, X.price.get 1 15 i.val =
    Int.ofNat (Nat.sub (WalkTables.prices.nat i.val) (Nat.pow 2 63))
  tags : X.tags = J7.tags
  gauge : X.freeGauge = J7.freeGauge
  columns : X.columns = PayOrig.columns

variable {X : PacketJoin.Tables}

/-! ### Definitions of the packet, each for every packet

The equations below have a free packet, book or file record on both sides. The proofs further down
only rewrite with them. So the packet is never compared with the stored tables. -/

theorem book_out (X : PacketJoin.Tables) (b s : ℕ) :
    (PacketJoin.book X).out b s = Decode.vec (Decode.outW X.files b s) := rfl
theorem book_label (X : PacketJoin.Tables) (l : ℕ) :
    (PacketJoin.book X).label l = Decode.vec (Decode.labelW X.files l) := rfl
theorem book_free (X : PacketJoin.Tables) : (PacketJoin.book X).free = PacketJoin.free X := rfl
theorem word_eq (X : PacketJoin.Tables) (l : ℕ) : PacketJoin.labelWord X l =
    PayPack.mix X.columns.thin PayPack.offset X.columns.phiThin ((PacketJoin.book X).label l) := rfl
theorem lab_eq {n : ℕ} (C : PayShare.Columns) (b : PayCheck.Book n) (l : ℕ) :
    C.lab b l = PayPack.mix C.thin PayPack.offset C.phiThin (b.label l) := rfl
theorem graph_blocks (X : PacketJoin.Tables) (k : ℕ) :
    (PacketJoin.bank X).graph.blocks k = some (blk (PacketJoin.joint X).store k) := rfl
theorem one_word (X : PacketJoin.Tables) (k : ℕ) :
    (PacketJoin.joint X).store.one k = Word22.field (X.one.get (2^193-1) 19 k) 0 := by
  change Word22.field (Word22.strict k fun i => X.one.get (2^193-1) 19 i) 0 = _
  rw [Word22.strict_eq]

theorem bookOf_out (F : Decode.Files) (b s : ℕ) :
    (bookOf F).out b s = Decode.vec (Decode.outW F b s) := rfl
theorem bookOf_label (F : Decode.Files) (l : ℕ) :
    (bookOf F).label l = Decode.vec (Decode.labelW F l) := rfl
theorem bookOf_free (F : Decode.Files) : (bookOf F).free = PayOrig.free := rfl
theorem bookOf_h (F : Decode.Files) (w : Graph.Word) : (bookOf F).h w =
    Int.ofNat (Nat.sub (WalkTables.prices.nat (PayOrig.place w)) (Nat.pow 2 63)) := rfl
theorem bookOf_g (F : Decode.Files) (w : Graph.Word) :
    (bookOf F).g w = J7.freeGauge.get 0 15 (PayOrig.place w) := rfl
theorem bookOf_tags (F : Decode.Files) (w : Graph.Word) :
    (bookOf F).tags w = J7.tags.get [] 15 (PayOrig.place w) := rfl

theorem outW_congr {F G : Decode.Files} (e : F.edge = G.edge) (s : F.start = G.start)
    (o : F.out = G.out) (b r : ℕ) : Decode.outW F b r = Decode.outW G b r := by
  unfold Decode.outW Decode.edge Decode.startAt
  rw [e,s,o]
theorem labelW_congr {F G : Decode.Files} (e : F.label = G.label) (l : ℕ) :
    Decode.labelW F l = Decode.labelW G l := by
  unfold Decode.labelW
  rw [e]
theorem mapZ_congr {F G : Decode.Files} (e : F.maps = G.maps) (a : ℕ) :
    Decode.mapZ F a = Decode.mapZ G a := by
  unfold Decode.mapZ Decode.mapU
  rw [e]
theorem embed_congr {F G : Decode.Files} (e : F.maps = G.maps) (s : ℕ) :
    Decode.embed F s = Decode.embed G s := by
  funext j
  unfold Decode.embed Decode.mapU
  rw [e]

theorem Held.edges (h : Held X) : X.files.edge = files.edge := h.edge
theorem Held.starts (h : Held X) : X.files.start = files.start := h.start
theorem Held.outs (h : Held X) : X.files.out = files.out := h.out
theorem Held.labels (h : Held X) : X.files.label = files.label := h.label
theorem Held.map (h : Held X) : X.files.maps = files.maps := h.maps

/-! ### The free map -/

/-- The free map of the packet as a function of its record files. -/
noncomputable def freeOf (F : Decode.Files) : FreeRound.MapF where
  tf := fun j i => if i.val < 20 then Decode.mapZ F (34807+20*i.val+j.val) else 0
  vf := Decode.vec64 (Decode.embed F 35207)
  wf := fun j => Decode.vec64 (Decode.embed F (35214+7*j.val))
  hf := fun i j => Decode.mapZ F (42356+20*i.val+j.val)
  sigma := fun j => Decode.mapZ F (42756+j.val)
  bf := 2

theorem free_eq (X : PacketJoin.Tables) : PacketJoin.free X = freeOf X.files := rfl

theorem free_tf : ∀ (j : Fin 20) (i : Fin 26), (freeOf files).tf j i = PayOrig.free.tf j i := by
  decide +kernel
theorem free_vf : ∀ i : Fin 26, (freeOf files).vf i = PayOrig.free.vf i := by decide +kernel
theorem free_wf : ∀ (j : Fin 6) (i : Fin 26), (freeOf files).wf j i = PayOrig.free.wf j i := by
  decide +kernel
theorem free_hf : ∀ i j : Fin 20, (freeOf files).hf i j = PayOrig.free.hf i j := by
  decide +kernel
theorem free_sigma : ∀ j : Fin 20, (freeOf files).sigma j = PayOrig.free.sigma j := by
  decide +kernel

theorem map_ext {a b : FreeRound.MapF} (tf : a.tf = b.tf) (vf : a.vf = b.vf) (wf : a.wf = b.wf)
    (hf : a.hf = b.hf) (sigma : a.sigma = b.sigma) (bf : a.bf = b.bf) : a = b := by
  obtain ⟨_,_,_,_,_,_⟩ := a
  obtain ⟨_,_,_,_,_,_⟩ := b
  exact (FreeRound.MapF.mk.injEq ..).mpr ⟨tf,vf,wf,hf,sigma,bf⟩

/-- The coefficient file holds the free map of the payment columns. -/
theorem free_files : freeOf files = PayOrig.free :=
  map_ext (funext fun j => funext (free_tf j)) (funext free_vf)
    (funext fun j => funext (free_wf j)) (funext fun i => funext (free_hf i))
    (funext free_sigma)
    ((rfl : (freeOf files).bf = 2).trans (rfl : (2:ℤ) = PayOrig.free.bf))

theorem free_same (h : Held X) : PacketJoin.free X = PayOrig.free := by
  rw [free_eq,← free_files]
  unfold freeOf
  simp only [mapZ_congr h.map,embed_congr h.map]

/-! ### Every read -/

theorem label_same (h : Held X) (l : ℕ) : (PacketJoin.book X).label l = book.label l := by
  unfold book
  rw [book_label,bookOf_label,labelW_congr h.labels]

theorem out_same (h : Held X) (b s : ℕ) : (PacketJoin.book X).out b s = book.out b s := by
  unfold book
  rw [book_out,bookOf_out,outW_congr h.edges h.starts h.outs]

theorem word_same (h : Held X) : PacketJoin.labelWord X = PayOrig.columns.lab book := by
  funext l
  rw [word_eq,h.columns,label_same h,lab_eq]

/-- A row that the bare table names is the row of the packet. -/
theorem root_same (h : Held X) {w : Graph.Word} (hw : w ∈ codes) {a : ℤ}
    (found : PayShard.direct graph w = some a) :
    PayShard.direct (PacketJoin.bank X).graph w = PayShard.direct graph w := by
  by_cases ne : w = []
  · subst ne
    rw [direct_empty,direct_empty]
  have full : J7.one.get 0 19 (PayOrig.key w) ≠ 0 := by
    intro z
    rw [no_row ne z] at found
    cases found
  refine PayOrig.direct_eq ?_
  have b : Nat.beq (J7.one.get 0 19 (PayOrig.key w)) 0 = false :=
    Bool.eq_false_iff.mpr fun t => full (Nat.eq_of_beq_eq_true t)
  have mine : graph.blocks (PayOrig.key w) =
      some (Word22.field (J7.one.get 0 19 (PayOrig.key w)) 0) := by
    rw [blocks_eq,b]
    rfl
  rw [mine,(h.one (PayOrig.key w)).resolve_left full,graph_blocks,blk_code _ hw ne,one_word]

/-- **One code in the packet.** The words are those of `Checks.runs`. -/
theorem in_packet (h : Held X) (i : Fin 23714) (ok : Passes i) :
    PayOrig.run X.columns (PacketJoin.labelWord X) (PacketJoin.bank X).graph (PacketJoin.book X)
      (PayShard.code i) = true := by
  have hw := (PayShard.decode i).1
  obtain ⟨a,found⟩ := ok.row
  rw [h.columns,word_same h]
  have price : (PacketJoin.book X).h (PayShard.code i) = book.h (PayShard.code i) := by
    unfold book
    rw [(PacketJoin.book_code i).1,h.price i,bookOf_h,PayOrig.place_code]
  have gauge : (PacketJoin.book X).g (PayShard.code i) = book.g (PayShard.code i) := by
    unfold book
    rw [(PacketJoin.book_code i).2.2,h.gauge,bookOf_g,PayOrig.place_code]
  have tags : (PacketJoin.book X).tags (PayShard.code i) = book.tags (PayShard.code i) := by
    unfold book
    rw [(PacketJoin.book_code i).2.1,h.tags,bookOf_tags,PayOrig.place_code]
  have free : (PacketJoin.book X).free = book.free := by
    unfold book
    rw [book_free,bookOf_free,free_same h]
  have out (a : ℤ) : PayShard.vector (PacketJoin.book X) a = PayShard.vector book a := by
    unfold PayShard.vector
    exact out_same h _ _
  rw [PayOrig.run_eq (root_same h hw found) price gauge tags free fun a _ => out a]
  exact ok

/-- One code by `chunk_words`, with the words of the packet and the shared tables. -/
theorem Code.words (h : Held X) {keys : PayFold.Keys} {a : ℕ} (c : Code keys a) (i : Fin 23714)
    (e : i.val = a) : PayOrig.run PayOrig.columns (PacketJoin.labelWord X) graph book
      (PayShard.code i) = true :=
  PayFold.chunk_words (b := book) PayFold.agrees wide_pos thin_pos
    (fun l => congrFun (word_same h) l) c i e.ge (by rw [e]; exact Nat.lt_succ_self a)

/-- **The field `runs` of `PacketJoin.Checks`,** from the full interval of codes. -/
theorem runs (h : Held X) (all : Span 0 23714) : ∀ i, PayOrig.run X.columns
    (PacketJoin.labelWord X) (PacketJoin.bank X).graph (PacketJoin.book X) (PayShard.code i) = true :=
  fun i => in_packet h i (all i (Nat.zero_le _) i.isLt)

end PayCodes
