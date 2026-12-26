import Growth1324.Upper.Check.Keys.Production.Store.FullerStores
import Growth1324.Upper.Check.Keys.PackedPacket
import Growth1324.Upper.Check.Payments.Labels.LabelJoin

/-! One window of `PayShard.starts` from the packed store.

`seeds` finds the root address of each code with the shared rank tables. It tests that the
source word and the row word are records before it uses them. `light` reads the source word
only and takes the row mask from `Copied`, which the joined key receipts supply. -/
namespace PriceKey
open Graph Graph.Binding Graph.Binding.KeyPack Word22 Forest
open Packed (digits)

/-! ### The address of a code -/

/-- `total catalan m` for `m` from 11 down to 0. -/
def totWord : Nat := 0x5CA21B060808027200C50041001700090004000200010000

theorem totWord_ok : totWord = digits 16 12 (total catalan) := by
  decide +kernel

def tot : Nat → Nat := look 16 12 totWord (total catalan)

theorem tot_eq (m : Nat) : tot m = total catalan m :=
  congrFun (look_eq totWord_ok (by decide +kernel)) m

def codeM (i : Nat) : Word :=
  let p := splitBy tot 11 i
  visible (growM grid.memo p.1 p.1 p.2)

theorem codeM_eq (i : Fin 23714) : codeM i.val = PayShard.code i := by
  simp only [codeM,PayShard.code,splitBy_eq tot_eq,growM_eq grid_ok.memo_ok,unrankF]

/-- `PayShard.direct`'s address with the shared tables. -/
def indexM (w : Word) : Nat :=
  let a := parse w
  if opens w < 10 then withinM grid.memo (shortKey a.front) else
    let u := a.rest.getD []
    97269 + (grid.memo.grp (opens u) +
      (rankM grid.memo (labelForest u) * grid.memo.lay 1 (10-opens u+1) +
        withinM grid.memo ⟨1,crossing a.front,[]⟩))

theorem root_index {w : Word} (hw : w ∈ codes) (ne : w ≠ []) :
    ∃ k, rootKey w = some k ∧ k.saved = [] ∧ rank k = indexM w := by
  have M := grid_ok.memo_ok
  rcases codes_mem.mp hw with hs | hl
  · obtain ⟨f,rfl,lt,hp⟩ := short_form hs
    have nz : f ≠ .z := by
      rintro rfl
      exact ne rfl
    refine ⟨shortKey f,short_root nz lt,rfl,?_⟩
    simp only [indexM,hp,ite_eq_left hs.2.2,withinM_eq M,rank_unit (k := shortKey f) rfl]
  · obtain ⟨p,u,rfl,hu,he,hp⟩ := long_form hl
    have high := Nat.not_lt.mpr (Nat.le_of_eq hl.2.2.symm)
    refine ⟨longKey p u,long_root hu he,rfl,?_⟩
    rw [← PayShard.markedEq p hu]
    simp only [indexM,hp,ite_eq_right high,Option.getD_some,withinM_eq M,rankM_eq M,M.grp,
      M.lay,PayShard.markedIndex,unit_count,span]

/-! ### One code -/

variable {J K : Joint} {d : Tables} {p : Mask.Plan} {i : Fin 23714}

/-- Source word and row word are records, the block is in range, and reserve 0 is used. -/
def seedM (J : Joint) (i : Nat) : Bool :=
  strict (indexM (codeM i)) fun a => strict (J.one a) fun h => strict (h % 2^22) fun b =>
    Nat.blt 0 h && (Nat.blt b 392348 && strict (J.row b) fun w =>
      Nat.blt 0 w && w.testBit 176)

/-- Reserve 0 in the mask that the source word stores for its block. No row is read. -/
def lightM (J : Joint) (i : Nat) : Bool :=
  strict (indexM (codeM i)) fun a => strict (J.one a) fun h =>
    Nat.blt (h % 2^22) 392348 && h.testBit 176

theorem use_bit (w : Nat) : (tagBits w 0 % 2^8).testBit 0 = w.testBit 176 := by
  rw [Nat.testBit_mod_two_pow,tag_bit (by decide)]
  rfl

/-- The common step: a root address whose block is in range and used at reserve 0. -/
theorem seed_of {k : Key} (ag : Agree d (tables K.store)) (link : Linked p K)
    (hk : rootKey (PayShard.code i) = some k) (lt : blk K.store (rank k) < 392348)
    (use : (K.row (blk K.store (rank k))).testBit 176 = true) :
    PayShard.seedAt d p (PayShard.code i) = true := by
  have v := root_valid hk
  have has := ag.blocks _ (rank_lt v)
  have bv : Bv d (rank k) = blk K.store (rank k) := by
    rw [Bv,has]
    rfl
  rw [PayShard.seedEq d p (PayShard.decode i).1]
  refine (Mask.root_address hk).mpr ?_
  rw [HasBlock,bv]
  refine ⟨⟨rank_lt v,has,lt⟩,lt,by decide,?_,?_⟩
  · rw [link.use _ lt]
    exact Nat.mod_lt _ (by decide)
  · rw [link.use _ lt,use_bit]
    exact use

theorem root_block {k : Key} (v : Valid k) (top : k.saved = []) :
    blk K.store (rank k) = K.one (rank k) % 2^22 := by
  rw [blk_rank v,top]
  rfl

theorem seed_sound (s : Sub J K) (ag : Agree d (tables K.store)) (link : Linked p K)
    (ne : i.val ≠ 0) (h : seedM J i.val = true) :
    PayShard.seedAt d p (PayShard.code i) = true := by
  obtain ⟨k,hk,top,eq⟩ := root_index (PayShard.decode i).1
    fun e => ne ((PayShard.emptyIndex i).mp e)
  simp only [seedM,strict_eq,codeM_eq,← eq,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨word,lt,row,use⟩ := h
  have one : J.one (rank k) = K.one (rank k) :=
    (s.one _).resolve_left (Nat.ne_of_gt word)
  have same : J.row (J.one (rank k) % 2^22) = K.row (J.one (rank k) % 2^22) :=
    (s.row _).resolve_left (Nat.ne_of_gt row)
  have block : blk K.store (rank k) = J.one (rank k) % 2^22 := by
    rw [root_block (root_valid hk) top,one]
  refine seed_of ag link hk ?_ ?_
  · rw [block]
    exact lt
  · rw [block,← same]
    exact use

theorem light_sound (s : Sub J K) (cp : Copied K) (ag : Agree d (tables K.store))
    (link : Linked p K) (ne : i.val ≠ 0) (h : lightM J i.val = true) :
    PayShard.seedAt d p (PayShard.code i) = true := by
  obtain ⟨k,hk,top,eq⟩ := root_index (PayShard.decode i).1
    fun e => ne ((PayShard.emptyIndex i).mp e)
  simp only [lightM,strict_eq,codeM_eq,← eq,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨lt,use⟩ := h
  have word : J.one (rank k) ≠ 0 := by
    intro e
    rw [e,Nat.zero_testBit] at use
    exact Bool.false_ne_true use
  have one : J.one (rank k) = K.one (rank k) := (s.one _).resolve_left word
  have v := root_valid hk
  rw [one] at lt use
  refine seed_of ag link hk ?_ ?_
  · rw [root_block v top]
    exact lt
  · have tag := copied_at cp v
    rw [← use_bit,tag,laneTag,top]
    exact (use_bit (K.one (rank k))).trans use

/-! ### One window -/

def sweep (f : Nat → Bool) (j : Nat) : Bool :=
  checkRange (fun i => strict i fun i => Nat.beq i 0 || f i) 12 (4096*j)
    (min 4096 (23714-4096*j))

def seeds (J : Joint) : Nat → Bool := sweep (seedM J)
def light (J : Joint) : Nat → Bool := sweep (lightM J)

theorem sweep_window (x : Sharded.Input) {f : Nat → Bool} {j : Nat} (hj : j < 6)
    (sound : ∀ i : Fin 23714, i.val ≠ 0 → f i.val = true →
      PayShard.seedAt x.data.d x.data.p (PayShard.code i) = true) (h : sweep f j = true) :
    PayShard.starts x j = true := by
  refine (Sharded.window_iff _).mpr ⟨by unfold Mask.start; omega,fun i hi => ?_⟩
  have lt := i.isLt
  have t := (checkRange_iff.mp h).2 i.val (by omega) (by omega)
  simp only [strict_eq,Bool.or_eq_true,Nat.beq_eq] at t
  change PayShard.seedAt x.data.d x.data.p (PayShard.code i) = true
  by_cases z : i.val = 0
  · have e : PayShard.code i = [] := (PayShard.emptyIndex i).mpr z
    rw [e]
    exact Mask.need_finish.mpr ⟨by decide,fun h => absurd h Bool.false_ne_true⟩
  · exact sound i z (t.resolve_left z)

/-- Window `j` of the payment starts, for every packet that reads its graph and masks from a
store with these records. -/
theorem seeds_window (s : Sub J K) (x : Sharded.Input) (ag : Agree x.data.d (tables K.store))
    (link : Linked x.data.p K) {j : Nat} (hj : j < 6) (h : seeds J j = true) :
    PayShard.starts x j = true :=
  sweep_window x hj (fun _ ne => seed_sound s ag link ne) h

/-- The same window without a row read, when the row masks are the copied masks. -/
theorem light_window (s : Sub J K) (cp : Copied K) (x : Sharded.Input)
    (ag : Agree x.data.d (tables K.store)) (link : Linked x.data.p K) {j : Nat} (hj : j < 6)
    (h : light J j = true) : PayShard.starts x j = true :=
  sweep_window x hj (fun _ ne => light_sound s cp ag link ne) h

end PriceKey
