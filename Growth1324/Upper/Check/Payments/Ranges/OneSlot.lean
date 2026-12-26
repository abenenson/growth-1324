import Growth1324.Upper.Check.Payments.Ranges.CodecRows

/-! One slot of a codec row, reduced to its scalar rule, and one window of slots. -/
namespace PriceRange
open Packed Folded Folded.Order Folded.Order.Arithmetic Signed Assembly SliceGuard
open TableCodec (Bank dotAt upAt wordOf modes field rowOf checkpoint)
open CloseRule (sheetWith)

variable {k m : ℕ} {φ M d c F : Bank}

/-- The rule of a slot: the output is the rounded token plus the rounded direct product, and it
is small. `z` is the row, eight to a site. -/
def Rule (φ d F : Bank) (k m z l : ℕ) : Prop :=
  field F m (z/8) (z%8) (m+1+l) =
      rd 30 .nearest ((2^30-424128020) * field F m (z/8) (z%8) l) +
        rd 60 .nearest (dotAt φ d k (z/8) (z%8) l) ∧
    (field F m (z/8) (z%8) (m+1+l)).natAbs < 2^90

/-! ## One slot -/

/-- `RowSource.slot` after its row has been fetched. -/
def slotOf {t : ℕ} (a : RowSource.Row m t) (A w limit : ℕ) (p : ℤ × ℤ) (u x : ℤ) (l : Fin m) :
    Bool :=
  let q := a.picks.get l
  let s := RowSource.edgeAt a q
  near (RowSource.closeAt a q) s p u x &&
    (BoundaryParts.position m A w l.val s.sumWord a.square &&
      BoundaryParts.field limit l.val x a.square)

theorem slotOf_ok (z : ℕ) (l : Fin m) {u x : ℤ} (hu : u = field F m (z/8) (z%8) l.val)
    (hx : x = field F m (z/8) (z%8) (m+1+l.val)) (rule : Rule φ d F k m z l.val) :
    slotOf (rowOf φ M d c F k m z) 162 (2*m+1) (2^90)
      (dotAt φ M k (z/8) (z%8) l.val,dotAt φ d k (z/8) (z%8) l.val) u x l = true := by
  have hl := l.isLt
  have picks : (rowOf φ M d c F k m z).picks.get l = ⟨l.val,l.val,l.val,l.val⟩ :=
    PayTab.get_vec _ _
  have token : (2^30-424128020) * field F m (z/8) (z%8) l.val = scaledToken u := by
    rw [hu,scaledToken]
    norm_num [Packed.Q]
  obtain ⟨eq,lim⟩ := rule
  rw [← hx,token] at eq
  unfold slotOf
  dsimp only
  rw [picks]
  refine Bool.and_eq_true_iff.mpr ⟨?_,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · have a := point_ok (t := 60) (count := m) (o := .nearest) (f := dotAt φ M k (z/8) (z%8)) hl rfl
    have b := point_ok (t := 60) (count := m) (o := .nearest) (f := dotAt φ d k (z/8) (z%8)) hl rfl
    have e := point_ok (t := 30) (count := m) (o := .nearest)
      (f := fun j => (2^30-424128020) * field F m (z/8) (z%8) j) hl token
    have s := point_ok (t := 0) (count := 2*m+1) (o := .nearest)
      (f := fun j => if j < m then field F m (z/8) (z%8) (m+1+j)
        else if j < 2*m then field F m (z/8) (z%8) (m+1+(2*m-1-j)) else 0)
      (show l.val < 2*m+1 by omega) ((ite_eq_left hl).trans (hx.symm.trans eq))
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,e⟩,s⟩,decide_eq_true eq⟩
  · have back : (if 2*m-1-l.val < m then field F m (z/8) (z%8) (m+1+(2*m-1-l.val))
        else if 2*m-1-l.val < 2*m then field F m (z/8) (z%8) (m+1+(2*m-1-(2*m-1-l.val)))
        else 0) = field F m (z/8) (z%8) (m+1+l.val) := by
      rw [ite_eq_right (by omega),ite_eq_left (by omega),
        show 2*m-1-(2*m-1-l.val) = l.val by omega]
    have s := cell_in (t := 0) (count := 2*m+1) (o := .nearest)
      (f := fun j => if j < m then field F m (z/8) (z%8) (m+1+j)
        else if j < 2*m then field F m (z/8) (z%8) (m+1+(2*m-1-j)) else 0)
      (show 2*m-1-l.val < 2*m+1 by omega)
    exact decide_eq_true ⟨rfl,rfl,rfl,rfl,(congrArg Prod.fst s).trans back⟩
  · exact decide_eq_true ⟨hx.symm,lim⟩

/-! ## The checkpoint -/

theorem digit_checkpoint (h : Outputs F) (i : ℕ) {r l : ℕ} (hr : r < 8) (hl : l < m) :
    valueAt 192 ((2*m+1)*r+l) (2^161) (checkpoint F m i) = field F m i r l := by
  let g : Vec := fun j =>
    if j % (2*m+1) < m then field F m i (j/(2*m+1)) (j%(2*m+1))
    else if j % (2*m+1) = 2*m then field F m i (j/(2*m+1)) m else 0
  have b (j : ℕ) : |g j| ≤ 2^127 := by
    change |if j % (2*m+1) < m then field F m i (j/(2*m+1)) (j%(2*m+1))
      else if j % (2*m+1) = 2*m then field F m i (j/(2*m+1)) m else 0| ≤ 2^127
    split_ifs
    · exact field_range h _ _ _
    · exact field_range h _ _ _
    · norm_num
  have v : Fits 192 (8*(2*m+1)) fun j => g j + 2^161 := fun j _ => by
    have a := abs_le.mp (b j)
    have e : (2:ℤ)^127 + 2^161 < base 192 := by norm_num [base]
    have e' : (2:ℤ)^127 ≤ 2^161 := by norm_num
    constructor <;> linarith [a.1,a.2]
  have e : Encodes 192 (8*(2*m+1)) (2^161) g (checkpoint F m i) :=
    Int.toNat_of_nonneg (CloseRule.pack_nonneg v)
  have lane : ((2*m+1)*r+l) % (2*m+1) = l := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have group : ((2*m+1)*r+l) / (2*m+1) = r := by
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  rw [Packed.read e v (by nlinarith)]
  change (if ((2*m+1)*r+l) % (2*m+1) < m then _ else _) = _
  rw [lane,group,ite_eq_left hl]

/-! ## One window -/

theorem total_fin (n : ℕ) (f : Vec) : total n f = ∑ j : Fin n, f j.val := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,Fin.sum_univ_castSucc]; rfl

/-- The products that `PayBranch` reads from the cache, as the codec writes them. -/
theorem dots_eq {x : Sharded.Input} (T : PayTab.TreeCache x) (D : Tier x.data.n) (N : PayTab.Mat)
    (hs : ∀ i j, PayTab.signed x T i (D.pick j) = TableCodec.phi φ i.val j.val)
    (hr : ∀ q, PayTab.rounded D N q = (M.int q.val,d.int q.val))
    (l : Fin D.m) (i : Fin x.data.n) (r : Fin 8) :
    PayBranch.dots x T D N l i r =
      (dotAt φ M D.k i.val r.val l.val,dotAt φ d D.k i.val r.val l.val) := by
  have at_ (j : Fin D.k) : (finProdFinEquiv (l,finProdFinEquiv (r,j))).val =
      8*D.k*l.val + (D.k*r.val+j.val) := by
    change (j.val + D.k*r.val) + 8*D.k*l.val = _
    omega
  unfold PayBranch.dots dotAt
  simp only [hs,hr,at_]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum,total_fin]
  · simp only [Prod.snd_sum,total_fin]

/-- What the packet and its cache must read for the slots of one tier. -/
structure Cells (p : Gauge.Packet) (v : PayTab.TreeCache (Gauge.input p)) (t : Bool)
    (φ M d F : Bank) : Prop where
  outputs : ∀ r i l, (p.sheets t).X (r,i) ((p.sheets t).idx l) =
    field F (p.sheets t).m i.val r.val ((p.sheets t).m+1+l.val)
  words : ∀ i, (p.sheets t).word i = checkpoint F (p.sheets t).m i.val
  bits : (p.sheets t).w = 90
  features : ∀ i j, PayTab.signed (Gauge.input p) v i ((p.sheets t).pick j) =
    TableCodec.phi φ i.val j.val
  matrix : ∀ q, PayTab.rounded ((Gauge.input p).data.tiers t) (v.mats t) q =
    (M.int q.val,d.int q.val)

theorem via_rank {n : ℕ} (D : Tier n) (f : Reserve n → Fin D.m → Bool) (z : Reserve n)
    (l : Fin D.m) :
    BoundaryParts.via D (BoundaryParts.rankSlot D).symm f (BoundaryParts.rankSlot D (z,l)) =
      f z l := by
  unfold BoundaryParts.via
  rw [Equiv.symm_apply_apply]

theorem sheet_window {s : Intake.Shape} (x : Intake.SheetData s) (offsets mask blank root : ℕ)
    (W : ℕ → ℕ) (ok : s.valid = true) (S : Gauge.Sheet)
    (e : S = Intake.sheet (sheetWith x φ M d c F offsets mask blank root W) ok) (o : Outputs F)
    (hX : ∀ r i l, S.X (r,i) (S.idx l) = field F S.m i.val r.val (S.m+1+l.val))
    (hW : ∀ i, S.word i = checkpoint F S.m i.val) (hw : S.w = 90)
    (dots : Fin S.m → Fin 16796 → Fin 8 → ℤ × ℤ)
    (hd : ∀ l i r, dots l i r =
      (dotAt φ M S.k i.val r.val l.val,dotAt φ d S.k i.val r.val l.val))
    (j : ℕ) (live : Graph.Binding.Mask.start j < 16796*8*S.m)
    (rule : ∀ q, q < 16796*8*S.m → q/4096 = j → Rule φ d F S.k S.m (q/S.m) (q%S.m)) :
    Sharded.window (BoundaryParts.via (RowSource.tier (Gauge.deck S))
      (BoundaryParts.rankSlot (RowSource.tier (Gauge.deck S))).symm
      (RowSource.slot (Gauge.deck S) dots (2^S.w))) j = true := by
  refine (Sharded.window_iff _).mpr ⟨live,fun q hq => ?_⟩
  subst e
  obtain ⟨⟨z,l⟩,rfl⟩ := (BoundaryParts.rankSlot (RowSource.tier (Gauge.deck
    (Intake.sheet (sheetWith x φ M d c F offsets mask blank root W) ok)))).surjective q
  obtain ⟨r,i⟩ := z
  have hl : l.val < s.m := l.isLt
  have at_ : (BoundaryParts.rankSlot (RowSource.tier (Gauge.deck
      (Intake.sheet (sheetWith x φ M d c F offsets mask blank root W) ok))) ((r,i),l)).val =
      l.val + s.m*(r.val+8*i.val) := rfl
  have g := rule _ (Fin.isLt _) hq
  rw [at_] at g
  have row : (l.val + s.m*(r.val+8*i.val)) / s.m = r.val+8*i.val := by
    rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hl,Nat.zero_add]
  have lane : (l.val + s.m*(r.val+8*i.val)) % s.m = l.val := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
  change Rule φ d F s.k s.m ((l.val + s.m*(r.val+8*i.val)) / s.m)
    ((l.val + s.m*(r.val+8*i.val)) % s.m) at g
  rw [row,lane] at g
  have site : (r.val+8*i.val)/8 = i.val := by omega
  have res : (r.val+8*i.val)%8 = r.val := by omega
  refine (via_rank _ _ _ _).trans ?_
  have fetch : RowSource.fetch (Gauge.deck
      (Intake.sheet (sheetWith x φ M d c F offsets mask blank root W) ok)) (r,i) =
      rowOf φ M d c F s.k s.m (r.val+8*i.val) := PayTab.get_vec _ _
  have u := digit_checkpoint (m := s.m) o i.val r.isLt hl
  have main := slotOf_ok (M := M) (c := c) (r.val+8*i.val) l
    (u := digit (CloseRule.plan s.m offsets mask blank root W) (x.word i)
      (index (CloseRule.plan s.m offsets mask blank root W) l.val r))
    (x := x.X (r,i) (s.idx (Bool.and_eq_true_iff.mp ok).2 l))
    (by rw [site,res]; exact (congrArg (valueAt 192 ((2*s.m+1)*r.val+l.val) (2^161)) (hW i)).trans u)
    (by rw [site,res]; exact hX r i l) g
  have read : dots l i r = (dotAt φ M s.k i.val r.val l.val,dotAt φ d s.k i.val r.val l.val) :=
    hd l i r
  have wide : x.w = 90 := hw
  rw [site,res,← read,← wide] at main
  exact (congrArg (fun a : RowSource.Row s.m 30 => slotOf a 162 (2*s.m+1) (2^x.w) (dots l i r)
    (digit (CloseRule.plan s.m offsets mask blank root W) (x.word i)
      (index (CloseRule.plan s.m offsets mask blank root W) l.val r))
    (x.X (r,i) (s.idx (Bool.and_eq_true_iff.mp ok).2 l)) l) fetch).trans main

/-- One slot window of a tier, from the scalar rule at the slots that it owns. -/
theorem slots_window {p : Gauge.Packet} {t : Bool} (h : Form p t φ M d c F)
    (v : PayTab.TreeCache (Gauge.input p)) (o : Outputs F) (cells : Cells p v t φ M d F) (j : ℕ)
    (live : Graph.Binding.Mask.start j < 16796*8*(p.sheets t).m)
    (rule : ∀ q, q < 16796*8*(p.sheets t).m → q/4096 = j →
      Rule φ d F (p.sheets t).k (p.sheets t).m (q/(p.sheets t).m) (q%(p.sheets t).m)) :
    PayBranch.run (Gauge.bundle p) v t (.points .slots) j = true :=
  sheet_window h.rest h.offsets h.mask h.blank h.root h.close h.valid (p.sheets t) h.sheet o
    cells.outputs cells.words cells.bits _
    (dots_eq (x := Gauge.input p) v ((Gauge.input p).data.tiers t) (v.mats t)
      cells.features cells.matrix) j live rule

end PriceRange
