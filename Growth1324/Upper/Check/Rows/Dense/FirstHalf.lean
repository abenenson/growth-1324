import Growth1324.Upper.Check.Rows.Dense.DecoderLaws

/-! The first half of the dense test. `before_eq` says that the production `beforeWord` of a row
is the light `before`, for either tier, any positive rank and widths satisfying `Tied`. The premises are `Tied` for
the tier of the row, `At` for the row and the packed read mode. No row is evaluated.

Both sides reject a missing non-unit read. Even for a present vector encoded by word 0,
every field of the word 0 is `-2^(wo-1)`, which `Tied.absent` puts out of range. -/
namespace RowLeaf
open Assembly Graph.Binding Graph.Binding.Mask Coefficient
open P9Leaf (fld)

section
variable {n : ℕ} {D : Assembly.Tier n} {d : BlockZ.Data D} {S : ReadZ.Layout D}
  {L : BlockZ.TablesZ D} {V : ReadZ.Words D} {P : Policy} {T : Tier}
  (h : Tied T D d S L V P) {x : BlockZ.Input D} {w : ℕ} {g : ℤ} {b : ℕ} (hx : Cell T.z x w g b)
include h hx

/-! ### Ranges and norm -/

theorem ranges_eq : BlockZ.inputOK D L x = ranges T w g b := by
  have all := each_cols D.k fun c => |fld T.z.wx w c| ≤ (T.cx c : ℤ)
  rw [Bool.eq_iff_iff]
  unfold BlockZ.inputOK ranges cols
  rw [decide_eq_true_eq,Bool.and_eq_true,Bool.and_eq_true,P9Leaf.each_iff,P9Leaf.each_iff]
  simp only [within_iff]
  rw [h.k,h.l]
  constructor
  · intro a
    refine ⟨all.mpr fun r c => ?_,?_,fun l hl => ?_⟩
    · have e := a (.inl (r,c))
      change |x.X (r,c)| ≤ _ at e
      rw [hx.X,← h.cx] at e
      exact e
    · have e := a (.inr (.inl ()))
      change |x.G| ≤ _ at e
      rw [hx.G,← h.cg] at e
      exact e
    · have e := a (.inr (.inr ⟨l,hl⟩))
      change |x.B ⟨l,hl⟩| ≤ _ at e
      rw [hx.B,← h.cb] at e
      exact e
  · rintro ⟨a,c,e⟩ (j|(_|l))
    · change |x.X j| ≤ _
      rw [hx.X,← h.cx]
      exact all.mp a j.1 j.2
    · change |x.G| ≤ _
      rw [hx.G]
      exact c.trans_eq h.cg
    · change |x.B l| ≤ _
      rw [hx.B,← h.cb]
      exact e l.val l.isLt

theorem slope_eq (j : Col D.k) :
    BlockZ.slope D x j = slopeAt T w (j.1.val*D.k+j.2.val) := by
  obtain ⟨⟨r,hr⟩,c⟩ := j
  rw [BlockZ.slope,slopeAt,← h.a (⟨r,hr⟩,c),hx.X,h.k]
  refine congrArg (fun p : ℤ => T.a (r*D.k+c.val) * (fld T.z.wx w (r*D.k+c.val) - p)) ?_
  cases r with
  | zero =>
    have b : Nat.blt (0*D.k+c.val) D.k = true := by
      rw [Nat.blt_eq,Nat.zero_mul,Nat.zero_add]
      exact c.isLt
    change (0 : ℤ) = cond (Nat.blt (0*D.k+c.val) D.k) (Int.ofNat 0) _
    rw [b]
    rfl
  | succ r =>
    have m : (r+1)*D.k+c.val = r*D.k+c.val+D.k := by ring
    have b : Nat.blt ((r+1)*D.k+c.val) D.k = false := by
      rw [← Bool.not_eq_true,Nat.blt_eq,m]
      omega
    have s : Nat.sub ((r+1)*D.k+c.val) D.k = r*D.k+c.val := by
      rw [m]
      exact Nat.add_sub_cancel _ _
    change BlockZ.prior D x c (r+1) = cond (Nat.blt ((r+1)*D.k+c.val) D.k) (Int.ofNat 0)
      (fld T.z.wx w (Nat.sub ((r+1)*D.k+c.val) D.k))
    rw [b,s,BlockZ.prior,dite_eq_left (Nat.lt_of_succ_lt hr),hx.X]
    rfl

theorem allow_eq : BlockZ.allowance D x = allow T w g := by
  rw [BlockZ.allowance,allow,P9Leaf.sumZ_eq,cols,h.k,h.e,hx.G]
  refine congrArg₂ (· - ·) (pow_two _) ?_
  refine Eq.trans ?_ (sum_cols D.k fun c => square (slopeAt T w c))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slope_eq h hx j,pow_two]
  rfl

theorem bowl_eq : BlockZ.dot x.X L.H = bowl T w := by
  rw [bowl,P9Leaf.sumZ_eq,cols,h.k]
  refine Eq.trans ?_ (sum_cols D.k fun c => fld T.z.wx w c * T.H c)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hx.X,h.H]

omit hx in
theorem ball_eq (y q : ℤ) :
    (BlockZ.room L.u D.r L.b q && BlockZ.squareTest L.u D.r y q) = ball T y q := by
  rw [square_eq L.u h.rank,ball,h.u,h.m,h.h]
  refine congrArg (· && ballAt L.u D.r y q) ?_
  rw [Bool.eq_iff_iff,Bool.and_eq_true,BlockZ.room,decide_eq_true_eq,Nat.blt_eq,Nat.blt_eq]
  exact Iff.rfl

theorem norm_eq : BlockZ.normTest D x L.u L.b L.H = norm T w g b := by
  rw [BlockZ.normTest,norm,forceZ_eq,forceZ_eq,← allow_eq h hx,← bowl_eq h hx,Bool.and_assoc,
    ball_eq h]
  refine congrArg (· && ball T _ _) ?_
  rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.and_eq_true,P9Leaf.each_iff,nonneg_iff,h.l,hx.G]
  simp only [nonneg_iff,hx.B]
  exact and_congr Iff.rfl ⟨fun a l hl => a ⟨l,hl⟩,fun a l => a l.val l.isLt⟩

/-! ### Reads -/

omit h hx in
theorem pack_sum (s : ℕ) : ∀ (n : ℕ) (f : ℕ → ℤ),
    Packed.pack s n f = ∑ j ∈ Finset.range n, Packed.base (s*j) * f j
  | 0, _ => rfl
  | n+1, f => by
      rw [Packed.pack,pack_sum s n,Finset.sum_range_succ',Finset.mul_sum,Int.add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
      · unfold Packed.base
        rw [Nat.mul_succ,Nat.pow_add,Int.natCast_mul]
        ring
      · rw [Nat.mul_zero]
        exact (one_mul _).symm

omit h hx in
theorem word_eq (tv : ℕ) (v : ℕ → ℤ) : BlockZ.word tv (fun j => v j.val) = wordZ tv v := by
  rw [BlockZ.word,pack_sum,wordZ,P9Leaf.sumZ_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e : BlockZ.index j = ⟨j,Finset.mem_range.mp hj⟩ := dite_eq_left (Finset.mem_range.mp hj)
  rw [e]
  rfl

omit h hx in
theorem padded_eq (width : ℕ) (v : ℕ → ℤ) : padded width (fun j : Field => v j.val) =
    P9Leaf.each (fun j => or (Nat.blt j width) (or (Nat.ble 20 j) (isZero (v j)))) 26 := by
  rw [Bool.eq_iff_iff,P9Leaf.each_iff]
  unfold padded
  rw [decide_eq_true_eq]
  simp only [Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,isZero_iff]
  constructor
  · intro h j hj
    by_cases a : j < width
    · exact .inl a
    · by_cases b : 20 ≤ j
      · exact .inr (.inl b)
      · exact .inr (.inr (h ⟨j,hj⟩ (Nat.le_of_not_lt a) (Nat.lt_of_not_le b)))
  · intro h j a b
    rcases h j.val j.isLt with u | u | u
    · exact absurd u (Nat.not_lt.mpr a)
    · exact absurd u (Nat.not_le.mpr b)
    · exact u

omit hx in
theorem fits_eq (v : ℕ → ℤ) : ReadZ.fits D V (fun j : Field => v j.val) =
    P9Leaf.each (fun j => within (v j) T.cv) 26 := by
  rw [Bool.eq_iff_iff,P9Leaf.each_iff]
  unfold ReadZ.fits
  rw [decide_eq_true_eq]
  simp only [within_iff,h.cv]
  exact ⟨fun a j hj => a ⟨j,hj⟩,fun a j => a j.val j.isLt⟩

/-- The two sums of a read. -/
theorem dot_eq (s : Fin 8) : BlockZ.dot (ReadZ.vector D x s) (V.C s) =
    P9Leaf.sumZ (fun j => Int.mul (fld T.z.wx w (Nat.add (Nat.mul s.val T.z.k) j))
        (T.Vx s.val j)) T.z.k +
      P9Leaf.sumZ (fun l => Int.mul (fld T.z.wb b l) (T.Vb s.val l)) T.z.l := by
  rw [BlockZ.dot,Fintype.sum_sum_type,P9Leaf.sumZ_eq,P9Leaf.sumZ_eq,h.k,h.l,Finset.sum_range,
    Finset.sum_range]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun l _ => ?_)
  · change x.X (s,j) * _ = _
    rw [hx.X,← h.Vx]
    rfl
  · change x.B l * _ = _
    rw [hx.B,← h.Vb]
    rfl

/-- One read, for a vector that is present. -/
theorem read_eq (s : Fin 8) (width : ℕ) (v : ℕ → ℤ) :
    ReadZ.compareRow D S V true x s width (some fun j : Field => v j.val) =
      readAt T w b s.val width v := by
  have p : ReadZ.packed D S V x s (fun j : Field => v j.val) = isZero (Int.sub
      (Int.add (P9Leaf.sumZ (fun j => Int.mul (fld T.z.wx w (Nat.add (Nat.mul s.val T.z.k) j))
        (T.Vx s.val j)) T.z.k)
        (P9Leaf.sumZ (fun l => Int.mul (fld T.z.wb b l) (T.Vb s.val l)) T.z.l))
      (Int.mul (Int.ofNat (Nat.pow 2 T.sh)) (wordZ T.tv v))) := by
    rw [Bool.eq_iff_iff,isZero_iff]
    unfold ReadZ.packed
    rw [decide_eq_true_eq,dot_eq h hx s,word_eq,h.sh,h.tv]
    exact Iff.rfl
  rw [ReadZ.compareRow,ReadZ.guard,ite_eq_left (rfl : true = true),
    ite_eq_left (rfl : true = true),padded_eq,fits_eq h,p,Bool.and_assoc]
  rfl

omit h hx in
theorem fld_zero (wo j : ℕ) : fld wo 0 j = -((2^(wo-1) : ℕ) : ℤ) := by
  rw [P9Leaf.fld_eq,P9Leaf.field_eq,Nat.zero_div,Nat.zero_mod]
  exact zero_sub _

omit hx in
/-- The word 0 is refused by the range of the reads. -/
theorem absent_refused (s : Fin 8) (width : ℕ) :
    ReadZ.compareRow D S V true x s width (some fun j : Field => fld T.z.wo 0 j.val) =
      false := by
  rw [ReadZ.compareRow]
  have e : ReadZ.guard D V true (fun j : Field => fld T.z.wo 0 j.val) = false := by
    rw [ReadZ.guard,ite_eq_left (rfl : true = true)]
    unfold ReadZ.fits
    rw [decide_eq_false_iff_not]
    intro a
    have c : |fld T.z.wo 0 (0 : Field).val| ≤ V.wc := a 0
    rw [fld_zero,abs_neg,← h.cv,abs_of_nonneg (Int.natCast_nonneg _),Int.ofNat_le] at c
    exact absurd h.absent (Nat.not_lt.mpr c)
  rw [e,Bool.and_false,Bool.false_and]

/-- One read as the row asks for it. -/
theorem slot_read {R : Rows} {B : PayCheck.Book n} {p : Plan} {u : CopiesInt}
    {W : Bool → Policy} {i : ℕ} (s : Fin 8) (f : ℕ) (r : Read R T.z.wo B p u i f)
    (width : ∀ t, R.width t = (W t).width) :
    ReadZ.compareRow D S V true x s (W (narrow p i ((f : ℤ)-6918))).width
        (get B p u i ((f : ℤ)-6918)) = readOne T R (R.up i) w b s.val f := by
  have e : widthAt R (R.up i) f = (W (narrow p i ((f : ℤ)-6918))).width := by
    rw [widthAt,r.narrow,width]
  unfold readOne
  by_cases c : f = 6918
  · subst c
    have g : get B p u i (((6918 : ℕ) : ℤ)-6918) = some fun j : Field => unit j.val := by
      unfold Coefficient.get
      rw [ite_eq_left (by norm_num)]
      refine congrArg some (funext fun j => ?_)
      by_cases k : j = 0
      · subst k
        rfl
      · have o : Nat.beq j.val 0 = false := by
          rw [← Bool.not_eq_true,Nat.beq_eq]
          exact fun e => k (Fin.ext e)
        change (if j = 0 then ExactGap.U else 0) = cond (Nat.beq j.val 0) _ (Int.ofNat 0)
        rw [ite_eq_right k,o]
        rfl
    rw [g,read_eq h hx,e]
    rfl
  · have o : Nat.beq f 6918 = false := by
      rw [← Bool.not_eq_true,Nat.beq_eq]
      exact c
    rw [o,P9Leaf.force_eq,e]
    change _ = (Nat.blt 0 (wordAt R (R.up i) f) && _)
    rcases r.word c with k | ⟨k,none'⟩
    · by_cases zero : wordAt R (R.up i) f = 0
      · rw [k,zero,absent_refused h]
        rfl
      · have pos : Nat.blt 0 (wordAt R (R.up i) f) = true := by
          rw [Nat.blt_eq]
          exact Nat.pos_of_ne_zero zero
        rw [k,read_eq h hx,pos,Bool.true_and]
    · rw [none',k]
      rfl
end

/-! ### The first half of one stored row -/

/-- `beforeWord` of the production packet is the light first half, for either tier. -/
theorem before_eq {z : Sharded.Input} {a : BlockZ.PlanZ z} {v : ReadZ.PlanR a}
    {S : KeyPack.Store} {R : Rows} {T : Tier} {t : Bool} {i : BatchZ.Addr}
    (h : Tied T (z.data.tiers t) (a.data t) (v.layout t) (a.constants t) (v.words t)
      (z.policy t)) (mode : v.mode t = true) (same : z.data.p.coarse i.val = t)
    (r : At v S T.z R i) :
    BatchZ.beforeWord v S t i (BatchZ.load a t i) = before T R i.val (R.row i.val) := by
  subst same
  rw [BatchZ.beforeWord,Word22.strict_eq,BatchZ.loadEq]
  have hx : Cell T.z { a.values i with code := BatchZ.codesW (S.row i.val) }
      (R.x i.val) (R.g i.val) (R.b i.val) := ⟨r.cell.X,r.cell.G,r.cell.B⟩
  generalize hy : { a.values i with code := BatchZ.codesW (S.row i.val) } = y at hx
  have code' (s : Fin 8) : y.code s = ((code (S.row i.val) s.val : ℕ) : ℤ) - 6918 := by
    rw [← hy]
    rfl
  unfold BatchZ.beforeFree before
  simp only [P9Leaf.force_eq,forceZ_eq]
  rw [ranges_eq h hx,norm_eq h hx,r.row]
  refine congrArg (and _) ?_
  rw [Bool.eq_iff_iff,ReadZ.allReads,PayCheck.all_sites,P9Leaf.each_iff]
  have one (s : Fin 8) := slot_read h hx s _ (r.read s) r.width
  have two (s : Fin 8) : ReadZ.slot (z.data.tiers (z.data.p.coarse i.val))
      (v.layout (z.data.p.coarse i.val)) (v.words (z.data.p.coarse i.val))
      (v.mode (z.data.p.coarse i.val)) y (GlobalCheck.payBook z.data) z.data.p z.data.u i.val
      z.policy s = readOne T R (R.up i.val) (R.x i.val) (R.b i.val) s.val
        (code (S.row i.val) s.val) := by
    rw [ReadZ.slot,mode,code' s]
    exact one s
  constructor
  · intro all s hs
    exact (two ⟨s,hs⟩).symm.trans (all ⟨s,hs⟩)
  · intro all s
    exact (two s).trans (all s.val s.isLt)

end RowLeaf
