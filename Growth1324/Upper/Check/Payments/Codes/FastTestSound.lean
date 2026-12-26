import Growth1324.Upper.Check.Payments.Codes.FastTest
import Growth1324.Upper.Check.Rows.Dense.PackedStoreTest

/-! `fast` equals the unchanged `PayOrig.run`, for every code, packet and price.

The premises are `Agrees`, which compares the fixed coefficients once, and two signs of the words
of ones. Both sides keep the same guards, so a refusal of one is a refusal of the other. -/
namespace PayFold
open FreeRound PayPack PayCheck List
open P9Leaf (force force_eq)

/-! ### Folds -/

theorem forceZ_eq {α : Type} (x : ℤ) (K : ℤ → α) : forceZ x K = K x := by
  cases x with
  | ofNat m => exact force_eq m fun m => K (Int.ofNat m)
  | negSucc m => exact force_eq m fun m => K (Int.negSucc m)

theorem listK_eq {ι α : Type} (f : ι → ℤ) (is : List ι) (K : List ℤ → α) :
    listK f is K = K (is.map f) := by
  induction is generalizing K with
  | nil => rfl
  | cons i is ih =>
    change forceZ (f i) (fun y => listK f is fun ys => K (y :: ys)) = _
    rw [forceZ_eq,ih]
    rfl

theorem dotK_eq {α : Type} (xs ys : List ℤ) (s : ℤ) (K : ℤ → α) :
    dotK xs ys s K = K (s + (zipWith (· * ·) xs ys).sum) := by
  induction xs generalizing ys s with
  | nil => exact congrArg K (add_zero s).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact congrArg K (add_zero s).symm
    | cons y ys =>
      change forceZ (s + x*y) (fun s => dotK xs ys s K) = _
      rw [forceZ_eq,ih,zipWith_cons_cons,sum_cons,add_assoc]

theorem squareK_eq {α : Type} (xs ys : List ℤ) (s : ℤ) (K : ℤ → α) :
    squareK xs ys s K = K (s + (zipWith (fun x y => (x*y)^2) xs ys).sum) := by
  induction xs generalizing ys s with
  | nil => exact congrArg K (add_zero s).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact congrArg K (add_zero s).symm
    | cons y ys =>
      change forceZ (x*y) (fun t => forceZ (s + t*t) fun s => squareK xs ys s K) = _
      rw [forceZ_eq,forceZ_eq,ih,zipWith_cons_cons,sum_cons,add_assoc,sq (x*y)]

theorem normK_eq {α : Type} (xs : List ℤ) (m : List (List ℤ)) (s : ℤ) (K : ℤ → α) :
    normK xs m s K = K (s + (m.map fun r => (zipWith (· * ·) r xs).sum^2).sum) := by
  induction m generalizing s with
  | nil => exact congrArg K (add_zero s).symm
  | cons r m ih =>
    change dotK r xs 0 (fun t => forceZ (s + t*t) fun s => normK xs m s K) = _
    rw [dotK_eq,forceZ_eq,ih,map_cons,sum_cons,zero_add,add_assoc,sq]

/-- One step puts the product on the side of its sign. -/
theorem mix_step {α : Type} (v : ℤ) (vs : List ℤ) (c : Cell) (cs : List Cell) (p q : ℕ) (s a : ℤ)
    (K : ℕ → ℕ → ℤ → ℤ → α) : ∃ x y : ℕ, (x : ℤ) - y = (p : ℤ) - q + v*c.1 ∧
      mixK (v :: vs) (c :: cs) p q s a K = forceZ (s+v) fun s =>
        forceZ (a + (v.natAbs : ℤ)*c.2) fun a => mixK vs cs x y s a K := by
  obtain ⟨word,size⟩ := c
  cases word with
  | ofNat w =>
    cases v with
    | ofNat m =>
      refine ⟨p + m*w,q,?_,rfl⟩
      change ((p + m*w : ℕ) : ℤ) - (q : ℤ) = (p : ℤ) - (q : ℤ) + (m : ℤ)*(w : ℤ)
      push_cast
      ring
    | negSucc m =>
      refine ⟨p,q + (m+1)*w,?_,rfl⟩
      change (p : ℤ) - ((q + (m+1)*w : ℕ) : ℤ) = (p : ℤ) - (q : ℤ) + Int.negSucc m*(w : ℤ)
      rw [Int.negSucc_eq]
      push_cast
      ring
  | negSucc w =>
    cases v with
    | ofNat m =>
      refine ⟨p,q + m*(w+1),?_,rfl⟩
      change (p : ℤ) - ((q + m*(w+1) : ℕ) : ℤ) = (p : ℤ) - (q : ℤ) + (m : ℤ)*Int.negSucc w
      rw [Int.negSucc_eq]
      push_cast
      ring
    | negSucc m =>
      refine ⟨p + (m+1)*(w+1),q,?_,rfl⟩
      change ((p + (m+1)*(w+1) : ℕ) : ℤ) - (q : ℤ) =
        (p : ℤ) - (q : ℤ) + Int.negSucc m*Int.negSucc w
      rw [Int.negSucc_eq m,Int.negSucc_eq w]
      push_cast
      ring

theorem mixK_eq {α : Type} (vs : List ℤ) (cs : List Cell) (p q : ℕ) (s a : ℤ)
    (K : ℕ → ℕ → ℤ → ℤ → α) : ∃ x y : ℕ,
      (x : ℤ) - y = (p : ℤ) - q + (zipWith (fun v c => v*c.1) vs cs).sum ∧
      mixK vs cs p q s a K = K x y (s + (zipWith (fun v _ => v) vs cs).sum)
        (a + (zipWith (fun v c => |v| * c.2) vs cs).sum) := by
  induction vs generalizing cs p q s a with
  | nil =>
    refine ⟨p,q,(add_zero ((p : ℤ) - q)).symm,?_⟩
    change K p q s a = K p q (s+0) (a+0)
    rw [add_zero,add_zero]
  | cons v vs ih =>
    cases cs with
    | nil =>
      refine ⟨p,q,(add_zero ((p : ℤ) - q)).symm,?_⟩
      change K p q s a = K p q (s+0) (a+0)
      rw [add_zero,add_zero]
    | cons c cs =>
      obtain ⟨x,y,e,step⟩ := mix_step v vs c cs p q s a K
      obtain ⟨x',y',e',rest⟩ := ih cs x y (s+v) (a + |v| * c.2)
      refine ⟨x',y',?_,?_⟩
      · rw [e',e]
        simp only [zipWith_cons_cons,sum_cons,add_assoc]
      · rw [step,forceZ_eq,forceZ_eq,Int.natCast_natAbs,rest]
        simp only [zipWith_cons_cons,sum_cons,add_assoc]

theorem allK_eq (p : ℕ → Bool) (ls : List ℕ) : allK p ls = ls.all p := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change (p l && allK p ls) = _
    rw [ih,all_cons]

/-! ### Rows of a fixed width -/

theorem zip_fin {α β γ : Type} (n : ℕ) (f : α → β → γ) (g : Fin n → α) (h : Fin n → β) :
    zipWith f ((finRange n).map g) ((finRange n).map h) =
      (finRange n).map fun i => f (g i) (h i) := by
  rw [zipWith_map,zipWith_self]

theorem sum_fin {n : ℕ} (f : Fin n → ℤ) : ((finRange n).map f).sum = ∑ i, f i :=
  (Fin.sum_univ_def f).symm

theorem fin26_eq : fin26 = finRange 26 := by decide

/-- The twenty ordinary and the six auxiliary fields of a row. -/
theorem parts (v : Vec) : (finRange 26).map v =
    (finRange 20).map (core v) ++ (finRange 6).map (aux v) := by
  rw [← fin26_eq]
  rfl

/-- A row of twenty coefficients meets the ordinary fields alone. -/
theorem zip_core {γ : Type} (f : ℤ → ℤ → γ) (a : Fin 20 → ℤ) (v : Vec) :
    zipWith f ((finRange 20).map a) ((finRange 26).map v) =
      (finRange 20).map fun j => f (a j) (core v j) := by
  have h := zipWith_append (f := f) (l₁ := (finRange 20).map a) (l₁' := [])
    (l₂ := (finRange 20).map (core v)) (l₂' := (finRange 6).map (aux v))
    (by simp only [length_map])
  rw [append_nil] at h
  rw [parts,h,zipWith_nil_left,append_nil,zip_fin]

theorem core_zip {γ : Type} (f : ℤ → ℤ → γ) (a : Fin 20 → ℤ) (v : Vec) :
    zipWith f ((finRange 26).map v) ((finRange 20).map a) =
      (finRange 20).map fun j => f (core v j) (a j) := by
  rw [zipWith_comm]
  exact zip_core (fun x y => f y x) a v

variable {M : Lists} {C : PayShare.Columns} {m : MapF}

theorem gaugeK_eq (A : Agrees M C m) (v : Vec) (g : ℤ) :
    gaugeK M ((finRange 26).map v) g = gaugeOK m v g := by
  have rows : (M.hf.map fun r => (zipWith (· * ·) r ((finRange 26).map v)).sum^2).sum =
      ∑ i, (∑ j, m.hf i j * core v j)^2 := by
    rw [A.hf,map_map,← sum_fin]
    refine congrArg List.sum (map_congr_left fun i _ => ?_)
    change (zipWith (· * ·) ((finRange 20).map fun j => m.hf i j) _).sum^2 = _
    rw [zip_core,sum_fin]
  have last : (zipWith (fun x y => (x*y)^2) ((finRange 26).map v) M.sigma).sum =
      ∑ j, (m.sigma j * core v j)^2 := by
    rw [A.sigma,core_zip,sum_fin]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  unfold gaugeK gaugeOK
  rw [normK_eq,squareK_eq,forceZ_eq,rows,last]
  change (decide (0 ≤ g) && decide (0 + _ + _ ≤ g*ExactGap.U*(g*ExactGap.U))) = _
  rw [zero_add,← sq,← Bool.decide_and]
  rfl

/-- The transformed row, field by field. -/
theorem transform_eq (A : Agrees M C m) (v : Vec) (g : ℤ) :
    M.tr.map (fun r => dotK r (g :: (finRange 26).map v) (Int.ofNat 0) fun s => s) =
      (finRange 26).map (transform m v g) := by
  rw [A.tr,map_map]
  refine map_congr_left fun k _ => ?_
  dsimp only [Function.comp_apply]
  rw [dotK_eq,show Int.ofNat 0 = 0 from rfl,zero_add,zipWith_cons_cons,sum_cons,parts,zipWith_append (by simp only [length_map]),
    zip_fin,zip_fin,sum_append,sum_fin,sum_fin]
  unfold transform
  simp only [mul_comm (m.tf _ k),mul_comm (m.wf _ k),mul_comm (m.vf k)]
  ring

/-! ### Rounding -/

/-- The entries that `roundK` hands on. -/
def roundL : List ℤ → List ℤ → ℤ → List ℤ
  | z :: zs, r :: rs, e => ((z+r)/1099511627776 + e) :: roundL zs rs 0
  | _, _, _ => []

theorem roundK_eq {α : Type} (zs rs : List ℤ) (e : ℤ) (K : List ℤ → α) :
    roundK zs rs e K = K (roundL zs rs e) := by
  induction zs generalizing rs e K with
  | nil => rfl
  | cons z zs ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      change forceZ ((z+r)/1099511627776 + e) (fun y => roundK zs rs 0 fun ys => K (y :: ys)) = _
      rw [forceZ_eq,ih]
      rfl

theorem up_eq (z e : ℤ) : (z+1099511627775)/1099511627776 + e = ce z + e := by
  change _ = (z + 1099511627776 - 1)/1099511627776 + e
  rw [add_sub_assoc]
  rfl

theorem near_eq (z : ℤ) : (z+549755813888)/1099511627776 + 0 = near z := by
  rw [add_zero]
  rfl

theorem rounded_eq (z : Vec) (bf : ℤ) :
    roundL ((finRange 26).map z) gain bf = (finRange 26).map (rounded z bf) := by
  have up (x : ℤ) : (x+1099511627775)/1099511627776 + 0 = ce x := by rw [up_eq,add_zero]
  rw [← fin26_eq]
  change ((_ : ℤ) :: _) = _ :: _
  refine congrArg₂ cons (up_eq _ _) ?_
  iterate 19 refine congrArg₂ cons (near_eq _) ?_
  iterate 6 refine congrArg₂ cons (up _) ?_
  rfl

/-! ### Packed words -/

theorem cellK_eq {α : Type} (o β : ℤ) (v : Vec) (r : Row) (K : ℤ → ℤ → α) :
    cellK o β ((finRange 26).map v) ((finRange 26).map r) K =
      K (mix o β r v).1 (mix o β r v).2 := by
  obtain ⟨x,y,e,all⟩ := mixK_eq ((finRange 26).map v) ((finRange 26).map r) 0 0 (Int.ofNat 0)
    (Int.ofNat 0) fun p q s a =>
      forceZ (Int.sub (Int.subNatNat p q) (Int.mul (Int.mul s β) o)) fun p => K p a
  unfold cellK
  refine all.trans ((forceZ_eq _ _).trans ?_)
  change K (Int.subNatNat x y - (0 + _)*β*o) (0 + _) = _
  rw [Int.subNatNat_eq_coe,e,zip_fin,zip_fin,zip_fin,sum_fin,sum_fin,sum_fin]
  change K (0 - 0 + _ - (0 + _)*β*o) (0 + _) = _
  rw [sub_zero,zero_add,zero_add,zero_add]
  rfl

theorem signs_eq {o : ℤ} (pos : 0 ≤ o) (t : ℕ) (c : Cell) : signs t o c.1 c.2 = test t o c := by
  have h : ((Packed.base t * o).toNat : ℤ) = Packed.base t * o :=
    Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg _) pos)
  unfold signs
  rw [force_eq]
  change (decide (c.2 < Packed.base t) &&
    Nat.beq ((c.1 + ((Packed.base t * o).toNat : ℤ)).toNat &&& (Packed.base t * o).toNat)
      (Packed.base t * o).toNat) = _
  rw [h]
  refine congrArg₂ (· && ·) rfl (Bool.eq_iff_iff.mpr ?_)
  rw [sign,decide_eq_true_eq]
  exact Iff.of_eq Nat.beq_eq

theorem abs_eq (x : ℤ) : Int.ofNat x.natAbs = |x| := Int.natCast_natAbs x
theorem bias_eq : Int.ofNat (Nat.pow 2 42) = offset := rfl
set_option exponentiation.threshold 400 in
theorem gap_eq : Int.ofNat (Nat.pow 2 374) = gapOffset := by
  change ((2^374 : ℕ) : ℤ) = (2 : ℤ)^374
  exact Nat.cast_pow 2 374

variable {n : ℕ} {L : ℕ → Cell} {d : Graph.Binding.Tables} {b : Book n}

theorem rowK_eq (A : Agrees M C b.free) (wide : 0 ≤ C.wide) (thin : 0 ≤ C.thin) (w : Graph.Word)
    (v : Vec) (g : ℤ) : rowK M C L ((finRange 26).map v) g (b.h w) b.free.bf (PayShard.expected w) =
      row test (PayOrig.stored C L) b w v (transform b.free v g) := by
  unfold rowK
  rw [A.wide,cellK_eq,listK_eq,transform_eq A,A.psi,cellK_eq,forceZ_eq,roundK_eq,rounded_eq,A.thin,
    cellK_eq,forceZ_eq,cellK_eq,forceZ_eq,forceZ_eq,allK_eq,bias_eq,gap_eq]
  unfold row
  dsimp only
  rw [Bool.and_assoc]
  refine congrArg₂ (· && ·) ?_ (congrArg₂ (· && ·) ?_ (congrArg (all _) (funext fun l => ?_)))
  · rw [abs_eq]
    exact signs_eq wide 479 (stepCell (PayOrig.stored C L) v (transform b.free v g))
  · rw [abs_eq]
    exact signs_eq thin 151 (capCell (PayOrig.stored C L) (b.h w) b.free.bf (transform b.free v g))
  · rw [abs_eq]
    exact signs_eq thin 151 (labelCell (PayOrig.stored C L) (b.h w) (demand (PayOrig.stored C L) v) l)

/-- The new form is the unchanged test. -/
theorem fast_eq (A : Agrees M C b.free) (wide : 0 ≤ C.wide) (thin : 0 ≤ C.thin) (w : Graph.Word) :
    fast M C L d b w = PayOrig.run C L d b w := by
  unfold fast PayOrig.run runCode
  refine congrArg₂ (· && ·) rfl ?_
  split
  · rfl
  cases PayShard.direct d w with
  | none => rfl
  | some a =>
    dsimp only
    refine congrArg₂ (· && ·) rfl ?_
    by_cases ht : b.tags w = PayShard.expected w
    · refine congrArg₂ (· && ·) rfl ?_
      rw [listK_eq,forceZ_eq,forceZ_eq,forceZ_eq,fin26_eq,gaugeK_eq A,ht,rowK_eq A wide thin]
    · rw [decide_eq_false ht]
      rfl

/-- What a production shard uses. -/
theorem fast_run (A : Agrees M C b.free) (wide : 0 ≤ C.wide) (thin : 0 ≤ C.thin) (w : Graph.Word)
    (ok : fast M C L d b w = true) : PayOrig.run C L d b w = true :=
  (fast_eq A wide thin w).symm.trans ok

/-- A new price changes no fixed coefficient. -/
theorem Agrees.priced (A : Agrees M C b.free) (p : ℤ) :
    Agrees M C (PayOrig.priced b p).free := A

end PayFold
