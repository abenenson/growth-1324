import Growth1324.Upper.Check.Guards.CopyPresence
import Growth1324.Upper.Check.Guards.TierTest
import Growth1324.Upper.Check.Guards.RationalRows

open Folded Folded.Order Folded.Order.Arithmetic Signed Signed.Gap.RealGap
open Graph.Binding Graph.Binding.Mask
namespace Assembly

variable {n : ℕ}

structure Block (D : Tier n) where
  coarse : Bool
  code : Fin 8 → ℤ
  x : Pay (Col D.k)
  a : Pay (Fin D.l)
  g : ℚ

variable (e : Contour.Site ≃ Fin n) (q : ExactGap.Weights) (b : PayCheck.Book n)
  (B : Book) (tree : Tree) (D : Tier n) (v : Block D)

def dyad {I : Type} (s : ℕ) (x : I → ℤ) : Pay I := fun i => (x i : ℚ) / 2^s

def phiQ {k : ℕ} (pick : Fin k ↪ Fin 26) : QMat (Fin n) (Fin k) :=
  fun i j => dyad 40 (b.φ i) (pick j)

def potQ (z : Reserve n) :=
  qmv (phiQ b (Function.Embedding.refl _)) (dyad (10+D.t) (D.c z.1)) z.2

def inputQ (z : Reserve n) :=
  qmv (qslots (phiQ b D.pick)) v.x z + qmv D.extra v.a z

def resultQ (z : Reserve n) :=
  qmv (qslots (phiQ b D.pick)) (qmv (fun i => dyad 40 (D.A i)) v.x) z +
    v.g * potQ b D z + qmv D.major v.a z

def coeffOK :=
  normOK (fun i => dyad 40 (D.H i)) (dyad 40 D.a) v.x v.g &&
    decide (∀ j, 0 ≤ v.a j)

def extraOK := columnOK ExactGap.alpha (Scan.B e (ExactGap.bias q)) D.extra D.major

variable (d : Tables) (p : Graph.Binding.Mask.Plan) (u : CopiesInt) (c : ℕ)

def routeOK (tier : Bool) (z : Fin 8 → ℤ) :=
  decide (tier = p.coarse c ∧ ∀ j, Tv d c j = some (z j) ∧ need p tier (z j) = true)

def readOK :=
  decide (∀ j : Fin 8, ∀ i, RootBinding.read p (decodedData b u) c (v.code j) i =
    inputQ b D v (j,i))

def storageOK (y : Pay (Reserve n)) (out : ℕ → Fin n → ℚ) :=
  decide (∀ s : Fin 8, Used p c s.val → ∀ i, y (Floor.cap s.val,i) ≤ out s.val i)

def blockGuard :=
  routeOK d p c v.coarse v.code && coeffOK D v && readOK b D v p u c &&
    storageOK p c (resultQ b D v) (PayCheck.outputQ b c)

theorem cast_dyad {I : Type} (s : ℕ) (x : I → ℤ) :
    liftPay (dyad s x) = decode s x := by
  funext i
  simp [liftPay,dyad,Folded.Order.Arithmetic.decode]

theorem cast_matrix {I J : Type} (s : ℕ) (x : Table I J) :
    realMat (fun i => dyad s (x i)) = matrix s x := by
  exact funext fun i => cast_dyad s (x i)

variable (hc : commonOK e q b B tree = true)
include hc

theorem cast_phi {k : ℕ} (pick : Fin k ↪ Fin 26) :
    realMat (phiQ b pick) = features e pick B := by
  funext i j
  unfold commonOK at hc
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2 i (pick j)
  change liftPay (dyad 40 (b.φ i)) (pick j) = _
  rw [cast_dyad]
  simp only [Folded.Order.Arithmetic.decode,eq,Int.cast_sub,Int.cast_natCast,
    Int.cast_pow,Int.cast_ofNat]
  rfl

theorem cast_pot : liftPay (potQ b D) = V e B D := by
  funext z
  change liftPay (qmv (phiQ b (Function.Embedding.refl _))
    (dyad (10+D.t) (D.c z.1))) z.2 = _
  rw [cast_mv,cast_phi e q b B tree hc,cast_dyad]
  rfl

theorem cast_result :
    liftPay (resultQ b D v) =
      candidate (slots (features e D.pick B)) (matrix 40 D.A) (V e B D)
        (realMat D.major) (liftPay v.x) (liftPay v.a) v.g := by
  funext z
  rw [liftPay,resultQ,Rat.cast_add,Rat.cast_add,Rat.cast_mul]
  change liftPay (qmv (qslots (phiQ b D.pick)) (qmv (fun i => dyad 40 (D.A i)) v.x)) z +
    (v.g : ℝ) * liftPay (potQ b D) z + liftPay (qmv D.major v.a) z = _
  rw [cast_mv,cast_slots,cast_phi e q b B tree hc,cast_mv,cast_matrix,
    cast_pot e q b B tree D hc,cast_mv]
  rfl

theorem cast_input (h : readOK b D v p u c = true) (j : Fin 8) (i : Fin n) :
    (RootBinding.read p (decodedData b u) c (v.code j) i : ℝ) =
      (∑ k, features e D.pick B i k * liftPay v.x (j,k)) +
        mv (realMat D.extra) (liftPay v.a) (j,i) := by
  unfold readOK at h
  rw [of_decide_eq_true h j i,inputQ,Rat.cast_add]
  change liftPay (qmv (qslots (phiQ b D.pick)) v.x) (j,i) +
    liftPay (qmv D.extra v.a) (j,i) = _
  rw [cast_mv,cast_slots,cast_phi e q b B tree hc,eval_slots,cast_mv]
/-- Under the common and tier checks, a passing block supplies a supersolution bounded by the outputs on used slots. -/
theorem checked_block (hp : packedOK e B tree D = true) (he : extraOK e q D = true)
    (h : blockGuard b D v d p u c = true) :
    ∃ y : Pay (Reserve n), Super ExactGap.alpha (Scan.B e (ExactGap.bias q))
      (fun j => RootBinding.read p (decodedData b u) c (RootBinding.slot d c j.1) j.2) y ∧
      ∀ s, Used p c s → ∀ i, y (Floor.cap s,i) ≤ PayCheck.outputQ b c s i := by
  obtain ⟨guard,sign,energy⟩ := ready e q b B tree D hc hp
  simp only [blockGuard,coeffOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨route,ng,na⟩,reads⟩,store⟩ := h
  have slotEq : RootBinding.slot d c = v.code := by
    funext j
    unfold routeOK at route
    rw [RootBinding.slot,((of_decide_eq_true route).2 j).1]
    rfl
  have hg := norm_bound ng
  rw [cast_matrix,cast_dyad] at hg
  rw [slotEq]
  refine Folded.local_row e (ExactGap.bias q) ExactGap.alpha (features e D.pick B)
    (matrix 40 D.A) (matrix 40 D.H) (matrix D.z D.Z) (decode 40 D.a) (decode 40 D.dual)
    (V e B D) guard sign energy (realMat D.extra) (realMat D.major)
    (liftPay v.x) (liftPay v.a) v.g hg (fun j => Rat.cast_nonneg.mpr (of_decide_eq_true na j))
    (column_bound he) v.code (RootBinding.read p (decodedData b u) c) (resultQ b D v)
    (cast_input e q b B tree D v p u c hc reads) (cast_result e q b B tree D v hc)
    (Used p c) (PayCheck.outputQ b c) ?_
  intro s used
  unfold storageOK at store
  exact of_decide_eq_true store ⟨s,used.2.1⟩ used

end Assembly
