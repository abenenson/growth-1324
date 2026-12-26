import Growth1324.Upper.Check.Guards.CoarseCopies
import Tests.Upper.Prices.SignedSum

open Coefficient Assembly AssemblyTests FreeRound ExactGap Graph.Binding Graph.Binding.Mask
namespace CoefficientTests

def signedFeature : Row := fun j => if j = 0 then 1 else if j = 1 then -2 else 0
def shifted : Vec := fun j => if j = 0 ∨ j = 1 then 1 else 0
def half : Row := fun j => if j = 1 then tick / 2 else 0

theorem ties :
    nearestOK (tick/2) tick = true ∧ nearestOK (tick/2) 0 = false ∧
    nearestOK (-(tick/2)) 0 = true ∧ nearestOK (-(tick/2)) (-tick) = false := by
  decide +kernel

theorem ceilings :
    ceilingOK (-(tick/2)) 0 = true ∧ ceilingOK (-(tick/2)) (-tick) = false ∧
    ceilingOK 0 tick = false ∧ ceilingOK 0 0 = true := by
  decide +kernel

theorem paidTie :
    siteOK ⟨2,1⟩ signedFeature = true ∧ siteOK ⟨2,0⟩ signedFeature = false ∧
    roundedOK ⟨2,1⟩ half shifted = true ∧
    fieldOK ⟨2,1⟩ half (fun _ => 0) 0 = false := by
  decide +kernel

theorem unpaidLoss :
    eval signedFeature (fun j => if j = 1 then tick else 0) < eval signedFeature half := by
  norm_num [eval,half,mul_ite,signedFeature,tick,U]

theorem negativeOmega (P : Policy) (f : Row) (j : Field) (h : 20 ≤ j.val) (bad : f j < 0) :
    siteOK P f ≠ true := by
  intro ok
  unfold siteOK at ok
  exact bad.not_ge ((of_decide_eq_true ok).2.2.2.1 j h)

theorem directedOmega :
    fieldOK ⟨2,1⟩ (fun _ => tick/2) (fun _ => 0) 20 = false ∧
    fieldOK ⟨2,1⟩ (fun _ => tick/2) (fun _ => 1) 25 = true := by
  decide +kernel

theorem padding :
    padded 2 (fun j => if j = 19 then 1 else 0) = false ∧
    padded 2 (fun j => if j = 20 then 1 else 0) = true ∧
    fieldOK ⟨2,1⟩ (fun _ => tick/2) (fun _ => 0) 19 = false ∧
    fieldOK ⟨2,1⟩ (fun _ => 0) (fun _ => 1) 2 = false := by
  decide +kernel

theorem missing (width : ℕ) (x : Row) : same width x none = false := by
  rfl

theorem coordinate {width : ℕ} {a : Row} {w : Vec}
    (j : Field) (wrong : a j ≠ unpack w j) : same width a (some w) ≠ true := by
  intro h
  exact wrong (congrFun (same_exact h) j)

theorem tailMismatch :
    same 2 (fun j => if j = 25 then 1 else 0) (some (fun _ => 0)) ≠ true := by
  apply coordinate 25
  decide +kernel

variable {n : ℕ} (b : PayCheck.Book n) (p : Plan) (u : CopiesInt) (c : ℕ)
  (P : Bool → Policy) (D : Tier n) (v : Block D) (E : Expansion D) (d : Tables)

theorem terminal :
    get b p u c 0 = some unitRow ∧ unpack unitRow 0 = 1 ∧ unpack unitRow 25 = 0 := by
  exact ⟨rfl,by decide +kernel,by decide +kernel⟩

theorem tags :
    get b (masks 128 128 true) u 0 (-6918) = some (b.label 6918) ∧
    get b (masks 128 128 true) u 1 (-6918) = u.label 6918 := by
  exact ⟨rfl,rfl⟩

theorem tierSwitch :
    get b (masks 128 128 true) u 1 (jump 0 7) = u.dest 0 7 ∧
    get b (masks 128 128 true) u 0 (jump 1 7) = some (b.out 1 7) ∧
    narrow (masks 128 128 true) 0 (jump 1 7) = true ∧
    narrow (masks 128 128 true) 0 (jump 0 7) = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem aliasConflict (r s : Fin 8) (eq : v.code r = v.code s)
    (bad : input D v E r ≠ input D v E s) : reads b p u c P D v E ≠ true := by
  intro h
  have hr := same_exact (PayCheck.all_sites.mp h r)
  rw [eq] at hr
  exact bad (hr.trans (same_exact (PayCheck.all_sites.mp h s)).symm)

theorem signedCode (r : Fin 8) (ne : v.code r ≠ 0)
    (bad : Tv d c r = some (-(v.code r))) :
    smallBlock b p u c P D v E d ≠ true := by
  intro h
  simp only [smallBlock,routeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := Option.some.inj (((h.1.1.1.2 r).1).symm.trans bad)
  omega

theorem missingBit (r : Fin 8) (bad : need p v.coarse (v.code r) = false) :
    smallBlock b p u c P D v E d ≠ true := by
  intro h
  simp only [smallBlock,routeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Bool.false_ne_true (bad.symm.trans (h.1.1.1.2 r).2)

theorem usedEntrance (s : Fin 8) (used : Used p c s)
    (bad : roundedOK (P (p.coarse c)) (result D v E (Floor.cap s)) (b.out c s) ≠ true) :
    store b (P (p.coarse c)) D v E p c ≠ true := by
  intro h
  exact bad (of_decide_eq_true (PayCheck.all_sites.mp h s) used)

theorem noCopy (M : Transfer n) (x : Vec) (g : ℚ) :
    compareCopy (P true) M x g none = false := by
  rfl

theorem negativeNorm (M : Transfer n) (x y : Vec) (g : ℚ) (neg : g < 0) :
    compareCopy (P true) M x g (some y) ≠ true := by
  intro h
  change formed (P true) M (unpack x) g y = true at h
  simp only [formed,Bool.and_eq_true,decide_eq_true_eq] at h
  exact neg.not_ge h.1.1.1

theorem missingTargetCopy (M : Transfer n) (hs : sites b (P true) = true)
    (hf : factor b (P true) M = true) (t s : ℕ) (used : Used p t s)
    (fine : p.coarse t = false) (size : p.usc t < 256) (bit : (p.usc t).testBit s = true)
    (miss : u.dest t s = none) : smallCopies b (P true) M p u ≠ true := by
  intro h
  exact missingTarget b p u t s used fine size bit miss
    (copyGuard b (P true) M p u hs hf h)

theorem missingTagCopy (M : Transfer n) (hs : sites b (P true) = true)
    (hf : factor b (P true) M = true) (l : ℕ) (lo : 0 < l) (hi : l ≤ 6918)
    (bit : p.labc l = true) (miss : u.label l = none) :
    smallCopies b (P true) M p u ≠ true := by
  intro h
  exact missingLabel b p u l lo hi bit miss (copyGuard b (P true) M p u hs hf h)

theorem omittedOffset (e : Contour.Site ≃ Fin n) (q : Weights)
    (B : Folded.Order.Book) (tree : Folded.Order.Tree) (i : Fin n) (j : Field)
    (raw : b.φ i j = (Folded.Order.Arithmetic.literal e (Function.Embedding.refl _) B i j : ℤ)) :
    commonOK e q b B tree ≠ true := by
  intro h
  unfold commonOK at h
  have hφ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2 i j
  rw [raw] at hφ
  omega

end CoefficientTests
