module

public import Growth1324.Lower.MaskedJoins.Exact
public import Growth1324.Lower.AlignedTransfer

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal AlignedTransfer VectorSupport TreeGaps
open scoped ENNReal Classical
noncomputable section

def slot (B : Library) : Fin B.m := ⟨0,by have := B.bound; omega⟩
def single (B : Library) : Index B := flat (slot B)

namespace ReadingMap
variable {B : Library} [Finite (Index B)] (L : ReadingMap B) {p : ℝ} (hp : PriceOK (1-p))

/-- One fixed finite formula per input, independent of the vector. -/
def code (i : Index B) := Classical.choose (L.exact_formula hp i)

def num (v : Values B) (i : Index B) := (L.code hp i).eval (1-p) v
def alpha (v : Values B) (i : Index B) := L.num hp v i * (1 - U v)⁻¹

theorem both_directions {v : Values B} (hv : Inside v) (i : Index B) :
    0 ≤ L.num hp v i ∧ ENNReal.ofReal (L.num hp v i) = BlockRenewal.C L.test p v i :=
  ⟨Formula.nn _ hp hv, (Classical.choose_spec (L.exact_formula hp i) v hv).symm⟩

theorem numerator : Numerator L.test p (fun _ => L.num hp) := by
  intro v nv uv i
  have b := L.both_directions hp ⟨nv,uv⟩ i
  exact ⟨b.1,b.2.le⟩

theorem includes (v : Values B) (nv : 0 ≤ v) (uv : U v < 1) (i : Index B) :
    0 ≤ L.num hp v i ∧ BlockRenewal.C L.test p v i ≤ ENNReal.ofReal (L.num hp v i) := by
  have b := L.both_directions hp ⟨nv,uv⟩ i
  exact ⟨b.1,b.2.ge⟩

theorem admissible : Admissible L.test p (L.alpha hp) :=
  (L.numerator hp).exactFactor

theorem lone_bound {v : Values B} (hv : Inside v) :
    (1 - U v)⁻¹ ≤ L.alpha hp v (single B) := by
  have b := L.both_directions hp hv (single B)
  obtain ⟨pr,price⟩ := lone_word (j := slot B) rfl (L.lone _ rfl) p
  have one : 1 ≤ L.num hp v (single B) := by
    apply (ENNReal.ofReal_le_ofReal_iff b.1).mp
    rw [b.2]
    refine le_trans ?_ (le_tsum (fun a : Prim L.test (single B) =>
      ENNReal.ofReal (projectedV B p (single B).val (shapes a.val.1) a.val.2) *
        pay (nn v) a.val.1) ⟨([],[true]),pr⟩)
    simp [single,price,pay]
  exact le_mul_of_one_le_left (inv_nonneg.mpr (sub_nonneg.mpr hv.2.le)) one

end ReadingMap

def Used (B : Library) (a : B.shape) := ∃ i : Index B, a ∈ i.val
abbrev Symbol (B : Library) := Subtype (Used B)
abbrev Key (B : Library) := Symbol B × Symbol B
abbrev Table (B : Library) := Key B → ℝ

variable {B : Library}

instance finiteSymbol [Finite (Index B)] : Finite (Symbol B) := by
  let f : (Σ i : Index B, Fin i.val.length) → Symbol B := fun z =>
    ⟨z.1.val[z.2.val],z.1,List.getElem_mem z.2.isLt⟩
  apply Finite.of_surjective f
  rintro ⟨a,i,m⟩
  obtain ⟨k,h,e⟩ := List.mem_iff_getElem.mp m
  exact ⟨⟨i,⟨k,h⟩⟩,Subtype.ext e⟩

def unitSymbol (B : Library) : Symbol B := ⟨B.single,single B,by simp [single,flat]⟩
def ss (B : Library) : Key B := (unitSymbol B,unitSymbol B)
def entry (t : Table B) (d a : B.shape) :=
  if hd : Used B d then
    if ha : Used B a then t (⟨d,hd⟩,⟨a,ha⟩) else 0
  else 0

theorem entry_key (t : Table B) (k : Key B) :
    entry t k.1.val k.2.val = t k := by simp [entry,k.1.property,k.2.property]

theorem entry_nn {t : Table B} (nt : 0 ≤ t) (d a : B.shape) : 0 ≤ entry t d a := by
  unfold entry
  split
  · split
    · exact nt _
    · exact le_rfl
  · exact le_rfl

end
end Growth1324.Lower.MaskedJoins
