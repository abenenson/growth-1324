module

public import Growth1324.Lower.MaskedJoins.Analytic
public import Growth1324.Lower.EndpointTransfer

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open TreeGaps BlockRenewal AlignedTransfer EndpointTransfer Filter Topology
open scoped Classical
noncomputable section
variable {B : Library} {L : ReadingMap B} {p : ℝ}

/-- The selection statistic and all projected indices are fixed as
the true alphabet varies. -/
def library (B : Library) (F : Finset Tree) : Library := { B with alphabet := F }

structure Sample (L : ReadingMap B) (p : ℝ) where
  alphabet : Finset Tree
  r : ℝ
  pos : 0 < r
  lt : r < p
  legal : Excludes (D := library B alphabet) L.test

namespace Sample
variable (s : Sample L p)

def table : Table B := fun k => T (library B s.alphabet) s.r k.1.val k.2.val

theorem nonneg (up : p < 1) : 0 ≤ s.table :=
  fun _ => (exact_lower (library B s.alphabet) s.pos (s.lt.trans up) _ _).1

theorem lower (up : p < 1) :
    Lowering (entry s.table) (T (library B s.alphabet) s.r) := by
  intro d a
  refine ⟨entry_nn (s.nonneg up) d a,?_⟩
  have n := (exact_lower (library B s.alphabet) s.pos (s.lt.trans up) d a).1
  unfold entry
  split
  · split
    · exact le_rfl
    · exact n
  · exact n

theorem at_key (k : Key B) :
    entry s.table k.1.val k.2.val = T (library B s.alphabet) s.r k.1.val k.2.val :=
  entry_key _ _

end Sample

namespace ReadingMap
variable (L : ReadingMap B)

def reindex (F : Finset Tree) (i : Index B) :
    Prim L.test i ≃ Prim (D := library B F) L.test i where
  toFun x := ⟨x.val,x.property.left,x.property.right,x.property.marked,x.property.simple,
    x.property.restricted⟩
  invFun x := ⟨x.val,x.property.left,x.property.right,x.property.marked,x.property.simple,
    x.property.restricted⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem change_alphabet (F : Finset Tree) (p : ℝ) (v : Values B) (i : Index B) :
    BlockRenewal.C (D := library B F) L.test p v i = BlockRenewal.C L.test p v i := by
  unfold BlockRenewal.C
  rw [← (L.reindex F i).tsum_eq]
  rfl

end ReadingMap

namespace ReadingMap
variable [Finite (Index B)] (L : ReadingMap B) (hp : PriceOK (1-p))

def model : Model where
  Coord := Index B
  Key := Key B
  finiteCoord := inferInstance
  finiteKey := inferInstance
  m := B.m
  bound := B.bound
  flats := flat
  pair := doubleton B
  ss := ss B
  step := L.step hp

theorem mass_eq (v : Values B) : (L.model hp).mass v = U v := by
  rw [U,tsum_fintype]
  rfl

theorem inside {v : Values B} : (L.model hp).Interior v ↔ Inside v := by
  change (0 ≤ v ∧ (L.model hp).mass v < 1) ↔ _
  rw [L.mass_eq]
  rfl

def stage (s : Sample L p) : Stage (L.model hp) p where
  D := library B s.alphabet
  coord := Equiv.refl _
  lengths := Equiv.refl _
  length_eq _ := rfl
  flat_eq _ := rfl
  pair_eq := rfl
  output k := k.1.val
  input k := k.2.val
  output_ss := rfl
  input_ss := rfl
  r := s.r
  pos := s.pos
  lt := s.lt
  Q := L.test
  legal := s.legal
  A := L.alpha hp
  admissible := by
    intro v nv uv
    obtain ⟨a,b⟩ := L.admissible hp v nv uv
    refine ⟨a,fun i => ?_⟩
    exact (b i).trans_eq (congrArg (fun z => z * ENNReal.ofReal (1-U v)⁻¹)
      (L.change_alphabet s.alphabet p v i).symm)
  P := tensor (entry s.table)
  lower := (s.lower (sub_pos.mp hp.1)).product

theorem represents (s : Sample L p) : (L.stage hp s).Represents :=
  fun _ _ _ => rfl

end ReadingMap

/-- Sequence of finite alphabets and coefficient expansions. No orbit
information is part of these data. -/
structure Data (L : ReadingMap B) (p : ℝ) where
  samples : ℕ → Sample L p
  increasing : Monotone (fun n => (samples n).r)
  radius : Tendsto (fun n => (samples n).r) atTop (𝓝 p)
  limit : Table B
  entries : ∀ k, Tendsto (fun n => (samples n).table k) atTop (𝓝 (limit k))
  positive : 0 < limit (ss B)

namespace Data
variable [Finite (Index B)] (D : Data L p) (hp : PriceOK (1-p))

def approx : Approximation (L.model hp) p where
  stage i := L.stage hp (D.samples i)
  represents i := L.represents hp (D.samples i)
  increasing := D.increasing
  radius := D.radius
  limit := D.limit
  entries := D.entries
  positive := D.positive

end Data
end
end Growth1324.Lower.MaskedJoins
