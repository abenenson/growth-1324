import Growth1324.Upper.Check.Rows.Copies.CopyScales

open Packed BlockZ
namespace CopyZ

variable {m : ℕ} (D : Layout m) (v : FreeRound.Vec) (G : ℤ)

def column (j : Fin D.k) :=
  pack (D.t+1) (2*m) (mirror m (fun i => row D i j))

def ready := absent D &&
  decide ((∀ j, D.C j = column D j) ∧ ∀ i, bound D.cap (entry D i) ≤ (D.b : ℤ))

def fits := decide (∀ j, |subvec D v j| ≤ D.cap j)
def packedY := BlockZ.dot (subvec D v) D.C
def valid (Q : ℤ) := decide (0 ≤ G ∧ G < base D.beta) && room D.t m D.b Q
def norm :=
  let Q := q D G
  valid D G Q && squareTest D.t m (packedY D v) Q

theorem packedEq (h : ready D = true) :
    packedY D v = pack (D.t+1) (2*m) (mirror m (imageZ D v)) := by
  have c := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).1
  rw [packedY,show D.C = column D from funext c]
  unfold column
  rw [dotSpec]
  apply pack_eq
  intro i _
  by_cases hi : i < m <;> simp [mirror,hi,imageZ,BlockZ.dot]

theorem bounded (h : ready D = true) (g : fits D v = true) (i : ℕ) (hi : i < m) :
    (imageZ D v i).natAbs ≤ D.b := by
  have u := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).2 ⟨i,hi⟩
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs,imageZ,show row D i = entry D ⟨i,hi⟩ by funext j; simp [row,hi]]
  unfold fits at g
  rw [decide_eq_true_eq] at g
  exact (dotBound g _).trans u

theorem mirrorSpec (h : ready D = true) (g : fits D v = true) :
    norm D v G = true ↔
    (G < base D.beta ∧ room D.t m D.b (q D G) = true) ∧
    (0 ≤ value D.g G ∧ Coefficient.sq (fun i =>
      Coefficient.eval (Coefficient.unpack v) (Assembly.dyad D.h (D.H i))) ≤ (value D.g G)^2) := by
  rw [norm]
  rw [Bool.and_eq_true,normSpec D (Bool.and_eq_true_iff.mp h).1,sign]
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨a,b⟩,r⟩,s⟩
    exact ⟨⟨b,r⟩,a,(ms (packedEq D v h) (bounded D v h g) r).mp s⟩
  rintro ⟨⟨b,r⟩,a,s⟩
  exact ⟨⟨⟨a,b⟩,r⟩,(ms (packedEq D v h) (bounded D v h g) r).mpr s⟩

end CopyZ
