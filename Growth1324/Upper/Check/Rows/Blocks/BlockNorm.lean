import Growth1324.Upper.Check.Rows.Blocks.BlockMatrix
import Growth1324.Upper.Check.Rows.Blocks.MirroredSquare

open Packed Assembly
namespace BlockZ

variable {n : ℕ} (D : Tier n) (d : Data D) (x : Input D)

def hrow (i : ℕ) (j : Col D.k) := if h : i < D.r then D.H ⟨i,h⟩ j else 0

def hx (i : ℕ) := dot x.X (hrow D i)

def prior (j : Fin D.k) : ℕ → ℤ
  | 0 => 0
  | u+1 => if h : u < 8 then x.X (⟨u,h⟩,j) else 0

def slope (j : Col D.k) := D.a j * (x.X j - prior D x j.2 j.1.val)

def allowance := (x.G * base (10+D.t))^2 - ∑ j, slope D x j ^ 2

theorem qH (i : Fin D.r) :
    qmv (fun j => dyad 40 (D.H j)) (block D d x).x i = scaled (d.r+1) (hx D x i.val) := by
  unfold hx dot
  rw [qmv,← sumScaled]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hrow,i.isLt,dite_eq_left,dyad,block]
  rw [mul_comm (x.X j)]
  exact scaleMul rfl _ _

theorem qSlope (j : Col D.k) :
    dyad 40 D.a j * ((block D d x).x j - prev (block D d x).x j.2 j.1.val) =
    scaled (d.r+1) (slope D x j) := by
  have p (u : ℕ) : prev (block D d x).x j.2 u =
      (prior D x j.2 u : ℚ) / 2^(d.r+1) := by
    cases u with
    | zero => simp [prev,prior]
    | succ u =>
      rw [prev,prior]
      split
      · rfl
      simp
  rw [p,slope,← scaleMul (a := 40) (b := d.r+1) rfl,Int.cast_sub,sub_div]
  rfl

theorem scaledSquares {J : Type} [Fintype J] (r : ℕ) (f : J → ℤ) :
    (∑ i, (scaled r (f i))^2) = ((∑ i, f i ^ 2 : ℤ) : ℚ) / (2^(40+r) : ℚ)^2 := by
  simp only [scaled,div_pow,Int.cast_sum,Int.cast_pow]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem normIff (ha : aligned D d = true) :
    coeffOK D (block D d x) = true ↔
      (0 ≤ x.G ∧ squares D.r (hx D x) ≤ allowance D x) ∧ ∀ j, 0 ≤ x.B j := by
  have hg := (of_decide_eq_true ha).1
  have gg : (block D d x).g = scaled (d.r+1) (x.G * base (10+D.t)) := by
    rw [← scaleMul hg]
    simp [block,base]
  have sign (v : ℤ) (s : ℕ) : (0 : ℚ) ≤ (v : ℚ) / 2^s ↔ 0 ≤ v := by
    rw [le_div_iff₀ (by positivity : (0:ℚ) < 2^s),zero_mul]
    exact_mod_cast Iff.rfl
  have sg : 0 ≤ (block D d x).g ↔ 0 ≤ x.G := sign _ _
  have sa (j : Fin D.l) : 0 ≤ (block D d x).a j ↔ 0 ≤ x.B j := sign _ _
  rw [coeffOK,Bool.and_eq_true,normOK,decide_eq_true_eq,decide_eq_true_eq,sg,gg]
  simp only [sa,qH,qSlope,scaledSquares]
  rw [Folded.Error.squares_sum,← Fin.sum_univ_eq_sum_range,allowance,
    ← add_div,scaled,div_pow,div_le_div_iff_of_pos_right (by positivity),
    ← Int.cast_add,← Int.cast_pow,Int.cast_le,le_sub_iff_add_le]

def mirrorCol (t : ℕ) (j : Col D.k) :=
  pack (t+1) (2*D.r) (mirror D.r (fun i => hrow D i j))

def normRoom (t b : ℕ) (cap c : Col D.k → ℤ) :=
  decide ((∀ j, c j = mirrorCol D t j) ∧ ∀ i : Fin D.r, bound cap (D.H i) ≤ (b : ℤ))

def normTest (t b : ℕ) (c : Col D.k → ℤ) :=
  decide (0 ≤ x.G ∧ ∀ j, 0 ≤ x.B j) && room t D.r b (allowance D x) &&
    squareTest t D.r (dot x.X c) (allowance D x)

theorem normSpec {t b : ℕ} {cap c : Col D.k → ℤ} (ha : aligned D d = true)
    (hr : normRoom D t b cap c = true) (guard : ∀ j, |x.X j| ≤ cap j) :
    normTest D x t b c = true ↔
      room t D.r b (allowance D x) = true ∧ coeffOK D (block D d x) = true := by
  obtain ⟨cols,fit⟩ := of_decide_eq_true hr
  have p : dot x.X c = pack (t+1) (2*D.r) (mirror D.r (hx D x)) := by
    rw [show c = mirrorCol D t from funext cols]
    unfold mirrorCol
    rw [dotSpec]
    apply pack_eq
    intro i _
    simp only [mirror,hx,dot]
    by_cases hi : i < D.r <;> simp [hi]
  have g (i : ℕ) (hi : i < D.r) : (hx D x i).natAbs ≤ b := by
    have e : hrow D i = D.H ⟨i,hi⟩ := by funext j; simp [hrow,hi]
    have z := (dotBound guard (hrow D i)).trans (e.symm ▸ fit ⟨i,hi⟩)
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact z
  rw [normTest,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,normIff D d x ha]
  constructor
  · rintro ⟨⟨⟨sg,sb⟩,u⟩,v⟩
    exact ⟨u,⟨sg,(ms p g u).mp v⟩,sb⟩
  rintro ⟨u,⟨sg,v⟩,sb⟩
  exact ⟨⟨⟨sg,sb⟩,u⟩,(ms p g u).mpr v⟩

end BlockZ
