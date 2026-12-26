import Growth1324.Upper.Check.Rows.Blocks.BlockRow

open Coefficient Assembly
namespace BlockZ

variable {n : ℕ} (D : Tier n)

/-- The exponents e and g scale R and the input G respectively. The separate aligned test checks their compatibility. -/
structure Data (D : Tier n) where
  r : ℕ
  g : ℕ
  a : ℕ
  e : ℕ
  R : Fin 8 → Fin D.l → FreeRound.Vec
  F : Fin 8 → Fin D.l → Row

structure Input (D : Tier n) where
  X : Col D.k → ℤ
  G : ℤ
  B : Fin D.l → ℤ
  coarse : Bool
  code : Fin 8 → ℤ

variable (d : Data D) (x : Input D)

def aligned := decide (d.g + (10+D.t) = 40+(d.r+1) ∧ d.e + d.a = 40+(d.r+1))

def block : Block D :=
  ⟨x.coarse,x.code,dyad (d.r+1) x.X,dyad d.a x.B,(x.G : ℚ) / 2^d.g⟩

def expansion : Expansion D := ⟨d.F,fun s l => dyad d.e (d.R s l)⟩

abbrev Key := Col D.k ⊕ Unit ⊕ Fin D.l

def dataVec : Key D → ℤ := Sum.elim x.X (Sum.elim (fun _ => x.G) x.B)

def project (s : Fin 8) (c : Col D.k) : FreeRound.Vec :=
  fun i => ∑ j, if i = D.pick j then D.A (s,j) c else 0

def matrix (s : Fin 8) : Key D → FreeRound.Vec :=
  Sum.elim (project D s) (Sum.elim (fun _ => D.c s) (d.R s))

theorem projected (s : Fin 8) (c : Col D.k) (j : Fin D.k) :
    project D s c (D.pick j) = D.A (s,j) c := by
  simp [project,EmbeddingLike.apply_eq_iff_eq]

theorem outside (s : Fin 8) (c : Col D.k) (i : Field) (h : ∀ j, i ≠ D.pick j) :
    project D s c i = 0 := by simp [project,h]

theorem scaleMul {a b r : ℕ} (h : a+b = 40+r) (u v : ℤ) :
    (u : ℚ) / 2^a * ((v : ℚ) / 2^b) = scaled r (u*v) := by
  rw [div_mul_div_comm,← pow_add,h,scaled,Int.cast_mul]

theorem sumScaled {J : Type} [Fintype J] (r : ℕ) (f : J → ℤ) :
    (∑ j, scaled r (f j)) = scaled r (∑ j, f j) := by
  simp only [scaled,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]

theorem ax (s : Fin 8) (i : Field) :
    inject D (qmv (fun j => dyad 40 (D.A j)) (block D d x).x) s i =
      scaled (d.r+1) (∑ c, x.X c * project D s c i) := by
  simp only [inject,mix,axis,qmv,block,dyad,Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  rw [← sumScaled]
  apply Finset.sum_congr rfl
  unfold project
  intro c _
  rw [Finset.mul_sum,← sumScaled]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = D.pick j
  · rw [ite_eq_left h,ite_eq_left h,one_mul,mul_comm (x.X c),scaleMul rfl]
  simp [h,scaled]

theorem resultEq (ha : aligned D d = true) (s : Fin 8) :
    result D (block D d x) (expansion D d) s =
      fun i => scaled (d.r+1) (lin (dataVec D x) (matrix D d s) i) := by
  obtain ⟨hg,hr⟩ := of_decide_eq_true ha
  funext i
  rw [result,ax]
  have a : mix ((expansion D d).R s) (block D d x).a i =
      scaled (d.r+1) (∑ l, x.B l * d.R s l i) := by
    rw [mix,← sumScaled]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_comm (x.B l)]
    exact scaleMul hr _ _
  rw [a]
  simp only [lin,Fintype.sum_sum_type,Fintype.sum_unique,dataVec,matrix,Sum.elim_inl,
    Sum.elim_inr,block,dyad,scaleMul hg,scaledAdd,add_assoc]

end BlockZ
