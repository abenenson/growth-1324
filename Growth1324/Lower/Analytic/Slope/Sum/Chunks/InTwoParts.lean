module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.OverTables

/-! # One chunk, two declarations

The kernel keeps everything it computes for a declaration until the declaration is done, so ten large
labels in one theorem need too much memory. Here a chunk is accepted from two Booleans: the first labels lead to given running
numbers, and from these numbers the other labels lead to accepted cells. The conclusion is `chunkAt` of the whole chunk, unchanged.

`Pass`: a walk either refuses for every continuation, or hands fixed numbers to every continuation. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
open Arith.Pack (nf nf_eq V6 Env Quad Root1 strictV strictV_eq runs rootsOf prefixes preTests kid promRow stopRow)
open Arith.Pack.Stored (Row useN useP useD useQ)
noncomputable section
set_option maxRecDepth 8192

/-! ## 1. Every walk passes fixed numbers on or refuses -/

/-- Refused for every continuation, or handed on with numbers that do not depend on the continuation. -/
def Pass (f : Next → Bool) : Prop := (∃ A R T B S U, ∀ k, f k = k A R T B S U) ∨ ∀ k, f k = false

theorem part_pass (a b : ℤ) (x : Row) (A R T : ℕ) :
    (∃ A' R' T', ∀ k, addPart a b x A R T k = k A' R' T') ∨ ∀ k, addPart a b x A R T k = false := by
  rcases a with a | a
  · rcases b with b | b
    · simp only [addPart,nf_eq]
      generalize (Nat.ble 1 a && Nat.ble 1 b) = p
      generalize (smallV x.v && smallV x.s) = q
      cases p
      · exact .inr fun _ ↦ rfl
      cases q
      · exact .inr fun _ ↦ rfl
      cases Nat.ble b a
      · generalize Nat.ble (Nat.mul 16 (Nat.sub b a)) (Nat.add a b) = e
        cases e
        · exact .inr fun _ ↦ rfl
        · exact .inl ⟨_,_,_,fun _ ↦ rfl⟩
      · generalize Nat.ble (Nat.mul 16 (Nat.sub a b)) (Nat.add a b) = e
        cases e
        · exact .inr fun _ ↦ rfl
        · exact .inl ⟨_,_,_,fun _ ↦ rfl⟩
    · exact .inr fun _ ↦ rfl
  · exact .inr fun _ ↦ rfl

theorem row_pass (V : V6) (k : Row → Bool) : withRow V k = k ⟨cellsV 0 V,cellsV 1 V⟩ := by
  obtain ⟨a,b,c,d,e,f⟩ := V
  unfold withRow
  rw [strictV_eq]
  simp only [sealV,sealCell_eq]
  rfl

theorem seal_pass (u : Forest) (k : Forest → Bool) : sealF u k = k u := by
  induction u generalizing k with
  | nil => rfl
  | node c f hc hf => rw [sealF,hc,hf]

theorem states_pass (E : Env) (a : Root1) (l : List Root1) (pre : List (Option Quad)) (Ps : List Quad) (w₀ w₁ w₂ : ℕ → ℕ)
    (ds : List ℕ) (A R T B S U : ℕ) : Pass fun k ↦ addStates E a l pre Ps w₀ w₁ w₂ ds k A R T B S U := by
  induction ds generalizing A R T B S U with
  | nil => exact .inl ⟨A,R,T,B,S,U,fun _ ↦ rfl⟩
  | cons d ds ih =>
    simp only [addStates,nf_eq,row_pass]
    rcases E.nils[d]? with _ | q
    · exact .inr fun _ ↦ rfl
    dsimp only
    rcases runs E useD q (a :: l) [] with _ | ⟨s,t⟩
    · exact .inr fun _ ↦ rfl
    dsimp only
    generalize (⟨cellsV 0 (promRow E useQ a l pre Ps d q s t),cellsV 1 (promRow E useQ a l pre Ps d q s t)⟩ : Row) = x
    generalize (⟨cellsV 0 (stopRow E a l q s t d),cellsV 1 (stopRow E a l q s t d)⟩ : Row) = y
    rcases part_pass (.ofNat (w₀ d)) (.ofNat (w₁ d)) x A R T with ⟨A',R',T',h⟩ | h
    · rcases part_pass (.ofNat (w₂ d)) (.ofNat (w₀ d)) y B S U with ⟨B',S',U',g⟩ | g
      · rcases ih A' R' T' B' S' U' with ⟨A₁,R₁,T₁,B₁,S₁,U₁,i⟩ | i
        · exact .inl ⟨A₁,R₁,T₁,B₁,S₁,U₁,fun k ↦ (h _).trans ((g _).trans (i k))⟩
        · exact .inr fun k ↦ (h _).trans ((g _).trans (i k))
      · exact .inr fun _ ↦ (h _).trans (g _)
    · exact .inr fun _ ↦ h _

theorem label_pass (E : Env) (u : Forest) (w₀ w₁ w₂ : ℕ → ℕ) (A R T B S U : ℕ) :
    Pass fun k ↦ addLabel E u w₀ w₁ w₂ k A R T B S U := by
  unfold addLabel
  rcases rootsOf E useN u with _ | ⟨a,l⟩
  · exact .inr fun _ ↦ rfl
  dsimp only
  rcases prefixes E useN useP (kid E useN .nil).T (a :: l) (preTests E (a :: l)) (a :: l).length 1 [] [] [] [] [] [] with ⟨_,Ps,_,_⟩
  exact states_pass E a l _ Ps w₀ w₁ w₂ _ A R T B S U

variable {E : Env} {lab : ℕ → Forest} {rate : Bool → ℕ → ℕ → ℕ} {up : ℕ → ℕ}

theorem places_pass (I : List ℕ) (A R T B S U : ℕ) : Pass fun k ↦ addPlaces E lab rate up I k A R T B S U := by
  induction I generalizing A R T B S U with
  | nil => exact .inl ⟨A,R,T,B,S,U,fun _ ↦ rfl⟩
  | cons i I ih =>
    simp only [addPlaces,nf_eq,seal_pass]
    rcases label_pass E (lab i) (rate true i) (rate true (up i)) (rate false i) A R T B S U with ⟨A',R',T',B',S',U',h⟩ | h
    · rcases ih A' R' T' B' S' U' with ⟨A₁,R₁,T₁,B₁,S₁,U₁,g⟩ | g
      · exact .inl ⟨A₁,R₁,T₁,B₁,S₁,U₁,fun k ↦ (h _).trans (g k)⟩
      · exact .inr fun k ↦ (h _).trans (g k)
    · exact .inr fun _ ↦ h _

theorem places_append (I J : List ℕ) (k : Next) :
    addPlaces E lab rate up (I++J) k = addPlaces E lab rate up I (addPlaces E lab rate up J k) := by
  induction I with
  | nil => rfl
  | cons i I ih => simp only [List.cons_append,addPlaces,ih]

/-! ## 2. The two halves -/

/-- The six running numbers are these. -/
def sumsAre (A' R' T' B' S' U' : ℕ) : Next := fun A R T B S U ↦
  Nat.beq A A' && (Nat.beq R R' && (Nat.beq T T' && (Nat.beq B B' && (Nat.beq S S' && Nat.beq U U'))))

theorem places_split {I J : List ℕ} {k : Next} {A R T B S U A' R' T' B' S' U' : ℕ}
    (h : addPlaces E lab rate up I (sumsAre A' R' T' B' S' U') A R T B S U = true)
    (g : addPlaces E lab rate up J k A' R' T' B' S' U' = true) : addPlaces E lab rate up (I++J) k A R T B S U = true := by
  rw [places_append]
  rcases places_pass (E := E) (lab := lab) (rate := rate) (up := up) I A R T B S U with ⟨a,r,t,b,s,u,p⟩ | p
  · have q := (p _).symm.trans h
    simp only [sumsAre,Bool.and_eq_true] at q
    obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆⟩ := q
    obtain rfl := Nat.eq_of_beq_eq_true q₁
    obtain rfl := Nat.eq_of_beq_eq_true q₂
    obtain rfl := Nat.eq_of_beq_eq_true q₃
    obtain rfl := Nat.eq_of_beq_eq_true q₄
    obtain rfl := Nat.eq_of_beq_eq_true q₅
    obtain rfl := Nat.eq_of_beq_eq_true q₆
    exact (p _).trans g
  · exact absurd ((p _).symm.trans h) Bool.false_ne_true

end
end Domino.Motif.Eight.Trajectory.SlopePage

namespace Domino.Motif.Bind
open Eight.Trajectory.SlopePage
open Eight.Arith.Pack (nf)
noncomputable section

/-- A running number from its limbs of 192 bits, the lowest first. -/
def limbs : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.add a (Nat.mul (Nat.pow 2 192) (limbs l))

/-- The places `I` lead from zero to these running numbers. -/
def firstAt (I A R : List ℕ) (T : ℕ) (B S : List ℕ) (U : ℕ) : Bool :=
  nf (limbs A) fun A ↦ nf (limbs R) fun R ↦ nf (limbs B) fun B ↦ nf (limbs S) fun S ↦
    addPlaces Eight.Arith.Pack.env Rule.Real.label Rule.Real.ratePos (Rule.Real.pointer 2) I (sumsAre A R T B S U) 0 0 0 0 0 0

/-- From these running numbers the places `J` lead to accepted cells of a chunk of `n` places. -/
def restAt (n : ℕ) (J A R : List ℕ) (T : ℕ) (B S : List ℕ) (U : ℕ) (c : Wide) : Bool :=
  nf (limbs A) fun A ↦ nf (limbs R) fun R ↦ nf (limbs B) fun B ↦ nf (limbs S) fun S ↦
    addPlaces Eight.Arith.Pack.env Rule.Real.label Rule.Real.ratePos (Rule.Real.pointer 2) J (fun A R T B S U ↦
      nf (Nat.mul 5 n) fun n ↦ outOk n A R T c.prom && (outOk n B S U c.stop && massOk n T c.mass)) A R T B S U

/-- A CHUNK FROM TWO DECLARATIONS. The numbers between them are in both Booleans, so nothing about them is assumed. -/
theorem chunk_split {I J A R B S : List ℕ} {T U : ℕ} {c : Wide} (first : firstAt I A R T B S U = true)
    (rest : restAt (I++J).length J A R T B S U c = true) : chunkAt (I++J) c = true := by
  simp only [firstAt,restAt,Eight.Arith.Pack.nf_eq] at first rest
  simp only [chunkAt,placesOk,Eight.Arith.Pack.nf_eq]
  exact places_split first rest

end
end Domino.Motif.Bind
