import Growth1324.Upper.Check.Basis.Extra.PacketTables
import Growth1324.Upper.Check.Basis.SharedSiteTestSound
import Growth1324.Upper.Check.Rows.Decode.RowSide

/-! What the reads of `Growth1324.Upper.Check.Basis.Extra.PacketTables` are: the features of
`Tables.phi` with bias `2^42`, and the basis entries of the coefficient file with bias `2^63`. -/

set_option exponentiation.threshold 2048

namespace ExtraSites
open ExtraShare
open P9Leaf (force field)
open PacketJoin (mapsFile)
open Decode (force_eq)
open _root_.Tables (phi)

/-! ### Features -/

/-- Field `c` of a row word is field `26*i+c` of the bank, also at a site across two parts. -/
theorem word_field (part : ℕ → ℕ) (i c : ℕ) (hc : c < 26) :
    field 44 (wordOf part i) c =
      (part ((26*i+c)/190650) >>> (44*((26*i+c)%190650))) % 2^44 := by
  unfold wordOf
  rw [force_eq,force_eq]
  change ((cond (Nat.ble (26*i%190650+26) 190650)
      ((part (26*i/190650) >>> (44*(26*i%190650))) % 2^1144)
      (2^(44*(190650-26*i%190650)) * (part (26*i/190650+1) % 2^1144) +
        (part (26*i/190650) >>> (44*(26*i%190650))) % 2^(44*(190650-26*i%190650)))) >>>
      (44*c)) % 2^44 = _
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 44
  swap
  · simp only [Nat.testBit_mod_two_pow,hb,decide_false,Bool.false_and]
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hb,decide_true,Bool.true_and]
  by_cases h : 26*i%190650+26 ≤ 190650
  · have e : Nat.ble (26*i%190650+26) 190650 = true := Nat.ble_eq.mpr h
    have p : (26*i+c)/190650 = 26*i/190650 := by omega
    have q : 44*((26*i+c)%190650)+b = 44*(26*i%190650)+(44*c+b) := by omega
    have w : 44*c+b < 1144 := by omega
    rw [e,Bool.cond_true,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,p,q]
    simp only [w,decide_true,Bool.true_and]
  · have e : Nat.ble (26*i%190650+26) 190650 = false :=
      Bool.eq_false_iff.mpr fun z => h (Nat.le_of_ble_eq_true z)
    rw [e,Bool.cond_false,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    by_cases l : 44*c+b < 44*(190650-26*i%190650)
    · have p : (26*i+c)/190650 = 26*i/190650 := by omega
      have q : 44*((26*i+c)%190650)+b = 44*(26*i%190650)+(44*c+b) := by omega
      rw [ite_eq_left l,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,p,q]
      simp only [l,decide_true,Bool.true_and]
    · have p : (26*i+c)/190650 = 26*i/190650+1 := by omega
      have q : 44*((26*i+c)%190650)+b = 44*c+b-44*(190650-26*i%190650) := by omega
      have w : 44*c+b-44*(190650-26*i%190650) < 1144 := by omega
      rw [ite_eq_right l,Nat.testBit_mod_two_pow,p,q]
      simp only [w,decide_true,Bool.true_and]

theorem word_read (i : Fin 16796) (c : ℕ) (hc : c < 26) :
    field 44 (word i.val) c = phi.nat (26*i.val+c) := by
  have lt := i.isLt
  rw [word,word_field _ _ _ hc,TableCodec.Bank.nat,ite_eq_left (show 26*i.val+c < phi.total by
    change _ < 436696
    omega)]
  rfl

/-- The features of a site as the packet reads them. -/
noncomputable def features (i : Fin 16796) : FreeRound.Vec := fun j => TableCodec.phi phi i.val j.val

theorem feature_holds (i : Fin 16796) : Holds (feature i) (2^42) (features i) := by
  have h (c : ℕ) (hc : c < 26) : ((field 44 (word i.val) c : ℕ) : ℤ) =
      TableCodec.phi phi i.val c + 2^42 := by
    rw [word_read i c hc,TableCodec.phi]
    ring
  unfold feature
  rw [force_eq]
  exact ⟨h 0 (by omega),h 20 (by omega),h 21 (by omega),h 22 (by omega),h 23 (by omega),
    h 24 (by omega),h 25 (by omega)⟩

/-! ### Basis -/

/-- Entry `a` of the basis word is entry `32119+a` of the coefficient file, with bias `2^63`. -/
theorem basis_read {a : ℕ} (ha : a < 2688) :
    ((field 64 basisWord a : ℕ) : ℤ) = Decode.two 64 (mapsFile.get 8 (32119+a)) + 2^63 := by
  have s : field 64 basisWord a = Nat.xor (mapsFile.get 8 (32119+a)) (2^63) := by
    have f := PacketFields.slice_field (c := mapsFile.chunk) (a := 32119) (n := 2688) (p := 3)
      (h := 12) (i := a) (by decide) (by decide) ha
    have g : mapsFile.get 8 (32119+a) =
        (mapsFile.chunk ((32119+a)/1024) >>> (64*((32119+a)%1024))) % 2^64 := by
      unfold Decode.File.get
      rw [(Nat.blt_eq.mpr (show 32119+a < mapsFile.n by
        change _ < 43196
        omega) : Nat.blt (32119+a) mapsFile.n = true)]
      rfl
    rw [g]
    exact f
  rw [s]
  change _ = Int.subNatNat (Nat.xor (mapsFile.get 8 (32119+a)) (2^63)) (2^63) + 2^63
  rw [Int.subNatNat_eq_coe]
  push_cast
  ring

theorem basis_small (b k : ℕ) : (basisRow b k).c0 < 2^64 ∧ (basisRow b k).c1 < 2^64 ∧
    (basisRow b k).c2 < 2^64 ∧ (basisRow b k).c3 < 2^64 ∧ (basisRow b k).c4 < 2^64 ∧
      (basisRow b k).c5 < 2^64 ∧ (basisRow b k).c6 < 2^64 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> exact Decode.lane_lt _ _ _

theorem column_row (b j : ℕ) (r : Fin 8) :
    (column b j).row r = basisRow b (Nat.add (Nat.mul 8 j) r.val) := by
  fin_cases r <;> rfl

-- The elaborator does not evaluate the basis word below.
attribute [local irreducible] basisWord

/-- Row `k` of the basis word holds the seven stored coordinates from entry `32119+7*k` on. -/
theorem row_holds (F : Decode.Files) (hF : F.maps = mapsFile) {k : ℕ} (hk : k < 384) :
    Holds (basisRow basisWord k) (2^63)
      (Decode.vec64 (Decode.embed F (Nat.add Decode.mapW (Nat.mul 7 k)))) := by
  have h (c : ℕ) (hc : c < 7) : ((field 64 basisWord (Nat.add (Nat.mul 7 k) c) : ℕ) : ℤ) =
      Decode.two 64 (Decode.mapU F (Nat.add (Nat.add Decode.mapW (Nat.mul 7 k)) c)) + 2^63 := by
    have e : Nat.add (Nat.add Decode.mapW (Nat.mul 7 k)) c = 32119+(7*k+c) := by
      change 32119+7*k+c = _
      omega
    unfold Decode.mapU
    rw [hF,e]
    exact basis_read (a := 7*k+c) (by omega)
  exact ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega),h 4 (by omega),h 5 (by omega),
    h 6 (by omega)⟩

end ExtraSites
