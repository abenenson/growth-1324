import Growth1324.Upper.Data.Facts.Copies.CoefficientSizes
import Growth1324.Upper.Check.Rows.Decode.RowDecoder
import Growth1324.Upper.Check.Rows.Dense.PackedStoreTest
import Growth1324.Upper.Rounding.Packed.Square

/-! What a record of the shared coefficient file is, and how large it can be. Every statement is
about any `F` whose coefficient file is `PacketJoin.mapsFile`. -/
namespace SharedRead
open P9Leaf PacketJoin

theorem mid_pow : Nat.pow 2 (Nat.pred 64) = mid := by decide +kernel

theorem two_raw (w a : ℕ) : Decode.two 64 (field 64 w a) = (raw w a : ℤ) - mid := by
  unfold Decode.two raw
  rw [mid_pow, Int.subNatNat_eq_coe]

theorem two_zero : Decode.two 64 0 = 0 := by decide +kernel

theorem between {l u x : ℕ} {m c : ℤ} (h : and (Nat.blt l x) (Nat.blt x u) = true)
    (a : m - c ≤ l) (b : (u : ℤ) ≤ m + c) : |(x : ℤ) - m| < c := by
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
  rw [abs_lt]
  omega

/-- Record `a` in terms of its chunk. -/
theorem mapU_chunk {F : Decode.Files} (h : F.maps = mapsFile) {a q i : ℕ} (e : a = 1024*q+i)
    (hi : i < 1024) (ha : a < 43196) : Decode.mapU F a = field 64 (mapsFile.chunk q) i := by
  have b : Nat.blt a 43196 = true := Nat.blt_eq.mpr ha
  have d : Nat.div a 1024 = q := by change a / 1024 = q; omega
  have m : Nat.mod a 1024 = i := by change a % 1024 = i; omega
  have g : Decode.mapU F a = cond (Nat.blt a 43196)
      (field 64 (mapsFile.chunk (Nat.div a 1024)) (Nat.mod a 1024)) 0 := by
    unfold Decode.mapU
    rw [h]
    rfl
  rw [g, b, d, m]
  rfl

theorem mapZ_chunk {F : Decode.Files} (h : F.maps = mapsFile) {a q i : ℕ} (e : a = 1024*q+i)
    (hi : i < 1024) (ha : a < 43196) :
    Decode.mapZ F a = (raw (mapsFile.chunk q) i : ℤ) - mid := by
  unfold Decode.mapZ
  rw [mapU_chunk h e hi ha, two_raw]

section sizes
variable {F : Decode.Files} (h : F.maps = mapsFile) {a : ℕ}
include h

theorem mapZ_small (ha : a < 41984) : |Decode.mapZ F a| < 2^50 := by
  have r := each_iff.mp SharedChecks.chunks_small (a/1024) (by omega)
  beta_reduce at r
  rw [force_eq] at r
  have s := each_iff.mp r (a%1024) (Nat.mod_lt _ (by decide))
  rw [mapZ_chunk h (Nat.div_add_mod a 1024).symm (Nat.mod_lt _ (by decide)) (by omega)]
  exact between s (by decide +kernel) (by decide +kernel)

theorem mapZ_copy (l : 42136 ≤ a) (u : a < 42246) : |Decode.mapZ F a| < 2^50 := by
  have r := SharedChecks.copy_small
  rw [force_eq] at r
  have s := each_iff.mp r (a-42136) (by omega)
  rw [mapZ_chunk h (q := 41) (i := 152+(a-42136)) (by omega) (by omega) (by omega)]
  exact between s (by decide +kernel) (by decide +kernel)

/-- All 43196 records, for readers outside the two ranges above. -/
theorem mapZ_wide (ha : a < 43196) : |Decode.mapZ F a| < 2^55 := by
  have r := each_iff.mp SharedChecks.all_wide (a/1024) (by omega)
  beta_reduce at r
  rw [force_eq] at r
  have s := each_iff.mp r (a%1024) (Nat.mod_lt _ (by decide))
  rw [mapZ_chunk h (Nat.div_add_mod a 1024).symm (Nat.mod_lt _ (by decide)) ha]
  exact between s (by decide +kernel) (by decide +kernel)

/-- A vector stored as seven records. -/
theorem embed_small {j : ℕ} (ha : a+6 < 41984) (hj : j < 26) :
    |Decode.two 64 (Decode.embed F a j)| < 2^50 := by
  unfold Decode.embed
  cases h0 : Nat.beq j 0 with
  | true => exact mapZ_small h (a := a) (by omega)
  | false =>
    cases h1 : Nat.blt j 20 with
    | true =>
      change |Decode.two 64 0| < _
      rw [two_zero]
      decide +kernel
    | false => exact mapZ_small h (a := a+(j-19)) (by omega)

end sizes

/-! ### Packed words -/

open Packed

theorem join_digits (s : ℕ) (f : ℕ → ℕ) : ∀ n, join s f n = digits s n f
  | 0 => rfl
  | n+1 => by
      change join s f n + (f n) <<< (s*n) = _
      rw [join_digits s f n, digits_append, Nat.shiftLeft_eq, Nat.mul_comm (f n)]
      rfl

theorem signed_join (s n : ℕ) (f : ℕ → ℕ) :
    Int.subNatNat (join s f n) (join s (fun _ => mid) n) =
      pack s n fun i => (f i : ℤ) - mid := by
  have h := pack_add s n (fun i => (f i : ℤ) - mid) fun _ => (mid : ℤ)
  simp only [sub_add_cancel] at h
  rw [Int.subNatNat_eq_coe, join_digits, join_digits, cast_digits, cast_digits, h,
    add_sub_cancel_right]

theorem mirror_congr {s r : ℕ} {f g : ℕ → ℤ} (h : ∀ i, i < r → f i = g i) :
    pack s (2*r) (mirror r f) = pack s (2*r) (mirror r g) := by
  apply pack_eq
  intro i hi
  unfold mirror
  by_cases l : i < r
  · rw [ite_eq_left l, ite_eq_left l, h i l]
  · rw [ite_eq_right l, ite_eq_right l, h _ (by omega)]

end SharedRead
