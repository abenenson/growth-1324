module

public import Growth1324.Lower.Analytic.Slope.Rows.PackedSeries

/-! # The laws of packed series

`Rel n m s a f` says that `f` is analytic at `s` and that, unless the flag of `a` is
set, the first `m` Taylor coefficients of `f`, in units of `2^-112`, lie within the radii of the centers. `PackLaws`
lists the statements that the recursion over labels and the site constants use. This module only states them. The
theorem `packLaws : PackLaws` belongs to `Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.SeriesLawsHold`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Finset Filter Topology
noncomputable section

/-! ## 1. Limbs -/

/-- The number with limbs `f 0, …, f (n-1)` of `w` bits. -/
def dig (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ k ∈ range n, f k*2^(w*k)

/-- The signed sum of limbs of `w` bits. -/
def sig (w n : ℕ) (c : ℕ → ℤ) : ℤ := ∑ k ∈ range n, c k*2^(w*k)

/-! ## 2. The relation -/

/-- The centers `c`, radii `ρ` and sizes `γ` that a packed series stores. -/
structure Rep (n : ℕ) (a : Pk) (c : ℕ → ℤ) (ρ γ : ℕ → ℕ) : Prop where
  x : (a.x : ℤ) ≡ sig 384 n c [ZMOD 2^(384*n)]
  lt : a.x < 2^(384*n)
  r : a.r = dig 384 n ρ
  g : a.g = dig 384 n γ
  le : ∀ k < n, |c k| ≤ γ k
  room : ∀ k < n, ρ k < 2^186 ∧ γ k < 2^186

/-- `f` is analytic at `s`. Unless the flag is set, the first `m` Taylor coefficients are enclosed. -/
def Rel (n m : ℕ) (s : ℝ) (a : Pk) (f : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ f s ∧
    (a.b = 0 → ∃ c ρ γ, Rep n a c ρ γ ∧ ∀ k < m, |tay f s k*2^112-c k| ≤ (ρ k : ℝ))

/-! ## 3. A packed literal around interval cells -/

/-- Limb `k` of a number. -/
def limb (y k : ℕ) : ℕ := y/2^(384*k)%2^384

/-- The signed center of limb `k`. -/
def center (n x k : ℕ) : ℤ := (limb ((x+2^383*onesOf n)%2^(384*n)) k : ℤ)-2^383

/-- Check coverage for `k < min m n` and room for each of the `n` limbs. -/
def covers (n m : ℕ) (a : ℕ → Num) (P : Pk) : Bool :=
  (Nat.blt P.x (2^(384*n)) && (Nat.blt P.r (2^(384*n)) && Nat.blt P.g (2^(384*n)))) &&
    ((List.range n).all fun k ↦ (decide (|center n P.x k| ≤ limb P.g k) &&
      (Nat.blt (limb P.r k) (2^186) && Nat.blt (limb P.g k) (2^186))) &&
        (decide (m ≤ k) || (decide ((center n P.x k-limb P.r k)*10^31 ≤ (a k).cell.lo*2^112) &&
          decide ((a k).cell.hi*2^112 ≤ (center n P.x k+limb P.r k)*10^31))))

/-! ## 4. The laws -/

/-- Everything that the recursion over labels and the site constants use about packed series. -/
structure PackLaws : Prop where
  weaken : ∀ {n m l : ℕ} {s : ℝ} {a : Pk} {f : ℝ → ℝ}, Rel n m s a f → l ≤ m → Rel n l s a f
  congr : ∀ {n m : ℕ} {s : ℝ} {a : Pk} {f g : ℝ → ℝ}, Rel n m s a f → f =ᶠ[𝓝 s] g → Rel n m s a g
  add : ∀ {n m : ℕ} {s : ℝ} {a d : Pk} {f g : ℝ → ℝ}, m ≤ n → Rel n m s a f → Rel n m s d g →
    Rel n m s (a.add (par n) d) (f+g)
  sub : ∀ {n m : ℕ} {s : ℝ} {a d : Pk} {f g : ℝ → ℝ}, m ≤ n → Rel n m s a f → Rel n m s d g →
    Rel n m s (a.sub (par n) d) (f-g)
  mul : ∀ {n m : ℕ} {s : ℝ} {a d : Pk} {f g : ℝ → ℝ}, n ≤ 1000 → m ≤ n → Rel n m s a f → Rel n m s d g →
    Rel n m s (a.mul (par n) d) (f*g)
  /-- The constant coefficient as a constant series of length one, at any site `u`. -/
  head : ∀ {n m : ℕ} {s : ℝ} {a : Pk} {f : ℝ → ℝ}, 0 < m → m ≤ n → Rel n m s a f → ∀ u : ℝ,
    Rel 1 1 u a.head (fun _ ↦ f s)
  /-- A constant at any site and any positive packed length. -/
  lift : ∀ {n m : ℕ} {u s v : ℝ} {a : Pk}, 0 < n → Rel 1 1 u a (fun _ ↦ v) →
    Rel n m s (a.lift (par n)) (fun _ ↦ v)
  /-- One place down. Each of the first `m` coefficients of `h` matches the next coefficient of `f`. -/
  shift : ∀ {n m : ℕ} {s : ℝ} {a : Pk} {f h : ℝ → ℝ}, m+1 ≤ n → Rel n (m+1) s a f → AnalyticAt ℝ h s →
    (∀ k < m, tay h s k = tay f s (k+1)) → Rel n m s (a.shift (par n)) h
  /-- The sizes become the exact absolute centers. -/
  tight : ∀ {n m : ℕ} {s : ℝ} {a : Pk} {f : ℝ → ℝ}, Rel n m s a f → Rel n m s (a.tight (par n)) f
  /-- A checked literal encloses every function that the interval cells enclose. -/
  covers_sound : ∀ {n m : ℕ}, m ≤ n → ∀ {s : ℝ} {a : Ser n Num} {P : Pk} {f : ℝ → ℝ}, Taylor m s a f →
    covers n m a.co P = true → Rel n m s P f

end
end Domino.Motif.Eight.Arith.Pack
