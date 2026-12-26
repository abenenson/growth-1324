module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.AllPrefixes
public import Growth1324.Lower.Analytic.Slope.Rows.SiteConstants

/-! # The sixth anchor row of the packed evaluator

`sixth_of` gives the promoted anchor of every nonempty label with at most 18 vertices.
Its premises are visible: the laws of packed series, the constants of the anchor sites and the literal promoted block
`env.f.none`. No kernel evaluation happens here. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 8192

/-- The last entry of `marks` belongs to the label. The uses `mn` and `mp` are those of the undepthed runs and of the
prefixes. The uses `md` and `mq`, the table and the sites `d` and `l` are free. -/
def SixthAnchor (E : Env) (N : ℕ) : Prop :=
  ∀ (mn md mp mq : Use) (T : Table) (u : Forest), mn.r = true → mn.f = true → mp.f = true → u ≠ .nil →
    nodes u ≤ N → Rel 1 1 redAt ((label E mn md mp mq T u).table.marks.getLastD .nil) fun _ ↦ anchored none true u τ

/-- THE SIXTH ANCHOR under `PackLaws` for constants satisfying `EnvRel` and `BlkRel` at a divisor zero, with `N < S.n` and `N ≤ S.nf`. -/
theorem sixth_any (P : PackLaws) {S : Sites} {E : Env} (H : EnvRel S E) (zero : siteDiv none τ S.f = 0)
    (B : BlkRel S.nf S.f E.f.none) {N : ℕ} (n : N < S.n) (nf : N ≤ S.nf) : SixthAnchor E N :=
  fun _ md _ mq T u hr hn hf ne le ↦
    label_mark P H zero B md mq hr hn hf T u ne (Nat.lt_of_le_of_lt le n) (le.trans nf)

/-- THE SIXTH ANCHOR of the literal environment, up to 18 vertices. -/
theorem sixth_of (P : PackLaws) {S : Sites} (n : S.n = 19) (nf : S.nf = 19) (zero : siteDiv none τ S.f = 0)
    (H : EnvRel S env) (B : BlkRel 19 S.f env.f.none) : SixthAnchor env 18 := by
  refine sixth_any P H zero ?_ (by omega) (by omega)
  rw [nf]
  exact B

/-- The same for a caller of `prefixes` that does not go through `label`. -/
theorem sixth_mark_of (P : PackLaws) {S : Sites} (n : S.n = 19) (nf : S.nf = 19) (zero : siteDiv none τ S.f = 0)
    (H : EnvRel S env) (B : BlkRel 19 S.f env.f.none) (mn mp : Use) (gs : List (List Pk)) (gm : List Pk) (u : Forest)
    (r : mn.r = true) (f : mn.f = true) (f' : mp.f = true) (h : u ≠ .nil) (le : nodes u ≤ 18) :
    let L := rootsOf env ⟨true,mn.f,mn.d,mn.l⟩ u
    Rel 1 1 redAt ((prefixes env mn mp (kid env mn .nil).T L (preTests env L) L.length 1 gs gm [] [] [] []).2.2.2.getLastD
      .nil) fun _ ↦ anchored none true u τ := by
  have B' : BlkRel S.nf S.f env.f.none := by
    rw [nf]
    exact B
  exact last_mark P H zero B' r f f' gs gm u h (by omega) (by omega)

/-! ## How the numbers are read -/

/-- A packed number of length one with no flag. The size bound makes the center unique. -/
theorem one_read {s v : ℝ} {b : Pk} (h : Rel 1 1 s b fun _ ↦ v) (z : b.b = 0) :
    ∃ c : ℤ, (b.x : ℤ) ≡ c [ZMOD 2^384] ∧ |c| < 2^186 ∧ b.x < 2^384 ∧ |v*2^112-c| ≤ (b.r : ℝ) := by
  obtain ⟨c,ρ,γ,R,e⟩ := h.2 z
  have x := R.x
  have lt := R.lt
  have r := R.r
  simp only [sig,dig,Finset.sum_range_one,mul_zero,pow_zero,mul_one] at x lt r
  have q := e 0 one_pos
  rw [tay_zero] at q
  refine ⟨c 0,x,?_,lt,?_⟩
  · refine (R.le 0 one_pos).trans_lt ?_
    exact_mod_cast (R.room 0 one_pos).2
  rw [r]
  exact q

/-- The signed center of a number of one limb. -/
def mid1 (b : Pk) : ℤ := if b.x < 2^383 then b.x else b.x-2^384

theorem mid1_read {s v : ℝ} {b : Pk} (h : Rel 1 1 s b fun _ ↦ v) (z : b.b = 0) :
    |v*2^112-mid1 b| ≤ (b.r : ℝ) := by
  obtain ⟨c,x,small,lt,q⟩ := one_read h z
  have e : mid1 b = c := by
    obtain ⟨k,hk⟩ := (Int.modEq_iff_dvd.mp x)
    obtain ⟨lo,hi⟩ := abs_lt.mp small
    unfold mid1
    split <;> omega
  rw [e]
  exact q

/-- THE READING of the sixth anchor. -/
theorem sixth_read {E : Env} {N : ℕ} (A : SixthAnchor E N) (mn md mp mq : Use) (T : Table) (u : Forest)
    (hr : mn.r = true) (hn : mn.f = true) (hf : mp.f = true) (ne : u ≠ .nil) (le : nodes u ≤ N)
    (z : ((label E mn md mp mq T u).table.marks.getLastD .nil).b = 0) :
    |anchored none true u τ*2^112-mid1 ((label E mn md mp mq T u).table.marks.getLastD .nil)| ≤
      (((label E mn md mp mq T u).table.marks.getLastD .nil).r : ℝ) :=
  mid1_read (A mn md mp mq T u hr hn hf ne le) z

end
end Domino.Motif.Eight.Arith.Pack
