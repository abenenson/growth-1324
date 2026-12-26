module

public import Growth1324.Lower.Finite.Runs.IntervalTable
public import Growth1324.Lower.Finite.Runs.KeptLowerBounds

/-! # Both halves of `RunFacts` from stored columns

The run store is a working table of narrow boxes. Its rows are recomputed here from the root box, so
no box is taken as given, and `insideOK` checks each one against the pinned box of the same interval.
The record is then stated with the pinned path boxes and the pinned lower bounds, unchanged.

For a nonempty listed profile with a stored kept sum, a passing keep row reads the run after cut zero, and its passing run row reads every later
suffix, so no separate test of coverage is needed. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

/-- The signed entry of a stored lower bound. A missing profile has the entry zero. -/
def keepZ (w : Code → Option ℕ) (p : Code) : ℤ := ((w p).getD 0 : ℕ)

/-- Read a signed column from a list, using the same default `d` for every unlisted code. -/
def listZ (L : List (Code × ℤ)) (d : ℤ) (p : Code) : ℤ := (pickOf L p).getD d

/-- One finite test over the list covers every code when the default is not positive. -/
theorem list_le {L : List (Code × ℤ)} {d : ℤ} {w : Code → Option ℕ} (hd : d ≤ 0)
    (ok : ∀ a ∈ L, a.2 ≤ keepZ w a.1) (p : Code) : listZ L d p ≤ keepZ w p := by
  unfold listZ
  cases e : pickOf L p with
  | none => exact hd.trans (Int.natCast_nonneg _)
  | some c => exact ok (p,c) (pickOf_mem e)

/-- The stored box lies inside the pinned box of the same interval. A missing pinned box fails. -/
def insideOK (P : Code → Option Box) (p : Code) (e : Box) : Bool :=
  match P p with
  | none => false
  | some b => decide (b.lo ≤ e.lo) && decide (e.hi ≤ b.hi)

theorem inside_box {S : Shelf} {P : Code → Option Box} (ok : S.all (insideOK P) = true)
    {p : Code} {e : Box} (he : S.read p = some e) :
    ∃ b, P p = some b ∧ b.lo ≤ e.lo ∧ e.hi ≤ b.hi := by
  have t : insideOK P p e = true := Shelf.found ok he
  unfold insideOK at t
  split at t
  · contradiction
  rename_i b hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨b,hb,t.1,t.2⟩

noncomputable section
variable {κ : Type} {m : Menu} {B : Prices κ} {A : Assignment m B}
variable {h : Params} {r : ℝ} {L : List (Code × κ)} {T : RunTable}

/-- The field `RunFacts.keep` for every code, listed or not. A listed code may take any
entry up to its stored number. Every other code, complete or not, may take any entry up to zero,
because no coefficient is negative. -/
theorem keep_every {v : Code → Option Box} {w : Code → Option ℕ} {K : Code → ℤ}
    (hr : SmallRoot h.g r) (valid : h.Valid r) (rows : ∀ q e, v q = some e → rowOK h v q e = true)
    (keeps : ∀ q c, w q = some c → keepOK h v w q c = true)
    (listed : ∀ p c, w p = some c → K p ≤ (c:ℤ)) (other : ∀ p, w p = none → K p ≤ 0) (p : Code) :
    tick (K p) ≤ coefficient h.g r p := by
  cases e : w p with
  | none =>
    have a : tick (K p) ≤ tick 0 := tick_mono (other p e)
    rw [tick_zero] at a
    exact a.trans (coefficient_nn hr p)
  | some c =>
    have a : tick (K p) ≤ tick (c:ℤ) := tick_mono (listed p c e)
    have b : (c:ℝ) ≤ grain*coefficient h.g r p :=
      keep_low (v := v) (w := w) hr valid (fun _ _ hq he ↦ enclosed hr valid rows hq he) keeps e
    exact a.trans ((grain_tick c).1.mp b)

/-- The stored column itself, with the entry zero at every missing code. -/
theorem keep_sound {v : Code → Option Box} {w : Code → Option ℕ} (hr : SmallRoot h.g r)
    (valid : h.Valid r) (rows : ∀ q e, v q = some e → rowOK h v q e = true)
    (keeps : ∀ q c, w q = some c → keepOK h v w q c = true) (p : Code) :
    tick (keepZ w p) ≤ coefficient h.g r p :=
  keep_every (K := keepZ w) hr valid rows keeps (fun p c e ↦ by simp [keepZ,e])
    (fun p e ↦ by simp [keepZ,e]) p

/-- Passing rows cover every prior cut if each nonempty listed profile has a stored kept sum. -/
theorem keep_cover {v : Code → Option Box} {w : Code → Option ℕ}
    (rows : ∀ q e, v q = some e → rowOK h v q e = true)
    (keeps : ∀ q c, w q = some c → keepOK h v w q c = true)
    (listed : ∀ a ∈ L, a.1 ≠ [] → (w a.1).isSome = true) : CoverLaw v L := by
  intro a ha k hk
  have lt : k < a.1.length := mem_range.mp (mem_filter.mp hk).1
  have pos : 0 < a.1.length := by omega
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (listed a ha (List.length_pos_iff.mp pos))
  have first : (v (Jump.suffix a.1 1)).isSome = true := keep_reads (keeps _ _ hc) pos
  by_cases le : k ≤ 1
  · rw [max_eq_left le]
    exact first
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp first
  have t := row_reads (rows _ _ he) (j := k-2) (by rw [suffix_length]; omega)
  have s : Jump.suffix (Jump.suffix a.1 1) (k-2+1) = Jump.suffix a.1 (max 1 k) := by
    rw [suffix_suffix (show k-2+1+1 ≤ a.1.length by omega),show k-2+1+1 = max 1 k by omega]
  rw [s] at t
  exact t

/-- The pinned path boxes satisfy the path law, because each stored box lies inside its own. -/
theorem inside_law {S : Shelf} {P : Code → Option Box} (K : Code → ℤ)
    (ok : S.all (insideOK P) = true) (c : CoverLaw S.read L) :
    PathLaw S.read L (runTable P K) := by
  intro a ha k hk
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp (c a ha k hk)
  obtain ⟨b,hb,lo,hi⟩ := inside_box ok he
  simp [cutOK,runTable,he,hb,lo,hi]

/-- The whole record with pinned path boxes `P` and any signed column under the stored one. The
premises include a small root, finite checks and the pointwise conditions `pick` and `le` on all codes. -/
theorem pinned_sound {S P : Shelf} {K : Rack} {Z : Code → ℤ} {n : ℕ} (hr : SmallRoot h.g r)
    (root : rootOK h n = true) (runs : S.ok h = true) (keeps : K.ok h S.read = true)
    (inside : S.all (insideOK P.read) = true) (pick : ∀ p, A.pick p = pickOf L p)
    (listed : ∀ a ∈ L, a.1 ≠ [] → (K.read a.1).isSome = true) (le : ∀ p, Z p ≤ keepZ K.read p) :
    RunFacts A h.g r (runTable P.read Z) := by
  have rows : ∀ q e, S.read q = some e → rowOK h S.read q e = true :=
    fun _ _ x ↦ Shelf.found runs x
  have lows : ∀ q c, K.read q = some c → keepOK h S.read K.read q c = true :=
    fun _ _ x ↦ Rack.found keeps x
  have cover : CoverLaw S.read L := keep_cover (h := h) (w := K.read) rows lows listed
  exact run_facts hr root runs pick (inside_law Z inside cover) fun p ↦
    (tick_mono (le p)).trans (keep_sound hr (root_valid root hr) rows lows p)

/-- The same for columns written out cut by cut, once they contain the stored boxes. -/
theorem columns_sound {S : Shelf} {K : Rack} {n : ℕ} (hr : SmallRoot h.g r)
    (root : rootOK h n = true) (runs : S.ok h = true) (keeps : K.ok h S.read = true)
    (pick : ∀ p, A.pick p = pickOf L p) (law : PathLaw S.read L T)
    (le : ∀ p, T.keep p ≤ keepZ K.read p) : RunFacts A h.g r T := by
  have rows : ∀ q e, S.read q = some e → rowOK h S.read q e = true :=
    fun _ _ x ↦ Shelf.found runs x
  have lows : ∀ q c, K.read q = some c → keepOK h S.read K.read q c = true :=
    fun _ _ x ↦ Rack.found keeps x
  exact run_facts hr root runs pick law fun p ↦
    (tick_mono (le p)).trans (keep_sound hr (root_valid root hr) rows lows p)

end
end Domino.Motif.Bind
