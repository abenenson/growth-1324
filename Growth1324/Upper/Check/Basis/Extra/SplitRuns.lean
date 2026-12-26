import Growth1324.Upper.Check.Basis.Extra.SiteRuns

/-! A run of 128 sites from four runs of 32.

The kernel keeps every number of a declaration until its end. Four declarations of 32 sites
therefore need less memory at a time than one of 128.
The lemma puts them together and gives the statement `run a 128 = true` for the whole
run. -/

namespace ExtraSites
open Decode (force_eq each_iff)

/-- What a run says about each of its sites. -/
theorem run_iff {a n : ℕ} : run a n = true ↔
    ∀ k, k < n → packedAt (wideOf (column basisWord)) (a+k) = true := by
  unfold run
  rw [force_eq,widen_eq]
  exact each_iff

/-- Two runs, the second one starting where the first one ends. -/
theorem run_append {a b n m l : ℕ} (e : a+n = b) (t : n+m = l) (h : run a n = true)
    (k : run b m = true) : run a l = true := by
  subst e t
  refine run_iff.mpr fun i hi => ?_
  rcases Nat.lt_or_ge i n with s | s
  · exact run_iff.mp h i s
  · have z := run_iff.mp k (i-n) (by omega)
    rwa [show a+n+(i-n) = a+i by omega] at z

/-- **Four runs of 32 are one run of 128.** -/
theorem run_four {a b c d : ℕ} (eb : a+32 = b) (ec : a+64 = c) (ed : c+32 = d)
    (h0 : run a 32 = true) (h1 : run b 32 = true) (h2 : run c 32 = true) (h3 : run d 32 = true) :
    run a 128 = true :=
  run_append ec (rfl : 64+64 = 128) (run_append eb (rfl : 32+32 = 64) h0 h1)
    (run_append ed (rfl : 32+32 = 64) h2 h3)

end ExtraSites
