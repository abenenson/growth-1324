import Growth1324.Upper.Check.Basis.Extra.SplitRuns

/-! The last window, sites 16384 to 16795. It is incomplete: 412 sites, in runs of 128, 128, 128
and 28. Each run of 128 is put together from four runs of 32, one declaration each. -/

namespace ExtraSites

theorem part16384 : run 16384 32 = true := by decide +kernel
theorem part16416 : run 16416 32 = true := by decide +kernel
theorem part16448 : run 16448 32 = true := by decide +kernel
theorem part16480 : run 16480 32 = true := by decide +kernel
theorem part16512 : run 16512 32 = true := by decide +kernel
theorem part16544 : run 16544 32 = true := by decide +kernel
theorem part16576 : run 16576 32 = true := by decide +kernel
theorem part16608 : run 16608 32 = true := by decide +kernel
theorem part16640 : run 16640 32 = true := by decide +kernel
theorem part16672 : run 16672 32 = true := by decide +kernel
theorem part16704 : run 16704 32 = true := by decide +kernel
theorem part16736 : run 16736 32 = true := by decide +kernel

theorem run16384 : run 16384 128 = true :=
  run_four rfl rfl rfl part16384 part16416 part16448 part16480
theorem run16512 : run 16512 128 = true :=
  run_four rfl rfl rfl part16512 part16544 part16576 part16608
theorem run16640 : run 16640 128 = true :=
  run_four rfl rfl rfl part16640 part16672 part16704 part16736
theorem run16768 : run 16768 28 = true := by decide +kernel

theorem full4 : ∀ k, k < 3 → run (16384+128*k) 128 = true
  | 0, _ => run16384
  | 1, _ => run16512
  | 2, _ => run16640
  | k+3, h => absurd h (by omega)

/-- **Window 4,** all of its sites and no others. -/
theorem window4 (i : Fin 16796) (g : i.val/4096 = 4) : Good i := by
  have h := i.isLt
  rcases Nat.lt_or_ge i.val 16768 with l | l
  · exact runs_good (by decide) full4 (by omega) (by omega)
  · exact run_good run16768 l (by omega)

end ExtraSites
