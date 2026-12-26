import Growth1324.Upper.Check.SiteWalk.Cells.TierRows

/-! Two runs of lanes make one, so that no single kernel check has to hold a long run. -/
namespace PacketFields

theorem join_runs {f : ℕ → Bool} {n m : ℕ} (x : Word22.each f n = true)
    (y : Word22.each (fun l => f (n+l)) m = true) : Word22.each f (n+m) = true := by
  refine Word22.each_iff.mpr fun l hl => ?_
  rcases Nat.lt_or_ge l n with h | h
  · exact Word22.each_iff.mp x l h
  have e := Word22.each_iff.mp y (l-n) (by omega)
  rwa [Nat.add_sub_cancel' h] at e

end PacketFields
