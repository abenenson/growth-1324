import Growth1324.Lower.Check.SplitLaw
import Growth1324.Lower.Markers.Join.AnalyticHalf

/-! Each marked item must give exactly one error containing `ismatch`. The two items above the first marker are
the accepted twins of W2 and W11. An error there is a failure. -/

open Domino.Motif Domino.Motif.Bind

variable {m : Menu} {κ : Type} [Fintype κ]

example (h : Av1324.SplitLaw) : 11 < Domino.stanleyWilf1324 := by
  with_reducible exact h.eleven_lt

example {P : LawPacket m} (seen : SeenHalf P) :
    ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      Eight.Trajectory.TermFacts (seen.stopped d u) (Eight.Trajectory.eventSource false u d) :=
  seen.stoppedFacts

-- W2 | ismatch | the headline of a split law is not the target
example (h : Av1324.SplitLaw) : 11000001/1000000 < Domino.stanleyWilf1324 := by
  with_reducible exact h.eleven_lt

-- W11 | ismatch | stopped rows alone in place of both flags
example {P : LawPacket m} (seen : SeenHalf P) :
    ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil, ∀ c : Bool,
      Eight.Trajectory.TermFacts (seen.stopped d u) (Eight.Trajectory.eventSource c u d) :=
  fun d hd u hu _ ↦ seen.stoppedFacts d hd u hu
