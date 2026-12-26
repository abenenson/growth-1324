module

public import Growth1324.Lower.Law.PairMass
public import Mathlib.Tactic.NormNum

/-! # A conditional lower bound above eleven

`stanleyWilf1324` is the limit of the nth roots of the number of permutations of
length n that avoid 1324. This file shows that the limit exceeds 11 as soon as one
rate law satisfies two opposite statements about the same finite sums.

A `Menu` specifies a finite set of ordered forests with closure conditions. A `Frozen` law assigns a fixed positive
rate to each listed forest at each depth. `law.Small z` says that, for every pair of
sizes other than (0,0), each finite sum of the weights of forest pairs with those
sizes is at most four when the series variable is `z`.

* `light` says that the law is small at the reciprocal target if the limit lies
  below the target.
* `heavy` says that the law is not small there.

No law satisfying both is constructed in this file, so it contains no unconditional bound. The
finite half proves `light` and `Growth1324.Lower.Analytic.Slope.Test.SlopeTest` proves `heavy`, each
from explicit inputs. -/
@[expose] public section
namespace Av1324
open Domino Domino.Motif
noncomputable section

/-- The growth rate 11.000001 used by both halves of the argument. -/
def growthTarget : ℝ := 11000001 / 1000000

theorem growthTarget_pos : 0 < growthTarget := by
  norm_num [growthTarget]

theorem eleven_lt_growthTarget : 11 < growthTarget := by
  norm_num [growthTarget]

/-- One rate law carrying both halves of the argument. The two fields name the same
law and the same value of the series variable. -/
structure SplitLaw where
  menu : Menu
  law : Frozen menu
  light : stanleyWilf1324 < growthTarget → law.Small growthTarget⁻¹
  heavy : ¬ law.Small growthTarget⁻¹

theorem SplitLaw.target_le (s : SplitLaw) : growthTarget ≤ stanleyWilf1324 :=
  not_lt.mp fun low ↦ s.heavy (s.light low)

/-- The conditional bound. The hypothesis is a value of `SplitLaw`. -/
theorem SplitLaw.eleven_lt (s : SplitLaw) : 11 < stanleyWilf1324 :=
  eleven_lt_growthTarget.trans_le s.target_le

end
end Av1324
