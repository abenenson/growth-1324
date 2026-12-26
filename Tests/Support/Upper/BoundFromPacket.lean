import Growth1324.Upper.Check.Packet.PacketBound
import Growth1324.Shared.Bridges

/-! # The upper bound from one integer certificate

Conditional. The certificate `s` and the proof that it passes the test `GlobalCheck.accept` are
assumptions. This file does not construct a certificate and does not claim that one exists.
-/

open Filter Topology

namespace Growth1324

variable (s : GlobalCheck.Packet) (ok : GlobalCheck.accept s = true)
include ok

/-- If the certificate passes, any limit of the numbers `a n ^ (1 / n)` is at most 11.999. -/
theorem limit_le_of_packet (L : ℝ)
    (lim : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L)) : L ≤ 11999 / 1000 :=
  limit_le_of_exists (GlobalCheck.growth s ok) lim

/-- If the certificate passes, any limit of the numbers `a n ^ (1 / n)` is less than 12. -/
theorem limit_lt_of_packet (L : ℝ)
    (lim : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L)) : L < 12 :=
  (limit_le_of_packet s ok L lim).trans_lt (by norm_num)

end Growth1324
