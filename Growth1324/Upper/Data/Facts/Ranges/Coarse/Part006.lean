import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 6144 to 7167 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt192 : coarseSpan 192 = true := by decide +kernel
theorem coarseAt193 : coarseSpan 193 = true := by decide +kernel
theorem coarseAt194 : coarseSpan 194 = true := by decide +kernel
theorem coarseAt195 : coarseSpan 195 = true := by decide +kernel
theorem coarseAt196 : coarseSpan 196 = true := by decide +kernel
theorem coarseAt197 : coarseSpan 197 = true := by decide +kernel
theorem coarseAt198 : coarseSpan 198 = true := by decide +kernel
theorem coarseAt199 : coarseSpan 199 = true := by decide +kernel
theorem coarseAt200 : coarseSpan 200 = true := by decide +kernel
theorem coarseAt201 : coarseSpan 201 = true := by decide +kernel
theorem coarseAt202 : coarseSpan 202 = true := by decide +kernel
theorem coarseAt203 : coarseSpan 203 = true := by decide +kernel
theorem coarseAt204 : coarseSpan 204 = true := by decide +kernel
theorem coarseAt205 : coarseSpan 205 = true := by decide +kernel
theorem coarseAt206 : coarseSpan 206 = true := by decide +kernel
theorem coarseAt207 : coarseSpan 207 = true := by decide +kernel
theorem coarseAt208 : coarseSpan 208 = true := by decide +kernel
theorem coarseAt209 : coarseSpan 209 = true := by decide +kernel
theorem coarseAt210 : coarseSpan 210 = true := by decide +kernel
theorem coarseAt211 : coarseSpan 211 = true := by decide +kernel
theorem coarseAt212 : coarseSpan 212 = true := by decide +kernel
theorem coarseAt213 : coarseSpan 213 = true := by decide +kernel
theorem coarseAt214 : coarseSpan 214 = true := by decide +kernel
theorem coarseAt215 : coarseSpan 215 = true := by decide +kernel
theorem coarseAt216 : coarseSpan 216 = true := by decide +kernel
theorem coarseAt217 : coarseSpan 217 = true := by decide +kernel
theorem coarseAt218 : coarseSpan 218 = true := by decide +kernel
theorem coarseAt219 : coarseSpan 219 = true := by decide +kernel
theorem coarseAt220 : coarseSpan 220 = true := by decide +kernel
theorem coarseAt221 : coarseSpan 221 = true := by decide +kernel
theorem coarseAt222 : coarseSpan 222 = true := by decide +kernel
theorem coarseAt223 : coarseSpan 223 = true := by decide +kernel

theorem coarse_06 : ∀ q, q < 32 → coarseSpan (192+q) = true
  | 0, _ => coarseAt192 | 1, _ => coarseAt193 | 2, _ => coarseAt194
  | 3, _ => coarseAt195 | 4, _ => coarseAt196 | 5, _ => coarseAt197
  | 6, _ => coarseAt198 | 7, _ => coarseAt199 | 8, _ => coarseAt200
  | 9, _ => coarseAt201 | 10, _ => coarseAt202 | 11, _ => coarseAt203
  | 12, _ => coarseAt204 | 13, _ => coarseAt205 | 14, _ => coarseAt206
  | 15, _ => coarseAt207 | 16, _ => coarseAt208 | 17, _ => coarseAt209
  | 18, _ => coarseAt210 | 19, _ => coarseAt211 | 20, _ => coarseAt212
  | 21, _ => coarseAt213 | 22, _ => coarseAt214 | 23, _ => coarseAt215
  | 24, _ => coarseAt216 | 25, _ => coarseAt217 | 26, _ => coarseAt218
  | 27, _ => coarseAt219 | 28, _ => coarseAt220 | 29, _ => coarseAt221
  | 30, _ => coarseAt222 | 31, _ => coarseAt223
  | q+32, h => absurd h (by omega)

end RealTables
