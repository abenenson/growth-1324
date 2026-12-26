import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 10240 to 11263 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt320 : coarseSpan 320 = true := by decide +kernel
theorem coarseAt321 : coarseSpan 321 = true := by decide +kernel
theorem coarseAt322 : coarseSpan 322 = true := by decide +kernel
theorem coarseAt323 : coarseSpan 323 = true := by decide +kernel
theorem coarseAt324 : coarseSpan 324 = true := by decide +kernel
theorem coarseAt325 : coarseSpan 325 = true := by decide +kernel
theorem coarseAt326 : coarseSpan 326 = true := by decide +kernel
theorem coarseAt327 : coarseSpan 327 = true := by decide +kernel
theorem coarseAt328 : coarseSpan 328 = true := by decide +kernel
theorem coarseAt329 : coarseSpan 329 = true := by decide +kernel
theorem coarseAt330 : coarseSpan 330 = true := by decide +kernel
theorem coarseAt331 : coarseSpan 331 = true := by decide +kernel
theorem coarseAt332 : coarseSpan 332 = true := by decide +kernel
theorem coarseAt333 : coarseSpan 333 = true := by decide +kernel
theorem coarseAt334 : coarseSpan 334 = true := by decide +kernel
theorem coarseAt335 : coarseSpan 335 = true := by decide +kernel
theorem coarseAt336 : coarseSpan 336 = true := by decide +kernel
theorem coarseAt337 : coarseSpan 337 = true := by decide +kernel
theorem coarseAt338 : coarseSpan 338 = true := by decide +kernel
theorem coarseAt339 : coarseSpan 339 = true := by decide +kernel
theorem coarseAt340 : coarseSpan 340 = true := by decide +kernel
theorem coarseAt341 : coarseSpan 341 = true := by decide +kernel
theorem coarseAt342 : coarseSpan 342 = true := by decide +kernel
theorem coarseAt343 : coarseSpan 343 = true := by decide +kernel
theorem coarseAt344 : coarseSpan 344 = true := by decide +kernel
theorem coarseAt345 : coarseSpan 345 = true := by decide +kernel
theorem coarseAt346 : coarseSpan 346 = true := by decide +kernel
theorem coarseAt347 : coarseSpan 347 = true := by decide +kernel
theorem coarseAt348 : coarseSpan 348 = true := by decide +kernel
theorem coarseAt349 : coarseSpan 349 = true := by decide +kernel
theorem coarseAt350 : coarseSpan 350 = true := by decide +kernel
theorem coarseAt351 : coarseSpan 351 = true := by decide +kernel

theorem coarse_10 : ∀ q, q < 32 → coarseSpan (320+q) = true
  | 0, _ => coarseAt320 | 1, _ => coarseAt321 | 2, _ => coarseAt322
  | 3, _ => coarseAt323 | 4, _ => coarseAt324 | 5, _ => coarseAt325
  | 6, _ => coarseAt326 | 7, _ => coarseAt327 | 8, _ => coarseAt328
  | 9, _ => coarseAt329 | 10, _ => coarseAt330 | 11, _ => coarseAt331
  | 12, _ => coarseAt332 | 13, _ => coarseAt333 | 14, _ => coarseAt334
  | 15, _ => coarseAt335 | 16, _ => coarseAt336 | 17, _ => coarseAt337
  | 18, _ => coarseAt338 | 19, _ => coarseAt339 | 20, _ => coarseAt340
  | 21, _ => coarseAt341 | 22, _ => coarseAt342 | 23, _ => coarseAt343
  | 24, _ => coarseAt344 | 25, _ => coarseAt345 | 26, _ => coarseAt346
  | 27, _ => coarseAt347 | 28, _ => coarseAt348 | 29, _ => coarseAt349
  | 30, _ => coarseAt350 | 31, _ => coarseAt351
  | q+32, h => absurd h (by omega)

end RealTables
