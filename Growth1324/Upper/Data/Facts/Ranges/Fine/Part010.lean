import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 10240 to 11263 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt320 : fineSpan 320 = true := by decide +kernel
theorem fineAt321 : fineSpan 321 = true := by decide +kernel
theorem fineAt322 : fineSpan 322 = true := by decide +kernel
theorem fineAt323 : fineSpan 323 = true := by decide +kernel
theorem fineAt324 : fineSpan 324 = true := by decide +kernel
theorem fineAt325 : fineSpan 325 = true := by decide +kernel
theorem fineAt326 : fineSpan 326 = true := by decide +kernel
theorem fineAt327 : fineSpan 327 = true := by decide +kernel
theorem fineAt328 : fineSpan 328 = true := by decide +kernel
theorem fineAt329 : fineSpan 329 = true := by decide +kernel
theorem fineAt330 : fineSpan 330 = true := by decide +kernel
theorem fineAt331 : fineSpan 331 = true := by decide +kernel
theorem fineAt332 : fineSpan 332 = true := by decide +kernel
theorem fineAt333 : fineSpan 333 = true := by decide +kernel
theorem fineAt334 : fineSpan 334 = true := by decide +kernel
theorem fineAt335 : fineSpan 335 = true := by decide +kernel
theorem fineAt336 : fineSpan 336 = true := by decide +kernel
theorem fineAt337 : fineSpan 337 = true := by decide +kernel
theorem fineAt338 : fineSpan 338 = true := by decide +kernel
theorem fineAt339 : fineSpan 339 = true := by decide +kernel
theorem fineAt340 : fineSpan 340 = true := by decide +kernel
theorem fineAt341 : fineSpan 341 = true := by decide +kernel
theorem fineAt342 : fineSpan 342 = true := by decide +kernel
theorem fineAt343 : fineSpan 343 = true := by decide +kernel
theorem fineAt344 : fineSpan 344 = true := by decide +kernel
theorem fineAt345 : fineSpan 345 = true := by decide +kernel
theorem fineAt346 : fineSpan 346 = true := by decide +kernel
theorem fineAt347 : fineSpan 347 = true := by decide +kernel
theorem fineAt348 : fineSpan 348 = true := by decide +kernel
theorem fineAt349 : fineSpan 349 = true := by decide +kernel
theorem fineAt350 : fineSpan 350 = true := by decide +kernel
theorem fineAt351 : fineSpan 351 = true := by decide +kernel

theorem fine_10 : ∀ q, q < 32 → fineSpan (320+q) = true
  | 0, _ => fineAt320 | 1, _ => fineAt321 | 2, _ => fineAt322
  | 3, _ => fineAt323 | 4, _ => fineAt324 | 5, _ => fineAt325
  | 6, _ => fineAt326 | 7, _ => fineAt327 | 8, _ => fineAt328
  | 9, _ => fineAt329 | 10, _ => fineAt330 | 11, _ => fineAt331
  | 12, _ => fineAt332 | 13, _ => fineAt333 | 14, _ => fineAt334
  | 15, _ => fineAt335 | 16, _ => fineAt336 | 17, _ => fineAt337
  | 18, _ => fineAt338 | 19, _ => fineAt339 | 20, _ => fineAt340
  | 21, _ => fineAt341 | 22, _ => fineAt342 | 23, _ => fineAt343
  | 24, _ => fineAt344 | 25, _ => fineAt345 | 26, _ => fineAt346
  | 27, _ => fineAt347 | 28, _ => fineAt348 | 29, _ => fineAt349
  | 30, _ => fineAt350 | 31, _ => fineAt351
  | q+32, h => absurd h (by omega)

end RealTables
