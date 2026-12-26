import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 11264 to 12287 of the fine tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem fineAt352 : fineSpan 352 = true := by decide +kernel
theorem fineAt353 : fineSpan 353 = true := by decide +kernel
theorem fineAt354 : fineSpan 354 = true := by decide +kernel
theorem fineAt355 : fineSpan 355 = true := by decide +kernel
theorem fineAt356 : fineSpan 356 = true := by decide +kernel
theorem fineAt357 : fineSpan 357 = true := by decide +kernel
theorem fineAt358 : fineSpan 358 = true := by decide +kernel
theorem fineAt359 : fineSpan 359 = true := by decide +kernel
theorem fineAt360 : fineSpan 360 = true := by decide +kernel
theorem fineAt361 : fineSpan 361 = true := by decide +kernel
theorem fineAt362 : fineSpan 362 = true := by decide +kernel
theorem fineAt363 : fineSpan 363 = true := by decide +kernel
theorem fineAt364 : fineSpan 364 = true := by decide +kernel
theorem fineAt365 : fineSpan 365 = true := by decide +kernel
theorem fineAt366 : fineSpan 366 = true := by decide +kernel
theorem fineAt367 : fineSpan 367 = true := by decide +kernel
theorem fineAt368 : fineSpan 368 = true := by decide +kernel
theorem fineAt369 : fineSpan 369 = true := by decide +kernel
theorem fineAt370 : fineSpan 370 = true := by decide +kernel
theorem fineAt371 : fineSpan 371 = true := by decide +kernel
theorem fineAt372 : fineSpan 372 = true := by decide +kernel
theorem fineAt373 : fineSpan 373 = true := by decide +kernel
theorem fineAt374 : fineSpan 374 = true := by decide +kernel
theorem fineAt375 : fineSpan 375 = true := by decide +kernel
theorem fineAt376 : fineSpan 376 = true := by decide +kernel
theorem fineAt377 : fineSpan 377 = true := by decide +kernel
theorem fineAt378 : fineSpan 378 = true := by decide +kernel
theorem fineAt379 : fineSpan 379 = true := by decide +kernel
theorem fineAt380 : fineSpan 380 = true := by decide +kernel
theorem fineAt381 : fineSpan 381 = true := by decide +kernel
theorem fineAt382 : fineSpan 382 = true := by decide +kernel
theorem fineAt383 : fineSpan 383 = true := by decide +kernel

theorem fine_11 : ∀ q, q < 32 → fineSpan (352+q) = true
  | 0, _ => fineAt352 | 1, _ => fineAt353 | 2, _ => fineAt354
  | 3, _ => fineAt355 | 4, _ => fineAt356 | 5, _ => fineAt357
  | 6, _ => fineAt358 | 7, _ => fineAt359 | 8, _ => fineAt360
  | 9, _ => fineAt361 | 10, _ => fineAt362 | 11, _ => fineAt363
  | 12, _ => fineAt364 | 13, _ => fineAt365 | 14, _ => fineAt366
  | 15, _ => fineAt367 | 16, _ => fineAt368 | 17, _ => fineAt369
  | 18, _ => fineAt370 | 19, _ => fineAt371 | 20, _ => fineAt372
  | 21, _ => fineAt373 | 22, _ => fineAt374 | 23, _ => fineAt375
  | 24, _ => fineAt376 | 25, _ => fineAt377 | 26, _ => fineAt378
  | 27, _ => fineAt379 | 28, _ => fineAt380 | 29, _ => fineAt381
  | 30, _ => fineAt382 | 31, _ => fineAt383
  | q+32, h => absurd h (by omega)

end RealTables
