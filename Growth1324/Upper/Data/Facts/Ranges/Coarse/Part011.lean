import Growth1324.Upper.Check.Payments.Ranges.StoredSpans

/-! Slots and rows of sites 11264 to 12287 of the coarse tier on the stored fold bank, 32 sites a test. -/
namespace RealTables

theorem coarseAt352 : coarseSpan 352 = true := by decide +kernel
theorem coarseAt353 : coarseSpan 353 = true := by decide +kernel
theorem coarseAt354 : coarseSpan 354 = true := by decide +kernel
theorem coarseAt355 : coarseSpan 355 = true := by decide +kernel
theorem coarseAt356 : coarseSpan 356 = true := by decide +kernel
theorem coarseAt357 : coarseSpan 357 = true := by decide +kernel
theorem coarseAt358 : coarseSpan 358 = true := by decide +kernel
theorem coarseAt359 : coarseSpan 359 = true := by decide +kernel
theorem coarseAt360 : coarseSpan 360 = true := by decide +kernel
theorem coarseAt361 : coarseSpan 361 = true := by decide +kernel
theorem coarseAt362 : coarseSpan 362 = true := by decide +kernel
theorem coarseAt363 : coarseSpan 363 = true := by decide +kernel
theorem coarseAt364 : coarseSpan 364 = true := by decide +kernel
theorem coarseAt365 : coarseSpan 365 = true := by decide +kernel
theorem coarseAt366 : coarseSpan 366 = true := by decide +kernel
theorem coarseAt367 : coarseSpan 367 = true := by decide +kernel
theorem coarseAt368 : coarseSpan 368 = true := by decide +kernel
theorem coarseAt369 : coarseSpan 369 = true := by decide +kernel
theorem coarseAt370 : coarseSpan 370 = true := by decide +kernel
theorem coarseAt371 : coarseSpan 371 = true := by decide +kernel
theorem coarseAt372 : coarseSpan 372 = true := by decide +kernel
theorem coarseAt373 : coarseSpan 373 = true := by decide +kernel
theorem coarseAt374 : coarseSpan 374 = true := by decide +kernel
theorem coarseAt375 : coarseSpan 375 = true := by decide +kernel
theorem coarseAt376 : coarseSpan 376 = true := by decide +kernel
theorem coarseAt377 : coarseSpan 377 = true := by decide +kernel
theorem coarseAt378 : coarseSpan 378 = true := by decide +kernel
theorem coarseAt379 : coarseSpan 379 = true := by decide +kernel
theorem coarseAt380 : coarseSpan 380 = true := by decide +kernel
theorem coarseAt381 : coarseSpan 381 = true := by decide +kernel
theorem coarseAt382 : coarseSpan 382 = true := by decide +kernel
theorem coarseAt383 : coarseSpan 383 = true := by decide +kernel

theorem coarse_11 : ∀ q, q < 32 → coarseSpan (352+q) = true
  | 0, _ => coarseAt352 | 1, _ => coarseAt353 | 2, _ => coarseAt354
  | 3, _ => coarseAt355 | 4, _ => coarseAt356 | 5, _ => coarseAt357
  | 6, _ => coarseAt358 | 7, _ => coarseAt359 | 8, _ => coarseAt360
  | 9, _ => coarseAt361 | 10, _ => coarseAt362 | 11, _ => coarseAt363
  | 12, _ => coarseAt364 | 13, _ => coarseAt365 | 14, _ => coarseAt366
  | 15, _ => coarseAt367 | 16, _ => coarseAt368 | 17, _ => coarseAt369
  | 18, _ => coarseAt370 | 19, _ => coarseAt371 | 20, _ => coarseAt372
  | 21, _ => coarseAt373 | 22, _ => coarseAt374 | 23, _ => coarseAt375
  | 24, _ => coarseAt376 | 25, _ => coarseAt377 | 26, _ => coarseAt378
  | 27, _ => coarseAt379 | 28, _ => coarseAt380 | 29, _ => coarseAt381
  | 30, _ => coarseAt382 | 31, _ => coarseAt383
  | q+32, h => absurd h (by omega)

end RealTables
