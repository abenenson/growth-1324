import Growth1324.Upper.Check.Payments.Codes.SharedReads

/-! Some codes and the codes next to them on the shared tables: accepted at the least price,
    refused
one below. Part 2 of 4. -/
namespace PayCodes.Least1
open PayFold (chunk lists)
open PayOrig (columns priced)

theorem least_10373 : chunk lists columns graph (priced book 394529074612) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil) 5670 .nil)) 5903 (.node (.node
    (.node .nil 5971 .nil) 5972 .nil) 5979 (.node .nil 5981 .nil))) 10373 1 = true := by
  decide +kernel
theorem below_10373 : chunk lists columns graph (priced book 394529074611) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil) 5670 .nil)) 5903 (.node (.node
    (.node .nil 5971 .nil) 5972 .nil) 5979 (.node .nil 5981 .nil))) 10373 1 = false := by
  decide +kernel
theorem least_10374 : chunk lists columns graph (priced book 394349977176) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil) 5670 .nil)) 5903 (.node (.node
    (.node .nil 5971 .nil) 5972 .nil) 5979 (.node .nil 5980 .nil))) 10374 1 = true := by
  decide +kernel
theorem below_10374 : chunk lists columns graph (priced book 394349977175) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil) 5670 .nil)) 5903 (.node (.node
    (.node .nil 5971 .nil) 5972 .nil) 5979 (.node .nil 5980 .nil))) 10374 1 = false := by
  decide +kernel
theorem least_10375 : chunk lists columns graph (priced book 394418776276) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil) 5670 .nil)) 5903 (.node (.node
    (.node .nil 5971 .nil) 5972 .nil) 5973 (.node .nil 5976 .nil))) 10375 1 = true := by
  decide +kernel
theorem below_10375 : chunk lists columns graph (priced book 394418776275) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil) 5670 .nil)) 5903 (.node (.node
    (.node .nil 5971 .nil) 5972 .nil) 5973 (.node .nil 5976 .nil))) 10375 1 = false := by
  decide +kernel
theorem least_13338 : chunk lists columns graph (priced book 117139157060) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 4043 .nil)) 4175 (.node (.node
    (.node .nil 4176 .nil) 4177 .nil) 4178 (.node .nil 4180 .nil))) 13338 1 = true := by
  decide +kernel
theorem below_13338 : chunk lists columns graph (priced book 117139157059) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 4043 .nil)) 4175 (.node (.node
    (.node .nil 4176 .nil) 4177 .nil) 4178 (.node .nil 4180 .nil))) 13338 1 = false := by
  decide +kernel
theorem least_13339 : chunk lists columns graph (priced book 117276862435) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 4043 .nil)) 4175 (.node (.node
    (.node .nil 4176 .nil) 4177 .nil) 4178 (.node .nil 4179 .nil))) 13339 1 = true := by
  decide +kernel
theorem below_13339 : chunk lists columns graph (priced book 117276862434) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 4043 .nil)) 4175 (.node (.node
    (.node .nil 4176 .nil) 4177 .nil) 4178 (.node .nil 4179 .nil))) 13339 1 = false := by
  decide +kernel
theorem least_13340 : chunk lists columns graph (priced book 117266476775) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 4043 .nil)) 4175 (.node (.node
    (.node .nil 4176 .nil) 4177 .nil) 4178 (.node .nil 4179 .nil))) 13340 1 = true := by
  decide +kernel
theorem below_13340 : chunk lists columns graph (priced book 117266476774) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 4043 .nil)) 4175 (.node (.node
    (.node .nil 4176 .nil) 4177 .nil) 4178 (.node .nil 4179 .nil))) 13340 1 = false := by
  decide +kernel
theorem least_16302 : chunk lists columns graph (priced book 30066315619) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 1382 .nil)) 1383 (.node (.node
    (.node .nil 1528 .nil) 1608 .nil) 1618 (.node .nil 1619 .nil))) 16302 1 = true := by
  decide +kernel
theorem below_16302 : chunk lists columns graph (priced book 30066315618) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 1382 .nil)) 1383 (.node (.node
    (.node .nil 1528 .nil) 1608 .nil) 1618 (.node .nil 1619 .nil))) 16302 1 = false := by
  decide +kernel
theorem least_16303 : chunk lists columns graph (priced book 30198770596) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 1382 .nil)) 1383 (.node (.node
    (.node .nil 1528 .nil) 1608 .nil) 1618 (.node .nil 1619 .nil))) 16303 1 = true := by
  decide +kernel
theorem below_16303 : chunk lists columns graph (priced book 30198770595) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 1382 .nil)) 1383 (.node (.node
    (.node .nil 1528 .nil) 1608 .nil) 1618 (.node .nil 1619 .nil))) 16303 1 = false := by
  decide +kernel
theorem least_16304 : chunk lists columns graph (priced book 20235343210) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 1382 .nil)) 1383 (.node (.node
    (.node .nil 1384 .nil) 1507 .nil) 1517 (.node .nil 1519 .nil))) 16304 1 = true := by
  decide +kernel
theorem below_16304 : chunk lists columns graph (priced book 20235343209) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 1382 .nil)) 1383 (.node (.node
    (.node .nil 1384 .nil) 1507 .nil) 1517 (.node .nil 1519 .nil))) 16304 1 = false := by
  decide +kernel
theorem least_17675 : chunk lists columns graph (priced book 14711998464) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 2812 (.node (.node
    (.node .nil 2813 .nil) 2814 .nil) 2850 (.node .nil 2852 .nil))) 17675 1 = true := by
  decide +kernel
theorem below_17675 : chunk lists columns graph (priced book 14711998463) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 2812 (.node (.node
    (.node .nil 2813 .nil) 2814 .nil) 2850 (.node .nil 2852 .nil))) 17675 1 = false := by
  decide +kernel
theorem least_17676 : chunk lists columns graph (priced book 10691557711) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 2812 (.node (.node
    (.node .nil 2813 .nil) 2814 .nil) 2850 (.node .nil 2851 .nil))) 17676 1 = true := by
  decide +kernel
theorem below_17676 : chunk lists columns graph (priced book 10691557710) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 2812 (.node (.node
    (.node .nil 2813 .nil) 2814 .nil) 2850 (.node .nil 2851 .nil))) 17676 1 = false := by
  decide +kernel
theorem least_17677 : chunk lists columns graph (priced book 22259624583) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 3188 (.node (.node
    (.node .nil 3290 .nil) 3317 .nil) 3324 (.node .nil 3327 .nil))) 17677 1 = true := by
  decide +kernel
theorem below_17677 : chunk lists columns graph (priced book 22259624582) (.node (.node (.node
    (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811 .nil)) 3188 (.node (.node
    (.node .nil 3290 .nil) 3317 .nil) 3324 (.node .nil 3327 .nil))) 17677 1 = false := by
  decide +kernel

end PayCodes.Least1
