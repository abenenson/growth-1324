import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 7168 to 8191. -/

namespace GapColumns

theorem rows112 : real 112 64 = true := by decide +kernel
theorem rows113 : real 113 64 = true := by decide +kernel
theorem rows114 : real 114 64 = true := by decide +kernel
theorem rows115 : real 115 64 = true := by decide +kernel
theorem rows116 : real 116 64 = true := by decide +kernel
theorem rows117 : real 117 64 = true := by decide +kernel
theorem rows118 : real 118 64 = true := by decide +kernel
theorem rows119 : real 119 64 = true := by decide +kernel
theorem rows120 : real 120 64 = true := by decide +kernel
theorem rows121 : real 121 64 = true := by decide +kernel
theorem rows122 : real 122 64 = true := by decide +kernel
theorem rows123 : real 123 64 = true := by decide +kernel
theorem rows124 : real 124 64 = true := by decide +kernel
theorem rows125 : real 125 64 = true := by decide +kernel
theorem rows126 : real 126 64 = true := by decide +kernel
theorem rows127 : real 127 64 = true := by decide +kernel

theorem part7 : Real 7168 8192 :=
  (good_of_block rows112 (by decide) (a := 7168) (b := 7232) rfl rfl).append <|
  (good_of_block rows113 (by decide) (a := 7232) (b := 7296) rfl rfl).append <|
  (good_of_block rows114 (by decide) (a := 7296) (b := 7360) rfl rfl).append <|
  (good_of_block rows115 (by decide) (a := 7360) (b := 7424) rfl rfl).append <|
  (good_of_block rows116 (by decide) (a := 7424) (b := 7488) rfl rfl).append <|
  (good_of_block rows117 (by decide) (a := 7488) (b := 7552) rfl rfl).append <|
  (good_of_block rows118 (by decide) (a := 7552) (b := 7616) rfl rfl).append <|
  (good_of_block rows119 (by decide) (a := 7616) (b := 7680) rfl rfl).append <|
  (good_of_block rows120 (by decide) (a := 7680) (b := 7744) rfl rfl).append <|
  (good_of_block rows121 (by decide) (a := 7744) (b := 7808) rfl rfl).append <|
  (good_of_block rows122 (by decide) (a := 7808) (b := 7872) rfl rfl).append <|
  (good_of_block rows123 (by decide) (a := 7872) (b := 7936) rfl rfl).append <|
  (good_of_block rows124 (by decide) (a := 7936) (b := 8000) rfl rfl).append <|
  (good_of_block rows125 (by decide) (a := 8000) (b := 8064) rfl rfl).append <|
  (good_of_block rows126 (by decide) (a := 8064) (b := 8128) rfl rfl).append <|
  (good_of_block rows127 (by decide) (a := 8128) (b := 8192) rfl rfl)

end GapColumns
