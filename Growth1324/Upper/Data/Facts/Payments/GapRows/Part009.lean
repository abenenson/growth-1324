import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 9216 to 10239. -/

namespace GapColumns

theorem rows144 : real 144 64 = true := by decide +kernel
theorem rows145 : real 145 64 = true := by decide +kernel
theorem rows146 : real 146 64 = true := by decide +kernel
theorem rows147 : real 147 64 = true := by decide +kernel
theorem rows148 : real 148 64 = true := by decide +kernel
theorem rows149 : real 149 64 = true := by decide +kernel
theorem rows150 : real 150 64 = true := by decide +kernel
theorem rows151 : real 151 64 = true := by decide +kernel
theorem rows152 : real 152 64 = true := by decide +kernel
theorem rows153 : real 153 64 = true := by decide +kernel
theorem rows154 : real 154 64 = true := by decide +kernel
theorem rows155 : real 155 64 = true := by decide +kernel
theorem rows156 : real 156 64 = true := by decide +kernel
theorem rows157 : real 157 64 = true := by decide +kernel
theorem rows158 : real 158 64 = true := by decide +kernel
theorem rows159 : real 159 64 = true := by decide +kernel

theorem part9 : Real 9216 10240 :=
  (good_of_block rows144 (by decide) (a := 9216) (b := 9280) rfl rfl).append <|
  (good_of_block rows145 (by decide) (a := 9280) (b := 9344) rfl rfl).append <|
  (good_of_block rows146 (by decide) (a := 9344) (b := 9408) rfl rfl).append <|
  (good_of_block rows147 (by decide) (a := 9408) (b := 9472) rfl rfl).append <|
  (good_of_block rows148 (by decide) (a := 9472) (b := 9536) rfl rfl).append <|
  (good_of_block rows149 (by decide) (a := 9536) (b := 9600) rfl rfl).append <|
  (good_of_block rows150 (by decide) (a := 9600) (b := 9664) rfl rfl).append <|
  (good_of_block rows151 (by decide) (a := 9664) (b := 9728) rfl rfl).append <|
  (good_of_block rows152 (by decide) (a := 9728) (b := 9792) rfl rfl).append <|
  (good_of_block rows153 (by decide) (a := 9792) (b := 9856) rfl rfl).append <|
  (good_of_block rows154 (by decide) (a := 9856) (b := 9920) rfl rfl).append <|
  (good_of_block rows155 (by decide) (a := 9920) (b := 9984) rfl rfl).append <|
  (good_of_block rows156 (by decide) (a := 9984) (b := 10048) rfl rfl).append <|
  (good_of_block rows157 (by decide) (a := 10048) (b := 10112) rfl rfl).append <|
  (good_of_block rows158 (by decide) (a := 10112) (b := 10176) rfl rfl).append <|
  (good_of_block rows159 (by decide) (a := 10176) (b := 10240) rfl rfl)

end GapColumns
