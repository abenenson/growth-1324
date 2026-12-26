import Growth1324.Upper.Check.Payments.Codes.SharedReads

/-! The codes 0 to 191, one to a theorem, each with its labels in search order. The words
of the labels are computed by the test. -/
namespace PayCodes.Part000

theorem c0 : Code (.node .nil 1 .nil) 0 := by
  decide +kernel
theorem c1 : Code (.node (.node .nil 1 .nil) 2 .nil) 1 := by
  decide +kernel
theorem c2 : Code (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 2 := by
  decide +kernel
theorem c3 : Code (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 3 := by
  decide +kernel
theorem c4 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 4864 (.node .nil 6294 .nil)) 4 := by
  decide +kernel
theorem c5 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 4864 (.node .nil 4865 .nil)) 5 := by
  decide +kernel
theorem c6 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node .nil 4239 .nil)) 6 := by
  decide +kernel
theorem c7 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node .nil 2810 .nil)) 7 := by
  decide +kernel
theorem c8 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node .nil 4 .nil)) 8 := by
  decide +kernel
theorem c9 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 6294 .nil)
    6723 .nil)) 9 := by
  decide +kernel
theorem c10 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 6294 .nil)
    6295 .nil)) 10 := by
  decide +kernel
theorem c11 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil)
    6098 .nil)) 11 := by
  decide +kernel
theorem c12 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil)
    5670 .nil)) 12 := by
  decide +kernel
theorem c13 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 4864 (.node (.node .nil 4865 .nil)
    4866 .nil)) 13 := by
  decide +kernel
theorem c14 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4239 .nil) 4668
    .nil)) 14 := by
  decide +kernel
theorem c15 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4239 .nil) 4240
    .nil)) 15 := by
  decide +kernel
theorem c16 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 4043
    .nil)) 16 := by
  decide +kernel
theorem c17 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 2614
    .nil)) 17 := by
  decide +kernel
theorem c18 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 3615
    .nil)) 18 := by
  decide +kernel
theorem c19 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 2810 .nil) 2811
    .nil)) 19 := by
  decide +kernel
theorem c20 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 2186
    .nil)) 20 := by
  decide +kernel
theorem c21 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 1382
    .nil)) 21 := by
  decide +kernel
theorem c22 : Code (.node (.node (.node .nil 1 .nil) 2 .nil) 3 (.node (.node .nil 4 .nil) 5
    .nil)) 22 := by
  decide +kernel
theorem c23 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6723 .nil) 6855 .nil)) 23 := by
  decide +kernel
theorem c24 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6723 .nil) 6724 .nil)) 24 := by
  decide +kernel
theorem c25 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6659 .nil)) 25 := by
  decide +kernel
theorem c26 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6528 .nil)) 26 := by
  decide +kernel
theorem c27 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6296 .nil)) 27 := by
  decide +kernel
theorem c28 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 6098 .nil) 6230 .nil)) 28 := by
  decide +kernel
theorem c29 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 6098 .nil) 6099 .nil)) 29 := by
  decide +kernel
theorem c30 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 6034 .nil)) 30 := by
  decide +kernel
theorem c31 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 5606 .nil)) 31 := by
  decide +kernel
theorem c32 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 5903 .nil)) 32 := by
  decide +kernel
theorem c33 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 5671 .nil)) 33 := by
  decide +kernel
theorem c34 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 5475 .nil)) 34 := by
  decide +kernel
theorem c35 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 5243 .nil)) 35 := by
  decide +kernel
theorem c36 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 4867 .nil)) 36 := by
  decide +kernel
theorem c37 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4668 .nil) 4800 .nil)) 37 := by
  decide +kernel
theorem c38 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4668 .nil) 4669 .nil)) 38 := by
  decide +kernel
theorem c39 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4604 .nil)) 39 := by
  decide +kernel
theorem c40 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4473 .nil)) 40 := by
  decide +kernel
theorem c41 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4241 .nil)) 41 := by
  decide +kernel
theorem c42 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 4043 .nil) 4175 .nil)) 42 := by
  decide +kernel
theorem c43 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 4043 .nil) 4044 .nil)) 43 := by
  decide +kernel
theorem c44 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2614 .nil) 2746 .nil)) 44 := by
  decide +kernel
theorem c45 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2614 .nil) 2615 .nil)) 45 := by
  decide +kernel
theorem c46 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3979 .nil)) 46 := by
  decide +kernel
theorem c47 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3551 .nil)) 47 := by
  decide +kernel
theorem c48 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2550 .nil)) 48 := by
  decide +kernel
theorem c49 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 2122 .nil)) 49 := by
  decide +kernel
theorem c50 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 1318 .nil)) 50 := by
  decide +kernel
theorem c51 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3848 .nil)) 51 := by
  decide +kernel
theorem c52 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3616 .nil)) 52 := by
  decide +kernel
theorem c53 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3420 .nil)) 53 := by
  decide +kernel
theorem c54 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3188 .nil)) 54 := by
  decide +kernel
theorem c55 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 2812 .nil)) 55 := by
  decide +kernel
theorem c56 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2419 .nil)) 56 := by
  decide +kernel
theorem c57 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2187 .nil)) 57 := by
  decide +kernel
theorem c58 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1991 .nil)) 58 := by
  decide +kernel
theorem c59 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 1187 .nil)) 59 := by
  decide +kernel
theorem c60 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1759 .nil)) 60 := by
  decide +kernel
theorem c61 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1383 .nil)) 61 := by
  decide +kernel
theorem c62 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 955 .nil)) 62 := by
  decide +kernel
theorem c63 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 579 .nil)) 63 := by
  decide +kernel
theorem c64 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 6 .nil)) 64 := by
  decide +kernel
theorem c65 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6723 .nil) 6855 (.node .nil 6897 .nil))) 65 := by
  decide +kernel
theorem c66 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6723 .nil) 6855 (.node .nil 6856 .nil))) 66 := by
  decide +kernel
theorem c67 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6723 .nil) 6724 (.node .nil 6833 .nil))) 67 := by
  decide +kernel
theorem c68 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6723 .nil) 6724 (.node .nil 6792 .nil))) 68 := by
  decide +kernel
theorem c69 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6723 .nil) 6724 (.node .nil 6725 .nil))) 69 := by
  decide +kernel
theorem c70 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6659 (.node .nil 6701 .nil))) 70 := by
  decide +kernel
theorem c71 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6659 (.node .nil 6660 .nil))) 71 := by
  decide +kernel
theorem c72 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6528 (.node .nil 6637 .nil))) 72 := by
  decide +kernel
theorem c73 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6296 (.node .nil 6506 .nil))) 73 := by
  decide +kernel
theorem c74 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6528 (.node .nil 6596 .nil))) 74 := by
  decide +kernel
theorem c75 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6528 (.node .nil 6529 .nil))) 75 := by
  decide +kernel
theorem c76 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6296 (.node .nil 6465 .nil))) 76 := by
  decide +kernel
theorem c77 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6296 (.node .nil 6398 .nil))) 77 := by
  decide +kernel
theorem c78 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 6294 (.node (.node
    .nil 6295 .nil) 6296 (.node .nil 6297 .nil))) 78 := by
  decide +kernel
theorem c79 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 6098 .nil) 6230 (.node .nil 6272 .nil))) 79 := by
  decide +kernel
theorem c80 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 6098 .nil) 6230 (.node .nil 6231 .nil))) 80 := by
  decide +kernel
theorem c81 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 6098 .nil) 6099 (.node .nil 6208 .nil))) 81 := by
  decide +kernel
theorem c82 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 6098 .nil) 6099 (.node .nil 6167 .nil))) 82 := by
  decide +kernel
theorem c83 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 6098 .nil) 6099 (.node .nil 6100 .nil))) 83 := by
  decide +kernel
theorem c84 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 6034 (.node .nil 6076 .nil))) 84 := by
  decide +kernel
theorem c85 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 6034 (.node .nil 6035 .nil))) 85 := by
  decide +kernel
theorem c86 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 5606 (.node .nil 5648 .nil))) 86 := by
  decide +kernel
theorem c87 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 5606 (.node .nil 5607 .nil))) 87 := by
  decide +kernel
theorem c88 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 5903 (.node .nil 6012 .nil))) 88 := by
  decide +kernel
theorem c89 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 5671 (.node .nil 5881 .nil))) 89 := by
  decide +kernel
theorem c90 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 5475 (.node .nil 5584 .nil))) 90 := by
  decide +kernel
theorem c91 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 5243 (.node .nil 5453 .nil))) 91 := by
  decide +kernel
theorem c92 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 4867 (.node .nil 5221 .nil))) 92 := by
  decide +kernel
theorem c93 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 5903 (.node .nil 5971 .nil))) 93 := by
  decide +kernel
theorem c94 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 5903 (.node .nil 5904 .nil))) 94 := by
  decide +kernel
theorem c95 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 5671 (.node .nil 5840 .nil))) 95 := by
  decide +kernel
theorem c96 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 5671 (.node .nil 5773 .nil))) 96 := by
  decide +kernel
theorem c97 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 5670 .nil) 5671 (.node .nil 5672 .nil))) 97 := by
  decide +kernel
theorem c98 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 5475 (.node .nil 5543 .nil))) 98 := by
  decide +kernel
theorem c99 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node (.node
    .nil 4866 .nil) 5475 (.node .nil 5476 .nil))) 99 := by
  decide +kernel
theorem c100 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node
    (.node .nil 4866 .nil) 5243 (.node .nil 5412 .nil))) 100 := by
  decide +kernel
theorem c101 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node
    (.node .nil 4866 .nil) 4867 (.node .nil 5180 .nil))) 101 := by
  decide +kernel
theorem c102 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node
    (.node .nil 4866 .nil) 5243 (.node .nil 5345 .nil))) 102 := by
  decide +kernel
theorem c103 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node
    (.node .nil 4866 .nil) 5243 (.node .nil 5244 .nil))) 103 := by
  decide +kernel
theorem c104 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node
    (.node .nil 4866 .nil) 4867 (.node .nil 5113 .nil))) 104 := by
  decide +kernel
theorem c105 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node
    (.node .nil 4866 .nil) 4867 (.node .nil 5012 .nil))) 105 := by
  decide +kernel
theorem c106 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 4864 .nil)) 4865 (.node
    (.node .nil 4866 .nil) 4867 (.node .nil 4868 .nil))) 106 := by
  decide +kernel
theorem c107 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4668 .nil) 4800 (.node .nil 4842 .nil))) 107 := by
  decide +kernel
theorem c108 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4668 .nil) 4800 (.node .nil 4801 .nil))) 108 := by
  decide +kernel
theorem c109 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4668 .nil) 4669 (.node .nil 4778 .nil))) 109 := by
  decide +kernel
theorem c110 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4668 .nil) 4669 (.node .nil 4737 .nil))) 110 := by
  decide +kernel
theorem c111 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4668 .nil) 4669 (.node .nil 4670 .nil))) 111 := by
  decide +kernel
theorem c112 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4604 (.node .nil 4646 .nil))) 112 := by
  decide +kernel
theorem c113 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4604 (.node .nil 4605 .nil))) 113 := by
  decide +kernel
theorem c114 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4473 (.node .nil 4582 .nil))) 114 := by
  decide +kernel
theorem c115 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4241 (.node .nil 4451 .nil))) 115 := by
  decide +kernel
theorem c116 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4473 (.node .nil 4541 .nil))) 116 := by
  decide +kernel
theorem c117 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4473 (.node .nil 4474 .nil))) 117 := by
  decide +kernel
theorem c118 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4241 (.node .nil 4410 .nil))) 118 := by
  decide +kernel
theorem c119 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4241 (.node .nil 4343 .nil))) 119 := by
  decide +kernel
theorem c120 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4239 (.node (.node
    .nil 4240 .nil) 4241 (.node .nil 4242 .nil))) 120 := by
  decide +kernel
theorem c121 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 4043 .nil) 4175 (.node .nil 4217 .nil))) 121 := by
  decide +kernel
theorem c122 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 4043 .nil) 4175 (.node .nil 4176 .nil))) 122 := by
  decide +kernel
theorem c123 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 4043 .nil) 4044 (.node .nil 4153 .nil))) 123 := by
  decide +kernel
theorem c124 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 4043 .nil) 4044 (.node .nil 4112 .nil))) 124 := by
  decide +kernel
theorem c125 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 4043 .nil) 4044 (.node .nil 4045 .nil))) 125 := by
  decide +kernel
theorem c126 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2614 .nil) 2746 (.node .nil 2788 .nil))) 126 := by
  decide +kernel
theorem c127 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2614 .nil) 2746 (.node .nil 2747 .nil))) 127 := by
  decide +kernel
theorem c128 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2614 .nil) 2615 (.node .nil 2724 .nil))) 128 := by
  decide +kernel
theorem c129 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2614 .nil) 2615 (.node .nil 2683 .nil))) 129 := by
  decide +kernel
theorem c130 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2614 .nil) 2615 (.node .nil 2616 .nil))) 130 := by
  decide +kernel
theorem c131 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3979 (.node .nil 4021 .nil))) 131 := by
  decide +kernel
theorem c132 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3979 (.node .nil 3980 .nil))) 132 := by
  decide +kernel
theorem c133 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3551 (.node .nil 3593 .nil))) 133 := by
  decide +kernel
theorem c134 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3551 (.node .nil 3552 .nil))) 134 := by
  decide +kernel
theorem c135 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2550 (.node .nil 2592 .nil))) 135 := by
  decide +kernel
theorem c136 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2550 (.node .nil 2551 .nil))) 136 := by
  decide +kernel
theorem c137 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 2122 (.node .nil 2164 .nil))) 137 := by
  decide +kernel
theorem c138 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 2122 (.node .nil 2123 .nil))) 138 := by
  decide +kernel
theorem c139 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 1318 (.node .nil 1360 .nil))) 139 := by
  decide +kernel
theorem c140 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 1318 (.node .nil 1319 .nil))) 140 := by
  decide +kernel
theorem c141 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3848 (.node .nil 3957 .nil))) 141 := by
  decide +kernel
theorem c142 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3616 (.node .nil 3826 .nil))) 142 := by
  decide +kernel
theorem c143 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3420 (.node .nil 3529 .nil))) 143 := by
  decide +kernel
theorem c144 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3188 (.node .nil 3398 .nil))) 144 := by
  decide +kernel
theorem c145 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 2812 (.node .nil 3166 .nil))) 145 := by
  decide +kernel
theorem c146 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2419 (.node .nil 2528 .nil))) 146 := by
  decide +kernel
theorem c147 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2187 (.node .nil 2397 .nil))) 147 := by
  decide +kernel
theorem c148 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1991 (.node .nil 2100 .nil))) 148 := by
  decide +kernel
theorem c149 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 1187 (.node .nil 1296 .nil))) 149 := by
  decide +kernel
theorem c150 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1759 (.node .nil 1969 .nil))) 150 := by
  decide +kernel
theorem c151 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1383 (.node .nil 1737 .nil))) 151 := by
  decide +kernel
theorem c152 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 955 (.node .nil 1165 .nil))) 152 := by
  decide +kernel
theorem c153 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 579 (.node .nil 933 .nil))) 153 := by
  decide +kernel
theorem c154 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 6 (.node .nil 557 .nil))) 154 := by
  decide +kernel
theorem c155 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3848 (.node .nil 3916 .nil))) 155 := by
  decide +kernel
theorem c156 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3848 (.node .nil 3849 .nil))) 156 := by
  decide +kernel
theorem c157 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3616 (.node .nil 3785 .nil))) 157 := by
  decide +kernel
theorem c158 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3616 (.node .nil 3718 .nil))) 158 := by
  decide +kernel
theorem c159 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 3615 .nil) 3616 (.node .nil 3617 .nil))) 159 := by
  decide +kernel
theorem c160 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3420 (.node .nil 3488 .nil))) 160 := by
  decide +kernel
theorem c161 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3420 (.node .nil 3421 .nil))) 161 := by
  decide +kernel
theorem c162 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3188 (.node .nil 3357 .nil))) 162 := by
  decide +kernel
theorem c163 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 2812 (.node .nil 3125 .nil))) 163 := by
  decide +kernel
theorem c164 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3188 (.node .nil 3290 .nil))) 164 := by
  decide +kernel
theorem c165 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 3188 (.node .nil 3189 .nil))) 165 := by
  decide +kernel
theorem c166 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 2812 (.node .nil 3058 .nil))) 166 := by
  decide +kernel
theorem c167 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 2812 (.node .nil 2957 .nil))) 167 := by
  decide +kernel
theorem c168 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 2810 (.node (.node
    .nil 2811 .nil) 2812 (.node .nil 2813 .nil))) 168 := by
  decide +kernel
theorem c169 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2419 (.node .nil 2487 .nil))) 169 := by
  decide +kernel
theorem c170 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2419 (.node .nil 2420 .nil))) 170 := by
  decide +kernel
theorem c171 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2187 (.node .nil 2356 .nil))) 171 := by
  decide +kernel
theorem c172 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2187 (.node .nil 2289 .nil))) 172 := by
  decide +kernel
theorem c173 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    2186 .nil) 2187 (.node .nil 2188 .nil))) 173 := by
  decide +kernel
theorem c174 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1991 (.node .nil 2059 .nil))) 174 := by
  decide +kernel
theorem c175 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1991 (.node .nil 1992 .nil))) 175 := by
  decide +kernel
theorem c176 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 1187 (.node .nil 1255 .nil))) 176 := by
  decide +kernel
theorem c177 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 1187 (.node .nil 1188 .nil))) 177 := by
  decide +kernel
theorem c178 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1759 (.node .nil 1928 .nil))) 178 := by
  decide +kernel
theorem c179 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1383 (.node .nil 1696 .nil))) 179 := by
  decide +kernel
theorem c180 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 955 (.node .nil 1124 .nil))) 180 := by
  decide +kernel
theorem c181 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 579 (.node .nil 892 .nil))) 181 := by
  decide +kernel
theorem c182 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 6 (.node .nil 516 .nil))) 182 := by
  decide +kernel
theorem c183 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1759 (.node .nil 1861 .nil))) 183 := by
  decide +kernel
theorem c184 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1759 (.node .nil 1760 .nil))) 184 := by
  decide +kernel
theorem c185 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1383 (.node .nil 1629 .nil))) 185 := by
  decide +kernel
theorem c186 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1383 (.node .nil 1528 .nil))) 186 := by
  decide +kernel
theorem c187 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    1382 .nil) 1383 (.node .nil 1384 .nil))) 187 := by
  decide +kernel
theorem c188 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 955 (.node .nil 1057 .nil))) 188 := by
  decide +kernel
theorem c189 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 955 (.node .nil 956 .nil))) 189 := by
  decide +kernel
theorem c190 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 579 (.node .nil 825 .nil))) 190 := by
  decide +kernel
theorem c191 : Code (.node (.node (.node .nil 1 .nil) 2 (.node .nil 3 .nil)) 4 (.node (.node .nil
    5 .nil) 6 (.node .nil 449 .nil))) 191 := by
  decide +kernel

theorem s0 : Span 0 32 :=
  c0.and (c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and (c8.and (c9.and (c10.and
    (c11.and (c12.and (c13.and (c14.and (c15.and (c16.and (c17.and (c18.and (c19.and (c20.and
    (c21.and (c22.and (c23.and (c24.and (c25.and (c26.and (c27.and (c28.and (c29.and (c30.and
    (c31.and (Span.none 32))))))))))))))))))))))))))))))))
theorem s32 : Span 32 64 :=
  c32.and (c33.and (c34.and (c35.and (c36.and (c37.and (c38.and (c39.and (c40.and (c41.and
    (c42.and (c43.and (c44.and (c45.and (c46.and (c47.and (c48.and (c49.and (c50.and (c51.and
    (c52.and (c53.and (c54.and (c55.and (c56.and (c57.and (c58.and (c59.and (c60.and (c61.and
    (c62.and (c63.and (Span.none 64))))))))))))))))))))))))))))))))
theorem s64 : Span 64 96 :=
  c64.and (c65.and (c66.and (c67.and (c68.and (c69.and (c70.and (c71.and (c72.and (c73.and
    (c74.and (c75.and (c76.and (c77.and (c78.and (c79.and (c80.and (c81.and (c82.and (c83.and
    (c84.and (c85.and (c86.and (c87.and (c88.and (c89.and (c90.and (c91.and (c92.and (c93.and
    (c94.and (c95.and (Span.none 96))))))))))))))))))))))))))))))))
theorem s96 : Span 96 128 :=
  c96.and (c97.and (c98.and (c99.and (c100.and (c101.and (c102.and (c103.and (c104.and (c105.and
    (c106.and (c107.and (c108.and (c109.and (c110.and (c111.and (c112.and (c113.and (c114.and
    (c115.and (c116.and (c117.and (c118.and (c119.and (c120.and (c121.and (c122.and (c123.and
    (c124.and (c125.and (c126.and (c127.and (Span.none 128))))))))))))))))))))))))))))))))
theorem s128 : Span 128 160 :=
  c128.and (c129.and (c130.and (c131.and (c132.and (c133.and (c134.and (c135.and (c136.and
    (c137.and (c138.and (c139.and (c140.and (c141.and (c142.and (c143.and (c144.and (c145.and
    (c146.and (c147.and (c148.and (c149.and (c150.and (c151.and (c152.and (c153.and (c154.and
    (c155.and (c156.and (c157.and (c158.and (c159.and (Span.none
    160))))))))))))))))))))))))))))))))
theorem s160 : Span 160 192 :=
  c160.and (c161.and (c162.and (c163.and (c164.and (c165.and (c166.and (c167.and (c168.and
    (c169.and (c170.and (c171.and (c172.and (c173.and (c174.and (c175.and (c176.and (c177.and
    (c178.and (c179.and (c180.and (c181.and (c182.and (c183.and (c184.and (c185.and (c186.and
    (c187.and (c188.and (c189.and (c190.and (c191.and (Span.none
    192))))))))))))))))))))))))))))))))

theorem span : Span 0 192 :=
  s0.and (s32.and (s64.and (s96.and (s128.and (s160.and (Span.none 192))))))

end PayCodes.Part000
