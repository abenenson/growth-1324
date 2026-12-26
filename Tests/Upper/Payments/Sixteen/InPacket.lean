import Tests.Upper.Payments.Sixteen.AtFinalPrices
import Tests.Upper.Payments.Sixteen.OneBelow
import Tests.Upper.Payments.Sixteen.Receipts072

/-! The sixteen codes in any packet that holds these entries. The original test needs only the reads of
the code and the receipts of its labels. The guard and the scalar payment also need `Ready`, the walk
check and `PaySite.pre`. No theorem here mentions a gauge state check. -/
namespace PayOrig
open Sharded PayTab

section Lists
variable {α : Type} {p : α → Prop} {a : α} {l : List α}
theorem more (h : p a) (t : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x := List.forall_mem_cons.mpr ⟨h,t⟩
theorem last (h : p a) : ∀ x ∈ [a], p x := more h (List.forall_mem_nil p)
end Lists

/-! The labels of each code, as the checker derives them. -/
abbrev tagsOf (i : Fin 23714) : List ℕ := PayShard.expected (PayShard.code i)
theorem tags_3486 : tagsOf c3486 = [1,2,3,4239,4668,4800,4842,4856,4861,4863] := by decide +kernel
theorem tags_18842 : tagsOf c18842 = [1,2,3,4,5,6,7,61,62,63] := by decide +kernel
theorem tags_23709 : tagsOf c23709 = [1,2,3,4,5,6,7,8,9,11] := by decide +kernel
theorem tags_18850 : tagsOf c18850 = [1,2,3,4,5,6,7,8,9,11] := by decide +kernel
theorem tags_22284 : tagsOf c22284 = [1,2,3,4,1382,1759,1861,1888,1895,1897] := by decide +kernel
theorem tags_23701 : tagsOf c23701 = [1,2,3,4,5,6,7,8,19,21] := by decide +kernel
theorem tags_17676 : tagsOf c17676 = [1,2,3,2810,2811,2812,2813,2814,2850,2851] := by decide +kernel
theorem tags_18851 : tagsOf c18851 = [1,2,3,4,5,6,7,8,9,10] := by decide +kernel
theorem tags_1482 : tagsOf c1482 = [1,2,3,4,5,579,825,884,885] := by decide +kernel
theorem tags_4446 : tagsOf c4446 = [1,2,3,2810,2811,2812,3166,3180,3185,3186] := by decide +kernel
theorem tags_7410 : tagsOf c7410 = [1,2,4864,6294,6295,6659,6660,6661,6677,6678] := by decide +kernel
theorem tags_10374 : tagsOf c10374 = [1,2,4864,4865,5670,5903,5971,5972,5979,5980] := by
  decide +kernel
theorem tags_13339 : tagsOf c13339 = [1,2,3,2810,4043,4175,4176,4177,4178,4179] := by decide +kernel
theorem tags_16303 : tagsOf c16303 = [1,2,3,4,1382,1383,1528,1608,1618,1619] := by decide +kernel
theorem tags_19267 : tagsOf c19267 = [1,2,3,2810,3615,3616,3617,3618,3627,3629] := by decide +kernel
theorem tags_22231 : tagsOf c22231 = [1,2,3,4,5,6,204,205,215,219] := by decide +kernel

/-! The receipts of each code. A receipt is shared by every code with that label. -/
abbrev Words (i : Fin 23714) : Prop := ∀ l ∈ tagsOf i, Word l
theorem words_3486 : Words c3486 := by
  rw [Words,tags_3486]
  exact more word_1 <| more word_2 <| more word_3 <| more word_4239 <| more word_4668 <|
    more word_4800 <| more word_4842 <| more word_4856 <| more word_4861 <| last word_4863
theorem words_18842 : Words c18842 := by
  rw [Words,tags_18842]
  exact more word_1 <| more word_2 <| more word_3 <| more word_4 <| more word_5 <|
    more word_6 <| more word_7 <| more word_61 <| more word_62 <| last word_63
theorem words_23709 : Words c23709 := by
  rw [Words,tags_23709]
  exact more word_1 <| more word_2 <| more word_3 <| more word_4 <| more word_5 <|
    more word_6 <| more word_7 <| more word_8 <| more word_9 <| last word_11
theorem words_18850 : Words c18850 := by
  rw [Words,tags_18850]
  exact more word_1 <| more word_2 <| more word_3 <| more word_4 <| more word_5 <|
    more word_6 <| more word_7 <| more word_8 <| more word_9 <| last word_11
theorem words_22284 : Words c22284 := by
  rw [Words,tags_22284]
  exact more word_1 <| more word_2 <| more word_3 <| more word_4 <| more word_1382 <|
    more word_1759 <| more word_1861 <| more word_1888 <| more word_1895 <| last word_1897
theorem words_23701 : Words c23701 := by
  rw [Words,tags_23701]
  exact more word_1 <| more word_2 <| more word_3 <| more word_4 <| more word_5 <|
    more word_6 <| more word_7 <| more word_8 <| more word_19 <| last word_21
theorem words_17676 : Words c17676 := by
  rw [Words,tags_17676]
  exact more word_1 <| more word_2 <| more word_3 <| more word_2810 <| more word_2811 <|
    more word_2812 <| more word_2813 <| more word_2814 <| more word_2850 <| last word_2851
theorem words_18851 : Words c18851 := by
  rw [Words,tags_18851]
  exact more word_1 <| more word_2 <| more word_3 <| more word_4 <| more word_5 <|
    more word_6 <| more word_7 <| more word_8 <| more word_9 <| last word_10
theorem words_1482 : Words c1482 := by
  rw [Words,tags_1482]
  exact more word_1 <| more word_2 <| more word_3 <| more word_4 <| more word_5 <|
    more word_579 <| more word_825 <| more word_884 <| last word_885
theorem words_4446 : Words c4446 := by
  rw [Words,tags_4446]
  exact more word_1 <| more word_2 <| more word_3 <| more word_2810 <| more word_2811 <|
    more word_2812 <| more word_3166 <| more word_3180 <| more word_3185 <| last word_3186
theorem words_7410 : Words c7410 := by
  rw [Words,tags_7410]
  exact more word_1 <| more word_2 <| more word_4864 <| more word_6294 <| more word_6295 <|
    more word_6659 <| more word_6660 <| more word_6661 <| more word_6677 <| last word_6678
theorem words_10374 : Words c10374 := by
  rw [Words,tags_10374]
  exact more word_1 <| more word_2 <| more word_4864 <| more word_4865 <| more word_5670 <|
    more word_5903 <| more word_5971 <| more word_5972 <| more word_5979 <| last word_5980
theorem words_13339 : Words c13339 := by
  rw [Words,tags_13339]
  exact more word_1 <| more word_2 <| more word_3 <| more word_2810 <| more word_4043 <|
    more word_4175 <| more word_4176 <| more word_4177 <| more word_4178 <| last word_4179
theorem words_16303 : Words c16303 := by
  rw [Words,tags_16303]
  exact more word_1 <| more word_2 <| more word_3 <| more word_4 <| more word_1382 <|
    more word_1383 <| more word_1528 <| more word_1608 <| more word_1618 <| last word_1619
theorem words_19267 : Words c19267 := by
  rw [Words,tags_19267]
  exact more word_1 <| more word_2 <| more word_3 <| more word_2810 <| more word_3615 <|
    more word_3616 <| more word_3617 <| more word_3618 <| more word_3627 <| last word_3629
theorem words_22231 : Words c22231 := by
  rw [Words,tags_22231]
  exact more word_1 <| more word_2 <| more word_3 <| more word_4 <| more word_5 <|
    more word_6 <| more word_204 <| more word_205 <| more word_215 <| last word_219

/-- The codes with a refused price one below a passing price in `LeastPrices`. -/
def limits : List (Fin 23714 × ℤ) :=
  [(c3486,57009989696),(c18842,7970113729),(c23709,632129688846),(c18850,7939391271),
    (c22284,637091536872),(c23701,632237621571),(c17676,10691557710),(c18851,7391951005),
    (c1482,26681649994),(c4446,22752266645),(c7410,16316403290),(c10374,394349977175),
    (c13339,117276862434),(c16303,30198770595),(c19267,632378240798),(c22231,633475944738)]

theorem words_all : ∀ q ∈ limits, Words q.1 :=
  more words_3486 <| more words_18842 <| more words_23709 <| more words_18850 <|
    more words_22284 <| more words_23701 <| more words_17676 <| more words_18851 <|
    more words_1482 <| more words_4446 <| more words_7410 <| more words_10374 <|
    more words_13339 <| more words_16303 <| more words_19267 <| last words_22231

theorem pays_all : ∀ q ∈ limits, Pays q.1 :=
  more ok_3486 <| more ok_18842 <| more ok_23709 <| more ok_18850 <|
    more ok_22284 <| more ok_23701 <| more ok_17676 <| more ok_18851 <|
    more ok_1482 <| more ok_4446 <| more ok_7410 <| more ok_10374 <|
    more ok_13339 <| more ok_16303 <| more ok_19267 <| last ok_22231

theorem refuses_all : ∀ q ∈ limits, Refuses q.1 q.2 :=
  more below_3486 <| more below_18842 <| more below_23709 <| more below_18850 <|
    more below_22284 <| more below_23701 <| more below_17676 <| more below_18851 <|
    more below_1482 <| more below_4446 <| more below_7410 <| more below_10374 <|
    more below_13339 <| more below_16303 <| more below_19267 <| last below_22231

variable {x : Input} {T : TreeCache x}

/-- The original test of the packet passes at the final prices. Nothing about the sites is assumed. -/
theorem full_all : ∀ q ∈ limits, Reads x tables book (PayShard.code q.1) →
    PayShare.code x columns q.1 = true :=
  fun q hq reads => (code_eq reads (words_all q hq)).trans (pays_all q hq)

/-- With the site evidence the size guard and the scalar payment follow. -/
theorem paid_all (h : Ready x T) (walks : Five x (walkOK x T))
    (pre : PaySite.pre x T columns = true) :
    ∀ q ∈ limits, Reads x tables book (PayShard.code q.1) → PayShare.code x columns q.1 = true ∧
      PayShare.roomAt x columns q.1 = true ∧ PayShard.perCode x q.1 :=
  fun q hq reads => paid h walks pre reads (words_all q hq) (pays_all q hq)

/-- For matching reads the original packet test refuses each code at its listed price. -/
theorem refused_all : ∀ q ∈ limits, Reads x tables (priced book q.2) (PayShard.code q.1) →
    PayShare.code x columns q.1 = false :=
  fun q hq reads => refused reads (words_all q hq) (refuses_all q hq)

end PayOrig
