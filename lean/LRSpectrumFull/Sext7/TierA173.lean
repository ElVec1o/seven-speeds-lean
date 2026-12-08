import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P173.Clean
import LRSpectrumFull.Sext6.K7B.P173.Tab2_0
import LRSpectrumFull.Sext6.K7B.P173.Tab3_0
import LRSpectrumFull.Sext6.K7B.P173.Tab3_1
import LRSpectrumFull.Sext6.K7B.P173.Tab6_0
import LRSpectrumFull.Sext6.K7B.P173.Tab6_1
import LRSpectrumFull.Sext6.K7B.P173.Tab6_2
import LRSpectrumFull.Sext6.K7B.P173.Tab6_3
import LRSpectrumFull.Sext6.K7B.P173.Tab6_4
import LRSpectrumFull.Sext6.K7B.P173.Tab6_5
import LRSpectrumFull.Sext6.K7B.P173.Tab6_6
import LRSpectrumFull.Sext6.K7B.P173.Tab6_7
import LRSpectrumFull.Sext6.K7B.P173.Tab6_8
import LRSpectrumFull.Sext6.K7B.P173.Tab6_9
import LRSpectrumFull.Sext6.K7B.P173.Tab6_10
import LRSpectrumFull.Sext6.K7B.P173.Tab6_11
import LRSpectrumFull.Sext6.K7B.P173.Tab6_12
import LRSpectrumFull.Sext6.K7B.P173.Tab6_13
import LRSpectrumFull.Sext6.K7B.P173.Tab6_14
import LRSpectrumFull.Sext6.K7B.P173.Tab6_15
import LRSpectrumFull.Sext6.K7B.P173.Tab6_16
import LRSpectrumFull.Sext6.K7B.P173.Tab6_17
import LRSpectrumFull.Sext6.K7B.P173.Tab6_18
import LRSpectrumFull.Sext6.K7B.P173.Tab6_19
import LRSpectrumFull.Sext6.K7B.P173.Tab6_20
import LRSpectrumFull.Sext6.K7B.P173.Tab6_21
import LRSpectrumFull.Sext6.K7B.P173.Tab6_22
import LRSpectrumFull.Sext6.K7B.P173.Tab6_23
import LRSpectrumFull.Sext6.K7B.P173.Tab6_24
import LRSpectrumFull.Sext6.K7B.P173.Tab6_25
import LRSpectrumFull.Sext6.K7B.P173.Tab6_26
import LRSpectrumFull.Sext6.K7B.P173.Tab6_27
import LRSpectrumFull.Sext6.K7B.P173.Tab6_28
import LRSpectrumFull.Sext6.K7B.P173.R0
/-
# Sext7.TierA173: `TierA7 173`, from the kernel-checked generated modules of `K7B/P173`

`tierA7_173 : TierA7 173` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_173`, `K7B.repsOK173`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 2 for q = 3, 29 for q = 6, split by x-range),
* the 7 per-rep mixed checks `rep173_0 .. rep173_6`.
The whole-table bounds `tabB*_173` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_173 : wtOKs 173 2 WT2_173 0 ((173 - 1) / 2 + 1) = true := by
  have h : (173 - 1) / 2 + 1 = 87 := by norm_num
  rw [h]; exact tabW2_173_0

theorem tab3_173 : wtOKs 173 3 WT3_173 0 ((173 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 173 3 WT3_173 0 50 87 tabW3_173_0 tabW3_173_50 (by norm_num) (by norm_num)
  have h : (173 - 1) / 2 + 1 = 87 := by norm_num
  rw [h]; exact a1

theorem tab6_173 : wtOKs 173 6 WT6_173 0 ((173 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 173 6 WT6_173 0 3 6 tabW6_173_0 tabW6_173_3 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 173 6 WT6_173 0 6 9 a1 tabW6_173_6 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 173 6 WT6_173 0 9 12 a2 tabW6_173_9 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 173 6 WT6_173 0 12 15 a3 tabW6_173_12 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 173 6 WT6_173 0 15 18 a4 tabW6_173_15 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 173 6 WT6_173 0 18 21 a5 tabW6_173_18 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 173 6 WT6_173 0 21 24 a6 tabW6_173_21 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 173 6 WT6_173 0 24 27 a7 tabW6_173_24 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 173 6 WT6_173 0 27 30 a8 tabW6_173_27 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 173 6 WT6_173 0 30 33 a9 tabW6_173_30 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 173 6 WT6_173 0 33 36 a10 tabW6_173_33 (by norm_num) (by norm_num)
  have a12 := wtOKs_append 173 6 WT6_173 0 36 39 a11 tabW6_173_36 (by norm_num) (by norm_num)
  have a13 := wtOKs_append 173 6 WT6_173 0 39 42 a12 tabW6_173_39 (by norm_num) (by norm_num)
  have a14 := wtOKs_append 173 6 WT6_173 0 42 45 a13 tabW6_173_42 (by norm_num) (by norm_num)
  have a15 := wtOKs_append 173 6 WT6_173 0 45 48 a14 tabW6_173_45 (by norm_num) (by norm_num)
  have a16 := wtOKs_append 173 6 WT6_173 0 48 51 a15 tabW6_173_48 (by norm_num) (by norm_num)
  have a17 := wtOKs_append 173 6 WT6_173 0 51 54 a16 tabW6_173_51 (by norm_num) (by norm_num)
  have a18 := wtOKs_append 173 6 WT6_173 0 54 57 a17 tabW6_173_54 (by norm_num) (by norm_num)
  have a19 := wtOKs_append 173 6 WT6_173 0 57 60 a18 tabW6_173_57 (by norm_num) (by norm_num)
  have a20 := wtOKs_append 173 6 WT6_173 0 60 63 a19 tabW6_173_60 (by norm_num) (by norm_num)
  have a21 := wtOKs_append 173 6 WT6_173 0 63 66 a20 tabW6_173_63 (by norm_num) (by norm_num)
  have a22 := wtOKs_append 173 6 WT6_173 0 66 69 a21 tabW6_173_66 (by norm_num) (by norm_num)
  have a23 := wtOKs_append 173 6 WT6_173 0 69 72 a22 tabW6_173_69 (by norm_num) (by norm_num)
  have a24 := wtOKs_append 173 6 WT6_173 0 72 75 a23 tabW6_173_72 (by norm_num) (by norm_num)
  have a25 := wtOKs_append 173 6 WT6_173 0 75 78 a24 tabW6_173_75 (by norm_num) (by norm_num)
  have a26 := wtOKs_append 173 6 WT6_173 0 78 81 a25 tabW6_173_78 (by norm_num) (by norm_num)
  have a27 := wtOKs_append 173 6 WT6_173 0 81 84 a26 tabW6_173_81 (by norm_num) (by norm_num)
  have a28 := wtOKs_append 173 6 WT6_173 0 84 87 a27 tabW6_173_84 (by norm_num) (by norm_num)
  have h : (173 - 1) / 2 + 1 = 87 := by norm_num
  rw [h]; exact a28

theorem mix173 : ∀ j < Rl173.length, repOKA shapesN 173 WT2_173 WT3_173 WT6_173 (Rl173.getD j []) = true := by
  intro j hj
  have hl : Rl173.length = 7 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep173_0
  · exact rep173_1
  · exact rep173_2
  · exact rep173_3
  · exact rep173_4
  · exact rep173_5
  · exact rep173_6

theorem tierA7_173 : TierA7 173 :=
  tierA7_of_clean 173 (by norm_num) (by norm_num) Rl173 repsOK173 cleanPrime7_173 WT2_173 WT3_173 WT6_173
    tab2_173 tab3_173 tab6_173 mix173

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_173
