import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P163.Clean
import LRSpectrumFull.Sext6.K7B.P163.Tab2_0
import LRSpectrumFull.Sext6.K7B.P163.Tab3_0
import LRSpectrumFull.Sext6.K7B.P163.Tab3_1
import LRSpectrumFull.Sext6.K7B.P163.Tab6_0
import LRSpectrumFull.Sext6.K7B.P163.Tab6_1
import LRSpectrumFull.Sext6.K7B.P163.Tab6_2
import LRSpectrumFull.Sext6.K7B.P163.Tab6_3
import LRSpectrumFull.Sext6.K7B.P163.Tab6_4
import LRSpectrumFull.Sext6.K7B.P163.Tab6_5
import LRSpectrumFull.Sext6.K7B.P163.Tab6_6
import LRSpectrumFull.Sext6.K7B.P163.Tab6_7
import LRSpectrumFull.Sext6.K7B.P163.Tab6_8
import LRSpectrumFull.Sext6.K7B.P163.Tab6_9
import LRSpectrumFull.Sext6.K7B.P163.Tab6_10
import LRSpectrumFull.Sext6.K7B.P163.Tab6_11
import LRSpectrumFull.Sext6.K7B.P163.Tab6_12
import LRSpectrumFull.Sext6.K7B.P163.Tab6_13
import LRSpectrumFull.Sext6.K7B.P163.Tab6_14
import LRSpectrumFull.Sext6.K7B.P163.Tab6_15
import LRSpectrumFull.Sext6.K7B.P163.Tab6_16
import LRSpectrumFull.Sext6.K7B.P163.Tab6_17
import LRSpectrumFull.Sext6.K7B.P163.Tab6_18
import LRSpectrumFull.Sext6.K7B.P163.Tab6_19
import LRSpectrumFull.Sext6.K7B.P163.Tab6_20
import LRSpectrumFull.Sext6.K7B.P163.Tab6_21
import LRSpectrumFull.Sext6.K7B.P163.Tab6_22
import LRSpectrumFull.Sext6.K7B.P163.Tab6_23
import LRSpectrumFull.Sext6.K7B.P163.Tab6_24
import LRSpectrumFull.Sext6.K7B.P163.Tab6_25
import LRSpectrumFull.Sext6.K7B.P163.Tab6_26
import LRSpectrumFull.Sext6.K7B.P163.Tab6_27
import LRSpectrumFull.Sext6.K7B.P163.R0
import LRSpectrumFull.Sext6.K7B.P163.R1
import LRSpectrumFull.Sext6.K7B.P163.R2
/-
# Sext7.TierA163: `TierA7 163`, from the kernel-checked generated modules of `K7B/P163`

`tierA7_163 : TierA7 163` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_163`, `K7B.repsOK163`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 2 for q = 3, 28 for q = 6, split by x-range),
* the 31 per-rep mixed checks `rep163_0 .. rep163_30`.
The whole-table bounds `tabB*_163` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_163 : wtOKs 163 2 WT2_163 0 ((163 - 1) / 2 + 1) = true := by
  have h : (163 - 1) / 2 + 1 = 82 := by norm_num
  rw [h]; exact tabW2_163_0

theorem tab3_163 : wtOKs 163 3 WT3_163 0 ((163 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 163 3 WT3_163 0 60 82 tabW3_163_0 tabW3_163_60 (by norm_num) (by norm_num)
  have h : (163 - 1) / 2 + 1 = 82 := by norm_num
  rw [h]; exact a1

theorem tab6_163 : wtOKs 163 6 WT6_163 0 ((163 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 163 6 WT6_163 0 3 6 tabW6_163_0 tabW6_163_3 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 163 6 WT6_163 0 6 9 a1 tabW6_163_6 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 163 6 WT6_163 0 9 12 a2 tabW6_163_9 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 163 6 WT6_163 0 12 15 a3 tabW6_163_12 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 163 6 WT6_163 0 15 18 a4 tabW6_163_15 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 163 6 WT6_163 0 18 21 a5 tabW6_163_18 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 163 6 WT6_163 0 21 24 a6 tabW6_163_21 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 163 6 WT6_163 0 24 27 a7 tabW6_163_24 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 163 6 WT6_163 0 27 30 a8 tabW6_163_27 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 163 6 WT6_163 0 30 33 a9 tabW6_163_30 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 163 6 WT6_163 0 33 36 a10 tabW6_163_33 (by norm_num) (by norm_num)
  have a12 := wtOKs_append 163 6 WT6_163 0 36 39 a11 tabW6_163_36 (by norm_num) (by norm_num)
  have a13 := wtOKs_append 163 6 WT6_163 0 39 42 a12 tabW6_163_39 (by norm_num) (by norm_num)
  have a14 := wtOKs_append 163 6 WT6_163 0 42 45 a13 tabW6_163_42 (by norm_num) (by norm_num)
  have a15 := wtOKs_append 163 6 WT6_163 0 45 48 a14 tabW6_163_45 (by norm_num) (by norm_num)
  have a16 := wtOKs_append 163 6 WT6_163 0 48 51 a15 tabW6_163_48 (by norm_num) (by norm_num)
  have a17 := wtOKs_append 163 6 WT6_163 0 51 54 a16 tabW6_163_51 (by norm_num) (by norm_num)
  have a18 := wtOKs_append 163 6 WT6_163 0 54 57 a17 tabW6_163_54 (by norm_num) (by norm_num)
  have a19 := wtOKs_append 163 6 WT6_163 0 57 60 a18 tabW6_163_57 (by norm_num) (by norm_num)
  have a20 := wtOKs_append 163 6 WT6_163 0 60 63 a19 tabW6_163_60 (by norm_num) (by norm_num)
  have a21 := wtOKs_append 163 6 WT6_163 0 63 66 a20 tabW6_163_63 (by norm_num) (by norm_num)
  have a22 := wtOKs_append 163 6 WT6_163 0 66 69 a21 tabW6_163_66 (by norm_num) (by norm_num)
  have a23 := wtOKs_append 163 6 WT6_163 0 69 72 a22 tabW6_163_69 (by norm_num) (by norm_num)
  have a24 := wtOKs_append 163 6 WT6_163 0 72 75 a23 tabW6_163_72 (by norm_num) (by norm_num)
  have a25 := wtOKs_append 163 6 WT6_163 0 75 78 a24 tabW6_163_75 (by norm_num) (by norm_num)
  have a26 := wtOKs_append 163 6 WT6_163 0 78 81 a25 tabW6_163_78 (by norm_num) (by norm_num)
  have a27 := wtOKs_append 163 6 WT6_163 0 81 82 a26 tabW6_163_81 (by norm_num) (by norm_num)
  have h : (163 - 1) / 2 + 1 = 82 := by norm_num
  rw [h]; exact a27

theorem mix163 : ∀ j < Rl163.length, repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD j []) = true := by
  intro j hj
  have hl : Rl163.length = 31 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep163_0
  · exact rep163_1
  · exact rep163_2
  · exact rep163_3
  · exact rep163_4
  · exact rep163_5
  · exact rep163_6
  · exact rep163_7
  · exact rep163_8
  · exact rep163_9
  · exact rep163_10
  · exact rep163_11
  · exact rep163_12
  · exact rep163_13
  · exact rep163_14
  · exact rep163_15
  · exact rep163_16
  · exact rep163_17
  · exact rep163_18
  · exact rep163_19
  · exact rep163_20
  · exact rep163_21
  · exact rep163_22
  · exact rep163_23
  · exact rep163_24
  · exact rep163_25
  · exact rep163_26
  · exact rep163_27
  · exact rep163_28
  · exact rep163_29
  · exact rep163_30

theorem tierA7_163 : TierA7 163 :=
  tierA7_of_clean 163 (by norm_num) (by norm_num) Rl163 repsOK163 cleanPrime7_163 WT2_163 WT3_163 WT6_163
    tab2_163 tab3_163 tab6_163 mix163

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_163
