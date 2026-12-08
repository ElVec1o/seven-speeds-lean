import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P157.Clean
import LRSpectrumFull.Sext6.K7B.P157.Tab2_0
import LRSpectrumFull.Sext6.K7B.P157.Tab3_0
import LRSpectrumFull.Sext6.K7B.P157.Tab3_1
import LRSpectrumFull.Sext6.K7B.P157.Tab6_0
import LRSpectrumFull.Sext6.K7B.P157.Tab6_1
import LRSpectrumFull.Sext6.K7B.P157.Tab6_2
import LRSpectrumFull.Sext6.K7B.P157.Tab6_3
import LRSpectrumFull.Sext6.K7B.P157.Tab6_4
import LRSpectrumFull.Sext6.K7B.P157.Tab6_5
import LRSpectrumFull.Sext6.K7B.P157.Tab6_6
import LRSpectrumFull.Sext6.K7B.P157.Tab6_7
import LRSpectrumFull.Sext6.K7B.P157.Tab6_8
import LRSpectrumFull.Sext6.K7B.P157.Tab6_9
import LRSpectrumFull.Sext6.K7B.P157.Tab6_10
import LRSpectrumFull.Sext6.K7B.P157.Tab6_11
import LRSpectrumFull.Sext6.K7B.P157.Tab6_12
import LRSpectrumFull.Sext6.K7B.P157.Tab6_13
import LRSpectrumFull.Sext6.K7B.P157.Tab6_14
import LRSpectrumFull.Sext6.K7B.P157.Tab6_15
import LRSpectrumFull.Sext6.K7B.P157.Tab6_16
import LRSpectrumFull.Sext6.K7B.P157.Tab6_17
import LRSpectrumFull.Sext6.K7B.P157.Tab6_18
import LRSpectrumFull.Sext6.K7B.P157.Tab6_19
import LRSpectrumFull.Sext6.K7B.P157.R0
import LRSpectrumFull.Sext6.K7B.P157.R1
import LRSpectrumFull.Sext6.K7B.P157.R2
/-
# Sext7.TierA157: `TierA7 157`, from the kernel-checked generated modules of `K7B/P157`

`tierA7_157 : TierA7 157` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_157`, `K7B.repsOK157`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 2 for q = 3, 20 for q = 6, split by x-range),
* the 32 per-rep mixed checks `rep157_0 .. rep157_31`.
The whole-table bounds `tabB*_157` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_157 : wtOKs 157 2 WT2_157 0 ((157 - 1) / 2 + 1) = true := by
  have h : (157 - 1) / 2 + 1 = 79 := by norm_num
  rw [h]; exact tabW2_157_0

theorem tab3_157 : wtOKs 157 3 WT3_157 0 ((157 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 157 3 WT3_157 0 67 79 tabW3_157_0 tabW3_157_67 (by norm_num) (by norm_num)
  have h : (157 - 1) / 2 + 1 = 79 := by norm_num
  rw [h]; exact a1

theorem tab6_157 : wtOKs 157 6 WT6_157 0 ((157 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 157 6 WT6_157 0 4 8 tabW6_157_0 tabW6_157_4 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 157 6 WT6_157 0 8 12 a1 tabW6_157_8 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 157 6 WT6_157 0 12 16 a2 tabW6_157_12 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 157 6 WT6_157 0 16 20 a3 tabW6_157_16 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 157 6 WT6_157 0 20 24 a4 tabW6_157_20 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 157 6 WT6_157 0 24 28 a5 tabW6_157_24 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 157 6 WT6_157 0 28 32 a6 tabW6_157_28 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 157 6 WT6_157 0 32 36 a7 tabW6_157_32 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 157 6 WT6_157 0 36 40 a8 tabW6_157_36 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 157 6 WT6_157 0 40 44 a9 tabW6_157_40 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 157 6 WT6_157 0 44 48 a10 tabW6_157_44 (by norm_num) (by norm_num)
  have a12 := wtOKs_append 157 6 WT6_157 0 48 52 a11 tabW6_157_48 (by norm_num) (by norm_num)
  have a13 := wtOKs_append 157 6 WT6_157 0 52 56 a12 tabW6_157_52 (by norm_num) (by norm_num)
  have a14 := wtOKs_append 157 6 WT6_157 0 56 60 a13 tabW6_157_56 (by norm_num) (by norm_num)
  have a15 := wtOKs_append 157 6 WT6_157 0 60 64 a14 tabW6_157_60 (by norm_num) (by norm_num)
  have a16 := wtOKs_append 157 6 WT6_157 0 64 68 a15 tabW6_157_64 (by norm_num) (by norm_num)
  have a17 := wtOKs_append 157 6 WT6_157 0 68 72 a16 tabW6_157_68 (by norm_num) (by norm_num)
  have a18 := wtOKs_append 157 6 WT6_157 0 72 76 a17 tabW6_157_72 (by norm_num) (by norm_num)
  have a19 := wtOKs_append 157 6 WT6_157 0 76 79 a18 tabW6_157_76 (by norm_num) (by norm_num)
  have h : (157 - 1) / 2 + 1 = 79 := by norm_num
  rw [h]; exact a19

theorem mix157 : ∀ j < Rl157.length, repOKA shapesN 157 WT2_157 WT3_157 WT6_157 (Rl157.getD j []) = true := by
  intro j hj
  have hl : Rl157.length = 32 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep157_0
  · exact rep157_1
  · exact rep157_2
  · exact rep157_3
  · exact rep157_4
  · exact rep157_5
  · exact rep157_6
  · exact rep157_7
  · exact rep157_8
  · exact rep157_9
  · exact rep157_10
  · exact rep157_11
  · exact rep157_12
  · exact rep157_13
  · exact rep157_14
  · exact rep157_15
  · exact rep157_16
  · exact rep157_17
  · exact rep157_18
  · exact rep157_19
  · exact rep157_20
  · exact rep157_21
  · exact rep157_22
  · exact rep157_23
  · exact rep157_24
  · exact rep157_25
  · exact rep157_26
  · exact rep157_27
  · exact rep157_28
  · exact rep157_29
  · exact rep157_30
  · exact rep157_31

theorem tierA7_157 : TierA7 157 :=
  tierA7_of_clean 157 (by norm_num) (by norm_num) Rl157 repsOK157 cleanPrime7_157 WT2_157 WT3_157 WT6_157
    tab2_157 tab3_157 tab6_157 mix157

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_157
