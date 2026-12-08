import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P137.Clean
import LRSpectrumFull.Sext6.K7B.P137.Tab2_0
import LRSpectrumFull.Sext6.K7B.P137.Tab3_0
import LRSpectrumFull.Sext6.K7B.P137.Tab6_0
import LRSpectrumFull.Sext6.K7B.P137.Tab6_1
import LRSpectrumFull.Sext6.K7B.P137.Tab6_2
import LRSpectrumFull.Sext6.K7B.P137.Tab6_3
import LRSpectrumFull.Sext6.K7B.P137.Tab6_4
import LRSpectrumFull.Sext6.K7B.P137.Tab6_5
import LRSpectrumFull.Sext6.K7B.P137.Tab6_6
import LRSpectrumFull.Sext6.K7B.P137.Tab6_7
import LRSpectrumFull.Sext6.K7B.P137.Tab6_8
import LRSpectrumFull.Sext6.K7B.P137.Tab6_9
import LRSpectrumFull.Sext6.K7B.P137.Tab6_10
import LRSpectrumFull.Sext6.K7B.P137.Tab6_11
import LRSpectrumFull.Sext6.K7B.P137.R0
import LRSpectrumFull.Sext6.K7B.P137.R1
import LRSpectrumFull.Sext6.K7B.P137.R2
import LRSpectrumFull.Sext6.K7B.P137.R3
import LRSpectrumFull.Sext6.K7B.P137.R4
import LRSpectrumFull.Sext6.K7B.P137.R5
import LRSpectrumFull.Sext6.K7B.P137.R6
/-
# Sext7.TierA137: `TierA7 137`, from the kernel-checked generated modules of `K7B/P137`

`tierA7_137 : TierA7 137` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_137`, `K7B.repsOK137`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 1 for q = 3, 12 for q = 6, split by x-range),
* the 87 per-rep mixed checks `rep137_0 .. rep137_86`.
The whole-table bounds `tabB*_137` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_137 : wtOKs 137 2 WT2_137 0 ((137 - 1) / 2 + 1) = true := by
  have h : (137 - 1) / 2 + 1 = 69 := by norm_num
  rw [h]; exact tabW2_137_0

theorem tab3_137 : wtOKs 137 3 WT3_137 0 ((137 - 1) / 2 + 1) = true := by
  have h : (137 - 1) / 2 + 1 = 69 := by norm_num
  rw [h]; exact tabW3_137_0

theorem tab6_137 : wtOKs 137 6 WT6_137 0 ((137 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 137 6 WT6_137 0 6 12 tabW6_137_0 tabW6_137_6 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 137 6 WT6_137 0 12 18 a1 tabW6_137_12 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 137 6 WT6_137 0 18 24 a2 tabW6_137_18 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 137 6 WT6_137 0 24 30 a3 tabW6_137_24 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 137 6 WT6_137 0 30 36 a4 tabW6_137_30 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 137 6 WT6_137 0 36 42 a5 tabW6_137_36 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 137 6 WT6_137 0 42 48 a6 tabW6_137_42 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 137 6 WT6_137 0 48 54 a7 tabW6_137_48 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 137 6 WT6_137 0 54 60 a8 tabW6_137_54 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 137 6 WT6_137 0 60 66 a9 tabW6_137_60 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 137 6 WT6_137 0 66 69 a10 tabW6_137_66 (by norm_num) (by norm_num)
  have h : (137 - 1) / 2 + 1 = 69 := by norm_num
  rw [h]; exact a11

theorem mix137 : ∀ j < Rl137.length, repOKA shapesN 137 WT2_137 WT3_137 WT6_137 (Rl137.getD j []) = true := by
  intro j hj
  have hl : Rl137.length = 87 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep137_0
  · exact rep137_1
  · exact rep137_2
  · exact rep137_3
  · exact rep137_4
  · exact rep137_5
  · exact rep137_6
  · exact rep137_7
  · exact rep137_8
  · exact rep137_9
  · exact rep137_10
  · exact rep137_11
  · exact rep137_12
  · exact rep137_13
  · exact rep137_14
  · exact rep137_15
  · exact rep137_16
  · exact rep137_17
  · exact rep137_18
  · exact rep137_19
  · exact rep137_20
  · exact rep137_21
  · exact rep137_22
  · exact rep137_23
  · exact rep137_24
  · exact rep137_25
  · exact rep137_26
  · exact rep137_27
  · exact rep137_28
  · exact rep137_29
  · exact rep137_30
  · exact rep137_31
  · exact rep137_32
  · exact rep137_33
  · exact rep137_34
  · exact rep137_35
  · exact rep137_36
  · exact rep137_37
  · exact rep137_38
  · exact rep137_39
  · exact rep137_40
  · exact rep137_41
  · exact rep137_42
  · exact rep137_43
  · exact rep137_44
  · exact rep137_45
  · exact rep137_46
  · exact rep137_47
  · exact rep137_48
  · exact rep137_49
  · exact rep137_50
  · exact rep137_51
  · exact rep137_52
  · exact rep137_53
  · exact rep137_54
  · exact rep137_55
  · exact rep137_56
  · exact rep137_57
  · exact rep137_58
  · exact rep137_59
  · exact rep137_60
  · exact rep137_61
  · exact rep137_62
  · exact rep137_63
  · exact rep137_64
  · exact rep137_65
  · exact rep137_66
  · exact rep137_67
  · exact rep137_68
  · exact rep137_69
  · exact rep137_70
  · exact rep137_71
  · exact rep137_72
  · exact rep137_73
  · exact rep137_74
  · exact rep137_75
  · exact rep137_76
  · exact rep137_77
  · exact rep137_78
  · exact rep137_79
  · exact rep137_80
  · exact rep137_81
  · exact rep137_82
  · exact rep137_83
  · exact rep137_84
  · exact rep137_85
  · exact rep137_86

theorem tierA7_137 : TierA7 137 :=
  tierA7_of_clean 137 (by norm_num) (by norm_num) Rl137 repsOK137 cleanPrime7_137 WT2_137 WT3_137 WT6_137
    tab2_137 tab3_137 tab6_137 mix137

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_137
