import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P131.Clean
import LRSpectrumFull.Sext6.K7B.P131.Tab2_0
import LRSpectrumFull.Sext6.K7B.P131.Tab3_0
import LRSpectrumFull.Sext6.K7B.P131.Tab6_0
import LRSpectrumFull.Sext6.K7B.P131.Tab6_1
import LRSpectrumFull.Sext6.K7B.P131.Tab6_2
import LRSpectrumFull.Sext6.K7B.P131.Tab6_3
import LRSpectrumFull.Sext6.K7B.P131.Tab6_4
import LRSpectrumFull.Sext6.K7B.P131.Tab6_5
import LRSpectrumFull.Sext6.K7B.P131.Tab6_6
import LRSpectrumFull.Sext6.K7B.P131.Tab6_7
import LRSpectrumFull.Sext6.K7B.P131.Tab6_8
import LRSpectrumFull.Sext6.K7B.P131.Tab6_9
import LRSpectrumFull.Sext6.K7B.P131.R0
import LRSpectrumFull.Sext6.K7B.P131.R1
import LRSpectrumFull.Sext6.K7B.P131.R2
import LRSpectrumFull.Sext6.K7B.P131.R3
import LRSpectrumFull.Sext6.K7B.P131.R4
import LRSpectrumFull.Sext6.K7B.P131.R5
import LRSpectrumFull.Sext6.K7B.P131.R6
import LRSpectrumFull.Sext6.K7B.P131.R7
/-
# Sext7.TierA131: `TierA7 131`, from the kernel-checked generated modules of `K7B/P131`

`tierA7_131 : TierA7 131` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_131`, `K7B.repsOK131`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 1 for q = 3, 10 for q = 6, split by x-range),
* the 106 per-rep mixed checks `rep131_0 .. rep131_105`.
The whole-table bounds `tabB*_131` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_131 : wtOKs 131 2 WT2_131 0 ((131 - 1) / 2 + 1) = true := by
  have h : (131 - 1) / 2 + 1 = 66 := by norm_num
  rw [h]; exact tabW2_131_0

theorem tab3_131 : wtOKs 131 3 WT3_131 0 ((131 - 1) / 2 + 1) = true := by
  have h : (131 - 1) / 2 + 1 = 66 := by norm_num
  rw [h]; exact tabW3_131_0

theorem tab6_131 : wtOKs 131 6 WT6_131 0 ((131 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 131 6 WT6_131 0 7 14 tabW6_131_0 tabW6_131_7 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 131 6 WT6_131 0 14 21 a1 tabW6_131_14 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 131 6 WT6_131 0 21 28 a2 tabW6_131_21 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 131 6 WT6_131 0 28 35 a3 tabW6_131_28 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 131 6 WT6_131 0 35 42 a4 tabW6_131_35 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 131 6 WT6_131 0 42 49 a5 tabW6_131_42 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 131 6 WT6_131 0 49 56 a6 tabW6_131_49 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 131 6 WT6_131 0 56 63 a7 tabW6_131_56 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 131 6 WT6_131 0 63 66 a8 tabW6_131_63 (by norm_num) (by norm_num)
  have h : (131 - 1) / 2 + 1 = 66 := by norm_num
  rw [h]; exact a9

theorem mix131 : ∀ j < Rl131.length, repOKA shapesN 131 WT2_131 WT3_131 WT6_131 (Rl131.getD j []) = true := by
  intro j hj
  have hl : Rl131.length = 106 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep131_0
  · exact rep131_1
  · exact rep131_2
  · exact rep131_3
  · exact rep131_4
  · exact rep131_5
  · exact rep131_6
  · exact rep131_7
  · exact rep131_8
  · exact rep131_9
  · exact rep131_10
  · exact rep131_11
  · exact rep131_12
  · exact rep131_13
  · exact rep131_14
  · exact rep131_15
  · exact rep131_16
  · exact rep131_17
  · exact rep131_18
  · exact rep131_19
  · exact rep131_20
  · exact rep131_21
  · exact rep131_22
  · exact rep131_23
  · exact rep131_24
  · exact rep131_25
  · exact rep131_26
  · exact rep131_27
  · exact rep131_28
  · exact rep131_29
  · exact rep131_30
  · exact rep131_31
  · exact rep131_32
  · exact rep131_33
  · exact rep131_34
  · exact rep131_35
  · exact rep131_36
  · exact rep131_37
  · exact rep131_38
  · exact rep131_39
  · exact rep131_40
  · exact rep131_41
  · exact rep131_42
  · exact rep131_43
  · exact rep131_44
  · exact rep131_45
  · exact rep131_46
  · exact rep131_47
  · exact rep131_48
  · exact rep131_49
  · exact rep131_50
  · exact rep131_51
  · exact rep131_52
  · exact rep131_53
  · exact rep131_54
  · exact rep131_55
  · exact rep131_56
  · exact rep131_57
  · exact rep131_58
  · exact rep131_59
  · exact rep131_60
  · exact rep131_61
  · exact rep131_62
  · exact rep131_63
  · exact rep131_64
  · exact rep131_65
  · exact rep131_66
  · exact rep131_67
  · exact rep131_68
  · exact rep131_69
  · exact rep131_70
  · exact rep131_71
  · exact rep131_72
  · exact rep131_73
  · exact rep131_74
  · exact rep131_75
  · exact rep131_76
  · exact rep131_77
  · exact rep131_78
  · exact rep131_79
  · exact rep131_80
  · exact rep131_81
  · exact rep131_82
  · exact rep131_83
  · exact rep131_84
  · exact rep131_85
  · exact rep131_86
  · exact rep131_87
  · exact rep131_88
  · exact rep131_89
  · exact rep131_90
  · exact rep131_91
  · exact rep131_92
  · exact rep131_93
  · exact rep131_94
  · exact rep131_95
  · exact rep131_96
  · exact rep131_97
  · exact rep131_98
  · exact rep131_99
  · exact rep131_100
  · exact rep131_101
  · exact rep131_102
  · exact rep131_103
  · exact rep131_104
  · exact rep131_105

theorem tierA7_131 : TierA7 131 :=
  tierA7_of_clean 131 (by norm_num) (by norm_num) Rl131 repsOK131 cleanPrime7_131 WT2_131 WT3_131 WT6_131
    tab2_131 tab3_131 tab6_131 mix131

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_131
