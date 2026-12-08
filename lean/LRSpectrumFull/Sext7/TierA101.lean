import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P101.Clean
import LRSpectrumFull.Sext6.K7B.P101.Tab2_0
import LRSpectrumFull.Sext6.K7B.P101.Tab3_0
import LRSpectrumFull.Sext6.K7B.P101.Tab6_0
import LRSpectrumFull.Sext6.K7B.P101.Tab6_1
import LRSpectrumFull.Sext6.K7B.P101.Tab6_2
import LRSpectrumFull.Sext6.K7B.P101.Tab6_3
import LRSpectrumFull.Sext6.K7B.P101.R0
import LRSpectrumFull.Sext6.K7B.P101.R1
import LRSpectrumFull.Sext6.K7B.P101.R2
import LRSpectrumFull.Sext6.K7B.P101.R3
import LRSpectrumFull.Sext6.K7B.P101.R4
import LRSpectrumFull.Sext6.K7B.P101.R5
import LRSpectrumFull.Sext6.K7B.P101.R6
import LRSpectrumFull.Sext6.K7B.P101.R7
import LRSpectrumFull.Sext6.K7B.P101.R8
import LRSpectrumFull.Sext6.K7B.P101.R9
/-
# Sext7.TierA101: `TierA7 101`, from the kernel-checked generated modules of `K7B/P101`

`tierA7_101 : TierA7 101` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_101`, `K7B.repsOK101`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 1 for q = 3, 4 for q = 6, split by x-range),
* the 133 per-rep mixed checks `rep101_0 .. rep101_132`.
The whole-table bounds `tabB*_101` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_101 : wtOKs 101 2 WT2_101 0 ((101 - 1) / 2 + 1) = true := by
  have h : (101 - 1) / 2 + 1 = 51 := by norm_num
  rw [h]; exact tabW2_101_0

theorem tab3_101 : wtOKs 101 3 WT3_101 0 ((101 - 1) / 2 + 1) = true := by
  have h : (101 - 1) / 2 + 1 = 51 := by norm_num
  rw [h]; exact tabW3_101_0

theorem tab6_101 : wtOKs 101 6 WT6_101 0 ((101 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 101 6 WT6_101 0 15 30 tabW6_101_0 tabW6_101_15 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 101 6 WT6_101 0 30 45 a1 tabW6_101_30 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 101 6 WT6_101 0 45 51 a2 tabW6_101_45 (by norm_num) (by norm_num)
  have h : (101 - 1) / 2 + 1 = 51 := by norm_num
  rw [h]; exact a3

theorem mix101 : ∀ j < Rl101.length, repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD j []) = true := by
  intro j hj
  have hl : Rl101.length = 133 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep101_0
  · exact rep101_1
  · exact rep101_2
  · exact rep101_3
  · exact rep101_4
  · exact rep101_5
  · exact rep101_6
  · exact rep101_7
  · exact rep101_8
  · exact rep101_9
  · exact rep101_10
  · exact rep101_11
  · exact rep101_12
  · exact rep101_13
  · exact rep101_14
  · exact rep101_15
  · exact rep101_16
  · exact rep101_17
  · exact rep101_18
  · exact rep101_19
  · exact rep101_20
  · exact rep101_21
  · exact rep101_22
  · exact rep101_23
  · exact rep101_24
  · exact rep101_25
  · exact rep101_26
  · exact rep101_27
  · exact rep101_28
  · exact rep101_29
  · exact rep101_30
  · exact rep101_31
  · exact rep101_32
  · exact rep101_33
  · exact rep101_34
  · exact rep101_35
  · exact rep101_36
  · exact rep101_37
  · exact rep101_38
  · exact rep101_39
  · exact rep101_40
  · exact rep101_41
  · exact rep101_42
  · exact rep101_43
  · exact rep101_44
  · exact rep101_45
  · exact rep101_46
  · exact rep101_47
  · exact rep101_48
  · exact rep101_49
  · exact rep101_50
  · exact rep101_51
  · exact rep101_52
  · exact rep101_53
  · exact rep101_54
  · exact rep101_55
  · exact rep101_56
  · exact rep101_57
  · exact rep101_58
  · exact rep101_59
  · exact rep101_60
  · exact rep101_61
  · exact rep101_62
  · exact rep101_63
  · exact rep101_64
  · exact rep101_65
  · exact rep101_66
  · exact rep101_67
  · exact rep101_68
  · exact rep101_69
  · exact rep101_70
  · exact rep101_71
  · exact rep101_72
  · exact rep101_73
  · exact rep101_74
  · exact rep101_75
  · exact rep101_76
  · exact rep101_77
  · exact rep101_78
  · exact rep101_79
  · exact rep101_80
  · exact rep101_81
  · exact rep101_82
  · exact rep101_83
  · exact rep101_84
  · exact rep101_85
  · exact rep101_86
  · exact rep101_87
  · exact rep101_88
  · exact rep101_89
  · exact rep101_90
  · exact rep101_91
  · exact rep101_92
  · exact rep101_93
  · exact rep101_94
  · exact rep101_95
  · exact rep101_96
  · exact rep101_97
  · exact rep101_98
  · exact rep101_99
  · exact rep101_100
  · exact rep101_101
  · exact rep101_102
  · exact rep101_103
  · exact rep101_104
  · exact rep101_105
  · exact rep101_106
  · exact rep101_107
  · exact rep101_108
  · exact rep101_109
  · exact rep101_110
  · exact rep101_111
  · exact rep101_112
  · exact rep101_113
  · exact rep101_114
  · exact rep101_115
  · exact rep101_116
  · exact rep101_117
  · exact rep101_118
  · exact rep101_119
  · exact rep101_120
  · exact rep101_121
  · exact rep101_122
  · exact rep101_123
  · exact rep101_124
  · exact rep101_125
  · exact rep101_126
  · exact rep101_127
  · exact rep101_128
  · exact rep101_129
  · exact rep101_130
  · exact rep101_131
  · exact rep101_132

theorem tierA7_101 : TierA7 101 :=
  tierA7_of_clean 101 (by norm_num) (by norm_num) Rl101 repsOK101 cleanPrime7_101 WT2_101 WT3_101 WT6_101
    tab2_101 tab3_101 tab6_101 mix101

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_101
