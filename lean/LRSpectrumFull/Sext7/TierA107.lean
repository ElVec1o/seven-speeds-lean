import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P107.Clean
import LRSpectrumFull.Sext6.K7B.P107.Tab2_0
import LRSpectrumFull.Sext6.K7B.P107.Tab3_0
import LRSpectrumFull.Sext6.K7B.P107.Tab6_0
import LRSpectrumFull.Sext6.K7B.P107.Tab6_1
import LRSpectrumFull.Sext6.K7B.P107.Tab6_2
import LRSpectrumFull.Sext6.K7B.P107.Tab6_3
import LRSpectrumFull.Sext6.K7B.P107.Tab6_4
import LRSpectrumFull.Sext6.K7B.P107.R0
import LRSpectrumFull.Sext6.K7B.P107.R1
import LRSpectrumFull.Sext6.K7B.P107.R2
import LRSpectrumFull.Sext6.K7B.P107.R3
import LRSpectrumFull.Sext6.K7B.P107.R4
import LRSpectrumFull.Sext6.K7B.P107.R5
import LRSpectrumFull.Sext6.K7B.P107.R6
import LRSpectrumFull.Sext6.K7B.P107.R7
/-
# Sext7.TierA107: `TierA7 107`, from the kernel-checked generated modules of `K7B/P107`

`tierA7_107 : TierA7 107` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_107`, `K7B.repsOK107`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 1 for q = 3, 5 for q = 6, split by x-range),
* the 106 per-rep mixed checks `rep107_0 .. rep107_105`.
The whole-table bounds `tabB*_107` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_107 : wtOKs 107 2 WT2_107 0 ((107 - 1) / 2 + 1) = true := by
  have h : (107 - 1) / 2 + 1 = 54 := by norm_num
  rw [h]; exact tabW2_107_0

theorem tab3_107 : wtOKs 107 3 WT3_107 0 ((107 - 1) / 2 + 1) = true := by
  have h : (107 - 1) / 2 + 1 = 54 := by norm_num
  rw [h]; exact tabW3_107_0

theorem tab6_107 : wtOKs 107 6 WT6_107 0 ((107 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 107 6 WT6_107 0 13 26 tabW6_107_0 tabW6_107_13 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 107 6 WT6_107 0 26 39 a1 tabW6_107_26 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 107 6 WT6_107 0 39 52 a2 tabW6_107_39 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 107 6 WT6_107 0 52 54 a3 tabW6_107_52 (by norm_num) (by norm_num)
  have h : (107 - 1) / 2 + 1 = 54 := by norm_num
  rw [h]; exact a4

theorem mix107 : ∀ j < Rl107.length, repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD j []) = true := by
  intro j hj
  have hl : Rl107.length = 106 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep107_0
  · exact rep107_1
  · exact rep107_2
  · exact rep107_3
  · exact rep107_4
  · exact rep107_5
  · exact rep107_6
  · exact rep107_7
  · exact rep107_8
  · exact rep107_9
  · exact rep107_10
  · exact rep107_11
  · exact rep107_12
  · exact rep107_13
  · exact rep107_14
  · exact rep107_15
  · exact rep107_16
  · exact rep107_17
  · exact rep107_18
  · exact rep107_19
  · exact rep107_20
  · exact rep107_21
  · exact rep107_22
  · exact rep107_23
  · exact rep107_24
  · exact rep107_25
  · exact rep107_26
  · exact rep107_27
  · exact rep107_28
  · exact rep107_29
  · exact rep107_30
  · exact rep107_31
  · exact rep107_32
  · exact rep107_33
  · exact rep107_34
  · exact rep107_35
  · exact rep107_36
  · exact rep107_37
  · exact rep107_38
  · exact rep107_39
  · exact rep107_40
  · exact rep107_41
  · exact rep107_42
  · exact rep107_43
  · exact rep107_44
  · exact rep107_45
  · exact rep107_46
  · exact rep107_47
  · exact rep107_48
  · exact rep107_49
  · exact rep107_50
  · exact rep107_51
  · exact rep107_52
  · exact rep107_53
  · exact rep107_54
  · exact rep107_55
  · exact rep107_56
  · exact rep107_57
  · exact rep107_58
  · exact rep107_59
  · exact rep107_60
  · exact rep107_61
  · exact rep107_62
  · exact rep107_63
  · exact rep107_64
  · exact rep107_65
  · exact rep107_66
  · exact rep107_67
  · exact rep107_68
  · exact rep107_69
  · exact rep107_70
  · exact rep107_71
  · exact rep107_72
  · exact rep107_73
  · exact rep107_74
  · exact rep107_75
  · exact rep107_76
  · exact rep107_77
  · exact rep107_78
  · exact rep107_79
  · exact rep107_80
  · exact rep107_81
  · exact rep107_82
  · exact rep107_83
  · exact rep107_84
  · exact rep107_85
  · exact rep107_86
  · exact rep107_87
  · exact rep107_88
  · exact rep107_89
  · exact rep107_90
  · exact rep107_91
  · exact rep107_92
  · exact rep107_93
  · exact rep107_94
  · exact rep107_95
  · exact rep107_96
  · exact rep107_97
  · exact rep107_98
  · exact rep107_99
  · exact rep107_100
  · exact rep107_101
  · exact rep107_102
  · exact rep107_103
  · exact rep107_104
  · exact rep107_105

theorem tierA7_107 : TierA7 107 :=
  tierA7_of_clean 107 (by norm_num) (by norm_num) Rl107 repsOK107 cleanPrime7_107 WT2_107 WT3_107 WT6_107
    tab2_107 tab3_107 tab6_107 mix107

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_107
