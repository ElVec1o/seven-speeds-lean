import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P71.Clean
import LRSpectrumFull.Sext6.K7B.P71.Tab2_0
import LRSpectrumFull.Sext6.K7B.P71.Tab3_0
import LRSpectrumFull.Sext6.K7B.P71.Tab6_0
import LRSpectrumFull.Sext6.K7B.P71.R0
import LRSpectrumFull.Sext6.K7B.P71.R1
import LRSpectrumFull.Sext6.K7B.P71.R2
import LRSpectrumFull.Sext6.K7B.P71.R3
import LRSpectrumFull.Sext6.K7B.P71.R4
import LRSpectrumFull.Sext6.K7B.P71.R5
import LRSpectrumFull.Sext6.K7B.P71.R6
/-
# Sext7.TierA71: `TierA7 71`, from the kernel-checked generated modules of `K7B/P71`

`tierA7_71 : TierA7 71` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_71`, `K7B.repsOK71`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 1 for q = 3, 1 for q = 6, split by x-range),
* the 89 per-rep mixed checks `rep71_0 .. rep71_88`.
The whole-table bounds `tabB*_71` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_71 : wtOKs 71 2 WT2_71 0 ((71 - 1) / 2 + 1) = true := by
  have h : (71 - 1) / 2 + 1 = 36 := by norm_num
  rw [h]; exact tabW2_71_0

theorem tab3_71 : wtOKs 71 3 WT3_71 0 ((71 - 1) / 2 + 1) = true := by
  have h : (71 - 1) / 2 + 1 = 36 := by norm_num
  rw [h]; exact tabW3_71_0

theorem tab6_71 : wtOKs 71 6 WT6_71 0 ((71 - 1) / 2 + 1) = true := by
  have h : (71 - 1) / 2 + 1 = 36 := by norm_num
  rw [h]; exact tabW6_71_0

theorem mix71 : ∀ j < Rl71.length, repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD j []) = true := by
  intro j hj
  have hl : Rl71.length = 89 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep71_0
  · exact rep71_1
  · exact rep71_2
  · exact rep71_3
  · exact rep71_4
  · exact rep71_5
  · exact rep71_6
  · exact rep71_7
  · exact rep71_8
  · exact rep71_9
  · exact rep71_10
  · exact rep71_11
  · exact rep71_12
  · exact rep71_13
  · exact rep71_14
  · exact rep71_15
  · exact rep71_16
  · exact rep71_17
  · exact rep71_18
  · exact rep71_19
  · exact rep71_20
  · exact rep71_21
  · exact rep71_22
  · exact rep71_23
  · exact rep71_24
  · exact rep71_25
  · exact rep71_26
  · exact rep71_27
  · exact rep71_28
  · exact rep71_29
  · exact rep71_30
  · exact rep71_31
  · exact rep71_32
  · exact rep71_33
  · exact rep71_34
  · exact rep71_35
  · exact rep71_36
  · exact rep71_37
  · exact rep71_38
  · exact rep71_39
  · exact rep71_40
  · exact rep71_41
  · exact rep71_42
  · exact rep71_43
  · exact rep71_44
  · exact rep71_45
  · exact rep71_46
  · exact rep71_47
  · exact rep71_48
  · exact rep71_49
  · exact rep71_50
  · exact rep71_51
  · exact rep71_52
  · exact rep71_53
  · exact rep71_54
  · exact rep71_55
  · exact rep71_56
  · exact rep71_57
  · exact rep71_58
  · exact rep71_59
  · exact rep71_60
  · exact rep71_61
  · exact rep71_62
  · exact rep71_63
  · exact rep71_64
  · exact rep71_65
  · exact rep71_66
  · exact rep71_67
  · exact rep71_68
  · exact rep71_69
  · exact rep71_70
  · exact rep71_71
  · exact rep71_72
  · exact rep71_73
  · exact rep71_74
  · exact rep71_75
  · exact rep71_76
  · exact rep71_77
  · exact rep71_78
  · exact rep71_79
  · exact rep71_80
  · exact rep71_81
  · exact rep71_82
  · exact rep71_83
  · exact rep71_84
  · exact rep71_85
  · exact rep71_86
  · exact rep71_87
  · exact rep71_88

theorem tierA7_71 : TierA7 71 :=
  tierA7_of_clean 71 (by norm_num) (by norm_num) Rl71 repsOK71 cleanPrime7_71 WT2_71 WT3_71 WT6_71
    tab2_71 tab3_71 tab6_71 mix71

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_71
