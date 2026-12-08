import LRSpectrumFull.Sext6.K7B.P101.Tab
import LRSpectrumFull.Sext6.K7B.P101.TabB
import LRSpectrumFull.Sext6.K7B.P101.RepsOK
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
import LRSpectrumFull.Sext6.K7B.P101.G0
namespace K7B
open KC
set_option maxRecDepth 200000
theorem hL101 : ∀ x ∈ Lg101, dfsG (leafB7 101 Rl101 Dl101) T101 M101 W101 5 x.1 x.2.1 x.2.2 = true := by
  intro x hx
  simp only [Lg101, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g101_0
  · exact g101_1
  · exact g101_2
  · exact g101_3
  · exact g101_4
  · exact g101_5
  · exact g101_6
  · exact g101_7
  · exact g101_8
  · exact g101_9
  · exact g101_10
  · exact g101_11
theorem top101 : topG (leafB7 101 Rl101 Dl101) T101 M101 W101 5 (memB Lg101) 1 (unc0 T101 M101 W101) 2 2 = true := by decide +kernel
/-- everything the certificate asserts at p = 101 (no soundness claim here: this is the checked data) -/
theorem cert101 : repsOK 101 n101 Rl101 = true ∧ tabOK8 101 n101 T101 M101 W101 = true ∧
    wtBound 101 n101 2 WT2_101 = true ∧ wtBound 101 n101 3 WT3_101 = true ∧ wtBound 101 n101 6 WT6_101 = true ∧
    wtOKs 101 2 WT2_101 0 51 = true ∧ wtOKs 101 3 WT3_101 0 51 = true ∧
    wtOKs 101 6 WT6_101 0 15 = true ∧ wtOKs 101 6 WT6_101 15 30 = true ∧ wtOKs 101 6 WT6_101 30 45 = true ∧ wtOKs 101 6 WT6_101 45 51 = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 0 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 1 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 2 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 3 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 4 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 5 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 6 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 7 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 8 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 9 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 10 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 11 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 12 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 13 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 14 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 15 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 16 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 17 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 18 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 19 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 20 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 21 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 22 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 23 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 24 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 25 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 26 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 27 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 28 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 29 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 30 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 31 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 32 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 33 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 34 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 35 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 36 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 37 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 38 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 39 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 40 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 41 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 42 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 43 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 44 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 45 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 46 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 47 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 48 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 49 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 50 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 51 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 52 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 53 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 54 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 55 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 56 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 57 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 58 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 59 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 60 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 61 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 62 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 63 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 64 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 65 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 66 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 67 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 68 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 69 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 70 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 71 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 72 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 73 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 74 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 75 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 76 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 77 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 78 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 79 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 80 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 81 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 82 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 83 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 84 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 85 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 86 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 87 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 88 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 89 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 90 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 91 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 92 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 93 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 94 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 95 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 96 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 97 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 98 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 99 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 100 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 101 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 102 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 103 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 104 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 105 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 106 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 107 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 108 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 109 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 110 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 111 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 112 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 113 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 114 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 115 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 116 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 117 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 118 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 119 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 120 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 121 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 122 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 123 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 124 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 125 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 126 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 127 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 128 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 129 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 130 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 131 []) = true ∧
    repOKA shapesN 101 WT2_101 WT3_101 WT6_101 (Rl101.getD 132 []) = true ∧
    topG (leafB7 101 Rl101 Dl101) T101 M101 W101 5 (memB Lg101) 1 (unc0 T101 M101 W101) 2 2 = true ∧
    (∀ x ∈ Lg101, dfsG (leafB7 101 Rl101 Dl101) T101 M101 W101 5 x.1 x.2.1 x.2.2 = true) :=
  ⟨repsOK101, tabT101, tabB2_101, tabB3_101, tabB6_101, tabW2_101_0, tabW3_101_0, tabW6_101_0, tabW6_101_15, tabW6_101_30, tabW6_101_45, rep101_0, rep101_1, rep101_2, rep101_3, rep101_4, rep101_5, rep101_6, rep101_7, rep101_8, rep101_9, rep101_10, rep101_11, rep101_12, rep101_13, rep101_14, rep101_15, rep101_16, rep101_17, rep101_18, rep101_19, rep101_20, rep101_21, rep101_22, rep101_23, rep101_24, rep101_25, rep101_26, rep101_27, rep101_28, rep101_29, rep101_30, rep101_31, rep101_32, rep101_33, rep101_34, rep101_35, rep101_36, rep101_37, rep101_38, rep101_39, rep101_40, rep101_41, rep101_42, rep101_43, rep101_44, rep101_45, rep101_46, rep101_47, rep101_48, rep101_49, rep101_50, rep101_51, rep101_52, rep101_53, rep101_54, rep101_55, rep101_56, rep101_57, rep101_58, rep101_59, rep101_60, rep101_61, rep101_62, rep101_63, rep101_64, rep101_65, rep101_66, rep101_67, rep101_68, rep101_69, rep101_70, rep101_71, rep101_72, rep101_73, rep101_74, rep101_75, rep101_76, rep101_77, rep101_78, rep101_79, rep101_80, rep101_81, rep101_82, rep101_83, rep101_84, rep101_85, rep101_86, rep101_87, rep101_88, rep101_89, rep101_90, rep101_91, rep101_92, rep101_93, rep101_94, rep101_95, rep101_96, rep101_97, rep101_98, rep101_99, rep101_100, rep101_101, rep101_102, rep101_103, rep101_104, rep101_105, rep101_106, rep101_107, rep101_108, rep101_109, rep101_110, rep101_111, rep101_112, rep101_113, rep101_114, rep101_115, rep101_116, rep101_117, rep101_118, rep101_119, rep101_120, rep101_121, rep101_122, rep101_123, rep101_124, rep101_125, rep101_126, rep101_127, rep101_128, rep101_129, rep101_130, rep101_131, rep101_132, top101, hL101⟩
end K7B
#print axioms K7B.cert101
