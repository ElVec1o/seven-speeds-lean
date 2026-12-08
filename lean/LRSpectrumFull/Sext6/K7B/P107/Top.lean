import LRSpectrumFull.Sext6.K7B.P107.Tab
import LRSpectrumFull.Sext6.K7B.P107.TabB
import LRSpectrumFull.Sext6.K7B.P107.RepsOK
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
import LRSpectrumFull.Sext6.K7B.P107.G0
namespace K7B
open KC
set_option maxRecDepth 200000
theorem hL107 : ∀ x ∈ Lg107, dfsG (leafB7 107 Rl107 Dl107) T107 M107 W107 5 x.1 x.2.1 x.2.2 = true := by
  intro x hx
  simp only [Lg107, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g107_0
  · exact g107_1
  · exact g107_2
  · exact g107_3
  · exact g107_4
  · exact g107_5
  · exact g107_6
  · exact g107_7
  · exact g107_8
  · exact g107_9
  · exact g107_10
  · exact g107_11
  · exact g107_12
theorem top107 : topG (leafB7 107 Rl107 Dl107) T107 M107 W107 5 (memB Lg107) 1 (unc0 T107 M107 W107) 2 2 = true := by decide +kernel
/-- everything the certificate asserts at p = 107 (no soundness claim here: this is the checked data) -/
theorem cert107 : repsOK 107 n107 Rl107 = true ∧ tabOK8 107 n107 T107 M107 W107 = true ∧
    wtBound 107 n107 2 WT2_107 = true ∧ wtBound 107 n107 3 WT3_107 = true ∧ wtBound 107 n107 6 WT6_107 = true ∧
    wtOKs 107 2 WT2_107 0 54 = true ∧ wtOKs 107 3 WT3_107 0 54 = true ∧
    wtOKs 107 6 WT6_107 0 13 = true ∧ wtOKs 107 6 WT6_107 13 26 = true ∧ wtOKs 107 6 WT6_107 26 39 = true ∧ wtOKs 107 6 WT6_107 39 52 = true ∧ wtOKs 107 6 WT6_107 52 54 = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 0 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 1 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 2 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 3 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 4 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 5 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 6 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 7 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 8 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 9 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 10 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 11 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 12 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 13 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 14 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 15 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 16 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 17 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 18 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 19 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 20 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 21 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 22 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 23 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 24 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 25 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 26 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 27 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 28 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 29 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 30 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 31 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 32 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 33 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 34 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 35 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 36 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 37 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 38 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 39 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 40 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 41 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 42 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 43 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 44 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 45 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 46 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 47 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 48 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 49 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 50 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 51 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 52 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 53 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 54 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 55 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 56 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 57 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 58 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 59 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 60 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 61 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 62 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 63 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 64 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 65 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 66 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 67 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 68 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 69 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 70 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 71 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 72 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 73 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 74 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 75 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 76 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 77 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 78 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 79 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 80 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 81 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 82 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 83 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 84 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 85 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 86 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 87 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 88 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 89 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 90 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 91 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 92 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 93 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 94 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 95 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 96 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 97 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 98 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 99 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 100 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 101 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 102 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 103 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 104 []) = true ∧
    repOKA shapesN 107 WT2_107 WT3_107 WT6_107 (Rl107.getD 105 []) = true ∧
    topG (leafB7 107 Rl107 Dl107) T107 M107 W107 5 (memB Lg107) 1 (unc0 T107 M107 W107) 2 2 = true ∧
    (∀ x ∈ Lg107, dfsG (leafB7 107 Rl107 Dl107) T107 M107 W107 5 x.1 x.2.1 x.2.2 = true) :=
  ⟨repsOK107, tabT107, tabB2_107, tabB3_107, tabB6_107, tabW2_107_0, tabW3_107_0, tabW6_107_0, tabW6_107_13, tabW6_107_26, tabW6_107_39, tabW6_107_52, rep107_0, rep107_1, rep107_2, rep107_3, rep107_4, rep107_5, rep107_6, rep107_7, rep107_8, rep107_9, rep107_10, rep107_11, rep107_12, rep107_13, rep107_14, rep107_15, rep107_16, rep107_17, rep107_18, rep107_19, rep107_20, rep107_21, rep107_22, rep107_23, rep107_24, rep107_25, rep107_26, rep107_27, rep107_28, rep107_29, rep107_30, rep107_31, rep107_32, rep107_33, rep107_34, rep107_35, rep107_36, rep107_37, rep107_38, rep107_39, rep107_40, rep107_41, rep107_42, rep107_43, rep107_44, rep107_45, rep107_46, rep107_47, rep107_48, rep107_49, rep107_50, rep107_51, rep107_52, rep107_53, rep107_54, rep107_55, rep107_56, rep107_57, rep107_58, rep107_59, rep107_60, rep107_61, rep107_62, rep107_63, rep107_64, rep107_65, rep107_66, rep107_67, rep107_68, rep107_69, rep107_70, rep107_71, rep107_72, rep107_73, rep107_74, rep107_75, rep107_76, rep107_77, rep107_78, rep107_79, rep107_80, rep107_81, rep107_82, rep107_83, rep107_84, rep107_85, rep107_86, rep107_87, rep107_88, rep107_89, rep107_90, rep107_91, rep107_92, rep107_93, rep107_94, rep107_95, rep107_96, rep107_97, rep107_98, rep107_99, rep107_100, rep107_101, rep107_102, rep107_103, rep107_104, rep107_105, top107, hL107⟩
end K7B
#print axioms K7B.cert107
