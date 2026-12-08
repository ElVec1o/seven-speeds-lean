import LRSpectrumFull.Sext6.K7B.P71.Tab
import LRSpectrumFull.Sext6.K7B.P71.TabB
import LRSpectrumFull.Sext6.K7B.P71.RepsOK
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
import LRSpectrumFull.Sext6.K7B.P71.G0
namespace K7B
open KC
set_option maxRecDepth 200000
theorem hL71 : ∀ x ∈ Lg71, dfsG (leafB7 71 Rl71 Dl71) T71 M71 W71 5 x.1 x.2.1 x.2.2 = true := by
  intro x hx
  simp only [Lg71, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g71_0
  · exact g71_1
  · exact g71_2
  · exact g71_3
  · exact g71_4
  · exact g71_5
  · exact g71_6
  · exact g71_7
theorem top71 : topG (leafB7 71 Rl71 Dl71) T71 M71 W71 5 (memB Lg71) 1 (unc0 T71 M71 W71) 2 2 = true := by decide +kernel
/-- everything the certificate asserts at p = 71 (no soundness claim here: this is the checked data) -/
theorem cert71 : repsOK 71 n71 Rl71 = true ∧ tabOK8 71 n71 T71 M71 W71 = true ∧
    wtBound 71 n71 2 WT2_71 = true ∧ wtBound 71 n71 3 WT3_71 = true ∧ wtBound 71 n71 6 WT6_71 = true ∧
    wtOKs 71 2 WT2_71 0 36 = true ∧ wtOKs 71 3 WT3_71 0 36 = true ∧
    wtOKs 71 6 WT6_71 0 36 = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 0 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 1 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 2 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 3 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 4 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 5 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 6 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 7 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 8 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 9 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 10 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 11 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 12 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 13 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 14 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 15 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 16 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 17 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 18 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 19 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 20 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 21 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 22 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 23 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 24 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 25 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 26 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 27 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 28 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 29 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 30 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 31 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 32 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 33 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 34 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 35 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 36 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 37 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 38 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 39 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 40 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 41 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 42 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 43 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 44 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 45 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 46 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 47 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 48 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 49 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 50 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 51 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 52 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 53 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 54 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 55 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 56 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 57 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 58 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 59 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 60 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 61 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 62 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 63 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 64 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 65 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 66 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 67 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 68 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 69 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 70 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 71 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 72 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 73 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 74 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 75 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 76 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 77 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 78 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 79 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 80 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 81 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 82 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 83 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 84 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 85 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 86 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 87 []) = true ∧
    repOKA shapesN 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 88 []) = true ∧
    topG (leafB7 71 Rl71 Dl71) T71 M71 W71 5 (memB Lg71) 1 (unc0 T71 M71 W71) 2 2 = true ∧
    (∀ x ∈ Lg71, dfsG (leafB7 71 Rl71 Dl71) T71 M71 W71 5 x.1 x.2.1 x.2.2 = true) :=
  ⟨repsOK71, tabT71, tabB2_71, tabB3_71, tabB6_71, tabW2_71_0, tabW3_71_0, tabW6_71_0, rep71_0, rep71_1, rep71_2, rep71_3, rep71_4, rep71_5, rep71_6, rep71_7, rep71_8, rep71_9, rep71_10, rep71_11, rep71_12, rep71_13, rep71_14, rep71_15, rep71_16, rep71_17, rep71_18, rep71_19, rep71_20, rep71_21, rep71_22, rep71_23, rep71_24, rep71_25, rep71_26, rep71_27, rep71_28, rep71_29, rep71_30, rep71_31, rep71_32, rep71_33, rep71_34, rep71_35, rep71_36, rep71_37, rep71_38, rep71_39, rep71_40, rep71_41, rep71_42, rep71_43, rep71_44, rep71_45, rep71_46, rep71_47, rep71_48, rep71_49, rep71_50, rep71_51, rep71_52, rep71_53, rep71_54, rep71_55, rep71_56, rep71_57, rep71_58, rep71_59, rep71_60, rep71_61, rep71_62, rep71_63, rep71_64, rep71_65, rep71_66, rep71_67, rep71_68, rep71_69, rep71_70, rep71_71, rep71_72, rep71_73, rep71_74, rep71_75, rep71_76, rep71_77, rep71_78, rep71_79, rep71_80, rep71_81, rep71_82, rep71_83, rep71_84, rep71_85, rep71_86, rep71_87, rep71_88, top71, hL71⟩
end K7B
#print axioms K7B.cert71
