import LRSpectrumFull.Sext6.K7B.P103.Tab
import LRSpectrumFull.Sext6.K7B.P103.TabB
import LRSpectrumFull.Sext6.K7B.P103.RepsOK
import LRSpectrumFull.Sext6.K7B.P103.Tab2_0
import LRSpectrumFull.Sext6.K7B.P103.Tab3_0
import LRSpectrumFull.Sext6.K7B.P103.Tab6_0
import LRSpectrumFull.Sext6.K7B.P103.Tab6_1
import LRSpectrumFull.Sext6.K7B.P103.Tab6_2
import LRSpectrumFull.Sext6.K7B.P103.Tab6_3
import LRSpectrumFull.Sext6.K7B.P103.R0
import LRSpectrumFull.Sext6.K7B.P103.R1
import LRSpectrumFull.Sext6.K7B.P103.R2
import LRSpectrumFull.Sext6.K7B.P103.G0
namespace K7B
open KC
set_option maxRecDepth 200000
theorem hL103 : ∀ x ∈ Lg103, dfsG (leafB7 103 Rl103 Dl103) T103 M103 W103 5 x.1 x.2.1 x.2.2 = true := by
  intro x hx
  simp only [Lg103, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g103_0
  · exact g103_1
  · exact g103_2
  · exact g103_3
  · exact g103_4
  · exact g103_5
  · exact g103_6
  · exact g103_7
  · exact g103_8
  · exact g103_9
  · exact g103_10
  · exact g103_11
theorem top103 : topG (leafB7 103 Rl103 Dl103) T103 M103 W103 5 (memB Lg103) 1 (unc0 T103 M103 W103) 2 2 = true := by decide +kernel
/-- everything the certificate asserts at p = 103 (no soundness claim here: this is the checked data) -/
theorem cert103 : repsOK 103 n103 Rl103 = true ∧ tabOK8 103 n103 T103 M103 W103 = true ∧
    wtBound 103 n103 2 WT2_103 = true ∧ wtBound 103 n103 3 WT3_103 = true ∧ wtBound 103 n103 6 WT6_103 = true ∧
    wtOKs 103 2 WT2_103 0 52 = true ∧ wtOKs 103 3 WT3_103 0 52 = true ∧
    wtOKs 103 6 WT6_103 0 14 = true ∧ wtOKs 103 6 WT6_103 14 28 = true ∧ wtOKs 103 6 WT6_103 28 42 = true ∧ wtOKs 103 6 WT6_103 42 52 = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 0 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 1 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 2 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 3 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 4 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 5 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 6 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 7 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 8 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 9 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 10 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 11 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 12 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 13 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 14 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 15 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 16 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 17 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 18 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 19 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 20 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 21 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 22 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 23 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 24 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 25 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 26 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 27 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 28 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 29 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 30 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 31 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 32 []) = true ∧
    repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD 33 []) = true ∧
    topG (leafB7 103 Rl103 Dl103) T103 M103 W103 5 (memB Lg103) 1 (unc0 T103 M103 W103) 2 2 = true ∧
    (∀ x ∈ Lg103, dfsG (leafB7 103 Rl103 Dl103) T103 M103 W103 5 x.1 x.2.1 x.2.2 = true) :=
  ⟨repsOK103, tabT103, tabB2_103, tabB3_103, tabB6_103, tabW2_103_0, tabW3_103_0, tabW6_103_0, tabW6_103_14, tabW6_103_28, tabW6_103_42, rep103_0, rep103_1, rep103_2, rep103_3, rep103_4, rep103_5, rep103_6, rep103_7, rep103_8, rep103_9, rep103_10, rep103_11, rep103_12, rep103_13, rep103_14, rep103_15, rep103_16, rep103_17, rep103_18, rep103_19, rep103_20, rep103_21, rep103_22, rep103_23, rep103_24, rep103_25, rep103_26, rep103_27, rep103_28, rep103_29, rep103_30, rep103_31, rep103_32, rep103_33, top103, hL103⟩
end K7B
#print axioms K7B.cert103
