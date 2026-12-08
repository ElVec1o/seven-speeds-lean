import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P103.Clean
import LRSpectrumFull.Sext6.K7B.P103.Tab2_0
import LRSpectrumFull.Sext6.K7B.P103.Tab3_0
import LRSpectrumFull.Sext6.K7B.P103.Tab6_0
import LRSpectrumFull.Sext6.K7B.P103.Tab6_1
import LRSpectrumFull.Sext6.K7B.P103.Tab6_2
import LRSpectrumFull.Sext6.K7B.P103.Tab6_3
import LRSpectrumFull.Sext6.K7B.P103.R0
import LRSpectrumFull.Sext6.K7B.P103.R1
import LRSpectrumFull.Sext6.K7B.P103.R2
/-
# Sext7.TierA103: `TierA7 103`, from the kernel-checked generated modules of `K7B/P103`

`tierA7_103 : TierA7 103` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_103`, `K7B.repsOK103`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 1 for q = 3, 4 for q = 6, split by x-range),
* the 34 per-rep mixed checks `rep103_0 .. rep103_33`.
The whole-table bounds `tabB*_103` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_103 : wtOKs 103 2 WT2_103 0 ((103 - 1) / 2 + 1) = true := by
  have h : (103 - 1) / 2 + 1 = 52 := by norm_num
  rw [h]; exact tabW2_103_0

theorem tab3_103 : wtOKs 103 3 WT3_103 0 ((103 - 1) / 2 + 1) = true := by
  have h : (103 - 1) / 2 + 1 = 52 := by norm_num
  rw [h]; exact tabW3_103_0

theorem tab6_103 : wtOKs 103 6 WT6_103 0 ((103 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 103 6 WT6_103 0 14 28 tabW6_103_0 tabW6_103_14 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 103 6 WT6_103 0 28 42 a1 tabW6_103_28 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 103 6 WT6_103 0 42 52 a2 tabW6_103_42 (by norm_num) (by norm_num)
  have h : (103 - 1) / 2 + 1 = 52 := by norm_num
  rw [h]; exact a3

theorem mix103 : ∀ j < Rl103.length, repOKA shapesN 103 WT2_103 WT3_103 WT6_103 (Rl103.getD j []) = true := by
  intro j hj
  have hl : Rl103.length = 34 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep103_0
  · exact rep103_1
  · exact rep103_2
  · exact rep103_3
  · exact rep103_4
  · exact rep103_5
  · exact rep103_6
  · exact rep103_7
  · exact rep103_8
  · exact rep103_9
  · exact rep103_10
  · exact rep103_11
  · exact rep103_12
  · exact rep103_13
  · exact rep103_14
  · exact rep103_15
  · exact rep103_16
  · exact rep103_17
  · exact rep103_18
  · exact rep103_19
  · exact rep103_20
  · exact rep103_21
  · exact rep103_22
  · exact rep103_23
  · exact rep103_24
  · exact rep103_25
  · exact rep103_26
  · exact rep103_27
  · exact rep103_28
  · exact rep103_29
  · exact rep103_30
  · exact rep103_31
  · exact rep103_32
  · exact rep103_33

theorem tierA7_103 : TierA7 103 :=
  tierA7_of_clean 103 (by norm_num) (by norm_num) Rl103 repsOK103 cleanPrime7_103 WT2_103 WT3_103 WT6_103
    tab2_103 tab3_103 tab6_103 mix103

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_103
