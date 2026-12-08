import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P127.Clean
import LRSpectrumFull.Sext6.K7B.P127.Tab
import LRSpectrumFull.Sext6.K7B.P127.Tab6_0
import LRSpectrumFull.Sext6.K7B.P127.Tab6_1
import LRSpectrumFull.Sext6.K7B.P127.Tab6_2
import LRSpectrumFull.Sext6.K7B.P127.Tab6_3
import LRSpectrumFull.Sext6.K7B.P127.R0
import LRSpectrumFull.Sext6.K7B.P127.R1
import LRSpectrumFull.Sext6.K7B.P127.R2

namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_127 : wtOKs 127 2 WT2_127 0 ((127 - 1) / 2 + 1) = true := by
  have h : (127 - 1) / 2 + 1 = n127 + 1 := by decide
  rw [h]; exact tabW2_127

theorem tab3_127 : wtOKs 127 3 WT3_127 0 ((127 - 1) / 2 + 1) = true := by
  have h : (127 - 1) / 2 + 1 = n127 + 1 := by decide
  rw [h]; exact tabW3_127

theorem tab6_127 : wtOKs 127 6 WT6_127 0 ((127 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 127 6 WT6_127 0 16 32 tabW6_127_0 tabW6_127_16 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 127 6 WT6_127 0 32 48 a1 tabW6_127_32 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 127 6 WT6_127 0 48 64 a2 tabW6_127_48 (by norm_num) (by norm_num)
  have h : (127 - 1) / 2 + 1 = 64 := by norm_num
  rw [h]; exact a3

theorem mix127 : ∀ j < Rl127.length, repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD j []) = true := by
  intro j hj
  have hl : Rl127.length = 42 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep127_0
  · exact rep127_1
  · exact rep127_2
  · exact rep127_3
  · exact rep127_4
  · exact rep127_5
  · exact rep127_6
  · exact rep127_7
  · exact rep127_8
  · exact rep127_9
  · exact rep127_10
  · exact rep127_11
  · exact rep127_12
  · exact rep127_13
  · exact rep127_14
  · exact rep127_15
  · exact rep127_16
  · exact rep127_17
  · exact rep127_18
  · exact rep127_19
  · exact rep127_20
  · exact rep127_21
  · exact rep127_22
  · exact rep127_23
  · exact rep127_24
  · exact rep127_25
  · exact rep127_26
  · exact rep127_27
  · exact rep127_28
  · exact rep127_29
  · exact rep127_30
  · exact rep127_31
  · exact rep127_32
  · exact rep127_33
  · exact rep127_34
  · exact rep127_35
  · exact rep127_36
  · exact rep127_37
  · exact rep127_38
  · exact rep127_39
  · exact rep127_40
  · exact rep127_41

theorem tierA7_127 : TierA7 127 :=
  tierA7_of_clean 127 (by norm_num) (by norm_num) Rl127 repsOK127 cleanPrime7_127 WT2_127 WT3_127 WT6_127
    tab2_127 tab3_127 tab6_127 mix127

end Sext7
end LRSpectrumFull
