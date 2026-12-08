import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P139.Clean
import LRSpectrumFull.Sext6.K7B.P139.Tab2_0
import LRSpectrumFull.Sext6.K7B.P139.Tab3_0
import LRSpectrumFull.Sext6.K7B.P139.Tab6_0
import LRSpectrumFull.Sext6.K7B.P139.Tab6_1
import LRSpectrumFull.Sext6.K7B.P139.Tab6_2
import LRSpectrumFull.Sext6.K7B.P139.Tab6_3
import LRSpectrumFull.Sext6.K7B.P139.Tab6_4
import LRSpectrumFull.Sext6.K7B.P139.Tab6_5
import LRSpectrumFull.Sext6.K7B.P139.Tab6_6
import LRSpectrumFull.Sext6.K7B.P139.Tab6_7
import LRSpectrumFull.Sext6.K7B.P139.Tab6_8
import LRSpectrumFull.Sext6.K7B.P139.Tab6_9
import LRSpectrumFull.Sext6.K7B.P139.Tab6_10
import LRSpectrumFull.Sext6.K7B.P139.Tab6_11
import LRSpectrumFull.Sext6.K7B.P139.R0
import LRSpectrumFull.Sext6.K7B.P139.R1
import LRSpectrumFull.Sext6.K7B.P139.R2
import LRSpectrumFull.Sext6.K7B.P139.R3
/-
# Sext7.TierA139: `TierA7 139`, from the kernel-checked generated modules of `K7B/P139`

`tierA7_139 : TierA7 139` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_139`, `K7B.repsOK139`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 1 for q = 3, 12 for q = 6, split by x-range),
* the 52 per-rep mixed checks `rep139_0 .. rep139_51`.
The whole-table bounds `tabB*_139` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_139 : wtOKs 139 2 WT2_139 0 ((139 - 1) / 2 + 1) = true := by
  have h : (139 - 1) / 2 + 1 = 70 := by norm_num
  rw [h]; exact tabW2_139_0

theorem tab3_139 : wtOKs 139 3 WT3_139 0 ((139 - 1) / 2 + 1) = true := by
  have h : (139 - 1) / 2 + 1 = 70 := by norm_num
  rw [h]; exact tabW3_139_0

theorem tab6_139 : wtOKs 139 6 WT6_139 0 ((139 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 139 6 WT6_139 0 6 12 tabW6_139_0 tabW6_139_6 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 139 6 WT6_139 0 12 18 a1 tabW6_139_12 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 139 6 WT6_139 0 18 24 a2 tabW6_139_18 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 139 6 WT6_139 0 24 30 a3 tabW6_139_24 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 139 6 WT6_139 0 30 36 a4 tabW6_139_30 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 139 6 WT6_139 0 36 42 a5 tabW6_139_36 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 139 6 WT6_139 0 42 48 a6 tabW6_139_42 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 139 6 WT6_139 0 48 54 a7 tabW6_139_48 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 139 6 WT6_139 0 54 60 a8 tabW6_139_54 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 139 6 WT6_139 0 60 66 a9 tabW6_139_60 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 139 6 WT6_139 0 66 70 a10 tabW6_139_66 (by norm_num) (by norm_num)
  have h : (139 - 1) / 2 + 1 = 70 := by norm_num
  rw [h]; exact a11

theorem mix139 : ∀ j < Rl139.length, repOKA shapesN 139 WT2_139 WT3_139 WT6_139 (Rl139.getD j []) = true := by
  intro j hj
  have hl : Rl139.length = 52 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep139_0
  · exact rep139_1
  · exact rep139_2
  · exact rep139_3
  · exact rep139_4
  · exact rep139_5
  · exact rep139_6
  · exact rep139_7
  · exact rep139_8
  · exact rep139_9
  · exact rep139_10
  · exact rep139_11
  · exact rep139_12
  · exact rep139_13
  · exact rep139_14
  · exact rep139_15
  · exact rep139_16
  · exact rep139_17
  · exact rep139_18
  · exact rep139_19
  · exact rep139_20
  · exact rep139_21
  · exact rep139_22
  · exact rep139_23
  · exact rep139_24
  · exact rep139_25
  · exact rep139_26
  · exact rep139_27
  · exact rep139_28
  · exact rep139_29
  · exact rep139_30
  · exact rep139_31
  · exact rep139_32
  · exact rep139_33
  · exact rep139_34
  · exact rep139_35
  · exact rep139_36
  · exact rep139_37
  · exact rep139_38
  · exact rep139_39
  · exact rep139_40
  · exact rep139_41
  · exact rep139_42
  · exact rep139_43
  · exact rep139_44
  · exact rep139_45
  · exact rep139_46
  · exact rep139_47
  · exact rep139_48
  · exact rep139_49
  · exact rep139_50
  · exact rep139_51

theorem tierA7_139 : TierA7 139 :=
  tierA7_of_clean 139 (by norm_num) (by norm_num) Rl139 repsOK139 cleanPrime7_139 WT2_139 WT3_139 WT6_139
    tab2_139 tab3_139 tab6_139 mix139

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_139
