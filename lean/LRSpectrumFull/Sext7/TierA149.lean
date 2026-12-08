import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P149.Clean
import LRSpectrumFull.Sext6.K7B.P149.Tab2_0
import LRSpectrumFull.Sext6.K7B.P149.Tab3_0
import LRSpectrumFull.Sext6.K7B.P149.Tab6_0
import LRSpectrumFull.Sext6.K7B.P149.Tab6_1
import LRSpectrumFull.Sext6.K7B.P149.Tab6_2
import LRSpectrumFull.Sext6.K7B.P149.Tab6_3
import LRSpectrumFull.Sext6.K7B.P149.Tab6_4
import LRSpectrumFull.Sext6.K7B.P149.Tab6_5
import LRSpectrumFull.Sext6.K7B.P149.Tab6_6
import LRSpectrumFull.Sext6.K7B.P149.Tab6_7
import LRSpectrumFull.Sext6.K7B.P149.Tab6_8
import LRSpectrumFull.Sext6.K7B.P149.Tab6_9
import LRSpectrumFull.Sext6.K7B.P149.Tab6_10
import LRSpectrumFull.Sext6.K7B.P149.Tab6_11
import LRSpectrumFull.Sext6.K7B.P149.Tab6_12
import LRSpectrumFull.Sext6.K7B.P149.Tab6_13
import LRSpectrumFull.Sext6.K7B.P149.Tab6_14
import LRSpectrumFull.Sext6.K7B.P149.Tab6_15
import LRSpectrumFull.Sext6.K7B.P149.Tab6_16
import LRSpectrumFull.Sext6.K7B.P149.Tab6_17
import LRSpectrumFull.Sext6.K7B.P149.Tab6_18
import LRSpectrumFull.Sext6.K7B.P149.R0
import LRSpectrumFull.Sext6.K7B.P149.R1
import LRSpectrumFull.Sext6.K7B.P149.R2
/-
# Sext7.TierA149: `TierA7 149`, from the kernel-checked generated modules of `K7B/P149`

`tierA7_149 : TierA7 149` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_149`, `K7B.repsOK149`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 1 for q = 3, 19 for q = 6, split by x-range),
* the 37 per-rep mixed checks `rep149_0 .. rep149_36`.
The whole-table bounds `tabB*_149` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_149 : wtOKs 149 2 WT2_149 0 ((149 - 1) / 2 + 1) = true := by
  have h : (149 - 1) / 2 + 1 = 75 := by norm_num
  rw [h]; exact tabW2_149_0

theorem tab3_149 : wtOKs 149 3 WT3_149 0 ((149 - 1) / 2 + 1) = true := by
  have h : (149 - 1) / 2 + 1 = 75 := by norm_num
  rw [h]; exact tabW3_149_0

theorem tab6_149 : wtOKs 149 6 WT6_149 0 ((149 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 149 6 WT6_149 0 4 8 tabW6_149_0 tabW6_149_4 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 149 6 WT6_149 0 8 12 a1 tabW6_149_8 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 149 6 WT6_149 0 12 16 a2 tabW6_149_12 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 149 6 WT6_149 0 16 20 a3 tabW6_149_16 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 149 6 WT6_149 0 20 24 a4 tabW6_149_20 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 149 6 WT6_149 0 24 28 a5 tabW6_149_24 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 149 6 WT6_149 0 28 32 a6 tabW6_149_28 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 149 6 WT6_149 0 32 36 a7 tabW6_149_32 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 149 6 WT6_149 0 36 40 a8 tabW6_149_36 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 149 6 WT6_149 0 40 44 a9 tabW6_149_40 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 149 6 WT6_149 0 44 48 a10 tabW6_149_44 (by norm_num) (by norm_num)
  have a12 := wtOKs_append 149 6 WT6_149 0 48 52 a11 tabW6_149_48 (by norm_num) (by norm_num)
  have a13 := wtOKs_append 149 6 WT6_149 0 52 56 a12 tabW6_149_52 (by norm_num) (by norm_num)
  have a14 := wtOKs_append 149 6 WT6_149 0 56 60 a13 tabW6_149_56 (by norm_num) (by norm_num)
  have a15 := wtOKs_append 149 6 WT6_149 0 60 64 a14 tabW6_149_60 (by norm_num) (by norm_num)
  have a16 := wtOKs_append 149 6 WT6_149 0 64 68 a15 tabW6_149_64 (by norm_num) (by norm_num)
  have a17 := wtOKs_append 149 6 WT6_149 0 68 72 a16 tabW6_149_68 (by norm_num) (by norm_num)
  have a18 := wtOKs_append 149 6 WT6_149 0 72 75 a17 tabW6_149_72 (by norm_num) (by norm_num)
  have h : (149 - 1) / 2 + 1 = 75 := by norm_num
  rw [h]; exact a18

theorem mix149 : ∀ j < Rl149.length, repOKA shapesN 149 WT2_149 WT3_149 WT6_149 (Rl149.getD j []) = true := by
  intro j hj
  have hl : Rl149.length = 37 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep149_0
  · exact rep149_1
  · exact rep149_2
  · exact rep149_3
  · exact rep149_4
  · exact rep149_5
  · exact rep149_6
  · exact rep149_7
  · exact rep149_8
  · exact rep149_9
  · exact rep149_10
  · exact rep149_11
  · exact rep149_12
  · exact rep149_13
  · exact rep149_14
  · exact rep149_15
  · exact rep149_16
  · exact rep149_17
  · exact rep149_18
  · exact rep149_19
  · exact rep149_20
  · exact rep149_21
  · exact rep149_22
  · exact rep149_23
  · exact rep149_24
  · exact rep149_25
  · exact rep149_26
  · exact rep149_27
  · exact rep149_28
  · exact rep149_29
  · exact rep149_30
  · exact rep149_31
  · exact rep149_32
  · exact rep149_33
  · exact rep149_34
  · exact rep149_35
  · exact rep149_36

theorem tierA7_149 : TierA7 149 :=
  tierA7_of_clean 149 (by norm_num) (by norm_num) Rl149 repsOK149 cleanPrime7_149 WT2_149 WT3_149 WT6_149
    tab2_149 tab3_149 tab6_149 mix149

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_149
