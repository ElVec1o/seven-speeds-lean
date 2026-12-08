import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P151.Clean
import LRSpectrumFull.Sext6.K7B.P151.Tab2_0
import LRSpectrumFull.Sext6.K7B.P151.Tab3_0
import LRSpectrumFull.Sext6.K7B.P151.Tab6_0
import LRSpectrumFull.Sext6.K7B.P151.Tab6_1
import LRSpectrumFull.Sext6.K7B.P151.Tab6_2
import LRSpectrumFull.Sext6.K7B.P151.Tab6_3
import LRSpectrumFull.Sext6.K7B.P151.Tab6_4
import LRSpectrumFull.Sext6.K7B.P151.Tab6_5
import LRSpectrumFull.Sext6.K7B.P151.Tab6_6
import LRSpectrumFull.Sext6.K7B.P151.Tab6_7
import LRSpectrumFull.Sext6.K7B.P151.Tab6_8
import LRSpectrumFull.Sext6.K7B.P151.Tab6_9
import LRSpectrumFull.Sext6.K7B.P151.Tab6_10
import LRSpectrumFull.Sext6.K7B.P151.Tab6_11
import LRSpectrumFull.Sext6.K7B.P151.Tab6_12
import LRSpectrumFull.Sext6.K7B.P151.Tab6_13
import LRSpectrumFull.Sext6.K7B.P151.Tab6_14
import LRSpectrumFull.Sext6.K7B.P151.Tab6_15
import LRSpectrumFull.Sext6.K7B.P151.Tab6_16
import LRSpectrumFull.Sext6.K7B.P151.Tab6_17
import LRSpectrumFull.Sext6.K7B.P151.Tab6_18
import LRSpectrumFull.Sext6.K7B.P151.R0
import LRSpectrumFull.Sext6.K7B.P151.R1
import LRSpectrumFull.Sext6.K7B.P151.R2
/-
# Sext7.TierA151: `TierA7 151`, from the kernel-checked generated modules of `K7B/P151`

`tierA7_151 : TierA7 151` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_151`, `K7B.repsOK151`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 1 for q = 3, 19 for q = 6, split by x-range),
* the 38 per-rep mixed checks `rep151_0 .. rep151_37`.
The whole-table bounds `tabB*_151` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_151 : wtOKs 151 2 WT2_151 0 ((151 - 1) / 2 + 1) = true := by
  have h : (151 - 1) / 2 + 1 = 76 := by norm_num
  rw [h]; exact tabW2_151_0

theorem tab3_151 : wtOKs 151 3 WT3_151 0 ((151 - 1) / 2 + 1) = true := by
  have h : (151 - 1) / 2 + 1 = 76 := by norm_num
  rw [h]; exact tabW3_151_0

theorem tab6_151 : wtOKs 151 6 WT6_151 0 ((151 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 151 6 WT6_151 0 4 8 tabW6_151_0 tabW6_151_4 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 151 6 WT6_151 0 8 12 a1 tabW6_151_8 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 151 6 WT6_151 0 12 16 a2 tabW6_151_12 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 151 6 WT6_151 0 16 20 a3 tabW6_151_16 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 151 6 WT6_151 0 20 24 a4 tabW6_151_20 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 151 6 WT6_151 0 24 28 a5 tabW6_151_24 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 151 6 WT6_151 0 28 32 a6 tabW6_151_28 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 151 6 WT6_151 0 32 36 a7 tabW6_151_32 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 151 6 WT6_151 0 36 40 a8 tabW6_151_36 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 151 6 WT6_151 0 40 44 a9 tabW6_151_40 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 151 6 WT6_151 0 44 48 a10 tabW6_151_44 (by norm_num) (by norm_num)
  have a12 := wtOKs_append 151 6 WT6_151 0 48 52 a11 tabW6_151_48 (by norm_num) (by norm_num)
  have a13 := wtOKs_append 151 6 WT6_151 0 52 56 a12 tabW6_151_52 (by norm_num) (by norm_num)
  have a14 := wtOKs_append 151 6 WT6_151 0 56 60 a13 tabW6_151_56 (by norm_num) (by norm_num)
  have a15 := wtOKs_append 151 6 WT6_151 0 60 64 a14 tabW6_151_60 (by norm_num) (by norm_num)
  have a16 := wtOKs_append 151 6 WT6_151 0 64 68 a15 tabW6_151_64 (by norm_num) (by norm_num)
  have a17 := wtOKs_append 151 6 WT6_151 0 68 72 a16 tabW6_151_68 (by norm_num) (by norm_num)
  have a18 := wtOKs_append 151 6 WT6_151 0 72 76 a17 tabW6_151_72 (by norm_num) (by norm_num)
  have h : (151 - 1) / 2 + 1 = 76 := by norm_num
  rw [h]; exact a18

theorem mix151 : ∀ j < Rl151.length, repOKA shapesN 151 WT2_151 WT3_151 WT6_151 (Rl151.getD j []) = true := by
  intro j hj
  have hl : Rl151.length = 38 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep151_0
  · exact rep151_1
  · exact rep151_2
  · exact rep151_3
  · exact rep151_4
  · exact rep151_5
  · exact rep151_6
  · exact rep151_7
  · exact rep151_8
  · exact rep151_9
  · exact rep151_10
  · exact rep151_11
  · exact rep151_12
  · exact rep151_13
  · exact rep151_14
  · exact rep151_15
  · exact rep151_16
  · exact rep151_17
  · exact rep151_18
  · exact rep151_19
  · exact rep151_20
  · exact rep151_21
  · exact rep151_22
  · exact rep151_23
  · exact rep151_24
  · exact rep151_25
  · exact rep151_26
  · exact rep151_27
  · exact rep151_28
  · exact rep151_29
  · exact rep151_30
  · exact rep151_31
  · exact rep151_32
  · exact rep151_33
  · exact rep151_34
  · exact rep151_35
  · exact rep151_36
  · exact rep151_37

theorem tierA7_151 : TierA7 151 :=
  tierA7_of_clean 151 (by norm_num) (by norm_num) Rl151 repsOK151 cleanPrime7_151 WT2_151 WT3_151 WT6_151
    tab2_151 tab3_151 tab6_151 mix151

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_151
