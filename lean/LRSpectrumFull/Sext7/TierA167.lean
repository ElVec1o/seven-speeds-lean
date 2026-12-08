import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P167.Clean
import LRSpectrumFull.Sext6.K7B.P167.Tab2_0
import LRSpectrumFull.Sext6.K7B.P167.Tab3_0
import LRSpectrumFull.Sext6.K7B.P167.Tab3_1
import LRSpectrumFull.Sext6.K7B.P167.Tab6_0
import LRSpectrumFull.Sext6.K7B.P167.Tab6_1
import LRSpectrumFull.Sext6.K7B.P167.Tab6_2
import LRSpectrumFull.Sext6.K7B.P167.Tab6_3
import LRSpectrumFull.Sext6.K7B.P167.Tab6_4
import LRSpectrumFull.Sext6.K7B.P167.Tab6_5
import LRSpectrumFull.Sext6.K7B.P167.Tab6_6
import LRSpectrumFull.Sext6.K7B.P167.Tab6_7
import LRSpectrumFull.Sext6.K7B.P167.Tab6_8
import LRSpectrumFull.Sext6.K7B.P167.Tab6_9
import LRSpectrumFull.Sext6.K7B.P167.Tab6_10
import LRSpectrumFull.Sext6.K7B.P167.Tab6_11
import LRSpectrumFull.Sext6.K7B.P167.Tab6_12
import LRSpectrumFull.Sext6.K7B.P167.Tab6_13
import LRSpectrumFull.Sext6.K7B.P167.Tab6_14
import LRSpectrumFull.Sext6.K7B.P167.Tab6_15
import LRSpectrumFull.Sext6.K7B.P167.Tab6_16
import LRSpectrumFull.Sext6.K7B.P167.Tab6_17
import LRSpectrumFull.Sext6.K7B.P167.Tab6_18
import LRSpectrumFull.Sext6.K7B.P167.Tab6_19
import LRSpectrumFull.Sext6.K7B.P167.Tab6_20
import LRSpectrumFull.Sext6.K7B.P167.Tab6_21
import LRSpectrumFull.Sext6.K7B.P167.Tab6_22
import LRSpectrumFull.Sext6.K7B.P167.Tab6_23
import LRSpectrumFull.Sext6.K7B.P167.Tab6_24
import LRSpectrumFull.Sext6.K7B.P167.Tab6_25
import LRSpectrumFull.Sext6.K7B.P167.Tab6_26
import LRSpectrumFull.Sext6.K7B.P167.Tab6_27
import LRSpectrumFull.Sext6.K7B.P167.R0
/-
# Sext7.TierA167: `TierA7 167`, from the kernel-checked generated modules of `K7B/P167`

`tierA7_167 : TierA7 167` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_167`, `K7B.repsOK167`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 2 for q = 3, 28 for q = 6, split by x-range),
* the 6 per-rep mixed checks `rep167_0 .. rep167_5`.
The whole-table bounds `tabB*_167` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_167 : wtOKs 167 2 WT2_167 0 ((167 - 1) / 2 + 1) = true := by
  have h : (167 - 1) / 2 + 1 = 84 := by norm_num
  rw [h]; exact tabW2_167_0

theorem tab3_167 : wtOKs 167 3 WT3_167 0 ((167 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 167 3 WT3_167 0 56 84 tabW3_167_0 tabW3_167_56 (by norm_num) (by norm_num)
  have h : (167 - 1) / 2 + 1 = 84 := by norm_num
  rw [h]; exact a1

theorem tab6_167 : wtOKs 167 6 WT6_167 0 ((167 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 167 6 WT6_167 0 3 6 tabW6_167_0 tabW6_167_3 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 167 6 WT6_167 0 6 9 a1 tabW6_167_6 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 167 6 WT6_167 0 9 12 a2 tabW6_167_9 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 167 6 WT6_167 0 12 15 a3 tabW6_167_12 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 167 6 WT6_167 0 15 18 a4 tabW6_167_15 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 167 6 WT6_167 0 18 21 a5 tabW6_167_18 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 167 6 WT6_167 0 21 24 a6 tabW6_167_21 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 167 6 WT6_167 0 24 27 a7 tabW6_167_24 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 167 6 WT6_167 0 27 30 a8 tabW6_167_27 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 167 6 WT6_167 0 30 33 a9 tabW6_167_30 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 167 6 WT6_167 0 33 36 a10 tabW6_167_33 (by norm_num) (by norm_num)
  have a12 := wtOKs_append 167 6 WT6_167 0 36 39 a11 tabW6_167_36 (by norm_num) (by norm_num)
  have a13 := wtOKs_append 167 6 WT6_167 0 39 42 a12 tabW6_167_39 (by norm_num) (by norm_num)
  have a14 := wtOKs_append 167 6 WT6_167 0 42 45 a13 tabW6_167_42 (by norm_num) (by norm_num)
  have a15 := wtOKs_append 167 6 WT6_167 0 45 48 a14 tabW6_167_45 (by norm_num) (by norm_num)
  have a16 := wtOKs_append 167 6 WT6_167 0 48 51 a15 tabW6_167_48 (by norm_num) (by norm_num)
  have a17 := wtOKs_append 167 6 WT6_167 0 51 54 a16 tabW6_167_51 (by norm_num) (by norm_num)
  have a18 := wtOKs_append 167 6 WT6_167 0 54 57 a17 tabW6_167_54 (by norm_num) (by norm_num)
  have a19 := wtOKs_append 167 6 WT6_167 0 57 60 a18 tabW6_167_57 (by norm_num) (by norm_num)
  have a20 := wtOKs_append 167 6 WT6_167 0 60 63 a19 tabW6_167_60 (by norm_num) (by norm_num)
  have a21 := wtOKs_append 167 6 WT6_167 0 63 66 a20 tabW6_167_63 (by norm_num) (by norm_num)
  have a22 := wtOKs_append 167 6 WT6_167 0 66 69 a21 tabW6_167_66 (by norm_num) (by norm_num)
  have a23 := wtOKs_append 167 6 WT6_167 0 69 72 a22 tabW6_167_69 (by norm_num) (by norm_num)
  have a24 := wtOKs_append 167 6 WT6_167 0 72 75 a23 tabW6_167_72 (by norm_num) (by norm_num)
  have a25 := wtOKs_append 167 6 WT6_167 0 75 78 a24 tabW6_167_75 (by norm_num) (by norm_num)
  have a26 := wtOKs_append 167 6 WT6_167 0 78 81 a25 tabW6_167_78 (by norm_num) (by norm_num)
  have a27 := wtOKs_append 167 6 WT6_167 0 81 84 a26 tabW6_167_81 (by norm_num) (by norm_num)
  have h : (167 - 1) / 2 + 1 = 84 := by norm_num
  rw [h]; exact a27

theorem mix167 : ∀ j < Rl167.length, repOKA shapesN 167 WT2_167 WT3_167 WT6_167 (Rl167.getD j []) = true := by
  intro j hj
  have hl : Rl167.length = 6 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep167_0
  · exact rep167_1
  · exact rep167_2
  · exact rep167_3
  · exact rep167_4
  · exact rep167_5

theorem tierA7_167 : TierA7 167 :=
  tierA7_of_clean 167 (by norm_num) (by norm_num) Rl167 repsOK167 cleanPrime7_167 WT2_167 WT3_167 WT6_167
    tab2_167 tab3_167 tab6_167 mix167

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_167
