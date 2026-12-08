import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P181.Clean
import LRSpectrumFull.Sext6.K7B.P181.Tab2_0
import LRSpectrumFull.Sext6.K7B.P181.Tab3_0
import LRSpectrumFull.Sext6.K7B.P181.Tab3_1
import LRSpectrumFull.Sext6.K7B.P181.Tab3_2
import LRSpectrumFull.Sext6.K7B.P181.Tab6_0
import LRSpectrumFull.Sext6.K7B.P181.Tab6_1
import LRSpectrumFull.Sext6.K7B.P181.Tab6_2
import LRSpectrumFull.Sext6.K7B.P181.Tab6_3
import LRSpectrumFull.Sext6.K7B.P181.Tab6_4
import LRSpectrumFull.Sext6.K7B.P181.Tab6_5
import LRSpectrumFull.Sext6.K7B.P181.Tab6_6
import LRSpectrumFull.Sext6.K7B.P181.Tab6_7
import LRSpectrumFull.Sext6.K7B.P181.Tab6_8
import LRSpectrumFull.Sext6.K7B.P181.Tab6_9
import LRSpectrumFull.Sext6.K7B.P181.Tab6_10
import LRSpectrumFull.Sext6.K7B.P181.Tab6_11
import LRSpectrumFull.Sext6.K7B.P181.Tab6_12
import LRSpectrumFull.Sext6.K7B.P181.Tab6_13
import LRSpectrumFull.Sext6.K7B.P181.Tab6_14
import LRSpectrumFull.Sext6.K7B.P181.Tab6_15
import LRSpectrumFull.Sext6.K7B.P181.Tab6_16
import LRSpectrumFull.Sext6.K7B.P181.Tab6_17
import LRSpectrumFull.Sext6.K7B.P181.Tab6_18
import LRSpectrumFull.Sext6.K7B.P181.Tab6_19
import LRSpectrumFull.Sext6.K7B.P181.Tab6_20
import LRSpectrumFull.Sext6.K7B.P181.Tab6_21
import LRSpectrumFull.Sext6.K7B.P181.Tab6_22
import LRSpectrumFull.Sext6.K7B.P181.Tab6_23
import LRSpectrumFull.Sext6.K7B.P181.Tab6_24
import LRSpectrumFull.Sext6.K7B.P181.Tab6_25
import LRSpectrumFull.Sext6.K7B.P181.Tab6_26
import LRSpectrumFull.Sext6.K7B.P181.Tab6_27
import LRSpectrumFull.Sext6.K7B.P181.Tab6_28
import LRSpectrumFull.Sext6.K7B.P181.Tab6_29
import LRSpectrumFull.Sext6.K7B.P181.Tab6_30
import LRSpectrumFull.Sext6.K7B.P181.Tab6_31
import LRSpectrumFull.Sext6.K7B.P181.Tab6_32
import LRSpectrumFull.Sext6.K7B.P181.Tab6_33
import LRSpectrumFull.Sext6.K7B.P181.Tab6_34
import LRSpectrumFull.Sext6.K7B.P181.Tab6_35
import LRSpectrumFull.Sext6.K7B.P181.Tab6_36
import LRSpectrumFull.Sext6.K7B.P181.Tab6_37
import LRSpectrumFull.Sext6.K7B.P181.Tab6_38
import LRSpectrumFull.Sext6.K7B.P181.Tab6_39
import LRSpectrumFull.Sext6.K7B.P181.Tab6_40
import LRSpectrumFull.Sext6.K7B.P181.Tab6_41
import LRSpectrumFull.Sext6.K7B.P181.Tab6_42
import LRSpectrumFull.Sext6.K7B.P181.Tab6_43
import LRSpectrumFull.Sext6.K7B.P181.Tab6_44
import LRSpectrumFull.Sext6.K7B.P181.Tab6_45
import LRSpectrumFull.Sext6.K7B.P181.R0
import LRSpectrumFull.Sext6.K7B.P181.R1
import LRSpectrumFull.Sext6.K7B.P181.R2
/-
# Sext7.TierA181: `TierA7 181`, from the kernel-checked generated modules of `K7B/P181`

`tierA7_181 : TierA7 181` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_181`, `K7B.repsOK181`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 3 for q = 3, 46 for q = 6, split by x-range),
* the 37 per-rep mixed checks `rep181_0 .. rep181_36`.
The whole-table bounds `tabB*_181` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_181 : wtOKs 181 2 WT2_181 0 ((181 - 1) / 2 + 1) = true := by
  have h : (181 - 1) / 2 + 1 = 91 := by norm_num
  rw [h]; exact tabW2_181_0

theorem tab3_181 : wtOKs 181 3 WT3_181 0 ((181 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 181 3 WT3_181 0 44 88 tabW3_181_0 tabW3_181_44 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 181 3 WT3_181 0 88 91 a1 tabW3_181_88 (by norm_num) (by norm_num)
  have h : (181 - 1) / 2 + 1 = 91 := by norm_num
  rw [h]; exact a2

theorem tab6_181 : wtOKs 181 6 WT6_181 0 ((181 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 181 6 WT6_181 0 2 4 tabW6_181_0 tabW6_181_2 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 181 6 WT6_181 0 4 6 a1 tabW6_181_4 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 181 6 WT6_181 0 6 8 a2 tabW6_181_6 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 181 6 WT6_181 0 8 10 a3 tabW6_181_8 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 181 6 WT6_181 0 10 12 a4 tabW6_181_10 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 181 6 WT6_181 0 12 14 a5 tabW6_181_12 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 181 6 WT6_181 0 14 16 a6 tabW6_181_14 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 181 6 WT6_181 0 16 18 a7 tabW6_181_16 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 181 6 WT6_181 0 18 20 a8 tabW6_181_18 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 181 6 WT6_181 0 20 22 a9 tabW6_181_20 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 181 6 WT6_181 0 22 24 a10 tabW6_181_22 (by norm_num) (by norm_num)
  have a12 := wtOKs_append 181 6 WT6_181 0 24 26 a11 tabW6_181_24 (by norm_num) (by norm_num)
  have a13 := wtOKs_append 181 6 WT6_181 0 26 28 a12 tabW6_181_26 (by norm_num) (by norm_num)
  have a14 := wtOKs_append 181 6 WT6_181 0 28 30 a13 tabW6_181_28 (by norm_num) (by norm_num)
  have a15 := wtOKs_append 181 6 WT6_181 0 30 32 a14 tabW6_181_30 (by norm_num) (by norm_num)
  have a16 := wtOKs_append 181 6 WT6_181 0 32 34 a15 tabW6_181_32 (by norm_num) (by norm_num)
  have a17 := wtOKs_append 181 6 WT6_181 0 34 36 a16 tabW6_181_34 (by norm_num) (by norm_num)
  have a18 := wtOKs_append 181 6 WT6_181 0 36 38 a17 tabW6_181_36 (by norm_num) (by norm_num)
  have a19 := wtOKs_append 181 6 WT6_181 0 38 40 a18 tabW6_181_38 (by norm_num) (by norm_num)
  have a20 := wtOKs_append 181 6 WT6_181 0 40 42 a19 tabW6_181_40 (by norm_num) (by norm_num)
  have a21 := wtOKs_append 181 6 WT6_181 0 42 44 a20 tabW6_181_42 (by norm_num) (by norm_num)
  have a22 := wtOKs_append 181 6 WT6_181 0 44 46 a21 tabW6_181_44 (by norm_num) (by norm_num)
  have a23 := wtOKs_append 181 6 WT6_181 0 46 48 a22 tabW6_181_46 (by norm_num) (by norm_num)
  have a24 := wtOKs_append 181 6 WT6_181 0 48 50 a23 tabW6_181_48 (by norm_num) (by norm_num)
  have a25 := wtOKs_append 181 6 WT6_181 0 50 52 a24 tabW6_181_50 (by norm_num) (by norm_num)
  have a26 := wtOKs_append 181 6 WT6_181 0 52 54 a25 tabW6_181_52 (by norm_num) (by norm_num)
  have a27 := wtOKs_append 181 6 WT6_181 0 54 56 a26 tabW6_181_54 (by norm_num) (by norm_num)
  have a28 := wtOKs_append 181 6 WT6_181 0 56 58 a27 tabW6_181_56 (by norm_num) (by norm_num)
  have a29 := wtOKs_append 181 6 WT6_181 0 58 60 a28 tabW6_181_58 (by norm_num) (by norm_num)
  have a30 := wtOKs_append 181 6 WT6_181 0 60 62 a29 tabW6_181_60 (by norm_num) (by norm_num)
  have a31 := wtOKs_append 181 6 WT6_181 0 62 64 a30 tabW6_181_62 (by norm_num) (by norm_num)
  have a32 := wtOKs_append 181 6 WT6_181 0 64 66 a31 tabW6_181_64 (by norm_num) (by norm_num)
  have a33 := wtOKs_append 181 6 WT6_181 0 66 68 a32 tabW6_181_66 (by norm_num) (by norm_num)
  have a34 := wtOKs_append 181 6 WT6_181 0 68 70 a33 tabW6_181_68 (by norm_num) (by norm_num)
  have a35 := wtOKs_append 181 6 WT6_181 0 70 72 a34 tabW6_181_70 (by norm_num) (by norm_num)
  have a36 := wtOKs_append 181 6 WT6_181 0 72 74 a35 tabW6_181_72 (by norm_num) (by norm_num)
  have a37 := wtOKs_append 181 6 WT6_181 0 74 76 a36 tabW6_181_74 (by norm_num) (by norm_num)
  have a38 := wtOKs_append 181 6 WT6_181 0 76 78 a37 tabW6_181_76 (by norm_num) (by norm_num)
  have a39 := wtOKs_append 181 6 WT6_181 0 78 80 a38 tabW6_181_78 (by norm_num) (by norm_num)
  have a40 := wtOKs_append 181 6 WT6_181 0 80 82 a39 tabW6_181_80 (by norm_num) (by norm_num)
  have a41 := wtOKs_append 181 6 WT6_181 0 82 84 a40 tabW6_181_82 (by norm_num) (by norm_num)
  have a42 := wtOKs_append 181 6 WT6_181 0 84 86 a41 tabW6_181_84 (by norm_num) (by norm_num)
  have a43 := wtOKs_append 181 6 WT6_181 0 86 88 a42 tabW6_181_86 (by norm_num) (by norm_num)
  have a44 := wtOKs_append 181 6 WT6_181 0 88 90 a43 tabW6_181_88 (by norm_num) (by norm_num)
  have a45 := wtOKs_append 181 6 WT6_181 0 90 91 a44 tabW6_181_90 (by norm_num) (by norm_num)
  have h : (181 - 1) / 2 + 1 = 91 := by norm_num
  rw [h]; exact a45

theorem mix181 : ∀ j < Rl181.length, repOKA shapesN 181 WT2_181 WT3_181 WT6_181 (Rl181.getD j []) = true := by
  intro j hj
  have hl : Rl181.length = 37 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep181_0
  · exact rep181_1
  · exact rep181_2
  · exact rep181_3
  · exact rep181_4
  · exact rep181_5
  · exact rep181_6
  · exact rep181_7
  · exact rep181_8
  · exact rep181_9
  · exact rep181_10
  · exact rep181_11
  · exact rep181_12
  · exact rep181_13
  · exact rep181_14
  · exact rep181_15
  · exact rep181_16
  · exact rep181_17
  · exact rep181_18
  · exact rep181_19
  · exact rep181_20
  · exact rep181_21
  · exact rep181_22
  · exact rep181_23
  · exact rep181_24
  · exact rep181_25
  · exact rep181_26
  · exact rep181_27
  · exact rep181_28
  · exact rep181_29
  · exact rep181_30
  · exact rep181_31
  · exact rep181_32
  · exact rep181_33
  · exact rep181_34
  · exact rep181_35
  · exact rep181_36

theorem tierA7_181 : TierA7 181 :=
  tierA7_of_clean 181 (by norm_num) (by norm_num) Rl181 repsOK181 cleanPrime7_181 WT2_181 WT3_181 WT6_181
    tab2_181 tab3_181 tab6_181 mix181

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_181
