import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P179.Clean
import LRSpectrumFull.Sext6.K7B.P179.Tab2_0
import LRSpectrumFull.Sext6.K7B.P179.Tab3_0
import LRSpectrumFull.Sext6.K7B.P179.Tab3_1
import LRSpectrumFull.Sext6.K7B.P179.Tab6_0
import LRSpectrumFull.Sext6.K7B.P179.Tab6_1
import LRSpectrumFull.Sext6.K7B.P179.Tab6_2
import LRSpectrumFull.Sext6.K7B.P179.Tab6_3
import LRSpectrumFull.Sext6.K7B.P179.Tab6_4
import LRSpectrumFull.Sext6.K7B.P179.Tab6_5
import LRSpectrumFull.Sext6.K7B.P179.Tab6_6
import LRSpectrumFull.Sext6.K7B.P179.Tab6_7
import LRSpectrumFull.Sext6.K7B.P179.Tab6_8
import LRSpectrumFull.Sext6.K7B.P179.Tab6_9
import LRSpectrumFull.Sext6.K7B.P179.Tab6_10
import LRSpectrumFull.Sext6.K7B.P179.Tab6_11
import LRSpectrumFull.Sext6.K7B.P179.Tab6_12
import LRSpectrumFull.Sext6.K7B.P179.Tab6_13
import LRSpectrumFull.Sext6.K7B.P179.Tab6_14
import LRSpectrumFull.Sext6.K7B.P179.Tab6_15
import LRSpectrumFull.Sext6.K7B.P179.Tab6_16
import LRSpectrumFull.Sext6.K7B.P179.Tab6_17
import LRSpectrumFull.Sext6.K7B.P179.Tab6_18
import LRSpectrumFull.Sext6.K7B.P179.Tab6_19
import LRSpectrumFull.Sext6.K7B.P179.Tab6_20
import LRSpectrumFull.Sext6.K7B.P179.Tab6_21
import LRSpectrumFull.Sext6.K7B.P179.Tab6_22
import LRSpectrumFull.Sext6.K7B.P179.Tab6_23
import LRSpectrumFull.Sext6.K7B.P179.Tab6_24
import LRSpectrumFull.Sext6.K7B.P179.Tab6_25
import LRSpectrumFull.Sext6.K7B.P179.Tab6_26
import LRSpectrumFull.Sext6.K7B.P179.Tab6_27
import LRSpectrumFull.Sext6.K7B.P179.Tab6_28
import LRSpectrumFull.Sext6.K7B.P179.Tab6_29
import LRSpectrumFull.Sext6.K7B.P179.Tab6_30
import LRSpectrumFull.Sext6.K7B.P179.Tab6_31
import LRSpectrumFull.Sext6.K7B.P179.Tab6_32
import LRSpectrumFull.Sext6.K7B.P179.Tab6_33
import LRSpectrumFull.Sext6.K7B.P179.Tab6_34
import LRSpectrumFull.Sext6.K7B.P179.Tab6_35
import LRSpectrumFull.Sext6.K7B.P179.Tab6_36
import LRSpectrumFull.Sext6.K7B.P179.Tab6_37
import LRSpectrumFull.Sext6.K7B.P179.Tab6_38
import LRSpectrumFull.Sext6.K7B.P179.Tab6_39
import LRSpectrumFull.Sext6.K7B.P179.Tab6_40
import LRSpectrumFull.Sext6.K7B.P179.Tab6_41
import LRSpectrumFull.Sext6.K7B.P179.Tab6_42
import LRSpectrumFull.Sext6.K7B.P179.Tab6_43
import LRSpectrumFull.Sext6.K7B.P179.Tab6_44
import LRSpectrumFull.Sext6.K7B.P179.R0
import LRSpectrumFull.Sext6.K7B.P179.R1
import LRSpectrumFull.Sext6.K7B.P179.R2
/-
# Sext7.TierA179: `TierA7 179`, from the kernel-checked generated modules of `K7B/P179`

`tierA7_179 : TierA7 179` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_179`, `K7B.repsOK179`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 2 for q = 3, 45 for q = 6, split by x-range),
* the 39 per-rep mixed checks `rep179_0 .. rep179_38`.
The whole-table bounds `tabB*_179` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_179 : wtOKs 179 2 WT2_179 0 ((179 - 1) / 2 + 1) = true := by
  have h : (179 - 1) / 2 + 1 = 90 := by norm_num
  rw [h]; exact tabW2_179_0

theorem tab3_179 : wtOKs 179 3 WT3_179 0 ((179 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 179 3 WT3_179 0 45 90 tabW3_179_0 tabW3_179_45 (by norm_num) (by norm_num)
  have h : (179 - 1) / 2 + 1 = 90 := by norm_num
  rw [h]; exact a1

theorem tab6_179 : wtOKs 179 6 WT6_179 0 ((179 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 179 6 WT6_179 0 2 4 tabW6_179_0 tabW6_179_2 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 179 6 WT6_179 0 4 6 a1 tabW6_179_4 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 179 6 WT6_179 0 6 8 a2 tabW6_179_6 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 179 6 WT6_179 0 8 10 a3 tabW6_179_8 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 179 6 WT6_179 0 10 12 a4 tabW6_179_10 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 179 6 WT6_179 0 12 14 a5 tabW6_179_12 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 179 6 WT6_179 0 14 16 a6 tabW6_179_14 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 179 6 WT6_179 0 16 18 a7 tabW6_179_16 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 179 6 WT6_179 0 18 20 a8 tabW6_179_18 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 179 6 WT6_179 0 20 22 a9 tabW6_179_20 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 179 6 WT6_179 0 22 24 a10 tabW6_179_22 (by norm_num) (by norm_num)
  have a12 := wtOKs_append 179 6 WT6_179 0 24 26 a11 tabW6_179_24 (by norm_num) (by norm_num)
  have a13 := wtOKs_append 179 6 WT6_179 0 26 28 a12 tabW6_179_26 (by norm_num) (by norm_num)
  have a14 := wtOKs_append 179 6 WT6_179 0 28 30 a13 tabW6_179_28 (by norm_num) (by norm_num)
  have a15 := wtOKs_append 179 6 WT6_179 0 30 32 a14 tabW6_179_30 (by norm_num) (by norm_num)
  have a16 := wtOKs_append 179 6 WT6_179 0 32 34 a15 tabW6_179_32 (by norm_num) (by norm_num)
  have a17 := wtOKs_append 179 6 WT6_179 0 34 36 a16 tabW6_179_34 (by norm_num) (by norm_num)
  have a18 := wtOKs_append 179 6 WT6_179 0 36 38 a17 tabW6_179_36 (by norm_num) (by norm_num)
  have a19 := wtOKs_append 179 6 WT6_179 0 38 40 a18 tabW6_179_38 (by norm_num) (by norm_num)
  have a20 := wtOKs_append 179 6 WT6_179 0 40 42 a19 tabW6_179_40 (by norm_num) (by norm_num)
  have a21 := wtOKs_append 179 6 WT6_179 0 42 44 a20 tabW6_179_42 (by norm_num) (by norm_num)
  have a22 := wtOKs_append 179 6 WT6_179 0 44 46 a21 tabW6_179_44 (by norm_num) (by norm_num)
  have a23 := wtOKs_append 179 6 WT6_179 0 46 48 a22 tabW6_179_46 (by norm_num) (by norm_num)
  have a24 := wtOKs_append 179 6 WT6_179 0 48 50 a23 tabW6_179_48 (by norm_num) (by norm_num)
  have a25 := wtOKs_append 179 6 WT6_179 0 50 52 a24 tabW6_179_50 (by norm_num) (by norm_num)
  have a26 := wtOKs_append 179 6 WT6_179 0 52 54 a25 tabW6_179_52 (by norm_num) (by norm_num)
  have a27 := wtOKs_append 179 6 WT6_179 0 54 56 a26 tabW6_179_54 (by norm_num) (by norm_num)
  have a28 := wtOKs_append 179 6 WT6_179 0 56 58 a27 tabW6_179_56 (by norm_num) (by norm_num)
  have a29 := wtOKs_append 179 6 WT6_179 0 58 60 a28 tabW6_179_58 (by norm_num) (by norm_num)
  have a30 := wtOKs_append 179 6 WT6_179 0 60 62 a29 tabW6_179_60 (by norm_num) (by norm_num)
  have a31 := wtOKs_append 179 6 WT6_179 0 62 64 a30 tabW6_179_62 (by norm_num) (by norm_num)
  have a32 := wtOKs_append 179 6 WT6_179 0 64 66 a31 tabW6_179_64 (by norm_num) (by norm_num)
  have a33 := wtOKs_append 179 6 WT6_179 0 66 68 a32 tabW6_179_66 (by norm_num) (by norm_num)
  have a34 := wtOKs_append 179 6 WT6_179 0 68 70 a33 tabW6_179_68 (by norm_num) (by norm_num)
  have a35 := wtOKs_append 179 6 WT6_179 0 70 72 a34 tabW6_179_70 (by norm_num) (by norm_num)
  have a36 := wtOKs_append 179 6 WT6_179 0 72 74 a35 tabW6_179_72 (by norm_num) (by norm_num)
  have a37 := wtOKs_append 179 6 WT6_179 0 74 76 a36 tabW6_179_74 (by norm_num) (by norm_num)
  have a38 := wtOKs_append 179 6 WT6_179 0 76 78 a37 tabW6_179_76 (by norm_num) (by norm_num)
  have a39 := wtOKs_append 179 6 WT6_179 0 78 80 a38 tabW6_179_78 (by norm_num) (by norm_num)
  have a40 := wtOKs_append 179 6 WT6_179 0 80 82 a39 tabW6_179_80 (by norm_num) (by norm_num)
  have a41 := wtOKs_append 179 6 WT6_179 0 82 84 a40 tabW6_179_82 (by norm_num) (by norm_num)
  have a42 := wtOKs_append 179 6 WT6_179 0 84 86 a41 tabW6_179_84 (by norm_num) (by norm_num)
  have a43 := wtOKs_append 179 6 WT6_179 0 86 88 a42 tabW6_179_86 (by norm_num) (by norm_num)
  have a44 := wtOKs_append 179 6 WT6_179 0 88 90 a43 tabW6_179_88 (by norm_num) (by norm_num)
  have h : (179 - 1) / 2 + 1 = 90 := by norm_num
  rw [h]; exact a44

theorem mix179 : ∀ j < Rl179.length, repOKA shapesN 179 WT2_179 WT3_179 WT6_179 (Rl179.getD j []) = true := by
  intro j hj
  have hl : Rl179.length = 39 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep179_0
  · exact rep179_1
  · exact rep179_2
  · exact rep179_3
  · exact rep179_4
  · exact rep179_5
  · exact rep179_6
  · exact rep179_7
  · exact rep179_8
  · exact rep179_9
  · exact rep179_10
  · exact rep179_11
  · exact rep179_12
  · exact rep179_13
  · exact rep179_14
  · exact rep179_15
  · exact rep179_16
  · exact rep179_17
  · exact rep179_18
  · exact rep179_19
  · exact rep179_20
  · exact rep179_21
  · exact rep179_22
  · exact rep179_23
  · exact rep179_24
  · exact rep179_25
  · exact rep179_26
  · exact rep179_27
  · exact rep179_28
  · exact rep179_29
  · exact rep179_30
  · exact rep179_31
  · exact rep179_32
  · exact rep179_33
  · exact rep179_34
  · exact rep179_35
  · exact rep179_36
  · exact rep179_37
  · exact rep179_38

theorem tierA7_179 : TierA7 179 :=
  tierA7_of_clean 179 (by norm_num) (by norm_num) Rl179 repsOK179 cleanPrime7_179 WT2_179 WT3_179 WT6_179
    tab2_179 tab3_179 tab6_179 mix179

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_179
