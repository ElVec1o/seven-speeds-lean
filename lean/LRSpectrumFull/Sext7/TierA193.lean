import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P193.Clean
import LRSpectrumFull.Sext6.K7B.P193.Tab2_0
import LRSpectrumFull.Sext6.K7B.P193.Tab3_0
import LRSpectrumFull.Sext6.K7B.P193.Tab3_1
import LRSpectrumFull.Sext6.K7B.P193.Tab3_2
import LRSpectrumFull.Sext6.K7B.P193.Tab6_0
import LRSpectrumFull.Sext6.K7B.P193.Tab6_1
import LRSpectrumFull.Sext6.K7B.P193.Tab6_2
import LRSpectrumFull.Sext6.K7B.P193.Tab6_3
import LRSpectrumFull.Sext6.K7B.P193.Tab6_4
import LRSpectrumFull.Sext6.K7B.P193.Tab6_5
import LRSpectrumFull.Sext6.K7B.P193.Tab6_6
import LRSpectrumFull.Sext6.K7B.P193.Tab6_7
import LRSpectrumFull.Sext6.K7B.P193.Tab6_8
import LRSpectrumFull.Sext6.K7B.P193.Tab6_9
import LRSpectrumFull.Sext6.K7B.P193.Tab6_10
import LRSpectrumFull.Sext6.K7B.P193.Tab6_11
import LRSpectrumFull.Sext6.K7B.P193.Tab6_12
import LRSpectrumFull.Sext6.K7B.P193.Tab6_13
import LRSpectrumFull.Sext6.K7B.P193.Tab6_14
import LRSpectrumFull.Sext6.K7B.P193.Tab6_15
import LRSpectrumFull.Sext6.K7B.P193.Tab6_16
import LRSpectrumFull.Sext6.K7B.P193.Tab6_17
import LRSpectrumFull.Sext6.K7B.P193.Tab6_18
import LRSpectrumFull.Sext6.K7B.P193.Tab6_19
import LRSpectrumFull.Sext6.K7B.P193.Tab6_20
import LRSpectrumFull.Sext6.K7B.P193.Tab6_21
import LRSpectrumFull.Sext6.K7B.P193.Tab6_22
import LRSpectrumFull.Sext6.K7B.P193.Tab6_23
import LRSpectrumFull.Sext6.K7B.P193.Tab6_24
import LRSpectrumFull.Sext6.K7B.P193.Tab6_25
import LRSpectrumFull.Sext6.K7B.P193.Tab6_26
import LRSpectrumFull.Sext6.K7B.P193.Tab6_27
import LRSpectrumFull.Sext6.K7B.P193.Tab6_28
import LRSpectrumFull.Sext6.K7B.P193.Tab6_29
import LRSpectrumFull.Sext6.K7B.P193.Tab6_30
import LRSpectrumFull.Sext6.K7B.P193.Tab6_31
import LRSpectrumFull.Sext6.K7B.P193.Tab6_32
import LRSpectrumFull.Sext6.K7B.P193.Tab6_33
import LRSpectrumFull.Sext6.K7B.P193.Tab6_34
import LRSpectrumFull.Sext6.K7B.P193.Tab6_35
import LRSpectrumFull.Sext6.K7B.P193.Tab6_36
import LRSpectrumFull.Sext6.K7B.P193.Tab6_37
import LRSpectrumFull.Sext6.K7B.P193.Tab6_38
import LRSpectrumFull.Sext6.K7B.P193.Tab6_39
import LRSpectrumFull.Sext6.K7B.P193.Tab6_40
import LRSpectrumFull.Sext6.K7B.P193.Tab6_41
import LRSpectrumFull.Sext6.K7B.P193.Tab6_42
import LRSpectrumFull.Sext6.K7B.P193.Tab6_43
import LRSpectrumFull.Sext6.K7B.P193.Tab6_44
import LRSpectrumFull.Sext6.K7B.P193.Tab6_45
import LRSpectrumFull.Sext6.K7B.P193.Tab6_46
import LRSpectrumFull.Sext6.K7B.P193.Tab6_47
import LRSpectrumFull.Sext6.K7B.P193.Tab6_48
import LRSpectrumFull.Sext6.K7B.P193.R0
import LRSpectrumFull.Sext6.K7B.P193.R1
import LRSpectrumFull.Sext6.K7B.P193.R2
/-
# Sext7.TierA193: `TierA7 193`, from the kernel-checked generated modules of `K7B/P193`

`tierA7_193 : TierA7 193` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_193`, `K7B.repsOK193`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 3 for q = 3, 49 for q = 6, split by x-range),
* the 33 per-rep mixed checks `rep193_0 .. rep193_32`.
The whole-table bounds `tabB*_193` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_193 : wtOKs 193 2 WT2_193 0 ((193 - 1) / 2 + 1) = true := by
  have h : (193 - 1) / 2 + 1 = 97 := by norm_num
  rw [h]; exact tabW2_193_0

theorem tab3_193 : wtOKs 193 3 WT3_193 0 ((193 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 193 3 WT3_193 0 36 72 tabW3_193_0 tabW3_193_36 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 193 3 WT3_193 0 72 97 a1 tabW3_193_72 (by norm_num) (by norm_num)
  have h : (193 - 1) / 2 + 1 = 97 := by norm_num
  rw [h]; exact a2

theorem tab6_193 : wtOKs 193 6 WT6_193 0 ((193 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 193 6 WT6_193 0 2 4 tabW6_193_0 tabW6_193_2 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 193 6 WT6_193 0 4 6 a1 tabW6_193_4 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 193 6 WT6_193 0 6 8 a2 tabW6_193_6 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 193 6 WT6_193 0 8 10 a3 tabW6_193_8 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 193 6 WT6_193 0 10 12 a4 tabW6_193_10 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 193 6 WT6_193 0 12 14 a5 tabW6_193_12 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 193 6 WT6_193 0 14 16 a6 tabW6_193_14 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 193 6 WT6_193 0 16 18 a7 tabW6_193_16 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 193 6 WT6_193 0 18 20 a8 tabW6_193_18 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 193 6 WT6_193 0 20 22 a9 tabW6_193_20 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 193 6 WT6_193 0 22 24 a10 tabW6_193_22 (by norm_num) (by norm_num)
  have a12 := wtOKs_append 193 6 WT6_193 0 24 26 a11 tabW6_193_24 (by norm_num) (by norm_num)
  have a13 := wtOKs_append 193 6 WT6_193 0 26 28 a12 tabW6_193_26 (by norm_num) (by norm_num)
  have a14 := wtOKs_append 193 6 WT6_193 0 28 30 a13 tabW6_193_28 (by norm_num) (by norm_num)
  have a15 := wtOKs_append 193 6 WT6_193 0 30 32 a14 tabW6_193_30 (by norm_num) (by norm_num)
  have a16 := wtOKs_append 193 6 WT6_193 0 32 34 a15 tabW6_193_32 (by norm_num) (by norm_num)
  have a17 := wtOKs_append 193 6 WT6_193 0 34 36 a16 tabW6_193_34 (by norm_num) (by norm_num)
  have a18 := wtOKs_append 193 6 WT6_193 0 36 38 a17 tabW6_193_36 (by norm_num) (by norm_num)
  have a19 := wtOKs_append 193 6 WT6_193 0 38 40 a18 tabW6_193_38 (by norm_num) (by norm_num)
  have a20 := wtOKs_append 193 6 WT6_193 0 40 42 a19 tabW6_193_40 (by norm_num) (by norm_num)
  have a21 := wtOKs_append 193 6 WT6_193 0 42 44 a20 tabW6_193_42 (by norm_num) (by norm_num)
  have a22 := wtOKs_append 193 6 WT6_193 0 44 46 a21 tabW6_193_44 (by norm_num) (by norm_num)
  have a23 := wtOKs_append 193 6 WT6_193 0 46 48 a22 tabW6_193_46 (by norm_num) (by norm_num)
  have a24 := wtOKs_append 193 6 WT6_193 0 48 50 a23 tabW6_193_48 (by norm_num) (by norm_num)
  have a25 := wtOKs_append 193 6 WT6_193 0 50 52 a24 tabW6_193_50 (by norm_num) (by norm_num)
  have a26 := wtOKs_append 193 6 WT6_193 0 52 54 a25 tabW6_193_52 (by norm_num) (by norm_num)
  have a27 := wtOKs_append 193 6 WT6_193 0 54 56 a26 tabW6_193_54 (by norm_num) (by norm_num)
  have a28 := wtOKs_append 193 6 WT6_193 0 56 58 a27 tabW6_193_56 (by norm_num) (by norm_num)
  have a29 := wtOKs_append 193 6 WT6_193 0 58 60 a28 tabW6_193_58 (by norm_num) (by norm_num)
  have a30 := wtOKs_append 193 6 WT6_193 0 60 62 a29 tabW6_193_60 (by norm_num) (by norm_num)
  have a31 := wtOKs_append 193 6 WT6_193 0 62 64 a30 tabW6_193_62 (by norm_num) (by norm_num)
  have a32 := wtOKs_append 193 6 WT6_193 0 64 66 a31 tabW6_193_64 (by norm_num) (by norm_num)
  have a33 := wtOKs_append 193 6 WT6_193 0 66 68 a32 tabW6_193_66 (by norm_num) (by norm_num)
  have a34 := wtOKs_append 193 6 WT6_193 0 68 70 a33 tabW6_193_68 (by norm_num) (by norm_num)
  have a35 := wtOKs_append 193 6 WT6_193 0 70 72 a34 tabW6_193_70 (by norm_num) (by norm_num)
  have a36 := wtOKs_append 193 6 WT6_193 0 72 74 a35 tabW6_193_72 (by norm_num) (by norm_num)
  have a37 := wtOKs_append 193 6 WT6_193 0 74 76 a36 tabW6_193_74 (by norm_num) (by norm_num)
  have a38 := wtOKs_append 193 6 WT6_193 0 76 78 a37 tabW6_193_76 (by norm_num) (by norm_num)
  have a39 := wtOKs_append 193 6 WT6_193 0 78 80 a38 tabW6_193_78 (by norm_num) (by norm_num)
  have a40 := wtOKs_append 193 6 WT6_193 0 80 82 a39 tabW6_193_80 (by norm_num) (by norm_num)
  have a41 := wtOKs_append 193 6 WT6_193 0 82 84 a40 tabW6_193_82 (by norm_num) (by norm_num)
  have a42 := wtOKs_append 193 6 WT6_193 0 84 86 a41 tabW6_193_84 (by norm_num) (by norm_num)
  have a43 := wtOKs_append 193 6 WT6_193 0 86 88 a42 tabW6_193_86 (by norm_num) (by norm_num)
  have a44 := wtOKs_append 193 6 WT6_193 0 88 90 a43 tabW6_193_88 (by norm_num) (by norm_num)
  have a45 := wtOKs_append 193 6 WT6_193 0 90 92 a44 tabW6_193_90 (by norm_num) (by norm_num)
  have a46 := wtOKs_append 193 6 WT6_193 0 92 94 a45 tabW6_193_92 (by norm_num) (by norm_num)
  have a47 := wtOKs_append 193 6 WT6_193 0 94 96 a46 tabW6_193_94 (by norm_num) (by norm_num)
  have a48 := wtOKs_append 193 6 WT6_193 0 96 97 a47 tabW6_193_96 (by norm_num) (by norm_num)
  have h : (193 - 1) / 2 + 1 = 97 := by norm_num
  rw [h]; exact a48

theorem mix193 : ∀ j < Rl193.length, repOKA shapesN 193 WT2_193 WT3_193 WT6_193 (Rl193.getD j []) = true := by
  intro j hj
  have hl : Rl193.length = 33 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep193_0
  · exact rep193_1
  · exact rep193_2
  · exact rep193_3
  · exact rep193_4
  · exact rep193_5
  · exact rep193_6
  · exact rep193_7
  · exact rep193_8
  · exact rep193_9
  · exact rep193_10
  · exact rep193_11
  · exact rep193_12
  · exact rep193_13
  · exact rep193_14
  · exact rep193_15
  · exact rep193_16
  · exact rep193_17
  · exact rep193_18
  · exact rep193_19
  · exact rep193_20
  · exact rep193_21
  · exact rep193_22
  · exact rep193_23
  · exact rep193_24
  · exact rep193_25
  · exact rep193_26
  · exact rep193_27
  · exact rep193_28
  · exact rep193_29
  · exact rep193_30
  · exact rep193_31
  · exact rep193_32

theorem tierA7_193 : TierA7 193 :=
  tierA7_of_clean 193 (by norm_num) (by norm_num) Rl193 repsOK193 cleanPrime7_193 WT2_193 WT3_193 WT6_193
    tab2_193 tab3_193 tab6_193 mix193

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_193
