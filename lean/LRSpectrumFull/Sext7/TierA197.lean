import LRSpectrumFull.Sext7.TierA
import LRSpectrumFull.Sext6.K7B.P197.Clean
import LRSpectrumFull.Sext6.K7B.P197.Tab2_0
import LRSpectrumFull.Sext6.K7B.P197.Tab3_0
import LRSpectrumFull.Sext6.K7B.P197.Tab3_1
import LRSpectrumFull.Sext6.K7B.P197.Tab3_2
import LRSpectrumFull.Sext6.K7B.P197.Tab6_0
import LRSpectrumFull.Sext6.K7B.P197.Tab6_1
import LRSpectrumFull.Sext6.K7B.P197.Tab6_2
import LRSpectrumFull.Sext6.K7B.P197.Tab6_3
import LRSpectrumFull.Sext6.K7B.P197.Tab6_4
import LRSpectrumFull.Sext6.K7B.P197.Tab6_5
import LRSpectrumFull.Sext6.K7B.P197.Tab6_6
import LRSpectrumFull.Sext6.K7B.P197.Tab6_7
import LRSpectrumFull.Sext6.K7B.P197.Tab6_8
import LRSpectrumFull.Sext6.K7B.P197.Tab6_9
import LRSpectrumFull.Sext6.K7B.P197.Tab6_10
import LRSpectrumFull.Sext6.K7B.P197.Tab6_11
import LRSpectrumFull.Sext6.K7B.P197.Tab6_12
import LRSpectrumFull.Sext6.K7B.P197.Tab6_13
import LRSpectrumFull.Sext6.K7B.P197.Tab6_14
import LRSpectrumFull.Sext6.K7B.P197.Tab6_15
import LRSpectrumFull.Sext6.K7B.P197.Tab6_16
import LRSpectrumFull.Sext6.K7B.P197.Tab6_17
import LRSpectrumFull.Sext6.K7B.P197.Tab6_18
import LRSpectrumFull.Sext6.K7B.P197.Tab6_19
import LRSpectrumFull.Sext6.K7B.P197.Tab6_20
import LRSpectrumFull.Sext6.K7B.P197.Tab6_21
import LRSpectrumFull.Sext6.K7B.P197.Tab6_22
import LRSpectrumFull.Sext6.K7B.P197.Tab6_23
import LRSpectrumFull.Sext6.K7B.P197.Tab6_24
import LRSpectrumFull.Sext6.K7B.P197.Tab6_25
import LRSpectrumFull.Sext6.K7B.P197.Tab6_26
import LRSpectrumFull.Sext6.K7B.P197.Tab6_27
import LRSpectrumFull.Sext6.K7B.P197.Tab6_28
import LRSpectrumFull.Sext6.K7B.P197.Tab6_29
import LRSpectrumFull.Sext6.K7B.P197.Tab6_30
import LRSpectrumFull.Sext6.K7B.P197.Tab6_31
import LRSpectrumFull.Sext6.K7B.P197.Tab6_32
import LRSpectrumFull.Sext6.K7B.P197.Tab6_33
import LRSpectrumFull.Sext6.K7B.P197.Tab6_34
import LRSpectrumFull.Sext6.K7B.P197.Tab6_35
import LRSpectrumFull.Sext6.K7B.P197.Tab6_36
import LRSpectrumFull.Sext6.K7B.P197.Tab6_37
import LRSpectrumFull.Sext6.K7B.P197.Tab6_38
import LRSpectrumFull.Sext6.K7B.P197.Tab6_39
import LRSpectrumFull.Sext6.K7B.P197.Tab6_40
import LRSpectrumFull.Sext6.K7B.P197.Tab6_41
import LRSpectrumFull.Sext6.K7B.P197.Tab6_42
import LRSpectrumFull.Sext6.K7B.P197.Tab6_43
import LRSpectrumFull.Sext6.K7B.P197.Tab6_44
import LRSpectrumFull.Sext6.K7B.P197.Tab6_45
import LRSpectrumFull.Sext6.K7B.P197.Tab6_46
import LRSpectrumFull.Sext6.K7B.P197.Tab6_47
import LRSpectrumFull.Sext6.K7B.P197.Tab6_48
import LRSpectrumFull.Sext6.K7B.P197.Tab6_49
import LRSpectrumFull.Sext6.K7B.P197.R0
/-
# Sext7.TierA197: `TierA7 197`, from the kernel-checked generated modules of `K7B/P197`

`tierA7_197 : TierA7 197` is `tierA7_of_clean` applied to
* `K7B.cleanPrime7_197`, `K7B.repsOK197`,
* the table range checks, glued by `wtOKs_append` (1 piece(s) for q = 2, 3 for q = 3, 50 for q = 6, split by x-range),
* the 6 per-rep mixed checks `rep197_0 .. rep197_5`.
The whole-table bounds `tabB*_197` are not used (see `wtab_sem`).
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem tab2_197 : wtOKs 197 2 WT2_197 0 ((197 - 1) / 2 + 1) = true := by
  have h : (197 - 1) / 2 + 1 = 99 := by norm_num
  rw [h]; exact tabW2_197_0

theorem tab3_197 : wtOKs 197 3 WT3_197 0 ((197 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 197 3 WT3_197 0 34 68 tabW3_197_0 tabW3_197_34 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 197 3 WT3_197 0 68 99 a1 tabW3_197_68 (by norm_num) (by norm_num)
  have h : (197 - 1) / 2 + 1 = 99 := by norm_num
  rw [h]; exact a2

theorem tab6_197 : wtOKs 197 6 WT6_197 0 ((197 - 1) / 2 + 1) = true := by
  have a1 := wtOKs_append 197 6 WT6_197 0 2 4 tabW6_197_0 tabW6_197_2 (by norm_num) (by norm_num)
  have a2 := wtOKs_append 197 6 WT6_197 0 4 6 a1 tabW6_197_4 (by norm_num) (by norm_num)
  have a3 := wtOKs_append 197 6 WT6_197 0 6 8 a2 tabW6_197_6 (by norm_num) (by norm_num)
  have a4 := wtOKs_append 197 6 WT6_197 0 8 10 a3 tabW6_197_8 (by norm_num) (by norm_num)
  have a5 := wtOKs_append 197 6 WT6_197 0 10 12 a4 tabW6_197_10 (by norm_num) (by norm_num)
  have a6 := wtOKs_append 197 6 WT6_197 0 12 14 a5 tabW6_197_12 (by norm_num) (by norm_num)
  have a7 := wtOKs_append 197 6 WT6_197 0 14 16 a6 tabW6_197_14 (by norm_num) (by norm_num)
  have a8 := wtOKs_append 197 6 WT6_197 0 16 18 a7 tabW6_197_16 (by norm_num) (by norm_num)
  have a9 := wtOKs_append 197 6 WT6_197 0 18 20 a8 tabW6_197_18 (by norm_num) (by norm_num)
  have a10 := wtOKs_append 197 6 WT6_197 0 20 22 a9 tabW6_197_20 (by norm_num) (by norm_num)
  have a11 := wtOKs_append 197 6 WT6_197 0 22 24 a10 tabW6_197_22 (by norm_num) (by norm_num)
  have a12 := wtOKs_append 197 6 WT6_197 0 24 26 a11 tabW6_197_24 (by norm_num) (by norm_num)
  have a13 := wtOKs_append 197 6 WT6_197 0 26 28 a12 tabW6_197_26 (by norm_num) (by norm_num)
  have a14 := wtOKs_append 197 6 WT6_197 0 28 30 a13 tabW6_197_28 (by norm_num) (by norm_num)
  have a15 := wtOKs_append 197 6 WT6_197 0 30 32 a14 tabW6_197_30 (by norm_num) (by norm_num)
  have a16 := wtOKs_append 197 6 WT6_197 0 32 34 a15 tabW6_197_32 (by norm_num) (by norm_num)
  have a17 := wtOKs_append 197 6 WT6_197 0 34 36 a16 tabW6_197_34 (by norm_num) (by norm_num)
  have a18 := wtOKs_append 197 6 WT6_197 0 36 38 a17 tabW6_197_36 (by norm_num) (by norm_num)
  have a19 := wtOKs_append 197 6 WT6_197 0 38 40 a18 tabW6_197_38 (by norm_num) (by norm_num)
  have a20 := wtOKs_append 197 6 WT6_197 0 40 42 a19 tabW6_197_40 (by norm_num) (by norm_num)
  have a21 := wtOKs_append 197 6 WT6_197 0 42 44 a20 tabW6_197_42 (by norm_num) (by norm_num)
  have a22 := wtOKs_append 197 6 WT6_197 0 44 46 a21 tabW6_197_44 (by norm_num) (by norm_num)
  have a23 := wtOKs_append 197 6 WT6_197 0 46 48 a22 tabW6_197_46 (by norm_num) (by norm_num)
  have a24 := wtOKs_append 197 6 WT6_197 0 48 50 a23 tabW6_197_48 (by norm_num) (by norm_num)
  have a25 := wtOKs_append 197 6 WT6_197 0 50 52 a24 tabW6_197_50 (by norm_num) (by norm_num)
  have a26 := wtOKs_append 197 6 WT6_197 0 52 54 a25 tabW6_197_52 (by norm_num) (by norm_num)
  have a27 := wtOKs_append 197 6 WT6_197 0 54 56 a26 tabW6_197_54 (by norm_num) (by norm_num)
  have a28 := wtOKs_append 197 6 WT6_197 0 56 58 a27 tabW6_197_56 (by norm_num) (by norm_num)
  have a29 := wtOKs_append 197 6 WT6_197 0 58 60 a28 tabW6_197_58 (by norm_num) (by norm_num)
  have a30 := wtOKs_append 197 6 WT6_197 0 60 62 a29 tabW6_197_60 (by norm_num) (by norm_num)
  have a31 := wtOKs_append 197 6 WT6_197 0 62 64 a30 tabW6_197_62 (by norm_num) (by norm_num)
  have a32 := wtOKs_append 197 6 WT6_197 0 64 66 a31 tabW6_197_64 (by norm_num) (by norm_num)
  have a33 := wtOKs_append 197 6 WT6_197 0 66 68 a32 tabW6_197_66 (by norm_num) (by norm_num)
  have a34 := wtOKs_append 197 6 WT6_197 0 68 70 a33 tabW6_197_68 (by norm_num) (by norm_num)
  have a35 := wtOKs_append 197 6 WT6_197 0 70 72 a34 tabW6_197_70 (by norm_num) (by norm_num)
  have a36 := wtOKs_append 197 6 WT6_197 0 72 74 a35 tabW6_197_72 (by norm_num) (by norm_num)
  have a37 := wtOKs_append 197 6 WT6_197 0 74 76 a36 tabW6_197_74 (by norm_num) (by norm_num)
  have a38 := wtOKs_append 197 6 WT6_197 0 76 78 a37 tabW6_197_76 (by norm_num) (by norm_num)
  have a39 := wtOKs_append 197 6 WT6_197 0 78 80 a38 tabW6_197_78 (by norm_num) (by norm_num)
  have a40 := wtOKs_append 197 6 WT6_197 0 80 82 a39 tabW6_197_80 (by norm_num) (by norm_num)
  have a41 := wtOKs_append 197 6 WT6_197 0 82 84 a40 tabW6_197_82 (by norm_num) (by norm_num)
  have a42 := wtOKs_append 197 6 WT6_197 0 84 86 a41 tabW6_197_84 (by norm_num) (by norm_num)
  have a43 := wtOKs_append 197 6 WT6_197 0 86 88 a42 tabW6_197_86 (by norm_num) (by norm_num)
  have a44 := wtOKs_append 197 6 WT6_197 0 88 90 a43 tabW6_197_88 (by norm_num) (by norm_num)
  have a45 := wtOKs_append 197 6 WT6_197 0 90 92 a44 tabW6_197_90 (by norm_num) (by norm_num)
  have a46 := wtOKs_append 197 6 WT6_197 0 92 94 a45 tabW6_197_92 (by norm_num) (by norm_num)
  have a47 := wtOKs_append 197 6 WT6_197 0 94 96 a46 tabW6_197_94 (by norm_num) (by norm_num)
  have a48 := wtOKs_append 197 6 WT6_197 0 96 98 a47 tabW6_197_96 (by norm_num) (by norm_num)
  have a49 := wtOKs_append 197 6 WT6_197 0 98 99 a48 tabW6_197_98 (by norm_num) (by norm_num)
  have h : (197 - 1) / 2 + 1 = 99 := by norm_num
  rw [h]; exact a49

theorem mix197 : ∀ j < Rl197.length, repOKA shapesN 197 WT2_197 WT3_197 WT6_197 (Rl197.getD j []) = true := by
  intro j hj
  have hl : Rl197.length = 6 := by decide +kernel
  rw [hl] at hj
  interval_cases j
  · exact rep197_0
  · exact rep197_1
  · exact rep197_2
  · exact rep197_3
  · exact rep197_4
  · exact rep197_5

theorem tierA7_197 : TierA7 197 :=
  tierA7_of_clean 197 (by norm_num) (by norm_num) Rl197 repsOK197 cleanPrime7_197 WT2_197 WT3_197 WT6_197
    tab2_197 tab3_197 tab6_197 mix197

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.tierA7_197
