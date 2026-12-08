import LRSpectrumFull.Sext6.K7B.P127.Tab
import LRSpectrumFull.Sext6.K7B.P127.TabB
import LRSpectrumFull.Sext6.K7B.P127.RepsOK
import LRSpectrumFull.Sext6.K7B.P127.Tab6_0
import LRSpectrumFull.Sext6.K7B.P127.Tab6_1
import LRSpectrumFull.Sext6.K7B.P127.Tab6_2
import LRSpectrumFull.Sext6.K7B.P127.Tab6_3
import LRSpectrumFull.Sext6.K7B.P127.R0
import LRSpectrumFull.Sext6.K7B.P127.R1
import LRSpectrumFull.Sext6.K7B.P127.R2
import LRSpectrumFull.Sext6.K7B.P127.G0
import LRSpectrumFull.Sext6.K7B.P127.G1
namespace K7B
open KC
set_option maxRecDepth 200000
theorem hL127 : ∀ x ∈ Lg127, dfsG (leafB7 127 Rl127 Dl127) T127 M127 W127 4 x.1 x.2.1 x.2.2 = true := by
  intro x hx
  simp only [Lg127, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g127_0
  · exact g127_1
  · exact g127_2
  · exact g127_3
  · exact g127_4
  · exact g127_5
  · exact g127_6
  · exact g127_7
  · exact g127_8
  · exact g127_9
  · exact g127_10
  · exact g127_11
  · exact g127_12
  · exact g127_13
  · exact g127_14
  · exact g127_15
  · exact g127_16
  · exact g127_17
  · exact g127_18
  · exact g127_19
  · exact g127_20
  · exact g127_21
  · exact g127_22
  · exact g127_23
  · exact g127_24
  · exact g127_25
  · exact g127_26
  · exact g127_27
  · exact g127_28
  · exact g127_29
  · exact g127_30
  · exact g127_31
  · exact g127_32
  · exact g127_33
  · exact g127_34
  · exact g127_35
  · exact g127_36
  · exact g127_37
  · exact g127_38
  · exact g127_39
  · exact g127_40
  · exact g127_41
  · exact g127_42
  · exact g127_43
  · exact g127_44
  · exact g127_45
  · exact g127_46
  · exact g127_47
  · exact g127_48
  · exact g127_49
  · exact g127_50
  · exact g127_51
  · exact g127_52
  · exact g127_53
  · exact g127_54
  · exact g127_55
  · exact g127_56
  · exact g127_57
  · exact g127_58
  · exact g127_59
  · exact g127_60
  · exact g127_61
  · exact g127_62
  · exact g127_63
  · exact g127_64
  · exact g127_65
  · exact g127_66
  · exact g127_67
  · exact g127_68
  · exact g127_69
  · exact g127_70
  · exact g127_71
  · exact g127_72
  · exact g127_73
  · exact g127_74
  · exact g127_75
  · exact g127_76
  · exact g127_77
  · exact g127_78
  · exact g127_79
  · exact g127_80
  · exact g127_81
  · exact g127_82
  · exact g127_83
  · exact g127_84
  · exact g127_85
  · exact g127_86
  · exact g127_87
  · exact g127_88
  · exact g127_89
  · exact g127_90
  · exact g127_91
  · exact g127_92
  · exact g127_93
  · exact g127_94
  · exact g127_95
  · exact g127_96
  · exact g127_97
  · exact g127_98
  · exact g127_99
  · exact g127_100
  · exact g127_101
  · exact g127_102
  · exact g127_103
  · exact g127_104
  · exact g127_105
  · exact g127_106
  · exact g127_107
  · exact g127_108
  · exact g127_109
  · exact g127_110
  · exact g127_111
  · exact g127_112
  · exact g127_113
  · exact g127_114
  · exact g127_115
  · exact g127_116
  · exact g127_117
  · exact g127_118
  · exact g127_119
  · exact g127_120
  · exact g127_121
  · exact g127_122
  · exact g127_123
  · exact g127_124
  · exact g127_125
  · exact g127_126
  · exact g127_127
  · exact g127_128
  · exact g127_129
  · exact g127_130
  · exact g127_131
  · exact g127_132
  · exact g127_133
  · exact g127_134
  · exact g127_135
  · exact g127_136
  · exact g127_137
  · exact g127_138
  · exact g127_139
  · exact g127_140
  · exact g127_141
  · exact g127_142
  · exact g127_143
  · exact g127_144
  · exact g127_145
  · exact g127_146
  · exact g127_147
  · exact g127_148
  · exact g127_149
  · exact g127_150
  · exact g127_151
  · exact g127_152
  · exact g127_153
  · exact g127_154
  · exact g127_155
  · exact g127_156
  · exact g127_157
  · exact g127_158
  · exact g127_159
  · exact g127_160
  · exact g127_161
  · exact g127_162
  · exact g127_163
  · exact g127_164
  · exact g127_165
  · exact g127_166
  · exact g127_167
  · exact g127_168
  · exact g127_169
  · exact g127_170
  · exact g127_171
  · exact g127_172
  · exact g127_173
  · exact g127_174
  · exact g127_175
  · exact g127_176
  · exact g127_177
  · exact g127_178
theorem top127 : topG (leafB7 127 Rl127 Dl127) T127 M127 W127 4 (memB Lg127) 2 (unc0 T127 M127 W127) 2 2 = true := by decide +kernel
/-- everything the certificate asserts at p = 127 (no soundness claim here: this is the checked data) -/
theorem cert127 : repsOK 127 n127 Rl127 = true ∧ tabOK8 127 n127 T127 M127 W127 = true ∧
    wtBound 127 n127 2 WT2_127 = true ∧ wtBound 127 n127 3 WT3_127 = true ∧ wtBound 127 n127 6 WT6_127 = true ∧
    wtOKs 127 2 WT2_127 0 (n127 + 1) = true ∧ wtOKs 127 3 WT3_127 0 (n127 + 1) = true ∧
    wtOKs 127 6 WT6_127 0 16 = true ∧ wtOKs 127 6 WT6_127 16 32 = true ∧ wtOKs 127 6 WT6_127 32 48 = true ∧ wtOKs 127 6 WT6_127 48 64 = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 0 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 1 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 2 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 3 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 4 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 5 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 6 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 7 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 8 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 9 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 10 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 11 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 12 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 13 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 14 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 15 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 16 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 17 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 18 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 19 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 20 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 21 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 22 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 23 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 24 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 25 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 26 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 27 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 28 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 29 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 30 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 31 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 32 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 33 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 34 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 35 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 36 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 37 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 38 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 39 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 40 []) = true ∧
    repOKA shapesN 127 WT2_127 WT3_127 WT6_127 (Rl127.getD 41 []) = true ∧
    topG (leafB7 127 Rl127 Dl127) T127 M127 W127 4 (memB Lg127) 2 (unc0 T127 M127 W127) 2 2 = true ∧
    (∀ x ∈ Lg127, dfsG (leafB7 127 Rl127 Dl127) T127 M127 W127 4 x.1 x.2.1 x.2.2 = true) :=
  ⟨repsOK127, tabT127, tabB2_127, tabB3_127, tabB6_127, tabW2_127, tabW3_127, tabW6_127_0, tabW6_127_16, tabW6_127_32, tabW6_127_48, rep127_0, rep127_1, rep127_2, rep127_3, rep127_4, rep127_5, rep127_6, rep127_7, rep127_8, rep127_9, rep127_10, rep127_11, rep127_12, rep127_13, rep127_14, rep127_15, rep127_16, rep127_17, rep127_18, rep127_19, rep127_20, rep127_21, rep127_22, rep127_23, rep127_24, rep127_25, rep127_26, rep127_27, rep127_28, rep127_29, rep127_30, rep127_31, rep127_32, rep127_33, rep127_34, rep127_35, rep127_36, rep127_37, rep127_38, rep127_39, rep127_40, rep127_41, top127, hL127⟩
end K7B
#print axioms K7B.cert127
