import LRSpectrumFull.Sext6.K7B.P167.Tab
import LRSpectrumFull.Sext6.K7B.P167.TabB
import LRSpectrumFull.Sext6.K7B.P167.RepsOK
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
import LRSpectrumFull.Sext6.K7B.P167.G0
import LRSpectrumFull.Sext6.K7B.P167.G1
import LRSpectrumFull.Sext6.K7B.P167.G2
import LRSpectrumFull.Sext6.K7B.P167.G3
import LRSpectrumFull.Sext6.K7B.P167.G4
import LRSpectrumFull.Sext6.K7B.P167.G5
namespace K7B
open KC
set_option maxRecDepth 200000
theorem hL167 : ∀ x ∈ Lg167, dfsG (leafB7 167 Rl167 Dl167) T167 M167 W167 4 x.1 x.2.1 x.2.2 = true := by
  intro x hx
  simp only [Lg167, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g167_0
  · exact g167_1
  · exact g167_2
  · exact g167_3
  · exact g167_4
  · exact g167_5
  · exact g167_6
  · exact g167_7
  · exact g167_8
  · exact g167_9
  · exact g167_10
  · exact g167_11
  · exact g167_12
  · exact g167_13
  · exact g167_14
  · exact g167_15
  · exact g167_16
  · exact g167_17
  · exact g167_18
  · exact g167_19
  · exact g167_20
  · exact g167_21
  · exact g167_22
  · exact g167_23
  · exact g167_24
  · exact g167_25
  · exact g167_26
  · exact g167_27
  · exact g167_28
  · exact g167_29
  · exact g167_30
  · exact g167_31
  · exact g167_32
  · exact g167_33
  · exact g167_34
  · exact g167_35
  · exact g167_36
  · exact g167_37
  · exact g167_38
  · exact g167_39
  · exact g167_40
  · exact g167_41
  · exact g167_42
  · exact g167_43
  · exact g167_44
  · exact g167_45
  · exact g167_46
  · exact g167_47
  · exact g167_48
  · exact g167_49
  · exact g167_50
  · exact g167_51
  · exact g167_52
  · exact g167_53
  · exact g167_54
  · exact g167_55
  · exact g167_56
  · exact g167_57
  · exact g167_58
  · exact g167_59
  · exact g167_60
  · exact g167_61
  · exact g167_62
  · exact g167_63
  · exact g167_64
  · exact g167_65
  · exact g167_66
  · exact g167_67
  · exact g167_68
  · exact g167_69
  · exact g167_70
  · exact g167_71
  · exact g167_72
  · exact g167_73
  · exact g167_74
  · exact g167_75
  · exact g167_76
  · exact g167_77
  · exact g167_78
  · exact g167_79
  · exact g167_80
  · exact g167_81
  · exact g167_82
  · exact g167_83
  · exact g167_84
  · exact g167_85
  · exact g167_86
  · exact g167_87
  · exact g167_88
  · exact g167_89
  · exact g167_90
  · exact g167_91
  · exact g167_92
  · exact g167_93
  · exact g167_94
  · exact g167_95
  · exact g167_96
  · exact g167_97
  · exact g167_98
  · exact g167_99
  · exact g167_100
  · exact g167_101
  · exact g167_102
  · exact g167_103
  · exact g167_104
  · exact g167_105
  · exact g167_106
  · exact g167_107
  · exact g167_108
  · exact g167_109
  · exact g167_110
  · exact g167_111
  · exact g167_112
  · exact g167_113
  · exact g167_114
  · exact g167_115
  · exact g167_116
  · exact g167_117
  · exact g167_118
  · exact g167_119
  · exact g167_120
  · exact g167_121
  · exact g167_122
  · exact g167_123
  · exact g167_124
  · exact g167_125
  · exact g167_126
  · exact g167_127
  · exact g167_128
  · exact g167_129
  · exact g167_130
  · exact g167_131
  · exact g167_132
  · exact g167_133
  · exact g167_134
  · exact g167_135
  · exact g167_136
  · exact g167_137
  · exact g167_138
  · exact g167_139
  · exact g167_140
  · exact g167_141
  · exact g167_142
  · exact g167_143
  · exact g167_144
  · exact g167_145
  · exact g167_146
  · exact g167_147
  · exact g167_148
  · exact g167_149
  · exact g167_150
  · exact g167_151
  · exact g167_152
  · exact g167_153
  · exact g167_154
  · exact g167_155
  · exact g167_156
  · exact g167_157
  · exact g167_158
  · exact g167_159
  · exact g167_160
  · exact g167_161
  · exact g167_162
  · exact g167_163
  · exact g167_164
  · exact g167_165
  · exact g167_166
  · exact g167_167
  · exact g167_168
  · exact g167_169
  · exact g167_170
  · exact g167_171
  · exact g167_172
  · exact g167_173
  · exact g167_174
  · exact g167_175
  · exact g167_176
  · exact g167_177
  · exact g167_178
  · exact g167_179
  · exact g167_180
  · exact g167_181
  · exact g167_182
  · exact g167_183
  · exact g167_184
  · exact g167_185
  · exact g167_186
  · exact g167_187
  · exact g167_188
  · exact g167_189
  · exact g167_190
  · exact g167_191
  · exact g167_192
  · exact g167_193
  · exact g167_194
  · exact g167_195
  · exact g167_196
  · exact g167_197
  · exact g167_198
  · exact g167_199
  · exact g167_200
  · exact g167_201
  · exact g167_202
  · exact g167_203
  · exact g167_204
  · exact g167_205
  · exact g167_206
  · exact g167_207
  · exact g167_208
  · exact g167_209
  · exact g167_210
  · exact g167_211
  · exact g167_212
  · exact g167_213
  · exact g167_214
  · exact g167_215
  · exact g167_216
  · exact g167_217
  · exact g167_218
  · exact g167_219
  · exact g167_220
  · exact g167_221
  · exact g167_222
  · exact g167_223
  · exact g167_224
  · exact g167_225
  · exact g167_226
  · exact g167_227
  · exact g167_228
  · exact g167_229
  · exact g167_230
  · exact g167_231
  · exact g167_232
  · exact g167_233
  · exact g167_234
  · exact g167_235
  · exact g167_236
  · exact g167_237
  · exact g167_238
  · exact g167_239
  · exact g167_240
  · exact g167_241
  · exact g167_242
  · exact g167_243
  · exact g167_244
  · exact g167_245
  · exact g167_246
  · exact g167_247
  · exact g167_248
  · exact g167_249
  · exact g167_250
  · exact g167_251
  · exact g167_252
  · exact g167_253
  · exact g167_254
  · exact g167_255
  · exact g167_256
  · exact g167_257
  · exact g167_258
  · exact g167_259
  · exact g167_260
  · exact g167_261
  · exact g167_262
  · exact g167_263
  · exact g167_264
  · exact g167_265
  · exact g167_266
  · exact g167_267
  · exact g167_268
  · exact g167_269
  · exact g167_270
  · exact g167_271
  · exact g167_272
  · exact g167_273
  · exact g167_274
  · exact g167_275
  · exact g167_276
  · exact g167_277
  · exact g167_278
  · exact g167_279
  · exact g167_280
  · exact g167_281
  · exact g167_282
  · exact g167_283
  · exact g167_284
  · exact g167_285
  · exact g167_286
  · exact g167_287
  · exact g167_288
  · exact g167_289
  · exact g167_290
  · exact g167_291
  · exact g167_292
  · exact g167_293
  · exact g167_294
  · exact g167_295
  · exact g167_296
  · exact g167_297
  · exact g167_298
  · exact g167_299
  · exact g167_300
  · exact g167_301
  · exact g167_302
  · exact g167_303
  · exact g167_304
  · exact g167_305
theorem top167 : topG (leafB7 167 Rl167 Dl167) T167 M167 W167 4 (memB Lg167) 2 (unc0 T167 M167 W167) 2 2 = true := by decide +kernel
/-- everything the certificate asserts at p = 167 (no soundness claim here: this is the checked data) -/
theorem cert167 : repsOK 167 n167 Rl167 = true ∧ tabOK8 167 n167 T167 M167 W167 = true ∧
    wtBound 167 n167 2 WT2_167 = true ∧ wtBound 167 n167 3 WT3_167 = true ∧ wtBound 167 n167 6 WT6_167 = true ∧
    wtOKs 167 2 WT2_167 0 84 = true ∧ wtOKs 167 3 WT3_167 0 56 = true ∧ wtOKs 167 3 WT3_167 56 84 = true ∧
    wtOKs 167 6 WT6_167 0 3 = true ∧ wtOKs 167 6 WT6_167 3 6 = true ∧ wtOKs 167 6 WT6_167 6 9 = true ∧ wtOKs 167 6 WT6_167 9 12 = true ∧ wtOKs 167 6 WT6_167 12 15 = true ∧ wtOKs 167 6 WT6_167 15 18 = true ∧ wtOKs 167 6 WT6_167 18 21 = true ∧ wtOKs 167 6 WT6_167 21 24 = true ∧ wtOKs 167 6 WT6_167 24 27 = true ∧ wtOKs 167 6 WT6_167 27 30 = true ∧ wtOKs 167 6 WT6_167 30 33 = true ∧ wtOKs 167 6 WT6_167 33 36 = true ∧ wtOKs 167 6 WT6_167 36 39 = true ∧ wtOKs 167 6 WT6_167 39 42 = true ∧ wtOKs 167 6 WT6_167 42 45 = true ∧ wtOKs 167 6 WT6_167 45 48 = true ∧ wtOKs 167 6 WT6_167 48 51 = true ∧ wtOKs 167 6 WT6_167 51 54 = true ∧ wtOKs 167 6 WT6_167 54 57 = true ∧ wtOKs 167 6 WT6_167 57 60 = true ∧ wtOKs 167 6 WT6_167 60 63 = true ∧ wtOKs 167 6 WT6_167 63 66 = true ∧ wtOKs 167 6 WT6_167 66 69 = true ∧ wtOKs 167 6 WT6_167 69 72 = true ∧ wtOKs 167 6 WT6_167 72 75 = true ∧ wtOKs 167 6 WT6_167 75 78 = true ∧ wtOKs 167 6 WT6_167 78 81 = true ∧ wtOKs 167 6 WT6_167 81 84 = true ∧
    repOKA shapesN 167 WT2_167 WT3_167 WT6_167 (Rl167.getD 0 []) = true ∧
    repOKA shapesN 167 WT2_167 WT3_167 WT6_167 (Rl167.getD 1 []) = true ∧
    repOKA shapesN 167 WT2_167 WT3_167 WT6_167 (Rl167.getD 2 []) = true ∧
    repOKA shapesN 167 WT2_167 WT3_167 WT6_167 (Rl167.getD 3 []) = true ∧
    repOKA shapesN 167 WT2_167 WT3_167 WT6_167 (Rl167.getD 4 []) = true ∧
    repOKA shapesN 167 WT2_167 WT3_167 WT6_167 (Rl167.getD 5 []) = true ∧
    topG (leafB7 167 Rl167 Dl167) T167 M167 W167 4 (memB Lg167) 2 (unc0 T167 M167 W167) 2 2 = true ∧
    (∀ x ∈ Lg167, dfsG (leafB7 167 Rl167 Dl167) T167 M167 W167 4 x.1 x.2.1 x.2.2 = true) :=
  ⟨repsOK167, tabT167, tabB2_167, tabB3_167, tabB6_167, tabW2_167_0, tabW3_167_0, tabW3_167_56, tabW6_167_0, tabW6_167_3, tabW6_167_6, tabW6_167_9, tabW6_167_12, tabW6_167_15, tabW6_167_18, tabW6_167_21, tabW6_167_24, tabW6_167_27, tabW6_167_30, tabW6_167_33, tabW6_167_36, tabW6_167_39, tabW6_167_42, tabW6_167_45, tabW6_167_48, tabW6_167_51, tabW6_167_54, tabW6_167_57, tabW6_167_60, tabW6_167_63, tabW6_167_66, tabW6_167_69, tabW6_167_72, tabW6_167_75, tabW6_167_78, tabW6_167_81, rep167_0, rep167_1, rep167_2, rep167_3, rep167_4, rep167_5, top167, hL167⟩
end K7B
#print axioms K7B.cert167
