import LRSpectrumFull.Sext6.K7B.P163.Tab
import LRSpectrumFull.Sext6.K7B.P163.TabB
import LRSpectrumFull.Sext6.K7B.P163.RepsOK
import LRSpectrumFull.Sext6.K7B.P163.Tab2_0
import LRSpectrumFull.Sext6.K7B.P163.Tab3_0
import LRSpectrumFull.Sext6.K7B.P163.Tab3_1
import LRSpectrumFull.Sext6.K7B.P163.Tab6_0
import LRSpectrumFull.Sext6.K7B.P163.Tab6_1
import LRSpectrumFull.Sext6.K7B.P163.Tab6_2
import LRSpectrumFull.Sext6.K7B.P163.Tab6_3
import LRSpectrumFull.Sext6.K7B.P163.Tab6_4
import LRSpectrumFull.Sext6.K7B.P163.Tab6_5
import LRSpectrumFull.Sext6.K7B.P163.Tab6_6
import LRSpectrumFull.Sext6.K7B.P163.Tab6_7
import LRSpectrumFull.Sext6.K7B.P163.Tab6_8
import LRSpectrumFull.Sext6.K7B.P163.Tab6_9
import LRSpectrumFull.Sext6.K7B.P163.Tab6_10
import LRSpectrumFull.Sext6.K7B.P163.Tab6_11
import LRSpectrumFull.Sext6.K7B.P163.Tab6_12
import LRSpectrumFull.Sext6.K7B.P163.Tab6_13
import LRSpectrumFull.Sext6.K7B.P163.Tab6_14
import LRSpectrumFull.Sext6.K7B.P163.Tab6_15
import LRSpectrumFull.Sext6.K7B.P163.Tab6_16
import LRSpectrumFull.Sext6.K7B.P163.Tab6_17
import LRSpectrumFull.Sext6.K7B.P163.Tab6_18
import LRSpectrumFull.Sext6.K7B.P163.Tab6_19
import LRSpectrumFull.Sext6.K7B.P163.Tab6_20
import LRSpectrumFull.Sext6.K7B.P163.Tab6_21
import LRSpectrumFull.Sext6.K7B.P163.Tab6_22
import LRSpectrumFull.Sext6.K7B.P163.Tab6_23
import LRSpectrumFull.Sext6.K7B.P163.Tab6_24
import LRSpectrumFull.Sext6.K7B.P163.Tab6_25
import LRSpectrumFull.Sext6.K7B.P163.Tab6_26
import LRSpectrumFull.Sext6.K7B.P163.Tab6_27
import LRSpectrumFull.Sext6.K7B.P163.R0
import LRSpectrumFull.Sext6.K7B.P163.R1
import LRSpectrumFull.Sext6.K7B.P163.R2
import LRSpectrumFull.Sext6.K7B.P163.G0
import LRSpectrumFull.Sext6.K7B.P163.G1
import LRSpectrumFull.Sext6.K7B.P163.G2
import LRSpectrumFull.Sext6.K7B.P163.G3
import LRSpectrumFull.Sext6.K7B.P163.G4
import LRSpectrumFull.Sext6.K7B.P163.G5
namespace K7B
open KC
set_option maxRecDepth 200000
theorem hL163 : ∀ x ∈ Lg163, dfsG (leafB7 163 Rl163 Dl163) T163 M163 W163 4 x.1 x.2.1 x.2.2 = true := by
  intro x hx
  simp only [Lg163, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g163_0
  · exact g163_1
  · exact g163_2
  · exact g163_3
  · exact g163_4
  · exact g163_5
  · exact g163_6
  · exact g163_7
  · exact g163_8
  · exact g163_9
  · exact g163_10
  · exact g163_11
  · exact g163_12
  · exact g163_13
  · exact g163_14
  · exact g163_15
  · exact g163_16
  · exact g163_17
  · exact g163_18
  · exact g163_19
  · exact g163_20
  · exact g163_21
  · exact g163_22
  · exact g163_23
  · exact g163_24
  · exact g163_25
  · exact g163_26
  · exact g163_27
  · exact g163_28
  · exact g163_29
  · exact g163_30
  · exact g163_31
  · exact g163_32
  · exact g163_33
  · exact g163_34
  · exact g163_35
  · exact g163_36
  · exact g163_37
  · exact g163_38
  · exact g163_39
  · exact g163_40
  · exact g163_41
  · exact g163_42
  · exact g163_43
  · exact g163_44
  · exact g163_45
  · exact g163_46
  · exact g163_47
  · exact g163_48
  · exact g163_49
  · exact g163_50
  · exact g163_51
  · exact g163_52
  · exact g163_53
  · exact g163_54
  · exact g163_55
  · exact g163_56
  · exact g163_57
  · exact g163_58
  · exact g163_59
  · exact g163_60
  · exact g163_61
  · exact g163_62
  · exact g163_63
  · exact g163_64
  · exact g163_65
  · exact g163_66
  · exact g163_67
  · exact g163_68
  · exact g163_69
  · exact g163_70
  · exact g163_71
  · exact g163_72
  · exact g163_73
  · exact g163_74
  · exact g163_75
  · exact g163_76
  · exact g163_77
  · exact g163_78
  · exact g163_79
  · exact g163_80
  · exact g163_81
  · exact g163_82
  · exact g163_83
  · exact g163_84
  · exact g163_85
  · exact g163_86
  · exact g163_87
  · exact g163_88
  · exact g163_89
  · exact g163_90
  · exact g163_91
  · exact g163_92
  · exact g163_93
  · exact g163_94
  · exact g163_95
  · exact g163_96
  · exact g163_97
  · exact g163_98
  · exact g163_99
  · exact g163_100
  · exact g163_101
  · exact g163_102
  · exact g163_103
  · exact g163_104
  · exact g163_105
  · exact g163_106
  · exact g163_107
  · exact g163_108
  · exact g163_109
  · exact g163_110
  · exact g163_111
  · exact g163_112
  · exact g163_113
  · exact g163_114
  · exact g163_115
  · exact g163_116
  · exact g163_117
  · exact g163_118
  · exact g163_119
  · exact g163_120
  · exact g163_121
  · exact g163_122
  · exact g163_123
  · exact g163_124
  · exact g163_125
  · exact g163_126
  · exact g163_127
  · exact g163_128
  · exact g163_129
  · exact g163_130
  · exact g163_131
  · exact g163_132
  · exact g163_133
  · exact g163_134
  · exact g163_135
  · exact g163_136
  · exact g163_137
  · exact g163_138
  · exact g163_139
  · exact g163_140
  · exact g163_141
  · exact g163_142
  · exact g163_143
  · exact g163_144
  · exact g163_145
  · exact g163_146
  · exact g163_147
  · exact g163_148
  · exact g163_149
  · exact g163_150
  · exact g163_151
  · exact g163_152
  · exact g163_153
  · exact g163_154
  · exact g163_155
  · exact g163_156
  · exact g163_157
  · exact g163_158
  · exact g163_159
  · exact g163_160
  · exact g163_161
  · exact g163_162
  · exact g163_163
  · exact g163_164
  · exact g163_165
  · exact g163_166
  · exact g163_167
  · exact g163_168
  · exact g163_169
  · exact g163_170
  · exact g163_171
  · exact g163_172
  · exact g163_173
  · exact g163_174
  · exact g163_175
  · exact g163_176
  · exact g163_177
  · exact g163_178
  · exact g163_179
  · exact g163_180
  · exact g163_181
  · exact g163_182
  · exact g163_183
  · exact g163_184
  · exact g163_185
  · exact g163_186
  · exact g163_187
  · exact g163_188
  · exact g163_189
  · exact g163_190
  · exact g163_191
  · exact g163_192
  · exact g163_193
  · exact g163_194
  · exact g163_195
  · exact g163_196
  · exact g163_197
  · exact g163_198
  · exact g163_199
  · exact g163_200
  · exact g163_201
  · exact g163_202
  · exact g163_203
  · exact g163_204
  · exact g163_205
  · exact g163_206
  · exact g163_207
  · exact g163_208
  · exact g163_209
  · exact g163_210
  · exact g163_211
  · exact g163_212
  · exact g163_213
  · exact g163_214
  · exact g163_215
  · exact g163_216
  · exact g163_217
  · exact g163_218
  · exact g163_219
  · exact g163_220
  · exact g163_221
  · exact g163_222
  · exact g163_223
  · exact g163_224
  · exact g163_225
  · exact g163_226
  · exact g163_227
  · exact g163_228
  · exact g163_229
  · exact g163_230
  · exact g163_231
  · exact g163_232
  · exact g163_233
  · exact g163_234
  · exact g163_235
  · exact g163_236
  · exact g163_237
  · exact g163_238
  · exact g163_239
  · exact g163_240
  · exact g163_241
  · exact g163_242
  · exact g163_243
  · exact g163_244
  · exact g163_245
  · exact g163_246
  · exact g163_247
  · exact g163_248
  · exact g163_249
  · exact g163_250
  · exact g163_251
  · exact g163_252
  · exact g163_253
  · exact g163_254
  · exact g163_255
  · exact g163_256
  · exact g163_257
  · exact g163_258
  · exact g163_259
  · exact g163_260
  · exact g163_261
  · exact g163_262
  · exact g163_263
  · exact g163_264
  · exact g163_265
  · exact g163_266
  · exact g163_267
  · exact g163_268
  · exact g163_269
  · exact g163_270
  · exact g163_271
  · exact g163_272
  · exact g163_273
  · exact g163_274
  · exact g163_275
  · exact g163_276
  · exact g163_277
  · exact g163_278
  · exact g163_279
  · exact g163_280
  · exact g163_281
  · exact g163_282
  · exact g163_283
  · exact g163_284
  · exact g163_285
  · exact g163_286
  · exact g163_287
  · exact g163_288
  · exact g163_289
  · exact g163_290
  · exact g163_291
  · exact g163_292
  · exact g163_293
  · exact g163_294
  · exact g163_295
  · exact g163_296
  · exact g163_297
  · exact g163_298
  · exact g163_299
  · exact g163_300
  · exact g163_301
  · exact g163_302
  · exact g163_303
  · exact g163_304
  · exact g163_305
  · exact g163_306
  · exact g163_307
  · exact g163_308
  · exact g163_309
  · exact g163_310
  · exact g163_311
  · exact g163_312
  · exact g163_313
  · exact g163_314
  · exact g163_315
  · exact g163_316
  · exact g163_317
  · exact g163_318
  · exact g163_319
  · exact g163_320
  · exact g163_321
  · exact g163_322
  · exact g163_323
  · exact g163_324
  · exact g163_325
  · exact g163_326
  · exact g163_327
  · exact g163_328
  · exact g163_329
  · exact g163_330
  · exact g163_331
  · exact g163_332
theorem top163 : topG (leafB7 163 Rl163 Dl163) T163 M163 W163 4 (memB Lg163) 2 (unc0 T163 M163 W163) 2 2 = true := by decide +kernel
/-- everything the certificate asserts at p = 163 (no soundness claim here: this is the checked data) -/
theorem cert163 : repsOK 163 n163 Rl163 = true ∧ tabOK8 163 n163 T163 M163 W163 = true ∧
    wtBound 163 n163 2 WT2_163 = true ∧ wtBound 163 n163 3 WT3_163 = true ∧ wtBound 163 n163 6 WT6_163 = true ∧
    wtOKs 163 2 WT2_163 0 82 = true ∧ wtOKs 163 3 WT3_163 0 60 = true ∧ wtOKs 163 3 WT3_163 60 82 = true ∧
    wtOKs 163 6 WT6_163 0 3 = true ∧ wtOKs 163 6 WT6_163 3 6 = true ∧ wtOKs 163 6 WT6_163 6 9 = true ∧ wtOKs 163 6 WT6_163 9 12 = true ∧ wtOKs 163 6 WT6_163 12 15 = true ∧ wtOKs 163 6 WT6_163 15 18 = true ∧ wtOKs 163 6 WT6_163 18 21 = true ∧ wtOKs 163 6 WT6_163 21 24 = true ∧ wtOKs 163 6 WT6_163 24 27 = true ∧ wtOKs 163 6 WT6_163 27 30 = true ∧ wtOKs 163 6 WT6_163 30 33 = true ∧ wtOKs 163 6 WT6_163 33 36 = true ∧ wtOKs 163 6 WT6_163 36 39 = true ∧ wtOKs 163 6 WT6_163 39 42 = true ∧ wtOKs 163 6 WT6_163 42 45 = true ∧ wtOKs 163 6 WT6_163 45 48 = true ∧ wtOKs 163 6 WT6_163 48 51 = true ∧ wtOKs 163 6 WT6_163 51 54 = true ∧ wtOKs 163 6 WT6_163 54 57 = true ∧ wtOKs 163 6 WT6_163 57 60 = true ∧ wtOKs 163 6 WT6_163 60 63 = true ∧ wtOKs 163 6 WT6_163 63 66 = true ∧ wtOKs 163 6 WT6_163 66 69 = true ∧ wtOKs 163 6 WT6_163 69 72 = true ∧ wtOKs 163 6 WT6_163 72 75 = true ∧ wtOKs 163 6 WT6_163 75 78 = true ∧ wtOKs 163 6 WT6_163 78 81 = true ∧ wtOKs 163 6 WT6_163 81 82 = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 0 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 1 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 2 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 3 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 4 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 5 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 6 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 7 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 8 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 9 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 10 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 11 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 12 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 13 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 14 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 15 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 16 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 17 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 18 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 19 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 20 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 21 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 22 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 23 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 24 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 25 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 26 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 27 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 28 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 29 []) = true ∧
    repOKA shapesN 163 WT2_163 WT3_163 WT6_163 (Rl163.getD 30 []) = true ∧
    topG (leafB7 163 Rl163 Dl163) T163 M163 W163 4 (memB Lg163) 2 (unc0 T163 M163 W163) 2 2 = true ∧
    (∀ x ∈ Lg163, dfsG (leafB7 163 Rl163 Dl163) T163 M163 W163 4 x.1 x.2.1 x.2.2 = true) :=
  ⟨repsOK163, tabT163, tabB2_163, tabB3_163, tabB6_163, tabW2_163_0, tabW3_163_0, tabW3_163_60, tabW6_163_0, tabW6_163_3, tabW6_163_6, tabW6_163_9, tabW6_163_12, tabW6_163_15, tabW6_163_18, tabW6_163_21, tabW6_163_24, tabW6_163_27, tabW6_163_30, tabW6_163_33, tabW6_163_36, tabW6_163_39, tabW6_163_42, tabW6_163_45, tabW6_163_48, tabW6_163_51, tabW6_163_54, tabW6_163_57, tabW6_163_60, tabW6_163_63, tabW6_163_66, tabW6_163_69, tabW6_163_72, tabW6_163_75, tabW6_163_78, tabW6_163_81, rep163_0, rep163_1, rep163_2, rep163_3, rep163_4, rep163_5, rep163_6, rep163_7, rep163_8, rep163_9, rep163_10, rep163_11, rep163_12, rep163_13, rep163_14, rep163_15, rep163_16, rep163_17, rep163_18, rep163_19, rep163_20, rep163_21, rep163_22, rep163_23, rep163_24, rep163_25, rep163_26, rep163_27, rep163_28, rep163_29, rep163_30, top163, hL163⟩
end K7B
#print axioms K7B.cert163
