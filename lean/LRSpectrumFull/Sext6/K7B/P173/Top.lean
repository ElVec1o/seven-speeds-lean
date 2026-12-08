import LRSpectrumFull.Sext6.K7B.P173.Tab
import LRSpectrumFull.Sext6.K7B.P173.TabB
import LRSpectrumFull.Sext6.K7B.P173.RepsOK
import LRSpectrumFull.Sext6.K7B.P173.Tab2_0
import LRSpectrumFull.Sext6.K7B.P173.Tab3_0
import LRSpectrumFull.Sext6.K7B.P173.Tab3_1
import LRSpectrumFull.Sext6.K7B.P173.Tab6_0
import LRSpectrumFull.Sext6.K7B.P173.Tab6_1
import LRSpectrumFull.Sext6.K7B.P173.Tab6_2
import LRSpectrumFull.Sext6.K7B.P173.Tab6_3
import LRSpectrumFull.Sext6.K7B.P173.Tab6_4
import LRSpectrumFull.Sext6.K7B.P173.Tab6_5
import LRSpectrumFull.Sext6.K7B.P173.Tab6_6
import LRSpectrumFull.Sext6.K7B.P173.Tab6_7
import LRSpectrumFull.Sext6.K7B.P173.Tab6_8
import LRSpectrumFull.Sext6.K7B.P173.Tab6_9
import LRSpectrumFull.Sext6.K7B.P173.Tab6_10
import LRSpectrumFull.Sext6.K7B.P173.Tab6_11
import LRSpectrumFull.Sext6.K7B.P173.Tab6_12
import LRSpectrumFull.Sext6.K7B.P173.Tab6_13
import LRSpectrumFull.Sext6.K7B.P173.Tab6_14
import LRSpectrumFull.Sext6.K7B.P173.Tab6_15
import LRSpectrumFull.Sext6.K7B.P173.Tab6_16
import LRSpectrumFull.Sext6.K7B.P173.Tab6_17
import LRSpectrumFull.Sext6.K7B.P173.Tab6_18
import LRSpectrumFull.Sext6.K7B.P173.Tab6_19
import LRSpectrumFull.Sext6.K7B.P173.Tab6_20
import LRSpectrumFull.Sext6.K7B.P173.Tab6_21
import LRSpectrumFull.Sext6.K7B.P173.Tab6_22
import LRSpectrumFull.Sext6.K7B.P173.Tab6_23
import LRSpectrumFull.Sext6.K7B.P173.Tab6_24
import LRSpectrumFull.Sext6.K7B.P173.Tab6_25
import LRSpectrumFull.Sext6.K7B.P173.Tab6_26
import LRSpectrumFull.Sext6.K7B.P173.Tab6_27
import LRSpectrumFull.Sext6.K7B.P173.Tab6_28
import LRSpectrumFull.Sext6.K7B.P173.R0
import LRSpectrumFull.Sext6.K7B.P173.G0
import LRSpectrumFull.Sext6.K7B.P173.G1
import LRSpectrumFull.Sext6.K7B.P173.G2
import LRSpectrumFull.Sext6.K7B.P173.G3
import LRSpectrumFull.Sext6.K7B.P173.G4
import LRSpectrumFull.Sext6.K7B.P173.G5
import LRSpectrumFull.Sext6.K7B.P173.G6
namespace K7B
open KC
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
theorem hL173 : ∀ x ∈ Lg173, dfsG (leafB7 173 Rl173 Dl173) T173 M173 W173 4 x.1 x.2.1 x.2.2 = true := by
  intro x hx
  simp only [Lg173, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g173_0
  · exact g173_1
  · exact g173_2
  · exact g173_3
  · exact g173_4
  · exact g173_5
  · exact g173_6
  · exact g173_7
  · exact g173_8
  · exact g173_9
  · exact g173_10
  · exact g173_11
  · exact g173_12
  · exact g173_13
  · exact g173_14
  · exact g173_15
  · exact g173_16
  · exact g173_17
  · exact g173_18
  · exact g173_19
  · exact g173_20
  · exact g173_21
  · exact g173_22
  · exact g173_23
  · exact g173_24
  · exact g173_25
  · exact g173_26
  · exact g173_27
  · exact g173_28
  · exact g173_29
  · exact g173_30
  · exact g173_31
  · exact g173_32
  · exact g173_33
  · exact g173_34
  · exact g173_35
  · exact g173_36
  · exact g173_37
  · exact g173_38
  · exact g173_39
  · exact g173_40
  · exact g173_41
  · exact g173_42
  · exact g173_43
  · exact g173_44
  · exact g173_45
  · exact g173_46
  · exact g173_47
  · exact g173_48
  · exact g173_49
  · exact g173_50
  · exact g173_51
  · exact g173_52
  · exact g173_53
  · exact g173_54
  · exact g173_55
  · exact g173_56
  · exact g173_57
  · exact g173_58
  · exact g173_59
  · exact g173_60
  · exact g173_61
  · exact g173_62
  · exact g173_63
  · exact g173_64
  · exact g173_65
  · exact g173_66
  · exact g173_67
  · exact g173_68
  · exact g173_69
  · exact g173_70
  · exact g173_71
  · exact g173_72
  · exact g173_73
  · exact g173_74
  · exact g173_75
  · exact g173_76
  · exact g173_77
  · exact g173_78
  · exact g173_79
  · exact g173_80
  · exact g173_81
  · exact g173_82
  · exact g173_83
  · exact g173_84
  · exact g173_85
  · exact g173_86
  · exact g173_87
  · exact g173_88
  · exact g173_89
  · exact g173_90
  · exact g173_91
  · exact g173_92
  · exact g173_93
  · exact g173_94
  · exact g173_95
  · exact g173_96
  · exact g173_97
  · exact g173_98
  · exact g173_99
  · exact g173_100
  · exact g173_101
  · exact g173_102
  · exact g173_103
  · exact g173_104
  · exact g173_105
  · exact g173_106
  · exact g173_107
  · exact g173_108
  · exact g173_109
  · exact g173_110
  · exact g173_111
  · exact g173_112
  · exact g173_113
  · exact g173_114
  · exact g173_115
  · exact g173_116
  · exact g173_117
  · exact g173_118
  · exact g173_119
  · exact g173_120
  · exact g173_121
  · exact g173_122
  · exact g173_123
  · exact g173_124
  · exact g173_125
  · exact g173_126
  · exact g173_127
  · exact g173_128
  · exact g173_129
  · exact g173_130
  · exact g173_131
  · exact g173_132
  · exact g173_133
  · exact g173_134
  · exact g173_135
  · exact g173_136
  · exact g173_137
  · exact g173_138
  · exact g173_139
  · exact g173_140
  · exact g173_141
  · exact g173_142
  · exact g173_143
  · exact g173_144
  · exact g173_145
  · exact g173_146
  · exact g173_147
  · exact g173_148
  · exact g173_149
  · exact g173_150
  · exact g173_151
  · exact g173_152
  · exact g173_153
  · exact g173_154
  · exact g173_155
  · exact g173_156
  · exact g173_157
  · exact g173_158
  · exact g173_159
  · exact g173_160
  · exact g173_161
  · exact g173_162
  · exact g173_163
  · exact g173_164
  · exact g173_165
  · exact g173_166
  · exact g173_167
  · exact g173_168
  · exact g173_169
  · exact g173_170
  · exact g173_171
  · exact g173_172
  · exact g173_173
  · exact g173_174
  · exact g173_175
  · exact g173_176
  · exact g173_177
  · exact g173_178
  · exact g173_179
  · exact g173_180
  · exact g173_181
  · exact g173_182
  · exact g173_183
  · exact g173_184
  · exact g173_185
  · exact g173_186
  · exact g173_187
  · exact g173_188
  · exact g173_189
  · exact g173_190
  · exact g173_191
  · exact g173_192
  · exact g173_193
  · exact g173_194
  · exact g173_195
  · exact g173_196
  · exact g173_197
  · exact g173_198
  · exact g173_199
  · exact g173_200
  · exact g173_201
  · exact g173_202
  · exact g173_203
  · exact g173_204
  · exact g173_205
  · exact g173_206
  · exact g173_207
  · exact g173_208
  · exact g173_209
  · exact g173_210
  · exact g173_211
  · exact g173_212
  · exact g173_213
  · exact g173_214
  · exact g173_215
  · exact g173_216
  · exact g173_217
  · exact g173_218
  · exact g173_219
  · exact g173_220
  · exact g173_221
  · exact g173_222
  · exact g173_223
  · exact g173_224
  · exact g173_225
  · exact g173_226
  · exact g173_227
  · exact g173_228
  · exact g173_229
  · exact g173_230
  · exact g173_231
  · exact g173_232
  · exact g173_233
  · exact g173_234
  · exact g173_235
  · exact g173_236
  · exact g173_237
  · exact g173_238
  · exact g173_239
  · exact g173_240
  · exact g173_241
  · exact g173_242
  · exact g173_243
  · exact g173_244
  · exact g173_245
  · exact g173_246
  · exact g173_247
  · exact g173_248
  · exact g173_249
  · exact g173_250
  · exact g173_251
  · exact g173_252
  · exact g173_253
  · exact g173_254
  · exact g173_255
  · exact g173_256
  · exact g173_257
  · exact g173_258
  · exact g173_259
  · exact g173_260
  · exact g173_261
  · exact g173_262
  · exact g173_263
  · exact g173_264
  · exact g173_265
  · exact g173_266
  · exact g173_267
  · exact g173_268
  · exact g173_269
  · exact g173_270
  · exact g173_271
  · exact g173_272
  · exact g173_273
  · exact g173_274
  · exact g173_275
  · exact g173_276
  · exact g173_277
  · exact g173_278
  · exact g173_279
  · exact g173_280
  · exact g173_281
  · exact g173_282
  · exact g173_283
  · exact g173_284
  · exact g173_285
  · exact g173_286
  · exact g173_287
  · exact g173_288
  · exact g173_289
  · exact g173_290
  · exact g173_291
  · exact g173_292
  · exact g173_293
  · exact g173_294
  · exact g173_295
  · exact g173_296
  · exact g173_297
  · exact g173_298
  · exact g173_299
  · exact g173_300
  · exact g173_301
  · exact g173_302
  · exact g173_303
  · exact g173_304
  · exact g173_305
  · exact g173_306
  · exact g173_307
  · exact g173_308
  · exact g173_309
  · exact g173_310
  · exact g173_311
  · exact g173_312
  · exact g173_313
  · exact g173_314
  · exact g173_315
  · exact g173_316
  · exact g173_317
  · exact g173_318
  · exact g173_319
  · exact g173_320
  · exact g173_321
  · exact g173_322
  · exact g173_323
  · exact g173_324
  · exact g173_325
  · exact g173_326
  · exact g173_327
  · exact g173_328
  · exact g173_329
  · exact g173_330
  · exact g173_331
  · exact g173_332
  · exact g173_333
  · exact g173_334
  · exact g173_335
  · exact g173_336
  · exact g173_337
  · exact g173_338
  · exact g173_339
  · exact g173_340
  · exact g173_341
  · exact g173_342
  · exact g173_343
  · exact g173_344
  · exact g173_345
  · exact g173_346
  · exact g173_347
  · exact g173_348
  · exact g173_349
  · exact g173_350
  · exact g173_351
  · exact g173_352
  · exact g173_353
  · exact g173_354
  · exact g173_355
theorem top173 : topG (leafB7 173 Rl173 Dl173) T173 M173 W173 4 (memB Lg173) 2 (unc0 T173 M173 W173) 2 2 = true := by decide +kernel
/-- everything the certificate asserts at p = 173 (no soundness claim here: this is the checked data) -/
theorem cert173 : repsOK 173 n173 Rl173 = true ∧ tabOK8 173 n173 T173 M173 W173 = true ∧
    wtBound 173 n173 2 WT2_173 = true ∧ wtBound 173 n173 3 WT3_173 = true ∧ wtBound 173 n173 6 WT6_173 = true ∧
    wtOKs 173 2 WT2_173 0 87 = true ∧ wtOKs 173 3 WT3_173 0 50 = true ∧ wtOKs 173 3 WT3_173 50 87 = true ∧
    wtOKs 173 6 WT6_173 0 3 = true ∧ wtOKs 173 6 WT6_173 3 6 = true ∧ wtOKs 173 6 WT6_173 6 9 = true ∧ wtOKs 173 6 WT6_173 9 12 = true ∧ wtOKs 173 6 WT6_173 12 15 = true ∧ wtOKs 173 6 WT6_173 15 18 = true ∧ wtOKs 173 6 WT6_173 18 21 = true ∧ wtOKs 173 6 WT6_173 21 24 = true ∧ wtOKs 173 6 WT6_173 24 27 = true ∧ wtOKs 173 6 WT6_173 27 30 = true ∧ wtOKs 173 6 WT6_173 30 33 = true ∧ wtOKs 173 6 WT6_173 33 36 = true ∧ wtOKs 173 6 WT6_173 36 39 = true ∧ wtOKs 173 6 WT6_173 39 42 = true ∧ wtOKs 173 6 WT6_173 42 45 = true ∧ wtOKs 173 6 WT6_173 45 48 = true ∧ wtOKs 173 6 WT6_173 48 51 = true ∧ wtOKs 173 6 WT6_173 51 54 = true ∧ wtOKs 173 6 WT6_173 54 57 = true ∧ wtOKs 173 6 WT6_173 57 60 = true ∧ wtOKs 173 6 WT6_173 60 63 = true ∧ wtOKs 173 6 WT6_173 63 66 = true ∧ wtOKs 173 6 WT6_173 66 69 = true ∧ wtOKs 173 6 WT6_173 69 72 = true ∧ wtOKs 173 6 WT6_173 72 75 = true ∧ wtOKs 173 6 WT6_173 75 78 = true ∧ wtOKs 173 6 WT6_173 78 81 = true ∧ wtOKs 173 6 WT6_173 81 84 = true ∧ wtOKs 173 6 WT6_173 84 87 = true ∧
    repOKA shapesN 173 WT2_173 WT3_173 WT6_173 (Rl173.getD 0 []) = true ∧
    repOKA shapesN 173 WT2_173 WT3_173 WT6_173 (Rl173.getD 1 []) = true ∧
    repOKA shapesN 173 WT2_173 WT3_173 WT6_173 (Rl173.getD 2 []) = true ∧
    repOKA shapesN 173 WT2_173 WT3_173 WT6_173 (Rl173.getD 3 []) = true ∧
    repOKA shapesN 173 WT2_173 WT3_173 WT6_173 (Rl173.getD 4 []) = true ∧
    repOKA shapesN 173 WT2_173 WT3_173 WT6_173 (Rl173.getD 5 []) = true ∧
    repOKA shapesN 173 WT2_173 WT3_173 WT6_173 (Rl173.getD 6 []) = true ∧
    topG (leafB7 173 Rl173 Dl173) T173 M173 W173 4 (memB Lg173) 2 (unc0 T173 M173 W173) 2 2 = true ∧
    (∀ x ∈ Lg173, dfsG (leafB7 173 Rl173 Dl173) T173 M173 W173 4 x.1 x.2.1 x.2.2 = true) :=
  ⟨repsOK173, tabT173, tabB2_173, tabB3_173, tabB6_173, tabW2_173_0, tabW3_173_0, tabW3_173_50, tabW6_173_0, tabW6_173_3, tabW6_173_6, tabW6_173_9, tabW6_173_12, tabW6_173_15, tabW6_173_18, tabW6_173_21, tabW6_173_24, tabW6_173_27, tabW6_173_30, tabW6_173_33, tabW6_173_36, tabW6_173_39, tabW6_173_42, tabW6_173_45, tabW6_173_48, tabW6_173_51, tabW6_173_54, tabW6_173_57, tabW6_173_60, tabW6_173_63, tabW6_173_66, tabW6_173_69, tabW6_173_72, tabW6_173_75, tabW6_173_78, tabW6_173_81, tabW6_173_84, rep173_0, rep173_1, rep173_2, rep173_3, rep173_4, rep173_5, rep173_6, top173, hL173⟩
end K7B
#print axioms K7B.cert173
