import T17.MapPackedTargets13
import T17.MapBatch13_000
import T17.MapBatch13_001
import T17.MapBatch13_002
import T17.MapBatch13_003
import T17.MapBatch13_004
import T17.MapBatch13_005
import T17.MapBatch13_006
import T17.MapBatch13_007
import T17.MapBatch13_008
import T17.MapBatch13_009
import T17.MapBatch13_010
import T17.MapBatch13_011
import T17.MapBatch13_012
import T17.MapBatch13_013
import T17.MapBatch13_014
import T17.MapBatch13_015
import T17.MapBatch13_016
import T17.MapBatch13_017
import T17.MapBatch13_018
import T17.MapBatch13_019
import T17.MapBatch13_020
import T17.MapBatch13_021
import T17.MapBatch13_022
import T17.MapBatch13_023
import T17.MapBatch13_024
import T17.MapBatch13_025
import T17.MapBatch13_026
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
def input13 : List Row := [data13_0, data13_1, data13_2, data13_3, data13_4, data13_5, data13_6, data13_7, data13_8, data13_9, data13_10, data13_11, data13_12, data13_13, data13_14, data13_15, data13_16, data13_17, data13_18, data13_19, data13_20, data13_21, data13_22, data13_23, data13_24, data13_25, data13_26, data13_27, data13_28, data13_29, data13_30, data13_31, data13_32, data13_33, data13_34, data13_35, data13_36, data13_37, data13_38, data13_39, data13_40, data13_41, data13_42, data13_43, data13_44, data13_45, data13_46, data13_47, data13_48, data13_49, data13_50, data13_51, data13_52, data13_53, data13_54, data13_55, data13_56, data13_57, data13_58, data13_59, data13_60, data13_61, data13_62, data13_63, data13_64, data13_65, data13_66, data13_67, data13_68, data13_69, data13_70, data13_71, data13_72, data13_73, data13_74, data13_75, data13_76, data13_77, data13_78, data13_79, data13_80, data13_81, data13_82, data13_83, data13_84, data13_85, data13_86, data13_87, data13_88, data13_89, data13_90, data13_91, data13_92, data13_93, data13_94, data13_95, data13_96, data13_97, data13_98, data13_99, data13_100, data13_101, data13_102, data13_103, data13_104, data13_105, data13_106, data13_107, data13_108, data13_109, data13_110, data13_111, data13_112, data13_113, data13_114, data13_115, data13_116, data13_117, data13_118, data13_119, data13_120, data13_121, data13_122, data13_123, data13_124, data13_125, data13_126, data13_127, data13_128, data13_129, data13_130, data13_131, data13_132, data13_133, data13_134, data13_135, data13_136, data13_137, data13_138, data13_139, data13_140, data13_141, data13_142, data13_143, data13_144, data13_145, data13_146, data13_147, data13_148, data13_149, data13_150, data13_151, data13_152, data13_153, data13_154, data13_155, data13_156, data13_157, data13_158, data13_159, data13_160, data13_161, data13_162, data13_163, data13_164, data13_165, data13_166, data13_167, data13_168, data13_169, data13_170, data13_171, data13_172, data13_173, data13_174, data13_175, data13_176, data13_177, data13_178, data13_179, data13_180, data13_181, data13_182, data13_183, data13_184, data13_185, data13_186, data13_187, data13_188, data13_189, data13_190, data13_191, data13_192, data13_193, data13_194, data13_195, data13_196, data13_197, data13_198, data13_199, data13_200, data13_201, data13_202, data13_203, data13_204, data13_205, data13_206, data13_207, data13_208, data13_209, data13_210, data13_211, data13_212, data13_213, data13_214, data13_215, data13_216, data13_217, data13_218, data13_219, data13_220, data13_221, data13_222, data13_223, data13_224, data13_225, data13_226, data13_227, data13_228, data13_229, data13_230, data13_231, data13_232, data13_233, data13_234, data13_235, data13_236, data13_237, data13_238, data13_239, data13_240, data13_241, data13_242, data13_243, data13_244, data13_245, data13_246, data13_247, data13_248, data13_249, data13_250, data13_251, data13_252, data13_253, data13_254, data13_255, data13_256, data13_257, data13_258, data13_259, data13_260, data13_261, data13_262, data13_263, data13_264, data13_265, data13_266, data13_267, data13_268, data13_269, data13_270, data13_271, data13_272, data13_273, data13_274, data13_275, data13_276, data13_277, data13_278, data13_279, data13_280, data13_281, data13_282, data13_283, data13_284, data13_285, data13_286, data13_287, data13_288, data13_289, data13_290, data13_291, data13_292, data13_293, data13_294, data13_295, data13_296, data13_297, data13_298, data13_299, data13_300, data13_301, data13_302, data13_303, data13_304, data13_305, data13_306, data13_307, data13_308, data13_309, data13_310, data13_311, data13_312]

private theorem onCons {x : Row} {l : List Row}
    (a : fastRow output13 13 x = true) (b : allList (fastRow output13 13) l = true) :
    allList (fastRow output13 13) (x::l) = true := Bool.and_eq_true_iff.mpr ⟨a,b⟩
theorem accepted13 : allList (fastRow output13 13) input13 = true :=
  onCons batch13_0 (
  onCons batch13_1 (
  onCons batch13_2 (
  onCons batch13_3 (
  onCons batch13_4 (
  onCons batch13_5 (
  onCons batch13_6 (
  onCons batch13_7 (
  onCons batch13_8 (
  onCons batch13_9 (
  onCons batch13_10 (
  onCons batch13_11 (
  onCons batch13_12 (
  onCons batch13_13 (
  onCons batch13_14 (
  onCons batch13_15 (
  onCons batch13_16 (
  onCons batch13_17 (
  onCons batch13_18 (
  onCons batch13_19 (
  onCons batch13_20 (
  onCons batch13_21 (
  onCons batch13_22 (
  onCons batch13_23 (
  onCons batch13_24 (
  onCons batch13_25 (
  onCons batch13_26 (
  onCons batch13_27 (
  onCons batch13_28 (
  onCons batch13_29 (
  onCons batch13_30 (
  onCons batch13_31 (
  onCons batch13_32 (
  onCons batch13_33 (
  onCons batch13_34 (
  onCons batch13_35 (
  onCons batch13_36 (
  onCons batch13_37 (
  onCons batch13_38 (
  onCons batch13_39 (
  onCons batch13_40 (
  onCons batch13_41 (
  onCons batch13_42 (
  onCons batch13_43 (
  onCons batch13_44 (
  onCons batch13_45 (
  onCons batch13_46 (
  onCons batch13_47 (
  onCons batch13_48 (
  onCons batch13_49 (
  onCons batch13_50 (
  onCons batch13_51 (
  onCons batch13_52 (
  onCons batch13_53 (
  onCons batch13_54 (
  onCons batch13_55 (
  onCons batch13_56 (
  onCons batch13_57 (
  onCons batch13_58 (
  onCons batch13_59 (
  onCons batch13_60 (
  onCons batch13_61 (
  onCons batch13_62 (
  onCons batch13_63 (
  onCons batch13_64 (
  onCons batch13_65 (
  onCons batch13_66 (
  onCons batch13_67 (
  onCons batch13_68 (
  onCons batch13_69 (
  onCons batch13_70 (
  onCons batch13_71 (
  onCons batch13_72 (
  onCons batch13_73 (
  onCons batch13_74 (
  onCons batch13_75 (
  onCons batch13_76 (
  onCons batch13_77 (
  onCons batch13_78 (
  onCons batch13_79 (
  onCons batch13_80 (
  onCons batch13_81 (
  onCons batch13_82 (
  onCons batch13_83 (
  onCons batch13_84 (
  onCons batch13_85 (
  onCons batch13_86 (
  onCons batch13_87 (
  onCons batch13_88 (
  onCons batch13_89 (
  onCons batch13_90 (
  onCons batch13_91 (
  onCons batch13_92 (
  onCons batch13_93 (
  onCons batch13_94 (
  onCons batch13_95 (
  onCons batch13_96 (
  onCons batch13_97 (
  onCons batch13_98 (
  onCons batch13_99 (
  onCons batch13_100 (
  onCons batch13_101 (
  onCons batch13_102 (
  onCons batch13_103 (
  onCons batch13_104 (
  onCons batch13_105 (
  onCons batch13_106 (
  onCons batch13_107 (
  onCons batch13_108 (
  onCons batch13_109 (
  onCons batch13_110 (
  onCons batch13_111 (
  onCons batch13_112 (
  onCons batch13_113 (
  onCons batch13_114 (
  onCons batch13_115 (
  onCons batch13_116 (
  onCons batch13_117 (
  onCons batch13_118 (
  onCons batch13_119 (
  onCons batch13_120 (
  onCons batch13_121 (
  onCons batch13_122 (
  onCons batch13_123 (
  onCons batch13_124 (
  onCons batch13_125 (
  onCons batch13_126 (
  onCons batch13_127 (
  onCons batch13_128 (
  onCons batch13_129 (
  onCons batch13_130 (
  onCons batch13_131 (
  onCons batch13_132 (
  onCons batch13_133 (
  onCons batch13_134 (
  onCons batch13_135 (
  onCons batch13_136 (
  onCons batch13_137 (
  onCons batch13_138 (
  onCons batch13_139 (
  onCons batch13_140 (
  onCons batch13_141 (
  onCons batch13_142 (
  onCons batch13_143 (
  onCons batch13_144 (
  onCons batch13_145 (
  onCons batch13_146 (
  onCons batch13_147 (
  onCons batch13_148 (
  onCons batch13_149 (
  onCons batch13_150 (
  onCons batch13_151 (
  onCons batch13_152 (
  onCons batch13_153 (
  onCons batch13_154 (
  onCons batch13_155 (
  onCons batch13_156 (
  onCons batch13_157 (
  onCons batch13_158 (
  onCons batch13_159 (
  onCons batch13_160 (
  onCons batch13_161 (
  onCons batch13_162 (
  onCons batch13_163 (
  onCons batch13_164 (
  onCons batch13_165 (
  onCons batch13_166 (
  onCons batch13_167 (
  onCons batch13_168 (
  onCons batch13_169 (
  onCons batch13_170 (
  onCons batch13_171 (
  onCons batch13_172 (
  onCons batch13_173 (
  onCons batch13_174 (
  onCons batch13_175 (
  onCons batch13_176 (
  onCons batch13_177 (
  onCons batch13_178 (
  onCons batch13_179 (
  onCons batch13_180 (
  onCons batch13_181 (
  onCons batch13_182 (
  onCons batch13_183 (
  onCons batch13_184 (
  onCons batch13_185 (
  onCons batch13_186 (
  onCons batch13_187 (
  onCons batch13_188 (
  onCons batch13_189 (
  onCons batch13_190 (
  onCons batch13_191 (
  onCons batch13_192 (
  onCons batch13_193 (
  onCons batch13_194 (
  onCons batch13_195 (
  onCons batch13_196 (
  onCons batch13_197 (
  onCons batch13_198 (
  onCons batch13_199 (
  onCons batch13_200 (
  onCons batch13_201 (
  onCons batch13_202 (
  onCons batch13_203 (
  onCons batch13_204 (
  onCons batch13_205 (
  onCons batch13_206 (
  onCons batch13_207 (
  onCons batch13_208 (
  onCons batch13_209 (
  onCons batch13_210 (
  onCons batch13_211 (
  onCons batch13_212 (
  onCons batch13_213 (
  onCons batch13_214 (
  onCons batch13_215 (
  onCons batch13_216 (
  onCons batch13_217 (
  onCons batch13_218 (
  onCons batch13_219 (
  onCons batch13_220 (
  onCons batch13_221 (
  onCons batch13_222 (
  onCons batch13_223 (
  onCons batch13_224 (
  onCons batch13_225 (
  onCons batch13_226 (
  onCons batch13_227 (
  onCons batch13_228 (
  onCons batch13_229 (
  onCons batch13_230 (
  onCons batch13_231 (
  onCons batch13_232 (
  onCons batch13_233 (
  onCons batch13_234 (
  onCons batch13_235 (
  onCons batch13_236 (
  onCons batch13_237 (
  onCons batch13_238 (
  onCons batch13_239 (
  onCons batch13_240 (
  onCons batch13_241 (
  onCons batch13_242 (
  onCons batch13_243 (
  onCons batch13_244 (
  onCons batch13_245 (
  onCons batch13_246 (
  onCons batch13_247 (
  onCons batch13_248 (
  onCons batch13_249 (
  onCons batch13_250 (
  onCons batch13_251 (
  onCons batch13_252 (
  onCons batch13_253 (
  onCons batch13_254 (
  onCons batch13_255 (
  onCons batch13_256 (
  onCons batch13_257 (
  onCons batch13_258 (
  onCons batch13_259 (
  onCons batch13_260 (
  onCons batch13_261 (
  onCons batch13_262 (
  onCons batch13_263 (
  onCons batch13_264 (
  onCons batch13_265 (
  onCons batch13_266 (
  onCons batch13_267 (
  onCons batch13_268 (
  onCons batch13_269 (
  onCons batch13_270 (
  onCons batch13_271 (
  onCons batch13_272 (
  onCons batch13_273 (
  onCons batch13_274 (
  onCons batch13_275 (
  onCons batch13_276 (
  onCons batch13_277 (
  onCons batch13_278 (
  onCons batch13_279 (
  onCons batch13_280 (
  onCons batch13_281 (
  onCons batch13_282 (
  onCons batch13_283 (
  onCons batch13_284 (
  onCons batch13_285 (
  onCons batch13_286 (
  onCons batch13_287 (
  onCons batch13_288 (
  onCons batch13_289 (
  onCons batch13_290 (
  onCons batch13_291 (
  onCons batch13_292 (
  onCons batch13_293 (
  onCons batch13_294 (
  onCons batch13_295 (
  onCons batch13_296 (
  onCons batch13_297 (
  onCons batch13_298 (
  onCons batch13_299 (
  onCons batch13_300 (
  onCons batch13_301 (
  onCons batch13_302 (
  onCons batch13_303 (
  onCons batch13_304 (
  onCons batch13_305 (
  onCons batch13_306 (
  onCons batch13_307 (
  onCons batch13_308 (
  onCons batch13_309 (
  onCons batch13_310 (
  onCons batch13_311 (
  onCons batch13_312 ((rfl : allList (fastRow output13 13) [] = true))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem checked13 : level 13 input13 output13 = true :=
  fast_sound (Bool.and_eq_true_iff.mpr ⟨layout13,accepted13⟩)
theorem complete13 : Exhausts 13 (input13.map Row.g) output13 :=
  level_sound checked13
end T17.Maps.Layers
#print axioms T17.Maps.Layers.complete13
