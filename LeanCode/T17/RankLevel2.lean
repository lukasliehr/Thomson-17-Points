import T17.RankD2R0
import T17.RankD2R1
import T17.RankD2R8
import T17.RankD2R16
import T17.RankD2R24
import T17.RankD2R32
import T17.RankD2R40
import T17.RankD2R48
import T17.RankD2R56
import T17.RankD2R64
import T17.RankD2R72
import T17.RankD2R80
import T17.RankD2R88
import T17.RankD2R96
import T17.RankD2R104
import T17.RankD2R112
import T17.RankD2R120
import T17.RankD2R128
import T17.RankD2R136
import T17.RankD2R144
import T17.RankD2R152
import T17.RankD2R160
import T17.RankD2R168
import T17.RankD2R176
import T17.RankD2R184
import T17.RankD2R192
import T17.RankD2R200
import T17.RankD2R208
import T17.RankD2R216
import T17.RankD2R224
import T17.RankD2R232
import T17.RankD2R240
import T17.RankD2R248
import T17.RankD2R256
import T17.RankD2R264
import T17.RankD2R272
import T17.RankD2R280
import T17.RankD2R288
import T17.RankD2R296
import T17.RankD2R304
import T17.RankD2R312
import T17.RankD2R320
import T17.RankD2R328
import T17.RankD2R336
import T17.RankD2R344
import T17.RankD2R352
import T17.RankD2R360
import T17.RankD2R368
import T17.RankD2R376
import T17.RankD2R384
import T17.RankD2R392
import T17.RankD2R400
import T17.RankD2R408
import T17.RankD2R416
import T17.RankD2R424
import T17.RankD2R432
import T17.RankD2R440
import T17.RankD2R448
import T17.RankD2R456
import T17.RankD2R464
import T17.RankD2R472
import T17.RankD2R480
import T17.RankD2R488
import T17.RankD2R496
import T17.RankD2R504
import T17.RankD2R512
import T17.RankD2R520
import T17.RankD2R528
import T17.RankD2R536
import T17.RankD2R544
import T17.RankD2R552
import T17.RankD2R560
import T17.RankD2R568
import T17.RankD2R576
import T17.RankD2R584
import T17.RankD2R592
import T17.RankD2R600
import T17.RankD2R608
import T17.RankD2R616
import T17.RankD2R624
import T17.RankD2R632
import T17.RankD2R640
import T17.RankD2R648
import T17.RankD2R656
import T17.RankD2R664
import T17.RankD2R672
import T17.RankD2R680
import T17.RankD2R688
import T17.RankD2R696
import T17.RankD2R704
import T17.RankD2R712
import T17.RankD2R720
import T17.RankD2R728
import T17.RankD2R736
import T17.ScreenKeys2

/-! Ordered coverage of deficit 2, through the first 738 input blocks. -/
namespace T17.Rank.Fast.Level2
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
def before := ((((((K2R0.before ++ K2R1.before) ++ (K2R8.before ++ (K2R16.before ++ K2R24.before))) ++ ((K2R32.before ++ (K2R40.before ++ K2R48.before)) ++ (K2R56.before ++ (K2R64.before ++ K2R72.before)))) ++ (((K2R80.before ++ (K2R88.before ++ K2R96.before)) ++ (K2R104.before ++ (K2R112.before ++ K2R120.before))) ++ ((K2R128.before ++ (K2R136.before ++ K2R144.before)) ++ (K2R152.before ++ (K2R160.before ++ K2R168.before))))) ++ ((((K2R176.before ++ (K2R184.before ++ K2R192.before)) ++ (K2R200.before ++ (K2R208.before ++ K2R216.before))) ++ ((K2R224.before ++ (K2R232.before ++ K2R240.before)) ++ (K2R248.before ++ (K2R256.before ++ K2R264.before)))) ++ (((K2R272.before ++ (K2R280.before ++ K2R288.before)) ++ (K2R296.before ++ (K2R304.before ++ K2R312.before))) ++ ((K2R320.before ++ (K2R328.before ++ K2R336.before)) ++ (K2R344.before ++ (K2R352.before ++ K2R360.before)))))) ++ (((((K2R368.before ++ K2R376.before) ++ (K2R384.before ++ (K2R392.before ++ K2R400.before))) ++ ((K2R408.before ++ (K2R416.before ++ K2R424.before)) ++ (K2R432.before ++ (K2R440.before ++ K2R448.before)))) ++ (((K2R456.before ++ (K2R464.before ++ K2R472.before)) ++ (K2R480.before ++ (K2R488.before ++ K2R496.before))) ++ ((K2R504.before ++ (K2R512.before ++ K2R520.before)) ++ (K2R528.before ++ (K2R536.before ++ K2R544.before))))) ++ ((((K2R552.before ++ (K2R560.before ++ K2R568.before)) ++ (K2R576.before ++ (K2R584.before ++ K2R592.before))) ++ ((K2R600.before ++ (K2R608.before ++ K2R616.before)) ++ (K2R624.before ++ (K2R632.before ++ K2R640.before)))) ++ (((K2R648.before ++ (K2R656.before ++ K2R664.before)) ++ (K2R672.before ++ (K2R680.before ++ K2R688.before))) ++ ((K2R696.before ++ (K2R704.before ++ K2R712.before)) ++ (K2R720.before ++ (K2R728.before ++ K2R736.before)))))))
def after := ((((((K2R0.keep ++ K2R1.keep) ++ (K2R8.keep ++ (K2R16.keep ++ K2R24.keep))) ++ ((K2R32.keep ++ (K2R40.keep ++ K2R48.keep)) ++ (K2R56.keep ++ (K2R64.keep ++ K2R72.keep)))) ++ (((K2R80.keep ++ (K2R88.keep ++ K2R96.keep)) ++ (K2R104.keep ++ (K2R112.keep ++ K2R120.keep))) ++ ((K2R128.keep ++ (K2R136.keep ++ K2R144.keep)) ++ (K2R152.keep ++ (K2R160.keep ++ K2R168.keep))))) ++ ((((K2R176.keep ++ (K2R184.keep ++ K2R192.keep)) ++ (K2R200.keep ++ (K2R208.keep ++ K2R216.keep))) ++ ((K2R224.keep ++ (K2R232.keep ++ K2R240.keep)) ++ (K2R248.keep ++ (K2R256.keep ++ K2R264.keep)))) ++ (((K2R272.keep ++ (K2R280.keep ++ K2R288.keep)) ++ (K2R296.keep ++ (K2R304.keep ++ K2R312.keep))) ++ ((K2R320.keep ++ (K2R328.keep ++ K2R336.keep)) ++ (K2R344.keep ++ (K2R352.keep ++ K2R360.keep)))))) ++ (((((K2R368.keep ++ K2R376.keep) ++ (K2R384.keep ++ (K2R392.keep ++ K2R400.keep))) ++ ((K2R408.keep ++ (K2R416.keep ++ K2R424.keep)) ++ (K2R432.keep ++ (K2R440.keep ++ K2R448.keep)))) ++ (((K2R456.keep ++ (K2R464.keep ++ K2R472.keep)) ++ (K2R480.keep ++ (K2R488.keep ++ K2R496.keep))) ++ ((K2R504.keep ++ (K2R512.keep ++ K2R520.keep)) ++ (K2R528.keep ++ (K2R536.keep ++ K2R544.keep))))) ++ ((((K2R552.keep ++ (K2R560.keep ++ K2R568.keep)) ++ (K2R576.keep ++ (K2R584.keep ++ K2R592.keep))) ++ ((K2R600.keep ++ (K2R608.keep ++ K2R616.keep)) ++ (K2R624.keep ++ (K2R632.keep ++ K2R640.keep)))) ++ (((K2R648.keep ++ (K2R656.keep ++ K2R664.keep)) ++ (K2R672.keep ++ (K2R680.keep ++ K2R688.keep))) ++ ((K2R696.keep ++ (K2R704.keep ++ K2R712.keep)) ++ (K2R720.keep ++ (K2R728.keep ++ K2R736.keep)))))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append K2R0.verified K2R1.verified) (Pass.append K2R8.verified (Pass.append K2R16.verified K2R24.verified))) (Pass.append (Pass.append K2R32.verified (Pass.append K2R40.verified K2R48.verified)) (Pass.append K2R56.verified (Pass.append K2R64.verified K2R72.verified)))) (Pass.append (Pass.append (Pass.append K2R80.verified (Pass.append K2R88.verified K2R96.verified)) (Pass.append K2R104.verified (Pass.append K2R112.verified K2R120.verified))) (Pass.append (Pass.append K2R128.verified (Pass.append K2R136.verified K2R144.verified)) (Pass.append K2R152.verified (Pass.append K2R160.verified K2R168.verified))))) (Pass.append (Pass.append (Pass.append (Pass.append K2R176.verified (Pass.append K2R184.verified K2R192.verified)) (Pass.append K2R200.verified (Pass.append K2R208.verified K2R216.verified))) (Pass.append (Pass.append K2R224.verified (Pass.append K2R232.verified K2R240.verified)) (Pass.append K2R248.verified (Pass.append K2R256.verified K2R264.verified)))) (Pass.append (Pass.append (Pass.append K2R272.verified (Pass.append K2R280.verified K2R288.verified)) (Pass.append K2R296.verified (Pass.append K2R304.verified K2R312.verified))) (Pass.append (Pass.append K2R320.verified (Pass.append K2R328.verified K2R336.verified)) (Pass.append K2R344.verified (Pass.append K2R352.verified K2R360.verified)))))) (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append K2R368.verified K2R376.verified) (Pass.append K2R384.verified (Pass.append K2R392.verified K2R400.verified))) (Pass.append (Pass.append K2R408.verified (Pass.append K2R416.verified K2R424.verified)) (Pass.append K2R432.verified (Pass.append K2R440.verified K2R448.verified)))) (Pass.append (Pass.append (Pass.append K2R456.verified (Pass.append K2R464.verified K2R472.verified)) (Pass.append K2R480.verified (Pass.append K2R488.verified K2R496.verified))) (Pass.append (Pass.append K2R504.verified (Pass.append K2R512.verified K2R520.verified)) (Pass.append K2R528.verified (Pass.append K2R536.verified K2R544.verified))))) (Pass.append (Pass.append (Pass.append (Pass.append K2R552.verified (Pass.append K2R560.verified K2R568.verified)) (Pass.append K2R576.verified (Pass.append K2R584.verified K2R592.verified))) (Pass.append (Pass.append K2R600.verified (Pass.append K2R608.verified K2R616.verified)) (Pass.append K2R624.verified (Pass.append K2R632.verified K2R640.verified)))) (Pass.append (Pass.append (Pass.append K2R648.verified (Pass.append K2R656.verified K2R664.verified)) (Pass.append K2R672.verified (Pass.append K2R680.verified K2R688.verified))) (Pass.append (Pass.append K2R696.verified (Pass.append K2R704.verified K2R712.verified)) (Pass.append K2R720.verified (Pass.append K2R728.verified K2R736.verified)))))))

theorem input_eq : before = Keys2.before := by decide +kernel
theorem output_eq : after = keysOf Keys2.after := by decide +kernel
theorem rank : Pass Keys2.before (keysOf Keys2.after) :=
  pass.congr input_eq output_eq

end T17.Rank.Fast.Level2
#print axioms T17.Rank.Fast.Level2.rank
