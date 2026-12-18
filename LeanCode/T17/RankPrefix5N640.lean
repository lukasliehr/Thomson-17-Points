import T17.RankD5R0
import T17.RankD5R1
import T17.RankD5R8
import T17.RankD5R16
import T17.RankD5R24
import T17.RankD5R32
import T17.RankD5R40
import T17.RankD5R48
import T17.RankD5R56
import T17.RankD5R64
import T17.RankD5R72
import T17.RankD5R80
import T17.RankD5R88
import T17.RankD5R96
import T17.RankD5R104
import T17.RankD5R112
import T17.RankD5R120
import T17.RankD5R128
import T17.RankD5R136
import T17.RankD5R144
import T17.RankD5R152
import T17.RankD5R160
import T17.RankD5R168
import T17.RankD5R176
import T17.RankD5R184
import T17.RankD5R192
import T17.RankD5R200
import T17.RankD5R208
import T17.RankD5R216
import T17.RankD5R224
import T17.RankD5R232
import T17.RankD5R240
import T17.RankD5R248
import T17.RankD5R256
import T17.RankD5R264
import T17.RankD5R272
import T17.RankD5R280
import T17.RankD5R288
import T17.RankD5R296
import T17.RankD5R304
import T17.RankD5R312
import T17.RankD5R320
import T17.RankD5R328
import T17.RankD5R336
import T17.RankD5R344
import T17.RankD5R352
import T17.RankD5R360
import T17.RankD5R368
import T17.RankD5R376
import T17.RankD5R384
import T17.RankD5R392
import T17.RankD5R400
import T17.RankD5R408
import T17.RankD5R416
import T17.RankD5R424
import T17.RankD5R432
import T17.RankD5R440
import T17.RankD5R448
import T17.RankD5R456
import T17.RankD5R464
import T17.RankD5R472
import T17.RankD5R480
import T17.RankD5R488
import T17.RankD5R496
import T17.RankD5R504
import T17.RankD5R512
import T17.RankD5R520
import T17.RankD5R528
import T17.RankD5R536
import T17.RankD5R544
import T17.RankD5R552
import T17.RankD5R560
import T17.RankD5R568
import T17.RankD5R576
import T17.RankD5R584
import T17.RankD5R592
import T17.RankD5R600
import T17.RankD5R608
import T17.RankD5R616
import T17.RankD5R624
import T17.RankD5R632
import T17.ScreenKeys5

/-! Ordered coverage of deficit 5, through the first 640 input blocks. -/
namespace T17.Rank.Fast.Prefix5N640
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
def before := ((((((K5R0.before ++ K5R1.before) ++ (K5R8.before ++ (K5R16.before ++ K5R24.before))) ++ ((K5R32.before ++ K5R40.before) ++ (K5R48.before ++ (K5R56.before ++ K5R64.before)))) ++ (((K5R72.before ++ K5R80.before) ++ (K5R88.before ++ (K5R96.before ++ K5R104.before))) ++ ((K5R112.before ++ K5R120.before) ++ (K5R128.before ++ (K5R136.before ++ K5R144.before))))) ++ ((((K5R152.before ++ K5R160.before) ++ (K5R168.before ++ (K5R176.before ++ K5R184.before))) ++ ((K5R192.before ++ K5R200.before) ++ (K5R208.before ++ (K5R216.before ++ K5R224.before)))) ++ (((K5R232.before ++ K5R240.before) ++ (K5R248.before ++ (K5R256.before ++ K5R264.before))) ++ ((K5R272.before ++ K5R280.before) ++ (K5R288.before ++ (K5R296.before ++ K5R304.before)))))) ++ (((((K5R312.before ++ K5R320.before) ++ (K5R328.before ++ (K5R336.before ++ K5R344.before))) ++ ((K5R352.before ++ K5R360.before) ++ (K5R368.before ++ (K5R376.before ++ K5R384.before)))) ++ (((K5R392.before ++ K5R400.before) ++ (K5R408.before ++ (K5R416.before ++ K5R424.before))) ++ ((K5R432.before ++ K5R440.before) ++ (K5R448.before ++ (K5R456.before ++ K5R464.before))))) ++ ((((K5R472.before ++ K5R480.before) ++ (K5R488.before ++ (K5R496.before ++ K5R504.before))) ++ ((K5R512.before ++ K5R520.before) ++ (K5R528.before ++ (K5R536.before ++ K5R544.before)))) ++ (((K5R552.before ++ K5R560.before) ++ (K5R568.before ++ (K5R576.before ++ K5R584.before))) ++ ((K5R592.before ++ (K5R600.before ++ K5R608.before)) ++ (K5R616.before ++ (K5R624.before ++ K5R632.before)))))))
def after := ((((((K5R0.keep ++ K5R1.keep) ++ (K5R8.keep ++ (K5R16.keep ++ K5R24.keep))) ++ ((K5R32.keep ++ K5R40.keep) ++ (K5R48.keep ++ (K5R56.keep ++ K5R64.keep)))) ++ (((K5R72.keep ++ K5R80.keep) ++ (K5R88.keep ++ (K5R96.keep ++ K5R104.keep))) ++ ((K5R112.keep ++ K5R120.keep) ++ (K5R128.keep ++ (K5R136.keep ++ K5R144.keep))))) ++ ((((K5R152.keep ++ K5R160.keep) ++ (K5R168.keep ++ (K5R176.keep ++ K5R184.keep))) ++ ((K5R192.keep ++ K5R200.keep) ++ (K5R208.keep ++ (K5R216.keep ++ K5R224.keep)))) ++ (((K5R232.keep ++ K5R240.keep) ++ (K5R248.keep ++ (K5R256.keep ++ K5R264.keep))) ++ ((K5R272.keep ++ K5R280.keep) ++ (K5R288.keep ++ (K5R296.keep ++ K5R304.keep)))))) ++ (((((K5R312.keep ++ K5R320.keep) ++ (K5R328.keep ++ (K5R336.keep ++ K5R344.keep))) ++ ((K5R352.keep ++ K5R360.keep) ++ (K5R368.keep ++ (K5R376.keep ++ K5R384.keep)))) ++ (((K5R392.keep ++ K5R400.keep) ++ (K5R408.keep ++ (K5R416.keep ++ K5R424.keep))) ++ ((K5R432.keep ++ K5R440.keep) ++ (K5R448.keep ++ (K5R456.keep ++ K5R464.keep))))) ++ ((((K5R472.keep ++ K5R480.keep) ++ (K5R488.keep ++ (K5R496.keep ++ K5R504.keep))) ++ ((K5R512.keep ++ K5R520.keep) ++ (K5R528.keep ++ (K5R536.keep ++ K5R544.keep)))) ++ (((K5R552.keep ++ K5R560.keep) ++ (K5R568.keep ++ (K5R576.keep ++ K5R584.keep))) ++ ((K5R592.keep ++ (K5R600.keep ++ K5R608.keep)) ++ (K5R616.keep ++ (K5R624.keep ++ K5R632.keep)))))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append K5R0.verified K5R1.verified) (Pass.append K5R8.verified (Pass.append K5R16.verified K5R24.verified))) (Pass.append (Pass.append K5R32.verified K5R40.verified) (Pass.append K5R48.verified (Pass.append K5R56.verified K5R64.verified)))) (Pass.append (Pass.append (Pass.append K5R72.verified K5R80.verified) (Pass.append K5R88.verified (Pass.append K5R96.verified K5R104.verified))) (Pass.append (Pass.append K5R112.verified K5R120.verified) (Pass.append K5R128.verified (Pass.append K5R136.verified K5R144.verified))))) (Pass.append (Pass.append (Pass.append (Pass.append K5R152.verified K5R160.verified) (Pass.append K5R168.verified (Pass.append K5R176.verified K5R184.verified))) (Pass.append (Pass.append K5R192.verified K5R200.verified) (Pass.append K5R208.verified (Pass.append K5R216.verified K5R224.verified)))) (Pass.append (Pass.append (Pass.append K5R232.verified K5R240.verified) (Pass.append K5R248.verified (Pass.append K5R256.verified K5R264.verified))) (Pass.append (Pass.append K5R272.verified K5R280.verified) (Pass.append K5R288.verified (Pass.append K5R296.verified K5R304.verified)))))) (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append K5R312.verified K5R320.verified) (Pass.append K5R328.verified (Pass.append K5R336.verified K5R344.verified))) (Pass.append (Pass.append K5R352.verified K5R360.verified) (Pass.append K5R368.verified (Pass.append K5R376.verified K5R384.verified)))) (Pass.append (Pass.append (Pass.append K5R392.verified K5R400.verified) (Pass.append K5R408.verified (Pass.append K5R416.verified K5R424.verified))) (Pass.append (Pass.append K5R432.verified K5R440.verified) (Pass.append K5R448.verified (Pass.append K5R456.verified K5R464.verified))))) (Pass.append (Pass.append (Pass.append (Pass.append K5R472.verified K5R480.verified) (Pass.append K5R488.verified (Pass.append K5R496.verified K5R504.verified))) (Pass.append (Pass.append K5R512.verified K5R520.verified) (Pass.append K5R528.verified (Pass.append K5R536.verified K5R544.verified)))) (Pass.append (Pass.append (Pass.append K5R552.verified K5R560.verified) (Pass.append K5R568.verified (Pass.append K5R576.verified K5R584.verified))) (Pass.append (Pass.append K5R592.verified (Pass.append K5R600.verified K5R608.verified)) (Pass.append K5R616.verified (Pass.append K5R624.verified K5R632.verified)))))))

theorem input_eq : before = Keys5.before.take 640 := by decide +kernel
theorem output_eq : after = (keysOf Keys5.after).take after.length := by decide +kernel
theorem rank : Pass (Keys5.before.take 640) (keysOf Keys5.after) :=
  fun q hq Y ha hu hh =>
    have e := pass q (input_eq.symm ▸ hq) Y ha hu hh
    List.mem_of_mem_take (output_eq ▸ e)
theorem extend (h : Pass (Keys5.before.drop 640) (keysOf Keys5.after)) :
    Pass Keys5.before (keysOf Keys5.after) := by
  intro q hq Y ha hu hh
  have ha' := rank.append h
  rw [List.take_append_drop] at ha'
  exact (List.mem_append.mp (ha' q hq Y ha hu hh)).elim id id

end T17.Rank.Fast.Prefix5N640
#print axioms T17.Rank.Fast.Prefix5N640.rank
