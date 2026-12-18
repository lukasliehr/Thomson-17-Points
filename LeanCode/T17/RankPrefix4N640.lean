import T17.RankD4R0
import T17.RankD4R1
import T17.RankD4R8
import T17.RankD4R16
import T17.RankD4R24
import T17.RankD4R32
import T17.RankD4R40
import T17.RankD4R48
import T17.RankD4R56
import T17.RankD4R64
import T17.RankD4R72
import T17.RankD4R80
import T17.RankD4R88
import T17.RankD4R96
import T17.RankD4R104
import T17.RankD4R112
import T17.RankD4R120
import T17.RankD4R128
import T17.RankD4R136
import T17.RankD4R144
import T17.RankD4R152
import T17.RankD4R160
import T17.RankD4R168
import T17.RankD4R176
import T17.RankD4R184
import T17.RankD4R192
import T17.RankD4R200
import T17.RankD4R208
import T17.RankD4R216
import T17.RankD4R224
import T17.RankD4R232
import T17.RankD4R240
import T17.RankD4R248
import T17.RankD4R256
import T17.RankD4R264
import T17.RankD4R272
import T17.RankD4R280
import T17.RankD4R288
import T17.RankD4R296
import T17.RankD4R304
import T17.RankD4R312
import T17.RankD4R320
import T17.RankD4R328
import T17.RankD4R336
import T17.RankD4R344
import T17.RankD4R352
import T17.RankD4R360
import T17.RankD4R368
import T17.RankD4R376
import T17.RankD4R384
import T17.RankD4R392
import T17.RankD4R400
import T17.RankD4R408
import T17.RankD4R416
import T17.RankD4R424
import T17.RankD4R432
import T17.RankD4R440
import T17.RankD4R448
import T17.RankD4R456
import T17.RankD4R464
import T17.RankD4R472
import T17.RankD4R480
import T17.RankD4R488
import T17.RankD4R496
import T17.RankD4R504
import T17.RankD4R512
import T17.RankD4R520
import T17.RankD4R528
import T17.RankD4R536
import T17.RankD4R544
import T17.RankD4R552
import T17.RankD4R560
import T17.RankD4R568
import T17.RankD4R576
import T17.RankD4R584
import T17.RankD4R592
import T17.RankD4R600
import T17.RankD4R608
import T17.RankD4R616
import T17.RankD4R624
import T17.RankD4R632
import T17.ScreenKeys4

/-! Ordered coverage of deficit 4, through the first 640 input blocks. -/
namespace T17.Rank.Fast.Prefix4N640
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
def before := ((((((K4R0.before ++ K4R1.before) ++ (K4R8.before ++ (K4R16.before ++ K4R24.before))) ++ ((K4R32.before ++ K4R40.before) ++ (K4R48.before ++ (K4R56.before ++ K4R64.before)))) ++ (((K4R72.before ++ K4R80.before) ++ (K4R88.before ++ (K4R96.before ++ K4R104.before))) ++ ((K4R112.before ++ K4R120.before) ++ (K4R128.before ++ (K4R136.before ++ K4R144.before))))) ++ ((((K4R152.before ++ K4R160.before) ++ (K4R168.before ++ (K4R176.before ++ K4R184.before))) ++ ((K4R192.before ++ K4R200.before) ++ (K4R208.before ++ (K4R216.before ++ K4R224.before)))) ++ (((K4R232.before ++ K4R240.before) ++ (K4R248.before ++ (K4R256.before ++ K4R264.before))) ++ ((K4R272.before ++ K4R280.before) ++ (K4R288.before ++ (K4R296.before ++ K4R304.before)))))) ++ (((((K4R312.before ++ K4R320.before) ++ (K4R328.before ++ (K4R336.before ++ K4R344.before))) ++ ((K4R352.before ++ K4R360.before) ++ (K4R368.before ++ (K4R376.before ++ K4R384.before)))) ++ (((K4R392.before ++ K4R400.before) ++ (K4R408.before ++ (K4R416.before ++ K4R424.before))) ++ ((K4R432.before ++ K4R440.before) ++ (K4R448.before ++ (K4R456.before ++ K4R464.before))))) ++ ((((K4R472.before ++ K4R480.before) ++ (K4R488.before ++ (K4R496.before ++ K4R504.before))) ++ ((K4R512.before ++ K4R520.before) ++ (K4R528.before ++ (K4R536.before ++ K4R544.before)))) ++ (((K4R552.before ++ K4R560.before) ++ (K4R568.before ++ (K4R576.before ++ K4R584.before))) ++ ((K4R592.before ++ (K4R600.before ++ K4R608.before)) ++ (K4R616.before ++ (K4R624.before ++ K4R632.before)))))))
def after := ((((((K4R0.keep ++ K4R1.keep) ++ (K4R8.keep ++ (K4R16.keep ++ K4R24.keep))) ++ ((K4R32.keep ++ K4R40.keep) ++ (K4R48.keep ++ (K4R56.keep ++ K4R64.keep)))) ++ (((K4R72.keep ++ K4R80.keep) ++ (K4R88.keep ++ (K4R96.keep ++ K4R104.keep))) ++ ((K4R112.keep ++ K4R120.keep) ++ (K4R128.keep ++ (K4R136.keep ++ K4R144.keep))))) ++ ((((K4R152.keep ++ K4R160.keep) ++ (K4R168.keep ++ (K4R176.keep ++ K4R184.keep))) ++ ((K4R192.keep ++ K4R200.keep) ++ (K4R208.keep ++ (K4R216.keep ++ K4R224.keep)))) ++ (((K4R232.keep ++ K4R240.keep) ++ (K4R248.keep ++ (K4R256.keep ++ K4R264.keep))) ++ ((K4R272.keep ++ K4R280.keep) ++ (K4R288.keep ++ (K4R296.keep ++ K4R304.keep)))))) ++ (((((K4R312.keep ++ K4R320.keep) ++ (K4R328.keep ++ (K4R336.keep ++ K4R344.keep))) ++ ((K4R352.keep ++ K4R360.keep) ++ (K4R368.keep ++ (K4R376.keep ++ K4R384.keep)))) ++ (((K4R392.keep ++ K4R400.keep) ++ (K4R408.keep ++ (K4R416.keep ++ K4R424.keep))) ++ ((K4R432.keep ++ K4R440.keep) ++ (K4R448.keep ++ (K4R456.keep ++ K4R464.keep))))) ++ ((((K4R472.keep ++ K4R480.keep) ++ (K4R488.keep ++ (K4R496.keep ++ K4R504.keep))) ++ ((K4R512.keep ++ K4R520.keep) ++ (K4R528.keep ++ (K4R536.keep ++ K4R544.keep)))) ++ (((K4R552.keep ++ K4R560.keep) ++ (K4R568.keep ++ (K4R576.keep ++ K4R584.keep))) ++ ((K4R592.keep ++ (K4R600.keep ++ K4R608.keep)) ++ (K4R616.keep ++ (K4R624.keep ++ K4R632.keep)))))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append K4R0.verified K4R1.verified) (Pass.append K4R8.verified (Pass.append K4R16.verified K4R24.verified))) (Pass.append (Pass.append K4R32.verified K4R40.verified) (Pass.append K4R48.verified (Pass.append K4R56.verified K4R64.verified)))) (Pass.append (Pass.append (Pass.append K4R72.verified K4R80.verified) (Pass.append K4R88.verified (Pass.append K4R96.verified K4R104.verified))) (Pass.append (Pass.append K4R112.verified K4R120.verified) (Pass.append K4R128.verified (Pass.append K4R136.verified K4R144.verified))))) (Pass.append (Pass.append (Pass.append (Pass.append K4R152.verified K4R160.verified) (Pass.append K4R168.verified (Pass.append K4R176.verified K4R184.verified))) (Pass.append (Pass.append K4R192.verified K4R200.verified) (Pass.append K4R208.verified (Pass.append K4R216.verified K4R224.verified)))) (Pass.append (Pass.append (Pass.append K4R232.verified K4R240.verified) (Pass.append K4R248.verified (Pass.append K4R256.verified K4R264.verified))) (Pass.append (Pass.append K4R272.verified K4R280.verified) (Pass.append K4R288.verified (Pass.append K4R296.verified K4R304.verified)))))) (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append K4R312.verified K4R320.verified) (Pass.append K4R328.verified (Pass.append K4R336.verified K4R344.verified))) (Pass.append (Pass.append K4R352.verified K4R360.verified) (Pass.append K4R368.verified (Pass.append K4R376.verified K4R384.verified)))) (Pass.append (Pass.append (Pass.append K4R392.verified K4R400.verified) (Pass.append K4R408.verified (Pass.append K4R416.verified K4R424.verified))) (Pass.append (Pass.append K4R432.verified K4R440.verified) (Pass.append K4R448.verified (Pass.append K4R456.verified K4R464.verified))))) (Pass.append (Pass.append (Pass.append (Pass.append K4R472.verified K4R480.verified) (Pass.append K4R488.verified (Pass.append K4R496.verified K4R504.verified))) (Pass.append (Pass.append K4R512.verified K4R520.verified) (Pass.append K4R528.verified (Pass.append K4R536.verified K4R544.verified)))) (Pass.append (Pass.append (Pass.append K4R552.verified K4R560.verified) (Pass.append K4R568.verified (Pass.append K4R576.verified K4R584.verified))) (Pass.append (Pass.append K4R592.verified (Pass.append K4R600.verified K4R608.verified)) (Pass.append K4R616.verified (Pass.append K4R624.verified K4R632.verified)))))))

theorem input_eq : before = Keys4.before.take 640 := by decide +kernel
theorem output_eq : after = (keysOf Keys4.after).take after.length := by decide +kernel
theorem rank : Pass (Keys4.before.take 640) (keysOf Keys4.after) :=
  fun q hq Y ha hu hh =>
    have e := pass q (input_eq.symm ▸ hq) Y ha hu hh
    List.mem_of_mem_take (output_eq ▸ e)
theorem extend (h : Pass (Keys4.before.drop 640) (keysOf Keys4.after)) :
    Pass Keys4.before (keysOf Keys4.after) := by
  intro q hq Y ha hu hh
  have ha' := rank.append h
  rw [List.take_append_drop] at ha'
  exact (List.mem_append.mp (ha' q hq Y ha hu hh)).elim id id

end T17.Rank.Fast.Prefix4N640
#print axioms T17.Rank.Fast.Prefix4N640.rank
