import T17.RankD3R0
import T17.RankD3R1
import T17.RankD3R8
import T17.RankD3R16
import T17.RankD3R24
import T17.RankD3R32
import T17.RankD3R40
import T17.RankD3R48
import T17.RankD3R56
import T17.RankD3R64
import T17.RankD3R72
import T17.RankD3R80
import T17.RankD3R88
import T17.RankD3R96
import T17.RankD3R104
import T17.RankD3R112
import T17.RankD3R120
import T17.RankD3R128
import T17.RankD3R136
import T17.RankD3R144
import T17.RankD3R152
import T17.RankD3R160
import T17.RankD3R168
import T17.RankD3R176
import T17.RankD3R184
import T17.RankD3R192
import T17.RankD3R200
import T17.RankD3R208
import T17.RankD3R216
import T17.RankD3R224
import T17.RankD3R232
import T17.RankD3R240
import T17.RankD3R248
import T17.RankD3R256
import T17.RankD3R264
import T17.RankD3R272
import T17.RankD3R280
import T17.RankD3R288
import T17.RankD3R296
import T17.RankD3R304
import T17.RankD3R312
import T17.RankD3R320
import T17.RankD3R328
import T17.RankD3R336
import T17.RankD3R344
import T17.RankD3R352
import T17.RankD3R360
import T17.RankD3R368
import T17.RankD3R376
import T17.RankD3R384
import T17.RankD3R392
import T17.RankD3R400
import T17.RankD3R408
import T17.RankD3R416
import T17.RankD3R424
import T17.RankD3R432
import T17.RankD3R440
import T17.RankD3R448
import T17.RankD3R456
import T17.RankD3R464
import T17.RankD3R472
import T17.RankD3R480
import T17.RankD3R488
import T17.RankD3R496
import T17.RankD3R504
import T17.RankD3R512
import T17.RankD3R520
import T17.RankD3R528
import T17.RankD3R536
import T17.RankD3R544
import T17.RankD3R552
import T17.RankD3R560
import T17.RankD3R568
import T17.RankD3R576
import T17.RankD3R584
import T17.RankD3R592
import T17.RankD3R600
import T17.RankD3R608
import T17.RankD3R616
import T17.RankD3R624
import T17.RankD3R632
import T17.ScreenKeys3

/-! Ordered coverage of deficit 3, through the first 640 input blocks. -/
namespace T17.Rank.Fast.Prefix3N640
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
def before := ((((((K3R0.before ++ K3R1.before) ++ (K3R8.before ++ (K3R16.before ++ K3R24.before))) ++ ((K3R32.before ++ K3R40.before) ++ (K3R48.before ++ (K3R56.before ++ K3R64.before)))) ++ (((K3R72.before ++ K3R80.before) ++ (K3R88.before ++ (K3R96.before ++ K3R104.before))) ++ ((K3R112.before ++ K3R120.before) ++ (K3R128.before ++ (K3R136.before ++ K3R144.before))))) ++ ((((K3R152.before ++ K3R160.before) ++ (K3R168.before ++ (K3R176.before ++ K3R184.before))) ++ ((K3R192.before ++ K3R200.before) ++ (K3R208.before ++ (K3R216.before ++ K3R224.before)))) ++ (((K3R232.before ++ K3R240.before) ++ (K3R248.before ++ (K3R256.before ++ K3R264.before))) ++ ((K3R272.before ++ K3R280.before) ++ (K3R288.before ++ (K3R296.before ++ K3R304.before)))))) ++ (((((K3R312.before ++ K3R320.before) ++ (K3R328.before ++ (K3R336.before ++ K3R344.before))) ++ ((K3R352.before ++ K3R360.before) ++ (K3R368.before ++ (K3R376.before ++ K3R384.before)))) ++ (((K3R392.before ++ K3R400.before) ++ (K3R408.before ++ (K3R416.before ++ K3R424.before))) ++ ((K3R432.before ++ K3R440.before) ++ (K3R448.before ++ (K3R456.before ++ K3R464.before))))) ++ ((((K3R472.before ++ K3R480.before) ++ (K3R488.before ++ (K3R496.before ++ K3R504.before))) ++ ((K3R512.before ++ K3R520.before) ++ (K3R528.before ++ (K3R536.before ++ K3R544.before)))) ++ (((K3R552.before ++ K3R560.before) ++ (K3R568.before ++ (K3R576.before ++ K3R584.before))) ++ ((K3R592.before ++ (K3R600.before ++ K3R608.before)) ++ (K3R616.before ++ (K3R624.before ++ K3R632.before)))))))
def after := ((((((K3R0.keep ++ K3R1.keep) ++ (K3R8.keep ++ (K3R16.keep ++ K3R24.keep))) ++ ((K3R32.keep ++ K3R40.keep) ++ (K3R48.keep ++ (K3R56.keep ++ K3R64.keep)))) ++ (((K3R72.keep ++ K3R80.keep) ++ (K3R88.keep ++ (K3R96.keep ++ K3R104.keep))) ++ ((K3R112.keep ++ K3R120.keep) ++ (K3R128.keep ++ (K3R136.keep ++ K3R144.keep))))) ++ ((((K3R152.keep ++ K3R160.keep) ++ (K3R168.keep ++ (K3R176.keep ++ K3R184.keep))) ++ ((K3R192.keep ++ K3R200.keep) ++ (K3R208.keep ++ (K3R216.keep ++ K3R224.keep)))) ++ (((K3R232.keep ++ K3R240.keep) ++ (K3R248.keep ++ (K3R256.keep ++ K3R264.keep))) ++ ((K3R272.keep ++ K3R280.keep) ++ (K3R288.keep ++ (K3R296.keep ++ K3R304.keep)))))) ++ (((((K3R312.keep ++ K3R320.keep) ++ (K3R328.keep ++ (K3R336.keep ++ K3R344.keep))) ++ ((K3R352.keep ++ K3R360.keep) ++ (K3R368.keep ++ (K3R376.keep ++ K3R384.keep)))) ++ (((K3R392.keep ++ K3R400.keep) ++ (K3R408.keep ++ (K3R416.keep ++ K3R424.keep))) ++ ((K3R432.keep ++ K3R440.keep) ++ (K3R448.keep ++ (K3R456.keep ++ K3R464.keep))))) ++ ((((K3R472.keep ++ K3R480.keep) ++ (K3R488.keep ++ (K3R496.keep ++ K3R504.keep))) ++ ((K3R512.keep ++ K3R520.keep) ++ (K3R528.keep ++ (K3R536.keep ++ K3R544.keep)))) ++ (((K3R552.keep ++ K3R560.keep) ++ (K3R568.keep ++ (K3R576.keep ++ K3R584.keep))) ++ ((K3R592.keep ++ (K3R600.keep ++ K3R608.keep)) ++ (K3R616.keep ++ (K3R624.keep ++ K3R632.keep)))))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append K3R0.verified K3R1.verified) (Pass.append K3R8.verified (Pass.append K3R16.verified K3R24.verified))) (Pass.append (Pass.append K3R32.verified K3R40.verified) (Pass.append K3R48.verified (Pass.append K3R56.verified K3R64.verified)))) (Pass.append (Pass.append (Pass.append K3R72.verified K3R80.verified) (Pass.append K3R88.verified (Pass.append K3R96.verified K3R104.verified))) (Pass.append (Pass.append K3R112.verified K3R120.verified) (Pass.append K3R128.verified (Pass.append K3R136.verified K3R144.verified))))) (Pass.append (Pass.append (Pass.append (Pass.append K3R152.verified K3R160.verified) (Pass.append K3R168.verified (Pass.append K3R176.verified K3R184.verified))) (Pass.append (Pass.append K3R192.verified K3R200.verified) (Pass.append K3R208.verified (Pass.append K3R216.verified K3R224.verified)))) (Pass.append (Pass.append (Pass.append K3R232.verified K3R240.verified) (Pass.append K3R248.verified (Pass.append K3R256.verified K3R264.verified))) (Pass.append (Pass.append K3R272.verified K3R280.verified) (Pass.append K3R288.verified (Pass.append K3R296.verified K3R304.verified)))))) (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append K3R312.verified K3R320.verified) (Pass.append K3R328.verified (Pass.append K3R336.verified K3R344.verified))) (Pass.append (Pass.append K3R352.verified K3R360.verified) (Pass.append K3R368.verified (Pass.append K3R376.verified K3R384.verified)))) (Pass.append (Pass.append (Pass.append K3R392.verified K3R400.verified) (Pass.append K3R408.verified (Pass.append K3R416.verified K3R424.verified))) (Pass.append (Pass.append K3R432.verified K3R440.verified) (Pass.append K3R448.verified (Pass.append K3R456.verified K3R464.verified))))) (Pass.append (Pass.append (Pass.append (Pass.append K3R472.verified K3R480.verified) (Pass.append K3R488.verified (Pass.append K3R496.verified K3R504.verified))) (Pass.append (Pass.append K3R512.verified K3R520.verified) (Pass.append K3R528.verified (Pass.append K3R536.verified K3R544.verified)))) (Pass.append (Pass.append (Pass.append K3R552.verified K3R560.verified) (Pass.append K3R568.verified (Pass.append K3R576.verified K3R584.verified))) (Pass.append (Pass.append K3R592.verified (Pass.append K3R600.verified K3R608.verified)) (Pass.append K3R616.verified (Pass.append K3R624.verified K3R632.verified)))))))

theorem input_eq : before = Keys3.before.take 640 := by decide +kernel
theorem output_eq : after = (keysOf Keys3.after).take after.length := by decide +kernel
theorem rank : Pass (Keys3.before.take 640) (keysOf Keys3.after) :=
  fun q hq Y ha hu hh =>
    have e := pass q (input_eq.symm ▸ hq) Y ha hu hh
    List.mem_of_mem_take (output_eq ▸ e)
theorem extend (h : Pass (Keys3.before.drop 640) (keysOf Keys3.after)) :
    Pass Keys3.before (keysOf Keys3.after) := by
  intro q hq Y ha hu hh
  have ha' := rank.append h
  rw [List.take_append_drop] at ha'
  exact (List.mem_append.mp (ha' q hq Y ha hu hh)).elim id id

end T17.Rank.Fast.Prefix3N640
#print axioms T17.Rank.Fast.Prefix3N640.rank
