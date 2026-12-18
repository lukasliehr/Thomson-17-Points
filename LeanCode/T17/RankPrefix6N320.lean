import T17.RankD6R0
import T17.RankD6R1
import T17.RankD6R8
import T17.RankD6R16
import T17.RankD6R24
import T17.RankD6R32
import T17.RankD6R40
import T17.RankD6R48
import T17.RankD6R56
import T17.RankD6R64
import T17.RankD6R72
import T17.RankD6R80
import T17.RankD6R88
import T17.RankD6R96
import T17.RankD6R104
import T17.RankD6R112
import T17.RankD6R120
import T17.RankD6R128
import T17.RankD6R136
import T17.RankD6R144
import T17.RankD6R152
import T17.RankD6R160
import T17.RankD6R168
import T17.RankD6R176
import T17.RankD6R184
import T17.RankD6R192
import T17.RankD6R200
import T17.RankD6R208
import T17.RankD6R216
import T17.RankD6R224
import T17.RankD6R232
import T17.RankD6R240
import T17.RankD6R248
import T17.RankD6R256
import T17.RankD6R264
import T17.RankD6R272
import T17.RankD6R280
import T17.RankD6R288
import T17.RankD6R296
import T17.RankD6R304
import T17.RankD6R312
import T17.ScreenKeys6

/-! Ordered coverage of deficit 6, through the first 320 input blocks. -/
namespace T17.Rank.Fast.Prefix6N320
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
def before := (((((K6R0.before ++ K6R1.before) ++ (K6R8.before ++ (K6R16.before ++ K6R24.before))) ++ ((K6R32.before ++ K6R40.before) ++ (K6R48.before ++ (K6R56.before ++ K6R64.before)))) ++ (((K6R72.before ++ K6R80.before) ++ (K6R88.before ++ (K6R96.before ++ K6R104.before))) ++ ((K6R112.before ++ K6R120.before) ++ (K6R128.before ++ (K6R136.before ++ K6R144.before))))) ++ ((((K6R152.before ++ K6R160.before) ++ (K6R168.before ++ (K6R176.before ++ K6R184.before))) ++ ((K6R192.before ++ K6R200.before) ++ (K6R208.before ++ (K6R216.before ++ K6R224.before)))) ++ (((K6R232.before ++ K6R240.before) ++ (K6R248.before ++ (K6R256.before ++ K6R264.before))) ++ ((K6R272.before ++ (K6R280.before ++ K6R288.before)) ++ (K6R296.before ++ (K6R304.before ++ K6R312.before))))))
def after := (((((K6R0.keep ++ K6R1.keep) ++ (K6R8.keep ++ (K6R16.keep ++ K6R24.keep))) ++ ((K6R32.keep ++ K6R40.keep) ++ (K6R48.keep ++ (K6R56.keep ++ K6R64.keep)))) ++ (((K6R72.keep ++ K6R80.keep) ++ (K6R88.keep ++ (K6R96.keep ++ K6R104.keep))) ++ ((K6R112.keep ++ K6R120.keep) ++ (K6R128.keep ++ (K6R136.keep ++ K6R144.keep))))) ++ ((((K6R152.keep ++ K6R160.keep) ++ (K6R168.keep ++ (K6R176.keep ++ K6R184.keep))) ++ ((K6R192.keep ++ K6R200.keep) ++ (K6R208.keep ++ (K6R216.keep ++ K6R224.keep)))) ++ (((K6R232.keep ++ K6R240.keep) ++ (K6R248.keep ++ (K6R256.keep ++ K6R264.keep))) ++ ((K6R272.keep ++ (K6R280.keep ++ K6R288.keep)) ++ (K6R296.keep ++ (K6R304.keep ++ K6R312.keep))))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append K6R0.verified K6R1.verified) (Pass.append K6R8.verified (Pass.append K6R16.verified K6R24.verified))) (Pass.append (Pass.append K6R32.verified K6R40.verified) (Pass.append K6R48.verified (Pass.append K6R56.verified K6R64.verified)))) (Pass.append (Pass.append (Pass.append K6R72.verified K6R80.verified) (Pass.append K6R88.verified (Pass.append K6R96.verified K6R104.verified))) (Pass.append (Pass.append K6R112.verified K6R120.verified) (Pass.append K6R128.verified (Pass.append K6R136.verified K6R144.verified))))) (Pass.append (Pass.append (Pass.append (Pass.append K6R152.verified K6R160.verified) (Pass.append K6R168.verified (Pass.append K6R176.verified K6R184.verified))) (Pass.append (Pass.append K6R192.verified K6R200.verified) (Pass.append K6R208.verified (Pass.append K6R216.verified K6R224.verified)))) (Pass.append (Pass.append (Pass.append K6R232.verified K6R240.verified) (Pass.append K6R248.verified (Pass.append K6R256.verified K6R264.verified))) (Pass.append (Pass.append K6R272.verified (Pass.append K6R280.verified K6R288.verified)) (Pass.append K6R296.verified (Pass.append K6R304.verified K6R312.verified))))))

theorem input_eq : before = Keys6.before.take 320 := by decide +kernel
theorem output_eq : after = (keysOf Keys6.after).take after.length := by decide +kernel
theorem rank : Pass (Keys6.before.take 320) (keysOf Keys6.after) :=
  fun q hq Y ha hu hh =>
    have e := pass q (input_eq.symm ▸ hq) Y ha hu hh
    List.mem_of_mem_take (output_eq ▸ e)
theorem extend (h : Pass (Keys6.before.drop 320) (keysOf Keys6.after)) :
    Pass Keys6.before (keysOf Keys6.after) := by
  intro q hq Y ha hu hh
  have ha' := rank.append h
  rw [List.take_append_drop] at ha'
  exact (List.mem_append.mp (ha' q hq Y ha hu hh)).elim id id

end T17.Rank.Fast.Prefix6N320
#print axioms T17.Rank.Fast.Prefix6N320.rank
