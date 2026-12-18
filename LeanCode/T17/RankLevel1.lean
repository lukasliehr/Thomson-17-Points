import T17.ScreenKeys1
import T17.RankD1R0
import T17.RankD1R1
import T17.RankD1R2
import T17.RankD1R3
import T17.RankD1R4
import T17.RankD1R5
import T17.RankD1R6
import T17.RankD1R7
import T17.RankD1R8
import T17.RankD1R9
import T17.RankD1R10
import T17.RankD1R11
import T17.RankD1R12
import T17.RankD1R13
import T17.RankD1R14
import T17.RankD1R15
import T17.RankD1R16
import T17.RankD1R17
import T17.RankD1R18
import T17.RankD1R19
import T17.RankD1R20
import T17.RankD1R21
import T17.RankD1R22
import T17.RankD1R23
import T17.RankD1R24
import T17.RankD1R25
import T17.RankD1R26
import T17.RankD1R27
import T17.RankD1R28
import T17.RankD1R29
import T17.RankD1R30
import T17.RankD1R31
import T17.RankD1R32
import T17.RankD1R33
import T17.RankD1R34
import T17.RankD1R35
import T17.RankD1R36
import T17.RankD1R37
import T17.RankD1R38
import T17.RankD1R39
import T17.RankD1R40
import T17.RankD1R41
import T17.RankD1R42
import T17.RankD1R43
import T17.RankD1R44
import T17.RankD1R45
import T17.RankD1R46
import T17.RankD1R47
import T17.RankD1R48
import T17.RankD1R49
import T17.RankD1R50
import T17.RankD1R51
import T17.RankD1R52
import T17.RankD1R53
import T17.RankD1R54
import T17.RankD1R55
import T17.RankD1R56
import T17.RankD1R57

namespace T17.Rank.Fast.Level1
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def before : List (ℕ × ℕ) := ((((([K1R0.blockIn] ++ ([K1R1.blockIn] ++ [K1R2.blockIn])) ++ (([K1R3.blockIn] ++ [K1R4.blockIn]) ++ ([K1R5.blockIn] ++ [K1R6.blockIn]))) ++ (([K1R7.blockIn] ++ ([K1R8.blockIn] ++ [K1R9.blockIn])) ++ (([K1R10.blockIn] ++ [K1R11.blockIn]) ++ ([K1R12.blockIn] ++ [K1R13.blockIn])))) ++ ((([K1R14.blockIn] ++ ([K1R15.blockIn] ++ [K1R16.blockIn])) ++ (([K1R17.blockIn] ++ [K1R18.blockIn]) ++ ([K1R19.blockIn] ++ [K1R20.blockIn]))) ++ ((([K1R21.blockIn] ++ [K1R22.blockIn]) ++ ([K1R23.blockIn] ++ [K1R24.blockIn])) ++ (([K1R25.blockIn] ++ [K1R26.blockIn]) ++ ([K1R27.blockIn] ++ [K1R28.blockIn]))))) ++ (((([K1R29.blockIn] ++ ([K1R30.blockIn] ++ [K1R31.blockIn])) ++ (([K1R32.blockIn] ++ [K1R33.blockIn]) ++ ([K1R34.blockIn] ++ [K1R35.blockIn]))) ++ (([K1R36.blockIn] ++ ([K1R37.blockIn] ++ [K1R38.blockIn])) ++ (([K1R39.blockIn] ++ [K1R40.blockIn]) ++ ([K1R41.blockIn] ++ [K1R42.blockIn])))) ++ ((([K1R43.blockIn] ++ ([K1R44.blockIn] ++ [K1R45.blockIn])) ++ (([K1R46.blockIn] ++ [K1R47.blockIn]) ++ ([K1R48.blockIn] ++ [K1R49.blockIn]))) ++ ((([K1R50.blockIn] ++ [K1R51.blockIn]) ++ ([K1R52.blockIn] ++ [K1R53.blockIn])) ++ (([K1R54.blockIn] ++ [K1R55.blockIn]) ++ ([K1R56.blockIn] ++ [K1R57.blockIn]))))))
def after : List ℕ := (((((K1R0.keep ++ (K1R1.keep ++ K1R2.keep)) ++ ((K1R3.keep ++ K1R4.keep) ++ (K1R5.keep ++ K1R6.keep))) ++ ((K1R7.keep ++ (K1R8.keep ++ K1R9.keep)) ++ ((K1R10.keep ++ K1R11.keep) ++ (K1R12.keep ++ K1R13.keep)))) ++ (((K1R14.keep ++ (K1R15.keep ++ K1R16.keep)) ++ ((K1R17.keep ++ K1R18.keep) ++ (K1R19.keep ++ K1R20.keep))) ++ (((K1R21.keep ++ K1R22.keep) ++ (K1R23.keep ++ K1R24.keep)) ++ ((K1R25.keep ++ K1R26.keep) ++ (K1R27.keep ++ K1R28.keep))))) ++ ((((K1R29.keep ++ (K1R30.keep ++ K1R31.keep)) ++ ((K1R32.keep ++ K1R33.keep) ++ (K1R34.keep ++ K1R35.keep))) ++ ((K1R36.keep ++ (K1R37.keep ++ K1R38.keep)) ++ ((K1R39.keep ++ K1R40.keep) ++ (K1R41.keep ++ K1R42.keep)))) ++ (((K1R43.keep ++ (K1R44.keep ++ K1R45.keep)) ++ ((K1R46.keep ++ K1R47.keep) ++ (K1R48.keep ++ K1R49.keep))) ++ (((K1R50.keep ++ K1R51.keep) ++ (K1R52.keep ++ K1R53.keep)) ++ ((K1R54.keep ++ K1R55.keep) ++ (K1R56.keep ++ K1R57.keep))))))

theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append (Pass.append K1R0.verified (Pass.append K1R1.verified K1R2.verified)) (Pass.append (Pass.append K1R3.verified K1R4.verified) (Pass.append K1R5.verified K1R6.verified))) (Pass.append (Pass.append K1R7.verified (Pass.append K1R8.verified K1R9.verified)) (Pass.append (Pass.append K1R10.verified K1R11.verified) (Pass.append K1R12.verified K1R13.verified)))) (Pass.append (Pass.append (Pass.append K1R14.verified (Pass.append K1R15.verified K1R16.verified)) (Pass.append (Pass.append K1R17.verified K1R18.verified) (Pass.append K1R19.verified K1R20.verified))) (Pass.append (Pass.append (Pass.append K1R21.verified K1R22.verified) (Pass.append K1R23.verified K1R24.verified)) (Pass.append (Pass.append K1R25.verified K1R26.verified) (Pass.append K1R27.verified K1R28.verified))))) (Pass.append (Pass.append (Pass.append (Pass.append K1R29.verified (Pass.append K1R30.verified K1R31.verified)) (Pass.append (Pass.append K1R32.verified K1R33.verified) (Pass.append K1R34.verified K1R35.verified))) (Pass.append (Pass.append K1R36.verified (Pass.append K1R37.verified K1R38.verified)) (Pass.append (Pass.append K1R39.verified K1R40.verified) (Pass.append K1R41.verified K1R42.verified)))) (Pass.append (Pass.append (Pass.append K1R43.verified (Pass.append K1R44.verified K1R45.verified)) (Pass.append (Pass.append K1R46.verified K1R47.verified) (Pass.append K1R48.verified K1R49.verified))) (Pass.append (Pass.append (Pass.append K1R50.verified K1R51.verified) (Pass.append K1R52.verified K1R53.verified)) (Pass.append (Pass.append K1R54.verified K1R55.verified) (Pass.append K1R56.verified K1R57.verified))))))

theorem input_eq : before = Keys1.before := by decide +kernel
theorem output_eq : after = keysOf Keys1.after := by decide +kernel

theorem rank : Pass Keys1.before (keysOf Keys1.after) :=
  pass.congr input_eq output_eq

end T17.Rank.Fast.Level1
#print axioms T17.Rank.Fast.Level1.rank
