import T17.RankCurveData0
import T17.RankCurveData1
import T17.RankCurveData2
import T17.RankCurveData3
import Mathlib.Tactic.IntervalCases

/-! All valid histogram types have a certified support curve. -/
noncomputable section
namespace T17.Rank.Curve
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def lookup : ℕ → Chain
  | 0 => chain0
  | 1 => chain1
  | 2 => chain2
  | 3 => chain3
  | 4 => chain4
  | 7 => chain7
  | 8 => chain8
  | 9 => chain9
  | 10 => chain10
  | 11 => chain11
  | 14 => chain14
  | 15 => chain15
  | 16 => chain16
  | 17 => chain17
  | 18 => chain18
  | 19 => chain19
  | 21 => chain21
  | 22 => chain22
  | 23 => chain23
  | 24 => chain24
  | 25 => chain25
  | 26 => chain26
  | 28 => chain28
  | 29 => chain29
  | 30 => chain30
  | 31 => chain31
  | 32 => chain32
  | 33 => chain33
  | 34 => chain34
  | 35 => chain35
  | 36 => chain36
  | 37 => chain37
  | 42 => chain42
  | 43 => chain43
  | 44 => chain44
  | 49 => chain49
  | 50 => chain50
  | 51 => chain51
  | 56 => chain56
  | 57 => chain57
  | 58 => chain58
  | 63 => chain63
  | 64 => chain64
  | 65 => chain65
  | _ => chain0

theorem covered {v : ℕ} (hv : v < 70) (hh : Shares.valid v = true) :
    covers v (lookup v) = true := by
  interval_cases v
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact absurd hh (by decide)
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact absurd hh (by decide)
  · exact ok28
  · exact ok29
  · exact ok30
  · exact ok31
  · exact ok32
  · exact ok33
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact ok42
  · exact ok43
  · exact ok44
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact ok49
  · exact ok50
  · exact ok51
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact ok56
  · exact ok57
  · exact ok58
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact ok63
  · exact ok64
  · exact ok65
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)

theorem from_nodes {v : ℕ} {t : ℝ} {z m : ℤ} (hv : v < 70) (hh : Shares.valid v = true)
    (hd : Poly.domain v t) (h : allAbove z m (lookup v).rest (lookup v).first) :
    supports v z m t :=
  covers_sound (covered hv hh) hd h

end T17.Rank.Curve
#print axioms T17.Rank.Curve.from_nodes
