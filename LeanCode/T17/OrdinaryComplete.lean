import T17.OrdinaryAll00
import T17.OrdinaryAll01
import T17.OrdinaryAll02
import T17.OrdinaryAll03
import T17.OrdinaryAll04
import T17.OrdinaryAll05
import T17.OrdinaryAll06
import T17.OrdinaryAll07
import T17.OrdinaryAll08
import T17.OrdinaryAll09
import T17.OrdinaryAll10

namespace T17.Anchors.PlainProof

private theorem all_rows : ∀ n, AllFor n := by
  intro n
  fin_cases n
  · exact Col00.complete
  · exact Col01.complete
  · exact Col02.complete
  · exact Col03.complete
  · exact Col04.complete
  · exact Col05.complete
  · exact Col06.complete
  · exact Col07.complete
  · exact Col08.complete
  · exact Col09.complete
  · exact Col10.complete

/-- Numerical ordinary comparison for all eleven C08 endpoint witnesses. -/
theorem ordinary :
    ∀ w ∈ witnesses, ∀ x y z, Local.Box x y z → x ≤ y → y ≤ z → 0 ≤ Local.plain w x y z :=
  from_rows all_rows

end T17.Anchors.PlainProof
