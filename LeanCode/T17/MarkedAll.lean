import T17.MarkedAll0
import T17.MarkedAll1
import T17.MarkedAll2
import T17.MarkedAll3
import T17.MarkedAll4
import T17.MarkedAll5
import T17.MarkedAll6
import T17.MarkedAll7
import T17.MarkedAll8
import T17.MarkedAll9

namespace T17.Anchors.MarkCode

theorem allSigns : AllSigns :=
  Chart.allCases (fun i => ∀ j k, okR i j → okS i k →
    ∀ e, (e = true → small i = false) → Passed i j k e)
    Chart.row0 Chart.row1 Chart.row2 Chart.row3 Chart.row4 Chart.row5 Chart.row6 Chart.row7 Chart.row8 Chart.row9

end T17.Anchors.MarkCode
