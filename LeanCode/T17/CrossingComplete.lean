import T17.CrossingProofSSD
import T17.CrossingProofSXX
import T17.CrossingProofDXX
import T17.CrossingProofXXY
import T17.CrossingProofYYY

import T17.CrossingLocal

namespace T17
open Crossing

theorem C04 : ExcludeMarked :=
  excluded fun
    | .SSD => checkedSSD
    | .SXX => checkedSXX
    | .DXX => checkedDXX
    | .XXY => checkedXXY
    | .YYY => checkedYYY

end T17
