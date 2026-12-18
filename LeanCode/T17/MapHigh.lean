import T17.MapRecords
open CAP.Enum
noncomputable section
namespace T17.Maps
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

structure HighBlock where
  n : ℕ
  rows : List ℕ
  checked : allList (badBlock n) rows = true

def HighBlock.contains (B : HighBlock) (g : Graph) :=
  ∃ w ∈ B.rows, ∃ j < B.n, g = bigRow (atRow w j)

theorem HighBlock.large {B : HighBlock} {g : Graph} (h : B.contains g) : Large g :=
  let ⟨w,hw,j,hj,he⟩ := h
  he.symm ▸ bad_sound ((allList_iff _ _).mp B.checked w hw) j hj

end T17.Maps
