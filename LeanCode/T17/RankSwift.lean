import T17.RankFastProof
import T17.RankBlock
noncomputable section
namespace T17.Rank.Fast
open CAP.Enum

theorem fast_discard {r : List Packed} (h : allList ok r = true) :
    Discards (r.map Packed.graph) :=
  fun _ hq =>
    let ⟨w,hw,he⟩ := List.mem_map.mp hq
    he ▸ eliminated_fast ((allList_iff _ _).mp h w hw)

end T17.Rank.Fast

