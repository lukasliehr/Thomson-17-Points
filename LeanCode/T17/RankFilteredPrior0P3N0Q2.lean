import T17.RankFiltered
import T17.RankFilteredKeys0
import T17.ScreenKeys0
import T17.ScreenChain
namespace T17.Rank.Filtered.D0.Prior0P3N0Q2
open T17.Screen5 T17.Rank.Fast
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
private def picks : Input := [
  (96,hex% "bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080"),
  (93,hex% "5fbd76e5bb566c57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b74e5b3568cd93160bd72d58ad529509d325488d1203e78e9c3668c982e58a9426488901e3868c16284880e182840608080")]
theorem used : Slice before (keysOf Keys0.after) 0 2 :=
  T17.Rank.Filtered.prior (src := Keys0.before) (out := keysOf Keys0.after)
    T17.Screen5.rankZero before 0 2 0 2 picks (by decide +kernel)
end T17.Rank.Filtered.D0.Prior0P3N0Q2
