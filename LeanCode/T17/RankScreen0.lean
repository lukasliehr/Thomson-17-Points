import T17.RankKeep0
import T17.RankRows0
import T17.RankRows1
import T17.RankRows2
import T17.RankRows3
import T17.RankRows4
import T17.RankRows5
import T17.RankRows6
import T17.RankRows7
import T17.RankRows8
import T17.MapRootHits
/-! Deficit zero: every graph is passed on or has a checked rank exclusion. -/
noncomputable section
namespace T17.Rank.Screen0
open CAP.Enum
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000



def rows := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26

private theorem append {a b : List Record} (ha : allList Record.check a = true)
    (hb : allList Record.check b = true) : allList Record.check (a ++ b) = true :=
  (allList_iff _ _).mpr fun r hr =>
    (List.mem_append.mp hr).elim ((allList_iff _ _).mp ha r) ((allList_iff _ _).mp hb r)

theorem passed : allList Record.check rows = true :=
  (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append check0 check1) check2) check3) check4) check5) check6) check7) check8) check9) check10) check11) check12) check13) check14) check15) check16) check17) check18) check19) check20) check21) check22) check23) check24) check25) check26)

theorem counts : Maps.front0.length = 193 ∧ keep.length = 112 ∧ rows.length = 81 := by decide +kernel

theorem cover : allList (fun g => keep.contains g || (rows.map Record.graph).contains g)
    Maps.front0 = true := by decide +kernel

theorem rank0 {g : ℕ} (hg : g ∈ Maps.front0) : g ∈ keep ∨ Record.Eliminated g :=
  let h := Bool.or_eq_true_iff.mp ((allList_iff _ _).mp cover g hg)
  h.imp (fun e => by simpa using e) (fun e => Record.discard passed (by simpa using e))

theorem survivors {Y : Config} {g : ℕ} (hg : g ∈ Maps.front0) (ha : admissible Y)
    (hu : energy Y < U) (hh : Maps.Hist Y g) : g ∈ keep :=
  (rank0 hg).resolve_right (fun bad => lt_asymm hu (bad Y ha hh.1 hh.2.1))

end T17.Rank.Screen0
#print axioms T17.Rank.Screen0.survivors
