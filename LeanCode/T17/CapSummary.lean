import T17.CapForest
import T17.FiniteClosure
import T17.MarkedAllComplete
import T17.Screen5First
import T17.Screen5Level1
import T17.Screen5Level2
import T17.Screen5Level3
import T17.Screen5Level4
import T17.Screen5Level5
import T17.Screen5Level6
import T17.RankFiltered6
import T17.RankFiltered3
import T17.RankFiltered4
import T17.RankFiltered5
import T17.RankFiltered0
import T17.RankFiltered1
import T17.RankFiltered2
import T17.Screen6Top1
import T17.Screen6Top2
import T17.Screen6Top3
import T17.Screen6Top4
import T17.Screen6Top6
import T17.MapConnectedJoin
import T17.LastLayers
import T17.MapThrough17
import T17.MapWalkByJoin
import T17.MapWalkFamilyResult

namespace T17
open Maps Labels Screen5

theorem treesSix : TreesPass Keys6.finalRows := fun _ h _ ha hu hp =>
  False.elim (hu.not_ge (Screen6.Top6.exclude_all h ha hp).le)

set_option maxRecDepth 10000 in
theorem treesDone4 : TreesPass Keys4.finalRows :=
  have hs : ∀ g ∈ Screen6.Top4.remaining, g ∈ Labels.targets.map Labels.Row.graph :=
    by decide +kernel
  fun q h _ ha hu hp =>
    ⟨q,hs q (Screen6.Top4.sound h ha hu.le hp),Maps.Iso.refl _⟩

set_option maxRecDepth 10000 in
theorem treesDone1 : TreesPass Keys1.finalRows :=
  have hs : ∀ g ∈ Screen6.Top1.remaining, g ∈ Labels.targets.map Labels.Row.graph :=
    by decide +kernel
  fun q h _ ha hu hp =>
    ⟨q,hs q (Screen6.Top1.sound h ha hu.le hp),Maps.Iso.refl _⟩

set_option maxRecDepth 10000 in
theorem treesDone2 : TreesPass Keys2.finalRows :=
  have hs : ∀ g ∈ Screen6.Top2.remaining, g ∈ Labels.targets.map Labels.Row.graph :=
    by decide +kernel
  fun q h _ ha hu hp =>
    ⟨q,hs q (Screen6.Top2.sound h ha hu.le hp),Maps.Iso.refl _⟩

set_option maxRecDepth 10000 in
theorem treesDone3 : TreesPass Keys3.finalRows :=
  have hs : ∀ g ∈ Screen6.Top3.remaining, g ∈ Labels.targets.map Labels.Row.graph :=
    by decide +kernel
  fun q h _ ha hu hp =>
    ⟨q,hs q (Screen6.Top3.sound h ha hu.le hp),Maps.Iso.refl _⟩

theorem filter_level {Y : Config} (a : GeometricInputs) (s : Survivor Y)
    {before mid last : List (ℕ × ℕ)} (rk : RankPass before mid) (bx : Link mid (keysOf last))
    (trees : TreesPass last) : Maps.Survives Y (keysOf before) :=
  fun q hq σ hr =>
    have ha := (s.permute σ).minimum.1
    have hu := (s.permute σ).ceiling
    have hp := a.pass s hr
    have hm := rk q hq _ ha hu (a.hist s hr)
    trees q (bx hm ha hu.le hp) _ ha hu hp

theorem append_keep {Y : Config} {u v : List Graph}
    (h : Maps.Survives Y u) (g : Maps.Survives Y v) : Maps.Survives Y (u ++ v) :=
  fun q hq => (List.mem_append.mp hq).elim (h q) (g q)

theorem verifiedScreen {Y : Config} (a : GeometricInputs) (s : Survivor Y) :
    Maps.Survives Y Maps.Walk.Family.familyKeys := by
  rw [Maps.Walk.Family.familyKeys_eq]
  exact (append_keep (append_keep (append_keep (append_keep (append_keep (append_keep (filter_level a s Rank.Filtered.D0.pass boxZero treesZero)
      (filter_level a s Rank.Filtered.D1.pass singleBoxes1 treesDone1))
      (filter_level a s Rank.Filtered.D2.pass singleBoxes2 treesDone2))
      (filter_level a s Rank.Filtered.D3.pass singleBoxes3 treesDone3))
      (filter_level a s Rank.Filtered.D4.pass singleBoxes4 treesDone4))
      (filter_level a s Rank.Filtered.D5.pass singleBoxes5 treesFive))
      (filter_level a s Rank.Filtered.D6.pass singleBoxes6 treesSix))

theorem geometryDone : GeometricInputs := ⟨C08⟩

/-- Two finite ledgers used by the analytic reduction. Both close in this file. -/
structure CapInputs : Prop where
  walks : Maps.Walk.ReachesBy Maps.Walk.Pruned Maps.Walk.Family.familyKeys
  grouped : Speed.Ties.Outstanding []

theorem CapInputs.finish (q : CapInputs) : Obligations where
  poles := fun _ h => C05 h.minimum.1 h.stat h.cap
  drawing := fun Y h => (contact_ordered Y h).elim fun m _ => ⟨m⟩
  frontier := fun Y h m he =>
    Maps.Walk.orderedBy m.contact he.degrees m.K he.reduced m.facial
      (Drawing.four_connected h.minimum.1 h.cap) h.minimum.1 h.ceiling h.stat h.cap
      (geometryDone.gap_bound h) Maps.Layers.all_generated
      q.walks
      (fun _ _ hr => geometryDone.pass h hr) (verifiedScreen geometryDone h)
  large := fun _ h => allLarge geometryDone.upper q.grouped h
  exterior := fun Y h r hr hy hm hd =>
    have hz : noCommon Y r.additions :=
      fun i j hij ha hh => (geometryDone.upper Y h _ hy).zero i j hij ha (by simp [hh])
    C14_with_domains h.minimum.1 h.stat h.cap hr hy hm hd hz

/-- The full reduced catalogue is now proved by the 76 reverse chapters. -/
theorem fullReverse : Maps.Walk.ReachesBy Maps.Walk.Pruned Maps.Walk.Family.familyKeys :=
  Maps.Walk.covered_all Maps.Walk.Family.remaining_complete Maps.Walk.Family.remaining_length

/-- A zero-length residual ledger and the complete set of active group indices. -/
theorem allCertificates : CapInputs :=
  ⟨fullReverse, GroupRuns.all no_further_groups⟩

theorem allObligations : Obligations := allCertificates.finish

end T17
#print axioms T17.fullReverse
#print axioms T17.allCertificates
#print axioms T17.allObligations
#print axioms T17.CapInputs.finish

