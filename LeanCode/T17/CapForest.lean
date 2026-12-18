import T17.Reduction
import T17.AngleLink
import T17.PackedPilot
import T17.MapCAPLink
import T17.ExteriorComplete
import T17.AngleFour
import T17.TreeV35Result
import T17.TreeClosed
import T17.TreePilots
import T17.TreeV0Result
import T17.IsolatedComplete
import T17.TreeGroupLinks
import T17.MapBatchJoin
import T17.ScreenDomainPass
import T17.LabelsPrices
import T17.Valence
import T17.GroupAll
import T17.GroupPricing
import T17.GroupShort
import T17.SpeedTiesReplay
import T17.GroupRunG00Full
import T17.GroupRunG02Full
import T17.GroupRunG03Full
import T17.GroupRunG04Full
import T17.GroupRunG05Full
import T17.GroupRunG06Full
import T17.GroupRunG09Full
import T17.GroupRunG10Full
import T17.GroupRunG11Full
import T17.GroupRunG13Full
import T17.GroupRunG14Full
import T17.GroupRunG15Full
import T17.GroupRunG18Full
import T17.GroupRunG20Full
import T17.GroupRunG21Full
import T17.GroupRunG23Full
import T17.GroupRunG24Full
import T17.GroupRunG25Full
import T17.GroupRunG26Full
import T17.GroupRunG27Full
import T17.GroupRunG30Mixed

/-! C15 to C17. The isolated and direct pilots are certified. -/
namespace T17
open Labels
open scoped Classical

theorem Survivor.permute {Y : Config} (hy : Survivor Y) (σ : Equiv.Perm (Fin 17)) :
    Survivor (Y ∘ σ) :=
  have hz := minimize_perm hy.minimum σ
  ⟨hz, stationary_of_minimizes hz, (energy_congruent (congruent_perm Y σ)).trans_lt hy.ceiling,
    fun i j h => hy.cap (σ i) (σ j) (σ.injective.ne h)⟩

/-- The group indices discharged below exhaust the nonempty active list. -/
def GroupRuns : Prop := Speed.Ties.Outstanding [0,2,3,4,5,6,9,10,11,13,14,15,18,20,21,23,24,25,26,27,30]

theorem GroupRuns.all (h : GroupRuns) : Speed.Ties.Outstanding [] :=
  have r00 : Speed.Ties.Outstanding [2,3,4,5,6,9,10,11,13,14,15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G00.Full.target GroupRun.G00.Full.listed GroupRun.G00.Full.aligned
      (.ofOrbit (.ofLoose (.fromExact (GroupRun.Reduced.covered GroupRun.G00.reduced)))) h
  have r02 : Speed.Ties.Outstanding [3,4,5,6,9,10,11,13,14,15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G02.Full.target GroupRun.G02.Full.listed GroupRun.G02.Full.aligned
      GroupRun.G02.reduced r00
  have r03 : Speed.Ties.Outstanding [4,5,6,9,10,11,13,14,15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G03.Full.target GroupRun.G03.Full.listed GroupRun.G03.Full.aligned
      GroupRun.G03.reduced r02
  have r04 : Speed.Ties.Outstanding [5,6,9,10,11,13,14,15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G04.Full.target GroupRun.G04.Full.listed GroupRun.G04.Full.aligned
      (.ofOrbit (.ofLoose (.fromExact (GroupRun.Reduced.covered GroupRun.G04.reduced)))) r03
  have r05 : Speed.Ties.Outstanding [6,9,10,11,13,14,15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G05.Full.target GroupRun.G05.Full.listed GroupRun.G05.Full.aligned
      GroupRun.G05.reduced r04
  have r06 : Speed.Ties.Outstanding [9,10,11,13,14,15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G06.Full.target GroupRun.G06.Full.listed GroupRun.G06.Full.aligned
      GroupRun.G06.reduced r05
  have r09 : Speed.Ties.Outstanding [10,11,13,14,15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G09.Full.target GroupRun.G09.Full.listed GroupRun.G09.Full.aligned
      GroupRun.G09.reduced r06
  have r10 : Speed.Ties.Outstanding [11,13,14,15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G10.Full.target GroupRun.G10.Full.listed GroupRun.G10.Full.aligned
      GroupRun.G10.reduced r09
  have r11 : Speed.Ties.Outstanding [13,14,15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G11.Full.target GroupRun.G11.Full.listed GroupRun.G11.Full.aligned
      (.ofOrbit (.ofLoose (.fromExact (GroupRun.Reduced.covered GroupRun.G11.reduced)))) r10
  have r13 : Speed.Ties.Outstanding [14,15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G13.Full.target GroupRun.G13.Full.listed GroupRun.G13.Full.aligned
      GroupRun.G13.reduced r11
  have r14 : Speed.Ties.Outstanding [15,18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G14.Full.target GroupRun.G14.Full.listed GroupRun.G14.Full.aligned
      GroupRun.G14.reduced r13
  have r15 : Speed.Ties.Outstanding [18,20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G15.Full.target GroupRun.G15.Full.listed GroupRun.G15.Full.aligned
      GroupRun.G15.reduced r14
  have r18 : Speed.Ties.Outstanding [20,21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G18.Full.target GroupRun.G18.Full.listed GroupRun.G18.Full.aligned
      (.ofOrbit (.ofLoose (.fromExact (GroupRun.Reduced.covered GroupRun.G18.reduced)))) r15
  have r20 : Speed.Ties.Outstanding [21,23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G20.Full.target GroupRun.G20.Full.listed GroupRun.G20.Full.aligned
      (.ofOrbit GroupRun.G20.reduced) r18
  have r21 : Speed.Ties.Outstanding [23,24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G21.Full.target GroupRun.G21.Full.listed GroupRun.G21.Full.aligned
      GroupRun.G21.reduced r20
  have r23 : Speed.Ties.Outstanding [24,25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G23.Full.target GroupRun.G23.Full.listed GroupRun.G23.Full.aligned
      (.ofOrbit (.ofLoose (.fromExact (GroupRun.Reduced.covered GroupRun.G23.reduced)))) r21
  have r24 : Speed.Ties.Outstanding [25,26,27,30] :=
    Speed.Ties.take_group GroupRun.G24.Full.target GroupRun.G24.Full.listed GroupRun.G24.Full.aligned
      (.ofOrbit (.ofLoose (.fromExact (GroupRun.Reduced.covered GroupRun.G24.reduced)))) r23
  have r25 : Speed.Ties.Outstanding [26,27,30] :=
    Speed.Ties.take_group GroupRun.G25.Full.target GroupRun.G25.Full.listed GroupRun.G25.Full.aligned
      (.ofOrbit (.ofLoose (.fromExact (GroupRun.Reduced.covered GroupRun.G25.reduced)))) r24
  have r26 : Speed.Ties.Outstanding [27,30] :=
    Speed.Ties.take_group GroupRun.G26.Full.target GroupRun.G26.Full.listed GroupRun.G26.Full.aligned
      (.ofOrbit (.ofLoose (.fromExact (GroupRun.Reduced.covered GroupRun.G26.reduced)))) r25
  have r27 : Speed.Ties.Outstanding [30] :=
    Speed.Ties.take_group GroupRun.G27.Full.target GroupRun.G27.Full.listed GroupRun.G27.Full.aligned
      (.ofOrbit GroupRun.G27.reduced) r26
  have r30 : Speed.Ties.Outstanding [] :=
    Speed.Ties.take_group GroupRun.G30.target GroupRun.G30.listed GroupRun.G30.aligned
      (.ofOrbit (.ofLoose (.fromExact (GroupRun.Reduced.covered GroupRun.G30.reduced)))) r27
  r30

def UpperDomains : Prop :=
  ∀ Y, Survivor Y → ∀ s, realizes Y s → Pilot.Upper Y s

theorem allLarge {Y : Config}
    (hu : UpperDomains) (hgps : Speed.Ties.Outstanding []) (hy : Survivor Y) : LargeCases Y where
  upper := fun σ v s _m b hp hm hl hh =>
    let hz := hy.permute σ
    CertifiedTrees.Current.upper (CertifiedTrees.selected_all v s b hp)
      hz.minimum.1 hz.ceiling.le (Exterior.capped_of_gram hz.cap)
      (hu _ hz s hm.1) hm hl hh
  isolated := fun σ s _m hp hm hl hh hd =>
    let hz := hy.permute σ
    Isolated.exclude hz.minimum.1 hz.ceiling.le (Exterior.capped_of_gram hz.cap)
      (hu _ hz s hm.1) hp hm hl hh hd
  grouped := fun r g e hr hg he ht ha hz hm hl hh hs =>
    have hops := hgps r hr g hg List.not_mem_nil he
    have mark : Labels.Survives Y r g e := ⟨ht,ha,hm,hl,hs⟩
    have result := hops.strict hr hy.minimum.1 (Exterior.capped_of_gram hy.cap)
      (hu _ hy _ hz) hz mark hh (starLaws_of_realizes hy.minimum.1 hy.cap hr hz)
    result.not_ge hy.ceiling.le
  pilot := fun σ _p s _m hp hf hm hl hh =>
    let hz := hy.permute σ
    CertifiedTrees.all_pilots hp hz.minimum.1 hz.ceiling.le (Exterior.capped_of_gram hz.cap)
      (hu _ hz s hm.1) hf hm hl hh

end T17

