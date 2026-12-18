import T17.LabelsPilot

/-! The finite assignment of all 105 events to the direct and grouped proofs. -/
namespace T17.Labels
noncomputable section
open CAP.Enum

def direct : List Job := (pilot.filter fun q => 0 < q.2).map Prod.fst

def grouped : List Job := groups.flatMap Group.active

def refers (e : Event) (p : Job) : Bool :=
  (p.1 == e.vertical) && ((patterns p.1)[p.2]? == some e.image)

def route (r : Row) (e : Event) : Bool :=
  (direct.any (refers e)) ||
    groups.any (fun g => (g.graph == r.graph) && g.active.any (refers e))

def linked (g : Group) : Bool :=
  (((targets.filter (fun r => r.additions != 0)).map Row.graph)[g.index]? == some g.graph) &&
  g.active.all (fun p => targets.any fun r =>
    (r.graph == g.graph) && r.events.any (fun e => refers e p))

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem routed : allList (fun r => allList (route r) r.events) targets = true := by
  decide +kernel

theorem groups_linked : allList linked groups = true := by decide +kernel

/-- The numbers of leaves and fragments here are totals of the source
metadata. Their replay and price obligations remain separate. -/
theorem route_counts :
    pilot.length = 31 ∧ direct.length = 28 ∧ grouped.length = 51 ∧
    (direct ++ grouped).Nodup ∧ groups.length = 21 ∧ (groups.map Group.graph).Nodup ∧
    (pilot.map Prod.snd).sum = 488945 ∧
    (groups.map Group.partCount).sum = 4772 ∧ (groups.map Group.nodes).sum = 36955007 ∧
    (groups.map Group.leaves).sum = 18477464 ∧ (groups.map Group.dead).sum = 50 := by
  decide +kernel

theorem event_route {r : Row} (hr : r ∈ targets) {e : Event} (he : e ∈ r.events) :
    (∃ p ∈ direct, p.1 = e.vertical ∧ (patterns p.1)[p.2]? = some e.image) ∨
    (∃ g ∈ groups, g.graph = r.graph ∧
      ∃ p ∈ g.active, p.1 = e.vertical ∧ (patterns p.1)[p.2]? = some e.image) := by
  simpa only [route, Bool.or_eq_true, List.any_eq_true, refers, Bool.and_eq_true_iff, beq_iff_eq]
    using (allList_iff _ _).mp ((allList_iff _ _).mp routed r hr) e he

end
end T17.Labels

