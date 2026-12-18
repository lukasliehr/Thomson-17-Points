import T17.GroupRunEntry
/-! C17. Allow different certified forests for the same initial graph.
No terminal count is assumed. A new forest must close the initial stack,
and the replay must use precisely the graph-specific checker. -/
namespace T17.GroupRun
open Trees V34Batch Grouped Labels
noncomputable section

def Reduced (r : Row) (g : Group) : Prop :=
  ∃ p, Closed p 1 ∧ Proof (source r g) p false [initial]

/-- The first fragment is allowed to be empty. It passes the one
    original box unchanged to the checker with angular propagation on. -/
def entryPad : Fragment := ⟨0,0,1,[]⟩

theorem entry_ok : Balanced entryPad 1 := balanced (by decide +kernel)

theorem Reduced.of_enabled {r : Row} {g : Group} {p : Forest} (hc : Closed p 1)
    (h : Proof (source r g) p true [initial]) : Reduced r g :=
  have skip : Piece (source r g) false entryPad 0 entryPad.n [initial] [initial] :=
    ⟨[],rfl,rfl,rfl⟩
  ⟨.next entryPad p,.next entry_ok (by decide) hc,skip.next h⟩

def Covered (r : Row) (g : Group) : Prop :=
  ∃ p, Closed p 1 ∧ Run r g p

def Outstanding (ids : List ℕ) : Prop :=
  ∀ r ∈ targets, ∀ g ∈ groups, g.index ∉ ids → g.graph = r.graph → Covered r g

theorem Reduced.covered {r : Row} {g : Group} (h : Reduced r g) : Covered r g :=
  let ⟨p,hc,hp⟩ := h
  ⟨p,hc,true,root hp⟩

theorem original {ids : List ℕ} (h : Pending ids) : Outstanding ids :=
  fun r hr g hg hn he =>
    let ⟨p,hp,hc⟩ := group_coverage g hg
    ⟨p,hc.1,h r hr g hg hn he p hp⟩

theorem take_group {row : Row} {group : Group} {ids : List ℕ}
    (ht : row ∈ targets) (hl : group ∈ groups) (ha : group.graph = row.graph)
    (hc : Covered row group) (more : Outstanding (group.index :: ids)) :
    Outstanding ids :=
  fun r hr g hg hn he =>
    if hi : g.index = group.index then
      have eg : g = group := key_unique Group.index hi index_unique hg hl
      have er : r = row := key_unique Row.graph
        (he.symm.trans ((congrArg Group.graph eg).trans ha)) counts.2.1 hr ht
      er.symm ▸ eg.symm ▸ hc
    else more r hr g hg (fun h => (List.mem_cons.mp h).elim hi hn) he

theorem complete_catalog {ids : List ℕ} (h : ∀ g ∈ groups, g.index ∈ ids) :
    Outstanding ids :=
  fun _ _ g hg hn _ => (hn (h g hg)).elim

theorem Covered.strict {r : Row} {g : Group} {e : Event} {Y : Config}
    (h : Covered r g) (hr : r ∈ targets) (ha : admissible Y) (hc : capped Y)
    (he : Pilot.Upper Y r.additions) (hy : realizes Y r.additions)
    (hs : Labels.Survives Y r g e) (hu : value Y e.added < 65/100)
    (hw : starLaws Y r) : U < energy Y :=
  let ⟨_,hc',_,hrun⟩ := h
  Maximum.grouped_bound hr ha hc he hy hs hu hw hrun hc'

end
end T17.GroupRun
#print axioms T17.GroupRun.take_group
#print axioms T17.GroupRun.Covered.strict
#print axioms T17.GroupRun.Reduced.of_enabled
