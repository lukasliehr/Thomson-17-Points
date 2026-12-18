import T17.GroupRunPiece
import T17.GroupAll

/-! Convert a list of checked grouped plans into the precise replay
obligations for the complete group ledger. Equal graph numbers determine both the concrete row and
the concrete group because the two lists have already passed distinctness. -/
namespace T17.GroupRun
open Trees V34Batch Grouped Labels
noncomputable section

theorem key_unique {α : Type} (key : α → ℕ) {a b : α} (h : key a = key b) :
    ∀ {xs : List α}, (xs.map key).Nodup → a ∈ xs → b ∈ xs → a = b
  | [], _, ha, _ => by contradiction
  | q :: qs, hn, ha, hb =>
    let ⟨hx,ht⟩ := List.nodup_cons.mp (show (key q :: qs.map key).Nodup from hn)
    (List.mem_cons.mp ha).elim
      (fun ea => (List.mem_cons.mp hb).elim
        (fun eb => ea.trans eb.symm)
        (fun hq => (hx (List.mem_map.mpr ⟨b,hq,h.symm.trans (congrArg key ea)⟩)).elim))
      (fun hq => (List.mem_cons.mp hb).elim
        (fun eb => (hx (List.mem_map.mpr ⟨a,hq,h.trans (congrArg key eb)⟩)).elim)
        (key_unique key h ht hq))

theorem index_unique : (groups.map Group.index).Nodup := by decide +kernel
theorem plan_unique : (plans.map Prod.fst).Nodup := by decide +kernel

structure Entry where
  row : Row
  group : Group
  plan : Forest
  target : row ∈ targets
  listed : group ∈ groups
  aligned : group.graph = row.graph
  located : (group.index,plan) ∈ plans
  replay : Proof (source row group) plan false [initial]

def Run (r : Row) (g : Group) (p : Forest) :=
  ∃ angles, Replay (source r g).checker angles p false [Trees.full]

def Pending (finished : List ℕ) : Prop :=
  ∀ r ∈ targets, ∀ g ∈ groups, g.index ∉ finished → g.graph = r.graph →
    ∀ p, (g.index,p) ∈ plans → Run r g p

/-- Same type as GroupRuns in CapForest, kept independent to avoid an import cycle. -/
def AllRuns : Prop :=
  ∀ r : Row, ∀ hr : r ∈ targets, ∀ g ∈ groups, g.graph = r.graph →
    ∀ p, (g.index,p) ∈ plans →
      ∃ angles, Replay
        ⟨Maximum.trim r g, Links.propagate (Links.rowLinks r), (Maximum.catalog r hr).priced⟩
          angles p false [Trees.full]

theorem Entry.atIndex (d : Entry) {r : Row} {g : Group} {p : Forest}
    (hr : r ∈ targets) (hg : g ∈ groups) (hi : g.index = d.group.index)
    (ha : g.graph = r.graph) (hp : (g.index,p) ∈ plans) :
    Run r g p :=
  have eg : g = d.group := key_unique Group.index hi index_unique hg d.listed
  have er : r = d.row := key_unique Row.graph
    (ha.symm.trans ((congrArg Group.graph eg).trans d.aligned)) counts.2.1 hr d.target
  have ep : p = d.plan := congrArg Prod.snd
    (key_unique Prod.fst hi plan_unique hp d.located)
  have hx : Run d.row d.group d.plan := ⟨true,root d.replay⟩
  er.symm ▸ eg.symm ▸ ep.symm ▸ hx

theorem Entry.remove (d : Entry) {xs : List ℕ} (h : Pending (d.group.index :: xs)) :
    Pending xs :=
  fun r hr g hg ht ha p hp =>
    if hi : g.index = d.group.index then d.atIndex hr hg hi ha hp
    else h r hr g hg (fun hmem => (List.mem_cons.mp hmem).elim hi ht) ha p hp

theorem close_all (h : Pending []) : AllRuns :=
  fun r hr g hg ha p hp => h r hr g hg (List.not_mem_nil) ha p hp

end
end T17.GroupRun
#print axioms T17.GroupRun.Entry.remove
#print axioms T17.GroupRun.close_all
