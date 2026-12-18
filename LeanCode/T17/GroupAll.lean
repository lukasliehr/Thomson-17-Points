import T17.LabelsPilot
import T17.GroupG00
import T17.GroupG02
import T17.GroupG03
import T17.GroupG04
import T17.GroupG05
import T17.GroupG06
import T17.GroupG09
import T17.GroupG10
import T17.GroupG11
import T17.GroupG13
import T17.GroupG14
import T17.GroupG15
import T17.GroupG18
import T17.GroupG20
import T17.GroupG21
import T17.GroupG23
import T17.GroupG24
import T17.GroupG25
import T17.GroupG26
import T17.GroupG27
import T17.GroupG30


/-! C17. All grouped branch streams and handoffs. Only the counter and
shape obligations are asserted in this module. Arithmetic tests for the
terminal boxes have their own soundness and instance obligations. -/
namespace T17.Grouped
open Labels

def fitsGroup (g : Group) (p : Forest) : Prop :=
  Closed p 1 ∧ observed p = ⟨g.partCount,g.nodes,g.leaves,g.dead⟩

def plans : List (ℕ × Forest) := [
  (0, G00.tree),
  (2, G02.tree),
  (3, G03.tree),
  (4, G04.tree),
  (5, G05.tree),
  (6, G06.tree),
  (9, G09.tree),
  (10, G10.tree),
  (11, G11.tree),
  (13, G13.tree),
  (14, G14.tree),
  (15, G15.tree),
  (18, G18.tree),
  (20, G20.tree),
  (21, G21.tree),
  (23, G23.tree),
  (24, G24.tree),
  (25, G25.tree),
  (26, G26.tree),
  (27, G27.tree),
  (30, G30.tree)]

def paired (gs : List Group) (ts : List (ℕ × Forest)) : Prop :=
  List.Forall₂ (fun g t => g.index = t.1 ∧ fitsGroup g t.2) gs ts

private theorem bind {g : Group} {p : Forest}
    (h : Closed p 1 ∧ stats p = ⟨g.partCount,g.nodes,g.leaves,g.dead⟩) : fitsGroup g p :=
  ⟨h.1, h.1.stats_eq.symm.trans h.2⟩

theorem all_closed : paired groups plans :=
  .cons ⟨rfl,bind G00.complete⟩ (
  .cons ⟨rfl,bind G02.complete⟩ (
  .cons ⟨rfl,bind G03.complete⟩ (
  .cons ⟨rfl,bind G04.complete⟩ (
  .cons ⟨rfl,bind G05.complete⟩ (
  .cons ⟨rfl,bind G06.complete⟩ (
  .cons ⟨rfl,bind G09.complete⟩ (
  .cons ⟨rfl,bind G10.complete⟩ (
  .cons ⟨rfl,bind G11.complete⟩ (
  .cons ⟨rfl,bind G13.complete⟩ (
  .cons ⟨rfl,bind G14.complete⟩ (
  .cons ⟨rfl,bind G15.complete⟩ (
  .cons ⟨rfl,bind G18.complete⟩ (
  .cons ⟨rfl,bind G20.complete⟩ (
  .cons ⟨rfl,bind G21.complete⟩ (
  .cons ⟨rfl,bind G23.complete⟩ (
  .cons ⟨rfl,bind G24.complete⟩ (
  .cons ⟨rfl,bind G25.complete⟩ (
  .cons ⟨rfl,bind G26.complete⟩ (
  .cons ⟨rfl,bind G27.complete⟩ (
  .cons ⟨rfl,bind G30.complete⟩ (
  .nil)))))))))))))))))))))


def totals : List (ℕ × Forest) → Counts
  | [] => ⟨0,0,0,0⟩
  | (_,p)::ts => plus (observed p) (totals ts)

def recorded : List Group → Counts
  | [] => ⟨0,0,0,0⟩
  | g::gs => plus ⟨g.partCount, g.nodes, g.leaves, g.dead⟩ (recorded gs)

theorem total_eq {gs ts} (h : paired gs ts) : totals ts = recorded gs := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ plus h.2.2 ih

theorem counted : totals plans = ⟨4772,36955007,18477464,50⟩ :=
  (total_eq all_closed).trans (by decide +kernel)

theorem covers {gs ts} (h : paired gs ts) :
    ∀ g ∈ gs, ∃ p, (g.index,p) ∈ ts ∧ fitsGroup g p := by
  induction h with
  | nil => simp
  | @cons g t gs ts h _ ih =>
    exact fun g' hg' => (List.mem_cons.mp hg').elim
      (fun e => e.symm ▸ ⟨t.2, List.mem_cons.mpr (.inl (by rw [h.1])), h.2⟩)
      (fun hm => (ih g' hm).elim fun p ⟨hp,hf⟩ => ⟨p,List.mem_cons_of_mem _ hp,hf⟩)

theorem group_coverage (g : Group) (hg : g ∈ groups) :
    ∃ p, (g.index,p) ∈ plans ∧ fitsGroup g p := covers all_closed g hg

end T17.Grouped
#print axioms T17.Grouped.counted
#print axioms T17.Grouped.group_coverage
