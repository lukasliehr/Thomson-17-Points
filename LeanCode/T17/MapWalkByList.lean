import T17.MapWalkByRun
import T17.MapWalkByJoin

/-! Assemble reduced-catalog reverse certificates and direct family proofs. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}

variable {g : Graph} {ts us gs rs : List Graph}

def DoneBy (ts gs : List Graph) : Prop := ∀ g ∈ gs, CoveredBy ts g

theorem DoneBy.cons (h : LocalBy ts 6 (rootCell g)) (t : DoneBy ts gs) :
    DoneBy ts (g::gs) := by
  intro a ha
  rcases List.mem_cons.mp ha with e|e
  · subst a; exact h.covers
  · exact t _ e

theorem DoneBy.nil : DoneBy ts [] := by simp [DoneBy]

theorem DoneBy.append (h : DoneBy ts gs) (t : DoneBy ts rs) : DoneBy ts (gs++rs) :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (t a)

theorem DoneBy.change (h : DoneBy ts gs) (e : gs = rs) : DoneBy ts rs := e ▸ h

theorem DoneBy.enlarge (h : DoneBy ts gs) (sub : ts ⊆ us) : DoneBy us gs :=
  ReachesBy.enlarge (roots := fun g => g ∈ gs) h sub

theorem DoneBy.byFront (h : Group gs) : DoneBy allFront gs :=
  fun _ hg => (h _ hg).byFront

theorem DoneBy.chapter {l : List (Page Available)} {a : Page Available}
    (h : DoneBy ts (allRows a.b a.marks)) (t : DoneBy ts (Collection l)) :
    DoneBy ts (Collection (a::l)) := h.append t

theorem DoneBy.all {l : List (Page Available)} (hl : l.map Page.b = highBlocks)
    (h : DoneBy ts regularStart) (t : DoneBy ts (Collection l)) :
    ReachesBy Pruned ts :=
  (ReachesBy.ofList hl (show ReachesBy (fun g => g ∈ listed l) ts from h.append t)).addSecond

def RemainsBy (ts gs rs : List Graph) : Prop :=
  ∀ g ∈ gs, g ∈ rs ∨ CoveredBy ts g

theorem RemainsBy.full (gs : List Graph) : RemainsBy ts gs gs := fun _ h => .inl h

theorem DoneBy.finished (h : DoneBy ts gs) : RemainsBy ts gs [] :=
  fun _ hy => .inr (h _ hy)

theorem RemainsBy.transfer (h : RemainsBy ts gs rs) (r : ReachesBy (fun g => g ∈ rs) ts) :
    ReachesBy (fun g => g ∈ gs) ts := fun g hg => (h _ hg).elim (r g) id

theorem RemainsBy.join {xs ys : List Graph} (h : RemainsBy ts gs xs)
    (t : RemainsBy ts rs ys) : RemainsBy ts (gs++rs) (xs++ys) :=
  fun g hg => (List.mem_append.mp hg).elim
    (fun m => (h g m).imp_left fun e => List.mem_append.mpr (Or.inl e))
    (fun m => (t g m).imp_left fun e => List.mem_append.mpr (Or.inr e))

theorem RemainsBy.chapter {a : Page Available} {l : List (Page Available)} {xs ys : List Graph}
    (h : RemainsBy ts (allRows a.b a.marks) xs)
    (t : RemainsBy ts (Collection l) ys) :
    RemainsBy ts (Collection (a::l)) (xs++ys) := h.join t

theorem RemainsBy.total {l : List (Page Available)} {xs ys : List Graph}
    (h : RemainsBy ts regularStart xs) (t : RemainsBy ts (Collection l) ys) :
    RemainsBy ts (listed l) (xs++ys) := h.join t

end T17.Maps.Walk
#print axioms T17.Maps.Walk.DoneBy.all
