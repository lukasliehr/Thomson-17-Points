import T17.MapWalkList
import T17.MapWalkLedger

/-! Incremental coverage. Each chapter has the original row order. A successful
chapter removes exactly those roots independently verified by replay. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def Gap (gs rs : List Graph) : Prop := ∀ g ∈ gs, g ∈ rs ∨ Covered g

theorem Gap.all (gs : List Graph) : Gap gs gs := fun _ hg => .inl hg

theorem Group.gap {gs : List Graph} (h : Group gs) : Gap gs [] :=
  fun g hg => .inr (h g hg)

theorem Gap.join {gs hs xs ys : List Graph} (g : Gap gs xs) (h : Gap hs ys) :
    Gap (gs++hs) (xs++ys) :=
  fun a ha => (List.mem_append.mp ha).elim
    (fun hg => (g _ hg).imp_left fun e => List.mem_append.mpr (Or.inl e))
    (fun hh => (h _ hh).imp_left fun e => List.mem_append.mpr (Or.inr e))

theorem Gap.cons {g : Graph} {gs rs : List Graph} (h : LocalDone 6 (rootCell g))
    (t : Gap gs rs) : Gap (g::gs) rs := by
  intro a ha
  rcases List.mem_cons.mp ha with e|e
  · subst a;exact .inr h.covers
  · exact t _ e

theorem Gap.wait {g : Graph} {gs rs : List Graph} (t : Gap gs rs) :
    Gap (g::gs) (g::rs) := by
  intro a ha
  rcases List.mem_cons.mp ha with e|e
  · exact .inl (List.mem_cons.mpr (.inl e))
  · exact (t _ e).imp_left (List.mem_cons_of_mem _)

theorem Gap.transfer {gs rs : List Graph} (h : Gap gs rs)
    (r : Reaches (fun g => g ∈ rs) allFront) :
    Reaches (fun g => g ∈ gs) allFront :=
  fun g hg => (h g hg).elim (r g) id

theorem Gap.change {gs ts rs : List Graph} (h : Gap gs rs) (e : gs = ts) :
    Gap ts rs := e ▸ h

theorem Gap.nil : Gap [] [] := .all _

def Collection (l : List (Page Available)) :=
  l.flatMap (fun a => allRows a.b a.marks)

theorem Gap.chapter {a : Page Available} {l : List (Page Available)} {xs ys : List Graph}
    (h : Gap (allRows a.b a.marks) xs) (t : Gap (Collection l) ys) :
    Gap (Collection (a::l)) (xs++ys) :=
  h.join t

theorem Gap.total {l : List (Page Available)} {xs ys : List Graph}
    (h : Gap regularStart xs) (t : Gap (Collection l) ys) :
    Gap (listed l) (xs++ys) :=
  h.join t

theorem Gap.complete {gs : List Graph} (h : Gap gs []) :
    Reaches (fun g => g ∈ gs) allFront :=
  h.transfer fun _ hg => False.elim (List.not_mem_nil hg)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.Gap.transfer
