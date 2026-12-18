import T17.Screen6Walk

/-! Low-word placement experiments for the verified reverse walk.
All changes are evaluation-only. The exact graph, branch mask, journal
and counter are definitionally recovered before the next step. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels T17.Screen5 Finset
namespace T17.Maps.Walk.KeyProbe
open Prune
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
set_option Elab.async false

abbrev Rec := Cell → ℕ → ℕ → ℕ
abbrev Wrap := Rec → Rec

def plainCell (r : Rec) (C : Cell) (w t : ℕ) :=
  forcedCell C (fun V => frcN w (fun b => frcN t (r V b)))

theorem plainCell_eq : plainCell = id :=
  funext fun r => funext fun C => funext fun w => funext fun t =>
    (force_cell C _).trans
      ((force_once w (fun b => frcN t (r C b))).trans (force_once t (r C w)))

def salted (r : Rec) (C : Cell) (w t : ℕ) :=
  let S := C.state
  bind t S.M fun m => bind t S.deg fun d => frcN S.pop fun p =>
  frcN S.four fun a => frcN S.ex fun e =>
  bind t C.mask fun b => bind t C.sums fun y => bind t w fun x =>
    frcN t (r ⟨⟨m,d,p,a,e⟩,b,y,C.marks⟩ x)

theorem salted_eq : salted = id :=
  funext fun r => funext fun C => funext fun w => funext fun t => by
    simp only [salted,bind_eq,force_once,id_eq]

def matrix (r : Rec) (C : Cell) (w t : ℕ) :=
  let S := C.state
  bind (tag S.M) S.M fun m => frcN S.deg fun d =>
    r ⟨⟨m,d,S.pop,S.four,S.ex⟩,C.mask,C.sums,C.marks⟩ w t

theorem matrix_eq : matrix = id :=
  funext fun r => funext fun C => funext fun w => funext fun t => by
    simp only [matrix,bind_eq,force_once,id_eq]

def cursor (r : Rec) (C : Cell) (w t : ℕ) :=
  frcN t (r C w)

theorem cursor_eq : cursor = id :=
  funext fun r => funext fun C => funext fun w => funext fun t =>
    force_once t (r C w)

def walk (wrap : Wrap) (fn : Finish) : ℕ → Rec :=
  Nat.rec (motive := fun _ => Rec)
    (fun C _ t => leafCheck fn C.state t)
    (fun k rec C w t =>
      let a := leafCheck fn C.state t
      pickN (canGrow C (k+1))
        (Direct.fold (Direct.nextBranch (wrap rec) k C w) 45 (omitBits (dashKeys C (k+1)) w) a) a)

def check (wrap : Wrap) (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (walk wrap (rate P J) k C (prior C) 1) 0)

theorem check_id (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) :
    check id P k C J = turboReplay P k C J := rfl

theorem aligned {wrap : Wrap} (e : wrap = id) {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : check wrap P k C J = true) : LocalBy (keysOf P.packets) k C :=
  turboReplay_ok (P:=P) (k:=k) (C:=C) (J:=J)
    ((check_id P k C J).symm.trans
      ((congrArg (fun f => check f P k C J) e).symm.trans h))

end T17.Maps.Walk.KeyProbe
#print axioms T17.Maps.Walk.KeyProbe.aligned
