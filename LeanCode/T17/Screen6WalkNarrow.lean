import T17.Screen6WalkBranch
import T17.MapWalkInclude

/-! N31 checks with the current five-bit degree gate. All record order,
terminal witnesses and branch work are preserved. -/
noncomputable section
open CAP T17.Labels T17.Screen5
namespace T17.Maps.Walk.KeyProbe
open Prune
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
set_option Elab.async false

def pass (wrap : Wrap) (fn : Finish) : ℕ → Rec :=
  Nat.rec (motive := fun _ => Rec)
    (fun C _ t => leafCheck fn C.state t)
    (fun k rec C w t =>
      let a := leafCheck fn C.state t
      pickN (canGrow C (k+1))
        (Direct.fold (Direct.narrowBranch (wrap rec) k C w) 45 (omitBits (dashKeys C (k+1)) w) a) a)

abbrev Key := State → ℕ → ℕ
def runAt (wrap : Wrap) (p q m : Binder) (index : Key) (P : Catalog) (k : ℕ)
    (C : Cell) (J : Journal) :=
  !(Nat.beq (pass wrap (read p q m index P J) k C (prior C) 1) 0)

theorem id_run (index : Key) (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) :
    runAt id force force free index P k C J = narrowReplay P k C J := rfl

theorem tested {wrap : Wrap} {p q m : Binder} {index : Key}
    (hw : wrap = id) (hp : p = free) (hq : q = free) (hm : m = free)
    {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : runAt wrap p q m index P k C J = true) : LocalBy (keysOf P.packets) k C :=
  let h₀ := congrArg (fun f => runAt f p q m index P k C J) hw
  let h₁ := congrArg (fun f => runAt id f q m index P k C J) (hp.trans force_free.symm)
  let h₂ := congrArg (fun f => runAt id force f m index P k C J) (hq.trans force_free.symm)
  let h₃ := congrArg (fun f => runAt id force force f index P k C J) hm
  narrowReplay_ok (P:=P) (k:=k) (C:=C) (J:=J)
    ((id_run index P k C J).symm.trans
     (h₃.symm.trans (h₂.symm.trans (h₁.symm.trans (h₀.symm.trans h)))))

def byCursor : Key := fun _ t => t
def byWord : Key := fun S _ => tag S.M
def byHigh : Key := fun S _ => Nat.shiftRight S.M 225


theorem BaselineRun {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : runAt id force force free byCursor P k C J = true) : LocalBy (keysOf P.packets) k C :=
  tested (wrap:=id) (p:=force) (q:=force) (m:=free) (index:=byCursor) rfl force_free force_free rfl h

theorem CursorRun {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : runAt cursor force force free byCursor P k C J = true) : LocalBy (keysOf P.packets) k C :=
  tested (wrap:=cursor) (p:=force) (q:=force) (m:=free) (index:=byCursor) cursor_eq force_free force_free rfl h

theorem ImageRun {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : runAt id force force force byCursor P k C J = true) : LocalBy (keysOf P.packets) k C :=
  tested (wrap:=id) (p:=force) (q:=force) (m:=force) (index:=byCursor) rfl force_free force_free force_free h

theorem LowRun {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : runAt cursor bind bind force byCursor P k C J = true) : LocalBy (keysOf P.packets) k C :=
  tested (wrap:=cursor) (p:=bind) (q:=bind) (m:=force) (index:=byCursor) cursor_eq bind_free bind_free force_free h

theorem HiRun {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : runAt id bind bind bind byHigh P k C J = true) : LocalBy (keysOf P.packets) k C :=
  tested (wrap:=id) (p:=bind) (q:=bind) (m:=bind) (index:=byHigh) rfl bind_free bind_free bind_free h

theorem WordRun {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : runAt id bind bind bind byWord P k C J = true) : LocalBy (keysOf P.packets) k C :=
  tested (wrap:=id) (p:=bind) (q:=bind) (m:=bind) (index:=byWord) rfl bind_free bind_free bind_free h

theorem FreeRun {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : runAt id free free force byCursor P k C J = true) : LocalBy (keysOf P.packets) k C :=
  tested (wrap:=id) (p:=free) (q:=free) (m:=force) (index:=byCursor) rfl rfl rfl force_free h

theorem PlainRun {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : runAt plainCell free free force byCursor P k C J = true) : LocalBy (keysOf P.packets) k C :=
  tested (wrap:=plainCell) (p:=free) (q:=free) (m:=force) (index:=byCursor) plainCell_eq rfl rfl force_free h
end T17.Maps.Walk.KeyProbe
#print axioms T17.Maps.Walk.KeyProbe.tested
