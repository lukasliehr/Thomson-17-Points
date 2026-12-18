import T17.MapFast

/-! Packed verification supplies precisely the original layer theorem. -/

noncomputable section
open CAP CAP.Enum T17.Labels
namespace T17.Maps.Layers

def fastResponse (targets : List Graph) (q : Graph) (n : Nat) (i : Vertex)
    (R : Ring) (s r : Nat) (a : Reply) : Bool :=
  (s == a.s) && (r == a.r) && a.perm.valid &&
    (match targets[a.idx]? with
    | none => false
    | some t => matrixMatch q t n i R s r a.perm)

def fastSplits (targets : List Graph) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || !eligible n (newEdge q n i R s r) ||
      R.replies.any (fastResponse targets q n i R s r)) r) R.d

def fastRow (targets : List Graph) (n : Nat) (r : Row) : Bool :=
  layout r.g && allBelow (fun i => match r.rings[i]? with
    | none => false
    | some R => fastSplits targets r.g n (vertex i) R) n

def fastLevel (n : Nat) (src : List Row) (dst : List Graph) :=
  allList layout dst && allList (fastRow dst n) src

variable {targets : List Graph} {q : Graph} {n : Nat} {i : Vertex}
    {R : Ring} {s r : Nat} {a : Reply}

theorem response_ok (hl : allList layout targets = true) (hq : layout q = true)
    (h : fastResponse targets q n i R s r a = true) : response targets q n i R s r a = true := by
  rw [fastResponse,Bool.and_eq_true] at h
  rw [response,Bool.and_eq_true]
  refine ⟨h.1,?_⟩
  have ha := h.2
  split at ha
  · contradiction
  · rename_i t he
    rw [he]
    change allPairs _ = true
    have ht := (allList_iff _ _).mp hl t (List.mem_of_getElem? he)
    unfold allPairs allV
    exact (allBelow_iff _ _).mpr fun j _ => (allBelow_iff _ _).mpr fun k _ =>
      beq_iff_eq.mpr (matrix_sound hq ht ha _ _)

theorem splits_ok (hl : allList layout targets = true) (hq : layout q = true)
    (h : fastSplits targets q n i R = true) : allSplits targets q n i R = true := by
  rw [fastSplits,Bool.and_eq_true] at h
  refine Bool.and_eq_true_iff.mpr ⟨h.1,(allBelow_iff _ _).mpr (fun r hr => ?_)⟩
  have ht := (allBelow_iff _ _).mp h.2 r hr
  refine (allBelow_iff _ _).mpr (fun s hs => ?_)
  have he := (allBelow_iff _ _).mp ht s hs
  rw [Bool.or_eq_true,List.any_eq_true] at he ⊢
  exact he.imp_right fun ⟨a,m,e⟩ => ⟨a,m,response_ok hl hq e⟩

theorem fast_sound {src : List Row} (h : fastLevel n src targets = true) :
    level n src targets = true := by
  obtain ⟨lay,hh⟩ := Bool.and_eq_true_iff.mp h
  refine (allList_iff _ _).mpr (fun r hr => ?_)
  obtain ⟨lo,hb⟩ := Bool.and_eq_true_iff.mp ((allList_iff _ _).mp hh r hr)
  refine (allBelow_iff _ _).mpr (fun i hi => ?_)
  have ht := (allBelow_iff _ _).mp hb i hi
  split at ht
  · contradiction
  · rename_i R eh
    rw [eh]
    exact splits_ok lay lo ht

end T17.Maps.Layers

