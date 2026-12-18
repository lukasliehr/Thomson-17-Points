import T17.MapPrimitiveSound

noncomputable section
open T17.Labels CAP CAP.Enum
namespace T17.Maps.Layers

def rapidResponse (targets : Bank) (q : Graph) (n : Nat) (i : Vertex)
    (R : Ring) (s r : Nat) (a : Reply) : Bool :=
  Nat.beq s a.s && Nat.beq r a.r &&
    (targets.lookup a.idx == some (supplied a.perm)) &&
    cert q n i R s r a.perm

def rapidSplits (targets : Bank) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || !eligible n (newEdge q n i R s r) ||
      R.replies.any (rapidResponse targets q n i R s r)) r) R.d

def rapidRow (targets : Bank) (n : Nat) (r : Row) : Bool :=
  layout r.g && allBelow (fun i => match r.rings[i]? with
    | none => false
    | some R => rapidSplits targets r.g n (vertex i) R) n

variable {b : Bank} {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {a : Reply}

theorem rapidResponse_ok (hb : b.good = true) (hl : allList layout b.list = true)
    (hn : n < 17) (hi : i.val < n) (hc : cycles q n i R = true)
    (h : rapidResponse b q n i R s r a = true) :
    lookupResponse b q n i R s r a = true := by
  obtain ⟨x,hc'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨t,z⟩ := Bool.and_eq_true_iff.mp x
  have eq := (b.correct hb a.idx).symm.trans (eq_of_beq z)
  have ht := (allList_iff _ _).mp hl _ (List.mem_of_getElem? eq)
  simp only [lookupResponse,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨by simpa only [Bool.and_eq_true,Nat.beq_eq] using t, code_ok hc'⟩,
    eq_of_beq z⟩,fast_valid hn hi hc ht hc'⟩

theorem rapidSplits_ok (hb : b.good = true) (hl : allList layout b.list = true)
    (hn : n < 17) (hi : i.val < n) (h : rapidSplits b q n i R = true) :
    lookupSplits b q n i R = true := by
  rw [rapidSplits,Bool.and_eq_true] at h
  refine Bool.and_eq_true_iff.mpr ⟨h.1,(allBelow_iff _ _).mpr (fun r hr => ?_)⟩
  have ht := (allBelow_iff _ _).mp h.2 r hr
  refine (allBelow_iff _ _).mpr (fun s hs => ?_)
  have he := (allBelow_iff _ _).mp ht s hs
  rw [Bool.or_eq_true,List.any_eq_true] at he ⊢
  exact he.imp_right fun ⟨a,m,e⟩ => ⟨a,m,rapidResponse_ok hb hl hn hi h.1 e⟩

theorem rapidRow_ok (hb : b.good = true) (hl : allList layout b.list = true)
    (hn : n < 17) {z : Row} (h : rapidRow b n z = true) :
    lookupRow b n z = true := by
  obtain ⟨lo,hq⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨lo,(allBelow_iff _ _).mpr (fun i hi => ?_)⟩
  have ht := (allBelow_iff _ _).mp hq i hi
  split at ht
  · contradiction
  · rename_i R he
    rw [he];exact rapidSplits_ok hb hl hn (by rw [vertex];simpa [Nat.mod_eq_of_lt (hi.trans hn)]) ht

end T17.Maps.Layers
#print axioms T17.Maps.Layers.rapidRow_ok

