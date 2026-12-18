import T17.MapFastLayers

/-! Balanced lookup for the large C09 target tables.  Instead of walking
    a list of thousands of entries for every split, verify subtree sizes
    once, then descend by index. The ordinary list specification is kept. -/
noncomputable section
open CAP.Enum T17.Labels
namespace T17.Maps.Layers

inductive Bank where
  | leaf (g : Graph)
  | branch (cut : ℕ) (lo hi : Bank)

def Bank.list : Bank → List Graph
  | .leaf g => [g]
  | .branch _ lo hi => lo.list ++ hi.list

def Bank.count : Bank → ℕ
  | .leaf _ => 1
  | .branch _ lo hi => Nat.add lo.count hi.count

def Bank.good : Bank → Bool
  | .leaf _ => true
  | .branch k lo hi => Nat.beq k lo.count && lo.good && hi.good

def Bank.lookup : Bank → ℕ → Option Graph
  | .leaf g,i => if Nat.beq i 0 then some g else none
  | .branch k lo hi,i => if Nat.blt i k then lo.lookup i else hi.lookup (Nat.sub i k)

theorem Bank.length (b : Bank) : b.list.length = b.count := by
  induction b with
  | leaf => rfl
  | branch _ _ _ l r => rw [list,List.length_append,l,r,count]; rfl

theorem Bank.correct (b : Bank) (h : b.good = true) (j : ℕ) :
    b.lookup j = b.list[j]? := by
  induction b generalizing j with
  | leaf => cases j <;> rfl
  | branch k a b l r =>
    simp only [good,Bool.and_eq_true,Nat.beq_eq] at h
    rw [lookup,list]
    have hk := h.1.1.trans a.length.symm
    by_cases q : j < k
    · rw [if_pos (Nat.blt_eq.mpr q),List.getElem?_append_left (q.trans_eq hk)]
      exact l h.1.2 j
    · rw [if_neg (fun e => q (Nat.blt_eq.mp e)),List.getElem?_append_right]
      · rw [← hk];exact r h.2 _
      · exact hk.symm.trans_le (le_of_not_gt q)

/-- Redundant target word in the high bits of the inverse permutation.
    Compare it to the bank once before checking the packed adjacency. -/
def supplied (p : Code) := Nat.shiftRight p.rev 85

def lookupResponse (targets : Bank) (q : Graph) (n : Nat) (i : Vertex)
    (R : Ring) (s r : Nat) (a : Reply) : Bool :=
  (s == a.s) && (r == a.r) && a.perm.valid &&
    (targets.lookup a.idx == some (supplied a.perm)) &&
    matrixMatch q (supplied a.perm) n i R s r a.perm

def lookupSplits (targets : Bank) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || !eligible n (newEdge q n i R s r) ||
      R.replies.any (lookupResponse targets q n i R s r)) r) R.d

def lookupRow (targets : Bank) (n : Nat) (r : Row) : Bool :=
  layout r.g && allBelow (fun i => match r.rings[i]? with
    | none => false
    | some R => lookupSplits targets r.g n (vertex i) R) n

variable {b : Bank} {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {a : Reply}

theorem lookup_good (hb : b.good = true)
    (h : lookupResponse b q n i R s r a = true) :
    fastResponse b.list q n i R s r a = true := by
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨t,z⟩ := Bool.and_eq_true_iff.mp x
  have eq := (b.correct hb a.idx).symm.trans (eq_of_beq z)
  rw [fastResponse,eq]
  exact Bool.and_eq_true_iff.mpr ⟨t,y⟩

theorem lookup_splits (hb : b.good = true)
    (h : lookupSplits b q n i R = true) : fastSplits b.list q n i R = true := by
  rw [lookupSplits,Bool.and_eq_true] at h
  refine Bool.and_eq_true_iff.mpr ⟨h.1,(allBelow_iff _ _).mpr (fun r hr => ?_)⟩
  have ht := (allBelow_iff _ _).mp h.2 r hr
  refine (allBelow_iff _ _).mpr (fun s hs => ?_)
  have he := (allBelow_iff _ _).mp ht s hs
  rw [Bool.or_eq_true,List.any_eq_true] at he ⊢
  exact he.imp_right fun ⟨a,m,e⟩ => ⟨a,m,lookup_good hb e⟩

theorem lookup_row (hb : b.good = true) {z : Row} (h : lookupRow b n z = true) :
    fastRow b.list n z = true := by
  obtain ⟨lo,hq⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨lo,(allBelow_iff _ _).mpr (fun i hi => ?_)⟩
  have ht := (allBelow_iff _ _).mp hq i hi
  split at ht
  · contradiction
  · rename_i R he
    rw [he]; exact lookup_splits hb ht

theorem lookup_level {l : List Row} (hb : b.good = true) (hl : allList layout b.list = true)
    (h : allList (lookupRow b n) l = true) : level n l b.list = true :=
  fast_sound (Bool.and_eq_true_iff.mpr
    ⟨hl,(allList_iff _ _).mpr fun x hx => lookup_row hb ((allList_iff _ _).mp h x hx)⟩)


def Bank.layouts : Bank → Bool
  | .leaf g => layout g
  | .branch _ lo hi => lo.layouts && hi.layouts

theorem Bank.layouts_sound (b : Bank) (h : b.layouts = true) : allList layout b.list = true := by
  induction b with
  | leaf g =>
    change layout g = true at h
    exact (allList_iff _ _).mpr fun z hz => (List.mem_singleton.mp hz).symm ▸ h
  | branch k a b ha hb =>
    obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp h
    rw [list,allList_iff]
    exact fun g hg => (List.mem_append.mp hg).elim
      ((allList_iff _ _).mp (ha e) g) ((allList_iff _ _).mp (hb f) g)

end T17.Maps.Layers

