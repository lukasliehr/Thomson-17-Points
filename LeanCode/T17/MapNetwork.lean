import T17.MapRoute
import T17.MapFamilies

/-! E5. C09 split layers certified with bit-permutation networks. -/
noncomputable section
open CAP CAP.Enum T17.Labels
namespace T17.Maps.Layers

def offers (targets : Bank) (q : Graph) (n : Nat) (i : Vertex)
    (R : Ring) (s r : Nat) (a : Reply) : Bool :=
  Nat.beq s a.s && Nat.beq r a.r &&
    (targets.lookup a.idx == some a.perm.rev) &&
    compare q n i R s r a.perm.rev a.perm.fwd

def choices (targets : Bank) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && prefixOK R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || R.replies.any (offers targets q n i R s r) ||
      !eligible n (newEdge q n i R s r)) r) R.d

def network (targets : Bank) (n : Nat) (r : Row) : Bool :=
  layout r.g && allBelow (fun i => match r.rings[i]? with
    | none => false
    | some R => choices targets r.g n (vertex i) R) n

variable {b : Bank} {n : ℕ} {g : Graph} {i : Vertex} {R : Ring} {H : AdjTable}
variable {r : Row} {src : List Row}

theorem network_sound (hb : b.good = true) (hl : b.layouts = true)
    (hn : n < 17) (h : network b n r = true)
    (split : ∀ q, Same (edge q) (edge r.g) → Prefix n q → SplitOf q n H)
    (fit : ∀ G, Same G H → eligible n G = true) : ∃ q ∈ b.list, Same (edge q) H := by
  obtain ⟨hq,ht⟩ := Bool.and_eq_true_iff.mp h
  have keys (i : Vertex) (hi : i.val < n) : ∃ R, choices b r.g n i R = true := by
    have e := (allBelow_iff _ _).mp ht i.val hi
    rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at e
    split at e
    · contradiction
    · exact ⟨_,e⟩
  have act : Prefix n r.g := by
    intro i hi
    obtain ⟨R,hr⟩ := keys _ hi
    have x := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hr).1).1
    simp only [cycles,Bool.and_eq_true,Nat.ble_eq] at x
    obtain ⟨⟨⟨⟨_,hd⟩,_⟩,adj⟩,_⟩ := x
    refine ⟨R.order.fn 0,?_⟩
    rw [eq_of_beq (allV_sound adj 0),Nat.blt_eq]
    change 0 < R.d
    omega
  obtain ⟨i,u,v,C,hi,cut,graphs⟩ := split r.g ⟨Equiv.refl _,fun _ _ => rfl⟩ act
  obtain ⟨R,hR⟩ := keys _ hi
  obtain ⟨t,all⟩ := Bool.and_eq_true_iff.mp hR
  obtain ⟨hc,pref⟩ := Bool.and_eq_true_iff.mp t
  have hcp := hc
  simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hcp
  obtain ⟨⟨⟨⟨hp,_⟩,hcard⟩,adj⟩,link⟩ := hcp
  let p := R.order.perm hp
  have e : Link (edge r.g) i R.d p := by
    refine ⟨hcard.trans hn,fun j => ?_,(allBelow_iff _ _).mp link⟩
    change edge _ _ (R.order.fn j) = true ↔ _
    rw [eq_of_beq (allV_sound adj j),Nat.blt_eq]
  obtain ⟨s,k,h₁,h₂,h₃,h₄⟩ := convert_cut (R := R) e (fun _ => rfl) cut graphs
  have y := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp all k h₂) s (by omega)
  have hleg : legal R s k = true := by simp [legal,Nat.ble_eq,h₁];omega
  have hfit := fit _ h₄
  simp only [hleg,hfit,Bool.not_true,Bool.false_or,Bool.or_false,List.any_eq_true] at y
  obtain ⟨a,_,ok⟩ := y
  obtain ⟨z,hcmp⟩ := Bool.and_eq_true_iff.mp ok
  have qq := (b.correct hb a.idx).symm.trans (eq_of_beq (Bool.and_eq_true_iff.mp z).2)
  have mem := List.mem_of_getElem? qq
  have hDst := (allList_iff _ _).mp (b.layouts_sound hl) _ mem
  obtain ⟨f,hf⟩ := compare_sound hq hDst hn hi hc pref h₁ h₂ hcmp
  obtain ⟨j,hj⟩ := h₄
  refine ⟨_,mem,f.symm.trans j,fun x y => ?_⟩
  simpa [Equiv.trans_apply] using
    (hf (f.symm x) (f.symm y)).symm.trans (hj (f.symm x) (f.symm y))

theorem Covers.network (hs : Covers n (src.map Row.g))
    (hb : b.good = true) (hl : b.layouts = true) (hn : 6 ≤ n ∧ n < 17)
    (checks : allList (Layers.network b n) src = true) : Covers (n+1) b.list := by
  intro H e
  cases e with
  | start => omega
  | grow prev split fit =>
    obtain ⟨g,hg,p,hp⟩ := hs _ prev
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    have hk := (allList_iff _ _).mp checks _ hr
    refine network_sound hb hl hn.2 hk ?_ fit
    rintro q ⟨j,hj⟩
    exact split q ⟨j.trans p,fun i k => (hj i k).trans (hp _ _)⟩

end T17.Maps.Layers
#print axioms T17.Maps.Layers.Covers.network

