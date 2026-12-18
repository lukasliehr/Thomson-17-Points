import T17.MapMixed
import T17.MapPackedRow

/-! Transfer the slot-indexed proof of a split to the original
    checker by exhibiting a list of the successfully checked requests. -/

noncomputable section
open CAP CAP.Enum T17.Labels
namespace T17.Maps.Layers

variable {b : Bank} {n : ℕ} {q : Graph} {i : Vertex} {R : Ring} {s r : ℕ}

def request (b : Bank) (R : Ring) (s r : ℕ) : Reply :=
  let x := slot 162 (Nat.shiftRight R.order.rev 85) (address s r)
  let k := Nat.sub (Nat.land 262143 x) 1
  ⟨s,r,k,⟨Nat.shiftRight x 18,(b.lookup k).getD 0⟩⟩

def expandRing (b : Bank) (R : Ring) : Ring :=
  {R with replies := (List.range R.d).flatMap fun r =>
    (List.range r).map fun s => request b R s r}

def expandRow (b : Bank) (r : Row) : Row := {r with rings := r.rings.map (expandRing b)}

theorem offered (hq : layout q = true)
    (hn : n < 17) (hi : i.val < n) (hc : cycles q n i R = true)
    (hp : prefixOK R = true) (hs : s+2 ≤ r) (hr : r < R.d)
    (he : eligible n (newEdge q n i R s r) = true)
    (h : packedSplit b q n i R s r = true) :
    offers b q n i R s r (request b R s r) = true := by
  unfold packedSplit at h
  dsimp only at h
  split at h
  · rw [eligibility hq hn hi hc hp hs hr,he] at h
    contradiction
  · split at h
    · contradiction
    · rename_i t ht
      simp only [offers,request,Nat.beq_refl,ht,Option.getD_some,Bool.true_and,beq_self_eq_true]
      exact h

theorem translated_ring (hq : layout q = true)
    (hn : n < 17) (hi : i.val < n) (h : packing b q n i R = true) :
    choices b q n i (expandRing b R) = true := by
  obtain ⟨e,t⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc,hp⟩ := links_ok hn hq e
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hc,hp⟩,?_⟩
  refine (allBelow_iff _ _).mpr fun r hr => (allBelow_iff _ _).mpr fun s _ => ?_
  by_cases legal' : legal R s r = true
  · have hs := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp legal').1
    have ht := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp t r hr) s (show s < r-1 by omega)
    have packed := (Bool.or_eq_true_iff.mp ht).resolve_left (by simp [legal'])
    by_cases he : eligible n (newEdge q n i R s r) = true
    · refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr ?_)))
      refine List.any_eq_true.mpr ⟨request b R s r,?_,?_⟩
      · exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,
          List.mem_map.mpr ⟨s,List.mem_range.mpr (by omega),rfl⟩⟩
      · exact offered hq hn hi hc hp hs hr he packed
    · exact Bool.or_eq_true_iff.mpr (Or.inr (show (!eligible n (newEdge q n i R s r)) = true by simp [Bool.eq_false_iff.mpr he]))
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr
      (Or.inl (show (!legal R s r) = true by simp [Bool.eq_false_iff.mpr legal']))))

theorem translated {row : Row} (hn : n < 17) (h : packedRow b n row = true) :
    network b n (expandRow b row) = true := by
  obtain ⟨hg,t⟩ := Bool.and_eq_true_iff.mp h
  have hq := Decode.sound hg
  refine Bool.and_eq_true_iff.mpr ⟨hq,(allBelow_iff _ _).mpr (fun i hi => ?_)⟩
  have e := (allBelow_iff _ _).mp t i hi
  split at e
  · contradiction
  · rename_i R hr
    simp only [expandRow,List.getElem?_map,hr,Option.map_some]
    exact translated_ring hq hn (by rw [vertex];simpa [Nat.mod_eq_of_lt (hi.trans hn)]) e

end T17.Maps.Layers
#print axioms T17.Maps.Layers.translated

