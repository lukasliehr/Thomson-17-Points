import T17.MapWalkSides
import T17.MapWalkLocal

/-! Maintain a mask of forbidden side and low-degree edges. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk
namespace Prune
variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j a b : Vertex} {n k m w : ℕ} {L : Marks} {C : Cell}

theorem endpoints (h : Ends p (i,j) x y) :
    (p i = x ∨ p i = y) ∧ (p j = x ∨ p j = y) ∧
    (x = p i ∨ x = p j) ∧ (y = p i ∨ y = p j) := by
  change (p i = x ∧ p j = y) ∨ (p i = y ∧ p j = x) at h
  rcases h with ⟨hx,hy⟩|⟨hy,hx⟩ <;> simp [hx,hy]

theorem off_side (s : A.Cut x u y v) (h : Live A (p a) (p b))
    (hi : p i = x ∨ p i = y) (hj : p j = u ∨ p j = v) :
    (both i j).testBit (place a b) = false :=
  both_ok a b i j (fun e => h.avoid s (e.1.symm ▸ hi) (e.2.symm ▸ hj))
    (fun e => h.rev.avoid s (e.2.symm ▸ hi) (e.1.symm ▸ hj))

theorem nonincident (s : A.Cut x u y v) (hd : TrueAt S A p)
    (h : Live A (p a) (p b)) (hi : p i = x ∨ p i = y) {z : Pair} (hz : Ends p z u v) :
    (adjacentTo S i z).testBit (place a b) = false := by
  unfold adjacentTo
  split
  · rename_i d
    have e : A.degree (p i) = 4 := (hd.degAt i).symm.trans (Nat.eq_of_beq_eq_true d)
    have l := h.left
    have r := h.right
    exact endpoint_ok i a b (by intro j; rw [j] at l; omega)
      (by intro j; rw [j] at r; omega)
  have parts := endpoints (i := z.1) (j := z.2) hz
  rw [Nat.lor_eq,Nat.testBit_or,off_side s h hi parts.1,off_side s h hi parts.2.1]
  rfl

theorem update (s : A.Cut x u y v) (he : Ends p (i,j) x y)
    (hd : TrueAt S A p) (safe : Safe w (A.split x u y v) p) :
    Safe (Nat.lor w (blocked S i j)) A p :=
  have hz := (found s hd.toAt he).1
  have hr := endpoints he
  fun a b h => by
    rw [Nat.lor_eq,Nat.testBit_or,safe a b (h.up s),blocked,shortcutAlt_eq,Nat.lor_eq,
      Nat.testBit_or,nonincident s hd h hr.1 hz,nonincident s hd h hr.2.1 hz]
    rfl

theorem masked_down (s : A.Cut x u y v) (hl : A.Least x y) (o : Origin A n)
    (hn : n+1 ≤ 6) (hk : n ≤ k) (h : On C (A.split x u y v) p)
    (safe : Safe w (A.split x u y v) p) :
    ∃ i j, (omitBits (C.keys (k+1)) w).testBit (place i j) = true ∧
      C.good k i j = true ∧ On (C.down i j) A p ∧
      Safe (Nat.lor w (blocked (C.state.drop i j) i j)) A p := by
  obtain ⟨i,j,hij,he⟩ := sorted_pair s p
  have hit := band_hit s hl o hn hk h.grid h.head hij he
  have d : GridAt (C.state.drop i j) A p (unmark C.mask i j) := by
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · exact GridAt.down s h.grid a b
    · exact GridAt.down_rev s h.grid b a
  obtain ⟨g,r⟩ := counted_ok s hl o hn hk d.toTrueAt he h.record
  have live : Live (A.split x u y v) (p i) (p j) := by
    change (p i = x ∧ p j = y) ∨ (p i = y ∧ p j = x) at he
    rcases he with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact Live.diagonal s
    · exact (Live.diagonal s).rev
  refine ⟨i,j,omitBits_hit (by rwa [Cell.keys,h.sums]) (safe _ _ live),g,
    ⟨d,?_,r,?_⟩,update s he d.toTrueAt safe⟩
  · change C.sums - (cross i + cross j) = _
    rw [h.sums]
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · exact delta A p s a b
    · rw [add_comm (cross i)]
      exact delta A p s b a
  · change known A p (some (i,j))
    change (p i = x ∧ p j = y) ∨ (p i = y ∧ p j = x) at he
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨u,v,by rw [a,b];exact s.allow⟩
    · exact ⟨v,u,by
        rw [a,b]
        exact ⟨s.old.rot.rot,fun z yz xz => (s.allow.exact_two z xz yz).symm⟩⟩

end Prune
end T17.Maps.Walk
#print axioms T17.Maps.Walk.Prune.masked_down
