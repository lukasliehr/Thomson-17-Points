import T17.MapFamilies
import T17.MapCAPLink

/-! A theorem about every representable graph in each tested size.
    All CAP comparisons are connected to the split relation, including
    reversals of the link and swaps of the two new vertices. -/

noncomputable section
open T17.Drawing
open T17.Labels (Vertex edge)
open scoped Classical
namespace T17.Maps.Layers

theorem reach13 : Covers 13 output12 := by
  obtain ⟨a,b,c,d⟩ := links
  have h₇ := initial.extend (by decide) checked6
  rw [a] at h₇
  have h₈ := h₇.extend (by decide) checked7
  rw [b] at h₈
  have h₉ := h₈.extend (by decide) checked8
  rw [c] at h₉
  have h₁₀ := h₉.extend (by decide) checked9
  rw [d] at h₁₀
  have h₁₁ := h₁₀.extend (by decide) checked10
  rw [← packed_start] at h₁₁
  have h₁₂ := h₁₁.packed.extend (by decide) checked11
  rw [packed_link] at h₁₂
  exact h₁₂.extend (by decide) checked12

def relation (T : Atlas) : AdjTable := fun i j => decide (T.edge i j)

theorem final_budget {T : Atlas} (he : T.Envelope 6)
    {G : AdjTable} (h : Same G (relation T)) : eligible 16 G = true := by
  obtain ⟨p,hp⟩ := h
  have deg (i) : sumV (fun j => (G i j).toNat) = T.degree (p i) := by
    rw [sumV_eq]
    calc
      _ = ∑ j, if T.edge (p i) (p j) then 1 else 0 := Finset.sum_congr rfl (fun j _ => by
        rw [hp]; by_cases v : T.edge (p i) (p j) <;> simp [relation,v])
      _ = _ := by
        rw [Equiv.sum_comp p (fun j => if T.edge (p i) j then (1:ℕ) else 0),
          Finset.sum_boole];rfl
  have h₁ : T17.Labels.allV (fun i => Nat.ble (T.degree (p i)) 12) = true :=
    (CAP.Enum.allBelow_iff _ _).mpr fun i _ => Nat.ble_eq.mpr (he.1 _)
  have h₂ : sumV (fun i => (T.degree (p i) == 4).toNat) ≤ 8 := by
    rw [sumV_eq]
    have eq (i) : (T.degree (p i) == 4).toNat = if T.degree (p i) = 4 then 1 else 0 := by
      by_cases e : T.degree (p i) = 4 <;> simp [e]
    simp_rw [eq]
    rw [Equiv.sum_comp p (fun t => if T.degree t = 4 then (1:ℕ) else 0),
      Finset.sum_boole,Nat.cast_id]
    exact he.2.1
  have h₃ : sumV (fun i => T.degree (p i) - 6) ≤ 12 := by
    rw [sumV_eq, Equiv.sum_comp p (fun i => T.degree i - 6)]
    exact he.2.2
  simp only [eligible, show Nat.beq 16 16 = true from rfl,ite_true,deg,
    Bool.and_eq_true,Nat.ble_eq]
  exact ⟨⟨h₁,h₂⟩,h₃⟩

def Decomposes : Prop :=
  ∀ T : Atlas, T.Sphere → T.Pure → T.Envelope 6 → (∑ i, T.degree i) = 90 →
    Built 17 (relation T)

theorem generated {l : List Graph} (h : Covers 17 l)
    (endpoints : ∀ g ∈ l, ∃ t, Root t ∧ Iso g t) (decomp : Decomposes) : Generated := by
  intro T hs hp he hm
  obtain ⟨g,hg,p,e⟩ := h _ (decomp T hs hp he hm)
  obtain ⟨q,hq,j,r⟩ := endpoints g hg
  refine ⟨q,j.symm.trans p,hq,fun i k => ?_⟩
  have eq := (r (j.symm i) (j.symm k)).symm.trans (e _ _)
  simp only [j.apply_symm_apply,relation] at eq
  rw [eq,decide_eq_true_iff]
  rfl

end T17.Maps.Layers
#print axioms T17.Maps.Layers.reach13
#print axioms T17.Maps.Layers.generated

