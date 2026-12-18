import T17.CountComplete
import T17.Global
import T17.SeparationBands
import T17.AngleFour
import T17.MapThree

/-! Inputs of Sections 5–15, reduced using the concrete geometry and arithmetic results. -/
namespace T17
open Counts Labels Drawing

structure ContactMap (Y : Config) where
  edges : ℕ
  faces : ℕ
  M : Drawing.Map (Fin edges) (Fin faces)
  contact : Contacts Y M
  K : Fan M
  facial : Facial Y M

def ThreeConnected (Y : Config) : Prop :=
  ∀ u v : Fin 17, u ≠ v → ∀ i j : Fin 17,
    (i ≠ u ∧ i ≠ v) → (j ≠ u ∧ j ≠ v) → AvoidPair Y u v i j

structure Eligible {Y : Config} (m : ContactMap Y) : Prop where
  degrees : Degrees Y
  reduced : Reduced (stats m.contact degrees m.K)
  three : ThreeConnected Y
  lengths : ∀ f, (boundary m.M f).card = 3 ∨ (boundary m.M f).card = 4
  quads : numFaces m.M 4 ≤ 6

theorem eligibility {Y : Config} (m : ContactMap Y) (h₁ : energy Y < U)
    (h₂ : FourConnected Y) (d : Degrees Y) (t : CountTests (stats m.contact d m.K)) :
    Eligible m :=
  have r := Counts.reduce h₁ d _ t
  have hc := quad_count m.contact d m.K r
  have he : 39 ≤ Fintype.card (Fin m.edges) := r.minEdges
  ⟨d, r, fun u v huv _ _ hi hj => three_connected m.contact d m.K r m.facial h₂ u v huv hi hj,
    small_faces m.contact d m.K r, by omega⟩

structure Survivor (Y : Config) : Prop where
  minimum : minimizes Y
  stat : stationary Y
  ceiling : energy Y < U
  cap : cap734 Y

/-- Inputs with no built-in assumption of congruence or uniqueness. -/
structure Obligations : Prop where
  poles : ∀ Y, Survivor Y → PoleTests Y
  drawing : ∀ Y, Survivor Y → Nonempty (ContactMap Y)
  frontier : ∀ Y, Survivor Y → ∀ m : ContactMap Y, Eligible m → forwarded Y
  large : ∀ Y, Survivor Y → LargeCases Y
  exterior : ∀ Y, Survivor Y →
    ∀ r ∈ targets, realizes Y r.additions → below Y (40/100) →
      0.302^2 < gapSq (gram Y) referenceTable → 106.050406066385725208 ≤ energy Y

theorem close_graphs (c : Obligations) {Y : Config} (s : Survivor Y) : forwarded Y :=
  have d := valid_degrees (c.poles Y s) s.ceiling
  (c.drawing Y s).elim fun m =>
    c.frontier Y s m (eligibility m s.ceiling (Drawing.four_connected s.minimum.1 s.cap) d (C06 s.minimum.1 s.stat s.cap m.contact d m.K m.facial))

theorem Obligations.exclusions (c : Obligations) : Exclusions where
  graphs := fun _ hy hs hu hb => close_graphs c ⟨hy,hs,hu,hb⟩
  large := fun Y hy hs hu hb => c.large Y ⟨hy,hs,hu,hb⟩
  exterior := fun Y hy hs hu hb => c.exterior Y ⟨hy,hs,hu,hb⟩

end T17

