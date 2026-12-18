import T17.MapDetour

/-! Extend the face potential across a new diagonal.  The potential on
    x-u-y is shifted by its net flux, the potential on y-v-x is unchanged. -/

noncomputable section
open scoped Classical
namespace T17.Drawing.Atlas

variable {A : Atlas} {x u y v a b : Label}

def shifted (p : Label → Label → ℝ) (x u y : Label) (k : ℝ) (a b : Label) :=
  if a = x ∧ b = y then p x u
  else if a = y ∧ b = x then p x u - k
  else p a b - k * (hit x a * hit u b + hit u a * hit y b)

theorem wind_rev (L : Route) (a b : Label) : wind L b a = -wind L a b := by
  induction L with
  | nil => simp [wind]
  | cons ij L ih =>
    rcases ij with ⟨i,j⟩
    rw [wind_step,wind_step,ih]; unfold mark; ring

theorem shifted_old (p : Label → Label → ℝ) (k : ℝ) (hn : ¬ Diagonal x y a b) :
    shifted p x u y k a b = p a b - k * (hit x a * hit u b + hit u a * hit y b) := by
  rw [shifted,if_neg (fun z => hn (Or.inl z)),if_neg (fun z => hn (Or.inr z))]

theorem shifted_away (p : Label → Label → ℝ) (k : ℝ)
    (hn : ¬Diagonal x y a b) (hs : ¬Side x u y v a b) : shifted p x u y k a b = p a b := by
  have f : ¬(u = b ∧ x = a) := fun z => hs (Or.inl ⟨z.2.symm,z.1.symm⟩)
  have g : ¬(y = b ∧ u = a) := fun z => hs (Or.inr (Or.inl ⟨z.2.symm,z.1.symm⟩))
  rw [shifted_old _ _ hn]
  simp only [hit,mul_ite,mul_one,mul_zero,← ite_and,f,g,ite_false,add_zero,sub_zero]

namespace Cut
variable (s : A.Cut x u y v)
include s

theorem shift_jump {L : Route} {p : Label → Label → ℝ}
    (hp : ∀ i j, A.edge i j → p i j - p j i = wind (detour x u y L) i j)
    (e : (A.split x u y v).edge a b) :
    shifted p x u y (wind L x y) a b - shifted p x u y (wind L x y) b a = wind L a b := by
  have xy := (s.old.dist s.reg).2.1
  rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have t := hp _ _ e
    rw [detour_wind _ xy, mark_zero (s.not_diag e)] at t
    rw [shifted_old _ _ (s.not_diag e),shifted_old _ _ (s.not_diag (s.reg.rev e))]
    unfold mark at t
    linarith
  · simp [shifted,xy.symm]
  · rw [wind_rev L b a]; simp [shifted,xy.symm]

theorem shift_turn {k : ℝ} {p : Label → Label → ℝ}
    (hp : ∀ i j, A.edge i j → p i j = p j (A.turn i j))
    (e : (A.split x u y v).edge a b) :
    shifted p x u y k a b = shifted p x u y k b ((A.split x u y v).turn a b) := by
  by_cases hs : Side x u y v a b ∨ Diagonal x y a b
  · obtain ⟨xu,xy,xv,uy,uv,yv⟩ := s.old.dist s.reg
    have t₁ := hp _ _ s.old.a.edge
    have t₂ := hp _ _ s.old.b.edge
    have t₃ := hp _ _ s.old.c.edge
    rw [s.old.a.next] at t₁
    rw [s.old.b.next] at t₂
    rw [s.old.c.next] at t₃
    have t := s.new
    rcases hs with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) | (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp [shifted,hit,xu,xy,xv,uy,uv,yv,xu.symm,xy.symm,xv.symm,uy.symm,yv.symm,
        t.1.a.next,t.1.b.next,t.1.c.next,t.2.a.next,t.2.b.next,t.2.c.next,t₁,t₂,t₃]
  · have ha : A.edge a b := Or.resolve_right e (fun z => hs (Or.inr z))
    have hb := s.reg.post ha
    have hn : ¬ Side x u y v a b := fun z => hs (Or.inl z)
    rw [s.away ha hn,shifted_away _ _ (s.not_diag ha) hn,
      shifted_away _ _ (s.not_diag hb) (s.next_away ⟨ha,rfl⟩ hn)]
    exact hp _ _ ha

theorem sphere_split : (A.split x u y v).Sphere := by
  refine ⟨s.regular,?_⟩
  intro L fit h₀
  obtain ⟨p,hp⟩ := s.sphere.fill _ (s.fits fit) (fun i => (detour_flux _ _ _ L i).trans (h₀ i))
  exact ⟨shifted p x u y (wind L x y),fun _ _ e =>
    ⟨s.shift_turn (fun i j t => (hp i j t).1) e,s.shift_jump (fun i j t => (hp i j t).2) e⟩⟩

end Cut
end T17.Drawing.Atlas

