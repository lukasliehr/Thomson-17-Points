import T17.LabelsShift

/-! A lower coefficient table paired with a Gram guard. -/
namespace T17.Anchors.MarkCode
noncomputable section

structure Certificate where
  degree : ℕ
  x : ℕ
  y : ℕ
  plan : Bern.Cut

namespace Certificate

def box (c : Certificate) : CAP.Bernstein.Params :=
  ⟨c.degree,256,96,0,2^111,0,1,0,1,0,1,0,1,0,1,0,1⟩

def pass (c : Certificate) := Bern.check c.box c.x c.y c.plan

theorem sound (c : Certificate) (h : c.pass = true) : Labels.Floor.Safe c.box c.x c.y :=
  fun x y z hx hy hz =>
    Bern.check_sound c.box c.x c.y c.plan h x y z
      (by simpa [box] using hx.1) (by simpa [box] using hx.2)
      (by simpa [box] using hy.1) (by simpa [box] using hy.2)
      (by simpa [box] using hz.1) (by simpa [box] using hz.2)

end Certificate
end
end T17.Anchors.MarkCode
