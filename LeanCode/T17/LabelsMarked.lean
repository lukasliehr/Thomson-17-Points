import T17.LabelsAnchorSum
import T17.InnerAccount

/-! Extract the 15 marked triples from the ordered sum over 680 triples. -/
namespace T17.Anchors
open Finset Separation T17.Inner
noncomputable section

def pick (i j : I) (p : I → ℝ) : Triple :=
  fun u v k => if u=i ∧ v=j then p k else 0

def sorted (f : Triple) (i j k : I) : ℝ :=
  if k < i then f k i j else if k < j then f i k j else f i j k

theorem picked_eq {i j : I} (hij : i < j) (p : I → ℝ) (u v : I) :
    (if u < v then shareSum (pick i j p) u v else 0) =
      if u=i then (if v=j then ∑ k ∈ others i j, p k else 0) else 0 :=
  if e : u=i ∧ v=j then
    have he : (univ.filter fun k => i ≠ k ∧ j ≠ k) = others i j :=
      Finset.ext fun k => by simp [others,ne_comm,and_comm]
    by simp only [e.1,e.2,hij,if_true,shareSum,pick,and_self,← sum_filter,he]
  else if e1 : u=i then
    have h : v ≠ j := fun hj => e ⟨e1,hj⟩
    by simp [shareSum,pick,e1,h]
  else by simp [shareSum,pick,e1]

theorem picked {i j : I} (hij : i < j) (p : I → ℝ) :
    triples (shares (pick i j p)) = ∑ k ∈ others i j, p k := by
  rw [← share_identity]
  simp [pairs,picked_eq hij]

theorem inside (f : Triple) (i j x y z : I) (hx : x < y) (hy : y < z)
    (h : 0 ≤ f x y z) :
    shares (pick i j (sorted f i j)) x y z ≤ f x y z :=
  if e : x=i ∧ y=j then by
    simp [shares,pick,sorted,e.1.symm,e.2.symm,hy.ne',hy.not_gt,(hx.trans hy).not_gt]
  else if d : x=i ∧ z=j then by
    simp [shares,pick,sorted,d.1.symm,d.2.symm,hy,hy.ne,hx.ne',hx.not_gt]
  else if c : y=i ∧ z=j then by
    simp [shares,pick,sorted,c.1.symm,c.2.symm,hx,hx.ne]
  else by simpa [shares,pick,e,d,c] using h

theorem extract {f : Triple} (h : ∀ x y z, x<y → y<z → 0 ≤ f x y z)
    {i j : I} (hij : i < j) :
    ∑ k ∈ others i j, sorted f i j k ≤ triples f :=
  (picked hij _).ge.trans (triples_mono fun x y z hx hy =>
    inside f i j x y z hx hy (h x y z hx hy))

end
end T17.Anchors

