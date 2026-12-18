import T17.LabelsGapModes1
import T17.LabelsGapModes2
import T17.LabelsGapModes3

/-! The remaining numerical premises for A11 as rational polynomial
comparisons on closed boxes. -/
namespace T17.Labels.Gap
open T17.Separation
noncomputable section

theorem transport {w z u v : AnchorWitness} {l h f : ℝ}
    (hl : -1 < l) (hh : h < 1)
    (hw : ∀ l f x y t : ℝ, -1 < t → t < 1 → price w l f x y t = price u l f x y t)
    (hz : ∀ l f x y t : ℝ, -1 < t → t < 1 → price z l f x y t = price v l f x y t)
    (hp : Left u v l h f) : Left w z l h f :=
  fun x hx y hy t ht hd =>
    have h₁ := hl.trans_le ht.1
    have h₂ := ht.2.trans_lt hh
    by simpa only [hw l f x y t h₁ h₂, hz l f x y t h₁ h₂] using hp x hx y hy t ht hd

structure Polynomials : Prop where
  p00 : Left Gap00.concrete Gap01.concrete start (-94/1000) (66226617853252/10^14)
  p01 : Left Gap01.concrete Gap02.concrete (-94/1000) (-48/1000) (67604614578064/10^14)
  p02 : Left Gap02.concrete Gap03.concrete (-48/1000) (-2/1000) (69072370499442/10^14)
  p03 : Left Gap03.concrete Gap04.concrete (-2/1000) (44/1000) (70640073330085/10^14)
  p04 : Left Gap04.concrete Gap05.concrete (44/1000) (90/1000) (72319606767546/10^14)
  p05 : Left Gap05.concrete Gap06.concrete (90/1000) (136/1000) (74124931666110/10^14)
  p06 : Left Gap06.concrete Gap07.concrete (136/1000) (182/1000) (76072577431273/10^14)
  p07 : Left Gap07.concrete Gap08.concrete (182/1000) (228/1000) (78182283400095/10^14)
  p08 : Left Gap08.concrete Gap09.concrete (228/1000) (274/1000) (80477847497456/10^14)
  p09 : Left Gap09.concrete Gap10.concrete (274/1000) (320/1000) (82988266288661/10^14)
  p10 : Left Gap10.concrete Gap11.concrete (320/1000) (366/1000) (85749292571254/10^14)
  p11 : Left Gap11.concrete Gap12.concrete (366/1000) (412/1000) (88805604165673/10^14)
  p12 : Left Gap12.concrete Gap13.concrete (412/1000) (458/1000) (92213889195414/10^14)
  p13 : Left Gap13.concrete Gap14.concrete (458/1000) (504/1000) (96047343799412/10^14)
  p14 : Left Gap14.concrete Gap15.concrete (504/1000) stop (100402416112812/10^14)

theorem Polynomials.left (h : Polynomials) : LeftPrices where
  p00 := transport (by norm_num [start]) (by norm_num) Gap00.same Gap01.same h.p00
  p01 := transport (by norm_num) (by norm_num) Gap01.same Gap02.same h.p01
  p02 := transport (by norm_num) (by norm_num) Gap02.same Gap03.same h.p02
  p03 := transport (by norm_num) (by norm_num) Gap03.same Gap04.same h.p03
  p04 := transport (by norm_num) (by norm_num) Gap04.same Gap05.same h.p04
  p05 := transport (by norm_num) (by norm_num) Gap05.same Gap06.same h.p05
  p06 := transport (by norm_num) (by norm_num) Gap06.same Gap07.same h.p06
  p07 := transport (by norm_num) (by norm_num) Gap07.same Gap08.same h.p07
  p08 := transport (by norm_num) (by norm_num) Gap08.same Gap09.same h.p08
  p09 := transport (by norm_num) (by norm_num) Gap09.same Gap10.same h.p09
  p10 := transport (by norm_num) (by norm_num) Gap10.same Gap11.same h.p10
  p11 := transport (by norm_num) (by norm_num) Gap11.same Gap12.same h.p11
  p12 := transport (by norm_num) (by norm_num) Gap12.same Gap13.same h.p12
  p13 := transport (by norm_num) (by norm_num) Gap13.same Gap14.same h.p13
  p14 := transport (by norm_num) (by norm_num [stop]) Gap14.same Gap15.same h.p14

theorem upper_polynomial {Y : Config} {s : Nat} {A : Drawing.Atlas}
    (ha : admissible Y) (hs : stationary Y) (hy : realizes Y s) (hu : energy Y ≤ U)
    (hp : Polynomials) (hc : Anchors.Local.Ordered)
    (hA : A.Regular) (hr : reads A s) (ho : angularOrder A Y) :
    Pilot.Upper Y s :=
  upper_ordered ha hs hy hu hp.left hc hA hr ho

end
end T17.Labels.Gap

