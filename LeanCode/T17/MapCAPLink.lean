import T17.MapSupply
import T17.MapDomain

/-! Precise analytic and certificate interfaces from the contact map to C11. -/
noncomputable section
open T17.Labels T17.Drawing T17.Counts
namespace T17.Maps

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F} {ts : List Graph}

def Survives (Y : Config) (ts : List Graph) :=
  ∀ g ∈ ts, ∀ p, Realizes Y g p → Match (targets.map Row.graph) g

theorem to_labels (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (hs : Shared Y) (gen : Generated) (walk : Walked ts) (next : Survives Y ts) :
    forwarded Y :=
  (frontier h hd K hr fac hc (rootSupply gen walk) hu
    (hist_of_drawing h (h.regular hd K hr fac) hd ha hcap hg hs)).forward next

/-- No reverse-tree hypothesis is needed if the contact graph is a triangulation. -/
theorem to_labels_full (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hfull : Fintype.card E = 45)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (hs : Shared Y) (gen : Generated) (next : Survives Y front0) :
    forwarded Y :=
  (saturated h hd K hr fac hc gen hfull hu
    (hist_of_drawing h (h.regular hd K hr fac) hd ha hcap hg hs)).forward next

end T17.Maps
#print axioms T17.Maps.to_labels
#print axioms T17.Maps.to_labels_full

