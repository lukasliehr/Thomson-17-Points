import T17.LabelsTriple
import T17.LabelsBands
import T17.PackedPilot
import T17.AngleGap

namespace T17.Labels
noncomputable section

variable {Y : Config} {s : Nat}

/-- A11 domain upper bounds used by the direct tree checker. The last
case uses the volume argument, which needs no drawing hypothesis. -/
theorem pilot_upper (ha : admissible Y) (hy : realizes Y s) (hc : capped Y)
    (hu : energy Y ≤ U) (hg : Anchors.separationGap Y s)
    (hz : Anchors.zeroChecks Y s) (ho : Anchors.oneChecks Y s)
    (hgeo : Anchors.oneGeometry Y s) : Pilot.Upper Y s where
  zero i j hne hn h := Anchors.zero_nonedge hu hy hg hz i j hne hn
    (List.length_eq_zero_iff.mp h)
  one _ _ hne hn h := (List.length_eq_one_iff.mp h).elim fun _ he =>
    (Anchors.one_nonedge hu hgeo ho hne hn he).le
  many _ _ hne hn h := (Many.three_common ha hy hc hne hn h).le

end
end T17.Labels

