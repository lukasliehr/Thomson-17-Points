import T17.LabelsData

/-! Closed checks. All loops and the individual adjacency comparisons reduce
inside the kernel. No orbit-counting argument about a minimizer is used. -/
namespace T17.Labels
open CAP.Enum
noncomputable section

def qDiagonals := quadrilaterals.flatMap (fun q => [q.1, q.2])

def shapeOK : Bool :=
  allPairs fun i j =>
    (edge base i j == basePairs.any (fun e => joins e i j)) &&
    ((edge diagonals i j == qDiagonals.any (fun e => joins e i j)) &&
     !(edge base i j && edge diagonals i j))

def moveOK (p : Code) : Bool :=
  p.valid && allPairs fun i j =>
    (edge base i j == edge base (p.fn i) (p.fn j)) &&
    (edge diagonals i j == edge diagonals (p.fn i) (p.fn j))

def augmented (s : Nat) (i j : Vertex) : Bool := edge base i j || edge s i j

def eventOK (r : Row) (e : Event) : Bool :=
  (moves.contains e.move) &&
  ((patterns e.vertical).contains e.image &&
  (edge r.additions e.added.1 e.added.2 &&
  (joins e.original (r.labels.fn e.added.1) (r.labels.fn e.added.2) &&
  (joins (representative e.vertical) (e.move.fn e.added.1) (e.move.fn e.added.2) &&
  ((allV fun i => digit e.toMarked (r.labels.fn i) == (e.move.fn i).val) &&
   (allPairs fun i j => edge r.additions i j == edge e.image (e.move.fn i) (e.move.fn j)))))))

def rowOK (r : Row) : Bool :=
  r.labels.valid &&
  ((allPairs fun i j =>
      (edge r.graph (r.labels.fn i) (r.labels.fn j) == augmented r.additions i j) &&
      (if edge r.additions i j then
        edge diagonals i j && r.events.any (fun e => joins e.added i j)
       else true)) &&
  ((allList (fun q => !(edge r.additions q.1.1 q.1.2 && edge r.additions q.2.1 q.2.2))
    quadrilaterals) &&
   allList (eventOK r) r.events))

def events := targets.flatMap Row.events

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem shape_checked : shapeOK = true := by decide +kernel

theorem moves_checked : allList moveOK moves = true := by decide +kernel

theorem rows_checked : allList rowOK targets = true := by decide +kernel

theorem counts :
    targets.length = 33 ∧ (targets.map Row.graph).Nodup ∧
    (targets.filter (fun r => r.additions == 0)).length = 1 ∧
    events.length = 105 ∧
    (events.filter Event.vertical).length = 47 ∧
    (events.filter (fun e => !e.vertical)).length = 58 ∧
    verticalPatterns.length = 36 ∧ verticalPatterns.Nodup ∧
    equatorialPatterns.length = 43 ∧ equatorialPatterns.Nodup ∧
    moves.length = 20 ∧ (moves.map Code.fwd).Nodup ∧
    basePairs.length = 40 ∧ basePairs.Nodup ∧
    quadrilaterals.length = 5 ∧ qDiagonals.length = 10 ∧ qDiagonals.Nodup := by
  decide +kernel

end
end T17.Labels

