import T17.MarkedAllFinite
import T17.MarkedW9330
import T17.MarkedW9331
import T17.MarkedW9340
import T17.MarkedW9341
import T17.MarkedW9350
import T17.MarkedW9351
import T17.MarkedW9430
import T17.MarkedW9431
import T17.MarkedW9440
import T17.MarkedW9441
import T17.MarkedW9450
import T17.MarkedW9451
import T17.MarkedW9530
import T17.MarkedW9531
import T17.MarkedW9540
import T17.MarkedW9541
import T17.MarkedW9550
import T17.MarkedW9551

namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof
set_option maxHeartbeats 2000000

private theorem col9_3 (k : Band) (hk : okS 9 k) :
    ∀ e, (e = true → small 9 = false) → Passed 9 3 k e :=
  coverS9 (fun k => ∀ e, (e = true → small 9 = false) → Passed 9 3 k e)
      (fun e => match e with
        | false => fun _ => C9330.passed
        | true => fun _ => C9331.passed)
      (fun e => match e with
        | false => fun _ => C9340.passed
        | true => fun _ => C9341.passed)
      (fun e => match e with
        | false => fun _ => C9350.passed
        | true => fun _ => C9351.passed)
      k hk

private theorem col9_4 (k : Band) (hk : okS 9 k) :
    ∀ e, (e = true → small 9 = false) → Passed 9 4 k e :=
  coverS9 (fun k => ∀ e, (e = true → small 9 = false) → Passed 9 4 k e)
      (fun e => match e with
        | false => fun _ => C9430.passed
        | true => fun _ => C9431.passed)
      (fun e => match e with
        | false => fun _ => C9440.passed
        | true => fun _ => C9441.passed)
      (fun e => match e with
        | false => fun _ => C9450.passed
        | true => fun _ => C9451.passed)
      k hk

private theorem col9_5 (k : Band) (hk : okS 9 k) :
    ∀ e, (e = true → small 9 = false) → Passed 9 5 k e :=
  coverS9 (fun k => ∀ e, (e = true → small 9 = false) → Passed 9 5 k e)
      (fun e => match e with
        | false => fun _ => C9530.passed
        | true => fun _ => C9531.passed)
      (fun e => match e with
        | false => fun _ => C9540.passed
        | true => fun _ => C9541.passed)
      (fun e => match e with
        | false => fun _ => C9550.passed
        | true => fun _ => C9551.passed)
      k hk

theorem row9 (j k : Band) (hj : okR 9 j) (hk : okS 9 k) :
    ∀ e, (e = true → small 9 = false) → Passed 9 j k e :=
  coverR9 (fun j => ∀ e, (e = true → small 9 = false) → Passed 9 j k e)
    (col9_3 k hk)
    (col9_4 k hk)
    (col9_5 k hk)
    j hj

end T17.Anchors.MarkCode.Chart
