import T17.MarkedAllFinite
import T17.MarkedW4000
import T17.MarkedW4010
import T17.MarkedW4020
import T17.MarkedW4030
import T17.MarkedW4040
import T17.MarkedW4050
import T17.MarkedW4100
import T17.MarkedW4110
import T17.MarkedW4120
import T17.MarkedW4130
import T17.MarkedW4140
import T17.MarkedW4150
import T17.MarkedW4200
import T17.MarkedW4210
import T17.MarkedW4220
import T17.MarkedW4230
import T17.MarkedW4240
import T17.MarkedW4250
import T17.MarkedW4300
import T17.MarkedW4310
import T17.MarkedW4320
import T17.MarkedW4330
import T17.MarkedW4340
import T17.MarkedW4350

namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof
set_option maxHeartbeats 2000000

private theorem col4_0 (k : Band) (hk : okS 4 k) :
    ∀ e, (e = true → small 4 = false) → Passed 4 0 k e :=
  coverS4 (fun k => ∀ e, (e = true → small 4 = false) → Passed 4 0 k e)
      (fun e => match e with
        | false => fun _ => C4000.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4010.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4020.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4030.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4040.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4050.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      k hk

private theorem col4_1 (k : Band) (hk : okS 4 k) :
    ∀ e, (e = true → small 4 = false) → Passed 4 1 k e :=
  coverS4 (fun k => ∀ e, (e = true → small 4 = false) → Passed 4 1 k e)
      (fun e => match e with
        | false => fun _ => C4100.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4110.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4120.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4130.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4140.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4150.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      k hk

private theorem col4_2 (k : Band) (hk : okS 4 k) :
    ∀ e, (e = true → small 4 = false) → Passed 4 2 k e :=
  coverS4 (fun k => ∀ e, (e = true → small 4 = false) → Passed 4 2 k e)
      (fun e => match e with
        | false => fun _ => C4200.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4210.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4220.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4230.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4240.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4250.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      k hk

private theorem col4_3 (k : Band) (hk : okS 4 k) :
    ∀ e, (e = true → small 4 = false) → Passed 4 3 k e :=
  coverS4 (fun k => ∀ e, (e = true → small 4 = false) → Passed 4 3 k e)
      (fun e => match e with
        | false => fun _ => C4300.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4310.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4320.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4330.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4340.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      (fun e => match e with
        | false => fun _ => C4350.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 4 = true by decide))))
      k hk

theorem row4 (j k : Band) (hj : okR 4 j) (hk : okS 4 k) :
    ∀ e, (e = true → small 4 = false) → Passed 4 j k e :=
  coverR4 (fun j => ∀ e, (e = true → small 4 = false) → Passed 4 j k e)
    (col4_0 k hk)
    (col4_1 k hk)
    (col4_2 k hk)
    (col4_3 k hk)
    j hj

end T17.Anchors.MarkCode.Chart
