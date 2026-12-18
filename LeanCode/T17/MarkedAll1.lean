import T17.MarkedAllFinite
import T17.MarkedW1000
import T17.MarkedW1010
import T17.MarkedW1020
import T17.MarkedW1030
import T17.MarkedW1040
import T17.MarkedW1050
import T17.MarkedW1100
import T17.MarkedW1110
import T17.MarkedW1120
import T17.MarkedW1130
import T17.MarkedW1140
import T17.MarkedW1150
import T17.MarkedW1200
import T17.MarkedW1210
import T17.MarkedW1220
import T17.MarkedW1230
import T17.MarkedW1240
import T17.MarkedW1250
import T17.MarkedW1300
import T17.MarkedW1310
import T17.MarkedW1320
import T17.MarkedW1330
import T17.MarkedW1340
import T17.MarkedW1350

namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof
set_option maxHeartbeats 2000000

private theorem col1_0 (k : Band) (hk : okS 1 k) :
    ∀ e, (e = true → small 1 = false) → Passed 1 0 k e :=
  coverS1 (fun k => ∀ e, (e = true → small 1 = false) → Passed 1 0 k e)
      (fun e => match e with
        | false => fun _ => C1000.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1010.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1020.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1030.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1040.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1050.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      k hk

private theorem col1_1 (k : Band) (hk : okS 1 k) :
    ∀ e, (e = true → small 1 = false) → Passed 1 1 k e :=
  coverS1 (fun k => ∀ e, (e = true → small 1 = false) → Passed 1 1 k e)
      (fun e => match e with
        | false => fun _ => C1100.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1110.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1120.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1130.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1140.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1150.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      k hk

private theorem col1_2 (k : Band) (hk : okS 1 k) :
    ∀ e, (e = true → small 1 = false) → Passed 1 2 k e :=
  coverS1 (fun k => ∀ e, (e = true → small 1 = false) → Passed 1 2 k e)
      (fun e => match e with
        | false => fun _ => C1200.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1210.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1220.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1230.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1240.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1250.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      k hk

private theorem col1_3 (k : Band) (hk : okS 1 k) :
    ∀ e, (e = true → small 1 = false) → Passed 1 3 k e :=
  coverS1 (fun k => ∀ e, (e = true → small 1 = false) → Passed 1 3 k e)
      (fun e => match e with
        | false => fun _ => C1300.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1310.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1320.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1330.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1340.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      (fun e => match e with
        | false => fun _ => C1350.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 1 = true by decide))))
      k hk

theorem row1 (j k : Band) (hj : okR 1 j) (hk : okS 1 k) :
    ∀ e, (e = true → small 1 = false) → Passed 1 j k e :=
  coverR1 (fun j => ∀ e, (e = true → small 1 = false) → Passed 1 j k e)
    (col1_0 k hk)
    (col1_1 k hk)
    (col1_2 k hk)
    (col1_3 k hk)
    j hj

end T17.Anchors.MarkCode.Chart
