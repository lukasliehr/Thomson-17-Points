import T17.MarkedAllFinite
import T17.MarkedW6000
import T17.MarkedW6010
import T17.MarkedW6020
import T17.MarkedW6030
import T17.MarkedW6040
import T17.MarkedW6050
import T17.MarkedW6100
import T17.MarkedW6110
import T17.MarkedW6120
import T17.MarkedW6130
import T17.MarkedW6140
import T17.MarkedW6150
import T17.MarkedW6200
import T17.MarkedW6210
import T17.MarkedW6220
import T17.MarkedW6230
import T17.MarkedW6240
import T17.MarkedW6250
import T17.MarkedW6300
import T17.MarkedW6310
import T17.MarkedW6320
import T17.MarkedW6330
import T17.MarkedW6340
import T17.MarkedW6350

namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof
set_option maxHeartbeats 2000000

private theorem col6_0 (k : Band) (hk : okS 6 k) :
    ∀ e, (e = true → small 6 = false) → Passed 6 0 k e :=
  coverS6 (fun k => ∀ e, (e = true → small 6 = false) → Passed 6 0 k e)
      (fun e => match e with
        | false => fun _ => C6000.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6010.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6020.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6030.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6040.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6050.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      k hk

private theorem col6_1 (k : Band) (hk : okS 6 k) :
    ∀ e, (e = true → small 6 = false) → Passed 6 1 k e :=
  coverS6 (fun k => ∀ e, (e = true → small 6 = false) → Passed 6 1 k e)
      (fun e => match e with
        | false => fun _ => C6100.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6110.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6120.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6130.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6140.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6150.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      k hk

private theorem col6_2 (k : Band) (hk : okS 6 k) :
    ∀ e, (e = true → small 6 = false) → Passed 6 2 k e :=
  coverS6 (fun k => ∀ e, (e = true → small 6 = false) → Passed 6 2 k e)
      (fun e => match e with
        | false => fun _ => C6200.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6210.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6220.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6230.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6240.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6250.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      k hk

private theorem col6_3 (k : Band) (hk : okS 6 k) :
    ∀ e, (e = true → small 6 = false) → Passed 6 3 k e :=
  coverS6 (fun k => ∀ e, (e = true → small 6 = false) → Passed 6 3 k e)
      (fun e => match e with
        | false => fun _ => C6300.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6310.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6320.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6330.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6340.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      (fun e => match e with
        | false => fun _ => C6350.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 6 = true by decide))))
      k hk

theorem row6 (j k : Band) (hj : okR 6 j) (hk : okS 6 k) :
    ∀ e, (e = true → small 6 = false) → Passed 6 j k e :=
  coverR6 (fun j => ∀ e, (e = true → small 6 = false) → Passed 6 j k e)
    (col6_0 k hk)
    (col6_1 k hk)
    (col6_2 k hk)
    (col6_3 k hk)
    j hj

end T17.Anchors.MarkCode.Chart
