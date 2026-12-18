import T17.MarkedAllFinite
import T17.MarkedW0000
import T17.MarkedW0010
import T17.MarkedW0020
import T17.MarkedW0030
import T17.MarkedW0040
import T17.MarkedW0050
import T17.MarkedW0100
import T17.MarkedW0110
import T17.MarkedW0120
import T17.MarkedW0130
import T17.MarkedW0140
import T17.MarkedW0150
import T17.MarkedW0200
import T17.MarkedW0210
import T17.MarkedW0220
import T17.MarkedW0230
import T17.MarkedW0240
import T17.MarkedW0250
import T17.MarkedW0300
import T17.MarkedW0310
import T17.MarkedW0320
import T17.MarkedW0330
import T17.MarkedW0340
import T17.MarkedW0350

namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof
set_option maxHeartbeats 2000000

private theorem col0_0 (k : Band) (hk : okS 0 k) :
    ∀ e, (e = true → small 0 = false) → Passed 0 0 k e :=
  coverS0 (fun k => ∀ e, (e = true → small 0 = false) → Passed 0 0 k e)
      (fun e => match e with
        | false => fun _ => C0000.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0010.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0020.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0030.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0040.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0050.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      k hk

private theorem col0_1 (k : Band) (hk : okS 0 k) :
    ∀ e, (e = true → small 0 = false) → Passed 0 1 k e :=
  coverS0 (fun k => ∀ e, (e = true → small 0 = false) → Passed 0 1 k e)
      (fun e => match e with
        | false => fun _ => C0100.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0110.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0120.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0130.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0140.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0150.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      k hk

private theorem col0_2 (k : Band) (hk : okS 0 k) :
    ∀ e, (e = true → small 0 = false) → Passed 0 2 k e :=
  coverS0 (fun k => ∀ e, (e = true → small 0 = false) → Passed 0 2 k e)
      (fun e => match e with
        | false => fun _ => C0200.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0210.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0220.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0230.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0240.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0250.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      k hk

private theorem col0_3 (k : Band) (hk : okS 0 k) :
    ∀ e, (e = true → small 0 = false) → Passed 0 3 k e :=
  coverS0 (fun k => ∀ e, (e = true → small 0 = false) → Passed 0 3 k e)
      (fun e => match e with
        | false => fun _ => C0300.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0310.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0320.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0330.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0340.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      (fun e => match e with
        | false => fun _ => C0350.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 0 = true by decide))))
      k hk

theorem row0 (j k : Band) (hj : okR 0 j) (hk : okS 0 k) :
    ∀ e, (e = true → small 0 = false) → Passed 0 j k e :=
  coverR0 (fun j => ∀ e, (e = true → small 0 = false) → Passed 0 j k e)
    (col0_0 k hk)
    (col0_1 k hk)
    (col0_2 k hk)
    (col0_3 k hk)
    j hj

end T17.Anchors.MarkCode.Chart
