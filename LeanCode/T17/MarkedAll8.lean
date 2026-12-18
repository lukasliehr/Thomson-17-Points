import T17.MarkedAllFinite
import T17.MarkedW8000
import T17.MarkedW8001
import T17.MarkedW8010
import T17.MarkedW8011
import T17.MarkedW8020
import T17.MarkedW8021
import T17.MarkedW8030
import T17.MarkedW8031
import T17.MarkedW8040
import T17.MarkedW8041
import T17.MarkedW8050
import T17.MarkedW8051
import T17.MarkedW8100
import T17.MarkedW8101
import T17.MarkedW8110
import T17.MarkedW8111
import T17.MarkedW8120
import T17.MarkedW8121
import T17.MarkedW8130
import T17.MarkedW8131
import T17.MarkedW8140
import T17.MarkedW8141
import T17.MarkedW8150
import T17.MarkedW8151
import T17.MarkedW8200
import T17.MarkedW8201
import T17.MarkedW8210
import T17.MarkedW8211
import T17.MarkedW8220
import T17.MarkedW8221
import T17.MarkedW8230
import T17.MarkedW8231
import T17.MarkedW8240
import T17.MarkedW8241
import T17.MarkedW8250
import T17.MarkedW8251
import T17.MarkedW8300
import T17.MarkedW8301
import T17.MarkedW8310
import T17.MarkedW8311
import T17.MarkedW8320
import T17.MarkedW8321
import T17.MarkedW8330
import T17.MarkedW8331
import T17.MarkedW8340
import T17.MarkedW8341
import T17.MarkedW8350
import T17.MarkedW8351

namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof
set_option maxHeartbeats 2000000

private theorem col8_0 (k : Band) (hk : okS 8 k) :
    ∀ e, (e = true → small 8 = false) → Passed 8 0 k e :=
  coverS8 (fun k => ∀ e, (e = true → small 8 = false) → Passed 8 0 k e)
      (fun e => match e with
        | false => fun _ => C8000.passed
        | true => fun _ => C8001.passed)
      (fun e => match e with
        | false => fun _ => C8010.passed
        | true => fun _ => C8011.passed)
      (fun e => match e with
        | false => fun _ => C8020.passed
        | true => fun _ => C8021.passed)
      (fun e => match e with
        | false => fun _ => C8030.passed
        | true => fun _ => C8031.passed)
      (fun e => match e with
        | false => fun _ => C8040.passed
        | true => fun _ => C8041.passed)
      (fun e => match e with
        | false => fun _ => C8050.passed
        | true => fun _ => C8051.passed)
      k hk

private theorem col8_1 (k : Band) (hk : okS 8 k) :
    ∀ e, (e = true → small 8 = false) → Passed 8 1 k e :=
  coverS8 (fun k => ∀ e, (e = true → small 8 = false) → Passed 8 1 k e)
      (fun e => match e with
        | false => fun _ => C8100.passed
        | true => fun _ => C8101.passed)
      (fun e => match e with
        | false => fun _ => C8110.passed
        | true => fun _ => C8111.passed)
      (fun e => match e with
        | false => fun _ => C8120.passed
        | true => fun _ => C8121.passed)
      (fun e => match e with
        | false => fun _ => C8130.passed
        | true => fun _ => C8131.passed)
      (fun e => match e with
        | false => fun _ => C8140.passed
        | true => fun _ => C8141.passed)
      (fun e => match e with
        | false => fun _ => C8150.passed
        | true => fun _ => C8151.passed)
      k hk

private theorem col8_2 (k : Band) (hk : okS 8 k) :
    ∀ e, (e = true → small 8 = false) → Passed 8 2 k e :=
  coverS8 (fun k => ∀ e, (e = true → small 8 = false) → Passed 8 2 k e)
      (fun e => match e with
        | false => fun _ => C8200.passed
        | true => fun _ => C8201.passed)
      (fun e => match e with
        | false => fun _ => C8210.passed
        | true => fun _ => C8211.passed)
      (fun e => match e with
        | false => fun _ => C8220.passed
        | true => fun _ => C8221.passed)
      (fun e => match e with
        | false => fun _ => C8230.passed
        | true => fun _ => C8231.passed)
      (fun e => match e with
        | false => fun _ => C8240.passed
        | true => fun _ => C8241.passed)
      (fun e => match e with
        | false => fun _ => C8250.passed
        | true => fun _ => C8251.passed)
      k hk

private theorem col8_3 (k : Band) (hk : okS 8 k) :
    ∀ e, (e = true → small 8 = false) → Passed 8 3 k e :=
  coverS8 (fun k => ∀ e, (e = true → small 8 = false) → Passed 8 3 k e)
      (fun e => match e with
        | false => fun _ => C8300.passed
        | true => fun _ => C8301.passed)
      (fun e => match e with
        | false => fun _ => C8310.passed
        | true => fun _ => C8311.passed)
      (fun e => match e with
        | false => fun _ => C8320.passed
        | true => fun _ => C8321.passed)
      (fun e => match e with
        | false => fun _ => C8330.passed
        | true => fun _ => C8331.passed)
      (fun e => match e with
        | false => fun _ => C8340.passed
        | true => fun _ => C8341.passed)
      (fun e => match e with
        | false => fun _ => C8350.passed
        | true => fun _ => C8351.passed)
      k hk

theorem row8 (j k : Band) (hj : okR 8 j) (hk : okS 8 k) :
    ∀ e, (e = true → small 8 = false) → Passed 8 j k e :=
  coverR8 (fun j => ∀ e, (e = true → small 8 = false) → Passed 8 j k e)
    (col8_0 k hk)
    (col8_1 k hk)
    (col8_2 k hk)
    (col8_3 k hk)
    j hj

end T17.Anchors.MarkCode.Chart
