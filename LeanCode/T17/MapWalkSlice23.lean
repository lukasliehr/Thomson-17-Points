import T17.MapWalkBlocks
/-! Original block 23, with 374 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept23 : List ℕ := [0xa975bf1e02f503fe634901738600005c, 0x7d83fcc689001000004ac514c8f436f3, 0x49cd8319f4f979a3bdcbf34bf1e04, 0x4a0bc08122ce417b8cd6cd8000030, 0x379958000418010000096f45da9f2010, 0x9f7afb0a3deff479e1c010063780020c, 0x1b8b40c76000075600267cf, 0x40000000000000000000000000000000, 0x2000000000000000003000000000, 0x0, 0x0, 0x1000000006000000000000000000000, 0x40800002000001000000000000000, 0x80000006040000230689d02000000000, 0x0, 0x40000000000000000]
theorem veto23_0 : veto 128 (rows23.getD 0 0) 225250906338093705955437531684361207900 = true := by decide +kernel
theorem veto23_1 : veto 128 (rows23.getD 1 0) 166838817258378366481008101954153625331 = true := by decide +kernel
theorem veto23_2 : veto 128 (rows23.getD 2 0) 23950371972772602286033419666136580 = true := by decide +kernel
theorem veto23_3 : veto 128 (rows23.getD 3 0) 24029270363128994493482002846580784 = true := by decide +kernel
theorem veto23_4 : veto 128 (rows23.getD 4 0) 73903746040838281965197131477241765904 = true := by decide +kernel
theorem veto23_5 : veto 128 (rows23.getD 5 0) 211985803242803687850040647982455456268 = true := by decide +kernel
theorem veto23_6 : veto 128 (rows23.getD 6 0) 532777616461078858121242575 = true := by decide +kernel
theorem veto23_7 : veto 128 (rows23.getD 7 0) 85070591730234615865843651857942052864 = true := by decide +kernel
theorem veto23_8 : veto 128 (rows23.getD 8 0) 649037107316853453566518199582720 = true := by decide +kernel
theorem veto23_9 : veto 128 (rows23.getD 9 0) 0 = true := by decide +kernel
theorem veto23_10 : veto 128 (rows23.getD 10 0) 0 = true := by decide +kernel
theorem veto23_11 : veto 128 (rows23.getD 11 0) 1329227995900972751586811461052137472 = true := by decide +kernel
theorem veto23_12 : veto 128 (rows23.getD 12 0) 20931446749654151258103201524613120 = true := by decide +kernel
theorem veto23_13 : veto 128 (rows23.getD 13 0) 170141183937076147502665888603775696896 = true := by decide +kernel
theorem veto23_14 : veto 128 (rows23.getD 14 0) 0 = true := by decide +kernel
theorem veto23_15 : veto 128 (rows23.getD 15 0) 73786976294838206464 = true := by decide +kernel

theorem served23 : Served high23 kept23 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto23_0
  · exact veto23_1
  · exact veto23_2
  · exact veto23_3
  · exact veto23_4
  · exact veto23_5
  · exact veto23_6
  · exact veto23_7
  · exact veto23_8
  · exact veto23_9
  · exact veto23_10
  · exact veto23_11
  · exact veto23_12
  · exact veto23_13
  · exact veto23_14
  · exact veto23_15

end T17.Maps.Walk
