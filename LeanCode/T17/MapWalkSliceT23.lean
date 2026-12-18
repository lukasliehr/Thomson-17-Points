import T17.MapWalkDash
import T17.MapWalkSlice23

/-! Original block 23, with 322 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active23 : List ℕ := [0xa874bf1e02e503f66249013386000044, 0x5d03fc04880000000042c514c0f436f3, 0x49cd8319f4f97983bd8bf24bf1e00, 0x400bc08122ce417b88d6c00000000, 0x379958000018000000086f41da9f0000, 0x9f7abb0a3deff059e1c010063180000c, 0x1b8b40c76000055200267cf, 0x40000000000000000000000000000000, 0x2000000000000000002000000000, 0x0, 0x0, 0x1000000002000000000000000000000, 0x40800000000001000000000000000, 0x6000000230601d02000000000, 0x0, 0x0]
theorem clip23_0 : secondTest 128 (rows23.getD 0 0) 225250906338093705955437531684361207900 223916486045430912294145349602364096580 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_1 : secondTest 128 (rows23.getD 1 0) 166838817258378366481008101954153625331 123638892024795512276665556564519958259 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_2 : secondTest 128 (rows23.getD 2 0) 23950371972772602286033419666136580 23950371972772602141913833275334144 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_3 : secondTest 128 (rows23.getD 3 0) 24029270363128994493482002846580784 20784084826544727225580070272761856 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_4 : secondTest 128 (rows23.getD 4 0) 73903746040838281965197131477241765904 73903746039600337203544986840540839936 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_5 : secondTest 128 (rows23.getD 5 0) 211985803242803687850040647982455456268 211984505168589034663371773520985980940 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_6 : secondTest 128 (rows23.getD 6 0) 532777616461078858121242575 532777616461078719608547279 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_7 : secondTest 128 (rows23.getD 7 0) 85070591730234615865843651857942052864 85070591730234615865843651857942052864 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_8 : secondTest 128 (rows23.getD 8 0) 649037107316853453566518199582720 649037107316853453566449480105984 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_9 : secondTest 128 (rows23.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_10 : secondTest 128 (rows23.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_11 : secondTest 128 (rows23.getD 11 0) 1329227995900972751586811461052137472 1329227995823601499131475193870942208 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_12 : secondTest 128 (rows23.getD 12 0) 20931446749654151258103201524613120 20931446710968525030435067934015488 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_13 : secondTest 128 (rows23.getD 13 0) 170141183937076147502665888603775696896 475368975731654924016159817728 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_14 : secondTest 128 (rows23.getD 14 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip23_15 : secondTest 128 (rows23.getD 15 0) 73786976294838206464 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim23 : trimmed high23 kept23 active23 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip23_0
  · exact clip23_1
  · exact clip23_2
  · exact clip23_3
  · exact clip23_4
  · exact clip23_5
  · exact clip23_6
  · exact clip23_7
  · exact clip23_8
  · exact clip23_9
  · exact clip23_10
  · exact clip23_11
  · exact clip23_12
  · exact clip23_13
  · exact clip23_14
  · exact clip23_15

end T17.Maps.Walk
