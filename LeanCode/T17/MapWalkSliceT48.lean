import T17.MapWalkDash
import T17.MapWalkSlice48

/-! Original block 48, with 279 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active48 : List ℕ := [0x5c0b406e1480a0af80a02a220000000f, 0x8740001d3a627e40e830a81800000002, 0xa0000e1e00bc0080800103bc2da29060, 0x73019008006000b003c0393bc2b27317, 0x66208800040060000000000091bffa, 0x1011110c00412001e00006600000000, 0xee200f017d07bd0840402a6c00b8e028, 0xd11ac4040b2038, 0x0, 0x0, 0x0, 0x0, 0xc0300000000000000000000000000, 0x828021c00000000000000000000, 0x62c000139008, 0x0]
theorem clip48_0 : secondTest 128 (rows48.getD 0 0) 292488601515290871210147611991326326799 122347397673313855204471853229239435279 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_1 : secondTest 128 (rows48.getD 1 0) 179788960277148303128967931291865464835 179778088745595786239365462490271973378 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_2 : secondTest 128 (rows48.getD 2 0) 214130611392627573505869590158645629034 212676765656393146640419642050944864352 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_3 : secondTest 128 (rows48.getD 3 0) 158603008365645965844690072473947501463 152869333113048146291802331861233070871 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_4 : secondTest 128 (rows48.getD 4 0) 531577563578127443433991550501502970 530274091712808685679479252424179706 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_5 : secondTest 128 (rows48.getD 5 0) 1376467054983208303685470377041985536 1334766420683355600894077781279768576 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_6 : secondTest 128 (rows48.getD 6 0) 317862982476959595655212952816933462056 316522720850350290912414151039306489896 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_7 : secondTest 128 (rows48.getD 7 0) 4672232567603933246 58857699316277304 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_8 : secondTest 128 (rows48.getD 8 0) 2305843009213693952 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_9 : secondTest 128 (rows48.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_10 : secondTest 128 (rows48.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_11 : secondTest 128 (rows48.getD 11 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_12 : secondTest 128 (rows48.getD 12 0) 67563241690964170640972386951757824 62368409531228886553637797704499200 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_13 : secondTest 128 (rows48.getD 13 0) 165429056149727681716578716483584 165429056149726528795074109636608 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_14 : secondTest 128 (rows48.getD 14 0) 108585364467976 108576774524936 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip48_15 : secondTest 128 (rows48.getD 15 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim48 : trimmed high48 kept48 active48 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip48_0
  · exact clip48_1
  · exact clip48_2
  · exact clip48_3
  · exact clip48_4
  · exact clip48_5
  · exact clip48_6
  · exact clip48_7
  · exact clip48_8
  · exact clip48_9
  · exact clip48_10
  · exact clip48_11
  · exact clip48_12
  · exact clip48_13
  · exact clip48_14
  · exact clip48_15

end T17.Maps.Walk
