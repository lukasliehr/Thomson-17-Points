import T17.Screen6RawBits

/-! C10. The complete common-contact matrix is the sum of 17 outer
products. Each entry uses a separate 40-bit lane. -/
noncomputable section
namespace T17.Screen6.Once
open CAP Labels
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

def row (q i : ℕ) := Fast.addUp 17 fun j =>
  Nat.shiftLeft (Raw.bit q i j) (Nat.mul 40 j)

def rows (q : ℕ) :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 137) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 136) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 134) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 131) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 127) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 122) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 116) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 109) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 101) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 92) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 82) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 71) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 59) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 46) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 32) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 17) 1) 640)) 0)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 137) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 135) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 133) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 130) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 126) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 121) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 115) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 108) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 100) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 91) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 81) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 70) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 58) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 45) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 31) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 16) 1) 640)) 680)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 136) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 135) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 132) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 129) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 125) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 120) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 114) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 107) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 99) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 90) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 80) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 69) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 57) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 44) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 30) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 15) 1) 640)) 1360)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 134) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 133) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 132) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 128) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 124) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 119) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 113) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 106) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 98) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 89) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 79) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 68) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 56) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 43) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 29) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 14) 1) 640)) 2040)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 131) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 130) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 129) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 128) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 123) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 118) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 112) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 105) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 97) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 88) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 78) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 67) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 55) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 42) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 28) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 13) 1) 640)) 2720)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 127) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 126) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 125) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 124) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 123) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 117) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 111) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 104) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 96) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 87) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 77) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 66) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 54) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 41) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 27) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 12) 1) 640)) 3400)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 122) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 121) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 120) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 119) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 118) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 117) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 110) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 103) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 95) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 86) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 76) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 65) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 53) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 40) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 26) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 11) 1) 640)) 4080)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 116) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 115) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 114) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 113) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 112) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 111) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 110) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 102) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 94) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 85) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 75) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 64) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 52) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 39) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 25) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 10) 1) 640)) 4760)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 109) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 108) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 107) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 106) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 105) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 104) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 103) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 102) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 93) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 84) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 74) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 63) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 51) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 38) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 24) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 9) 1) 640)) 5440)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 101) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 100) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 99) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 98) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 97) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 96) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 95) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 94) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 93) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 83) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 73) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 62) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 50) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 37) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 23) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 8) 1) 640)) 6120)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 92) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 91) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 90) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 89) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 88) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 87) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 86) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 85) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 84) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 83) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 72) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 61) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 49) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 36) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 22) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 7) 1) 640)) 6800)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 82) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 81) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 80) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 79) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 78) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 77) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 76) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 75) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 74) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 73) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 72) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 60) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 48) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 35) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 21) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 6) 1) 640)) 7480)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 71) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 70) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 69) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 68) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 67) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 66) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 65) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 64) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 63) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 62) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 61) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 60) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 47) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 34) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 20) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 5) 1) 640)) 8160)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 59) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 58) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 57) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 56) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 55) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 54) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 53) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 52) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 51) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 50) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 49) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 48) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 47) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 33) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 19) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 4) 1) 640)) 8840)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 46) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 45) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 44) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 43) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 42) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 41) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 40) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 39) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 38) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 37) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 36) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 35) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 34) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 33) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 18) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 3) 1) 640)) 9520)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 32) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 31) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 30) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 29) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 28) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 27) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 26) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 25) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 24) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 23) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 22) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 21) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 20) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 19) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 18) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 2) 1) 640)) 10200)) 
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.shiftLeft (Nat.land (Nat.shiftRight q 17) 1) 0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 16) 1) 40)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 15) 1) 80)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 14) 1) 120)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 13) 1) 160)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 12) 1) 200)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 11) 1) 240)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 10) 1) 280)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 9) 1) 320)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 8) 1) 360)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 7) 1) 400)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 6) 1) 440)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 5) 1) 480)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 4) 1) 520)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 3) 1) 560)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 2) 1) 600)) (Nat.shiftLeft (Nat.land (Nat.shiftRight q 138) 1) 640)) 10880))

theorem rows_eq (q : ℕ) :
    rows q = Fast.addUp 17 (fun i => Nat.shiftLeft (row q i) (Nat.mul 680 i)) := rfl

def adj (z : ℕ) :=
  Fast.addUp 17 fun i => Nat.shiftLeft (slot 680 z i) (Nat.mul 720 i)

def outer (x : ℕ) := Nat.mul x (Fast.sparse x)
def gramRows (z : ℕ) :=
  Fast.addUp 17 fun i => frcN (slot 680 z i) outer

def matRows (z : ℕ) :=
  Nat.add (gramRows z) (Nat.mul 3 (Nat.sub Fast.gridOnes (adj z)))

def step (test : ℕ → ℕ → Bool) (slots mat p : ℕ) :=
  test (slot 4 slots p) (slot 40 mat (slot 9 Fast.address p))

def fold (op : Bool → Bool → Bool) (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true fun i b => op (f i) b

def terms (op : Bool → Bool → Bool) (test : ℕ → ℕ → Bool) (slots mat : ℕ) :=
  (op 
    (test (Nat.land (Nat.shiftRight slots 540) 15) (Nat.land (Nat.shiftRight mat 12120) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 536) 15) (Nat.land (Nat.shiftRight mat 12080) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 532) 15) (Nat.land (Nat.shiftRight mat 11360) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 528) 15) (Nat.land (Nat.shiftRight mat 12040) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 524) 15) (Nat.land (Nat.shiftRight mat 11320) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 520) 15) (Nat.land (Nat.shiftRight mat 10600) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 516) 15) (Nat.land (Nat.shiftRight mat 12000) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 512) 15) (Nat.land (Nat.shiftRight mat 11280) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 508) 15) (Nat.land (Nat.shiftRight mat 10560) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 504) 15) (Nat.land (Nat.shiftRight mat 9840) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 500) 15) (Nat.land (Nat.shiftRight mat 11960) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 496) 15) (Nat.land (Nat.shiftRight mat 11240) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 492) 15) (Nat.land (Nat.shiftRight mat 10520) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 488) 15) (Nat.land (Nat.shiftRight mat 9800) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 484) 15) (Nat.land (Nat.shiftRight mat 9080) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 480) 15) (Nat.land (Nat.shiftRight mat 11920) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 476) 15) (Nat.land (Nat.shiftRight mat 11200) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 472) 15) (Nat.land (Nat.shiftRight mat 10480) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 468) 15) (Nat.land (Nat.shiftRight mat 9760) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 464) 15) (Nat.land (Nat.shiftRight mat 9040) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 460) 15) (Nat.land (Nat.shiftRight mat 8320) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 456) 15) (Nat.land (Nat.shiftRight mat 11880) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 452) 15) (Nat.land (Nat.shiftRight mat 11160) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 448) 15) (Nat.land (Nat.shiftRight mat 10440) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 444) 15) (Nat.land (Nat.shiftRight mat 9720) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 440) 15) (Nat.land (Nat.shiftRight mat 9000) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 436) 15) (Nat.land (Nat.shiftRight mat 8280) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 432) 15) (Nat.land (Nat.shiftRight mat 7560) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 428) 15) (Nat.land (Nat.shiftRight mat 11840) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 424) 15) (Nat.land (Nat.shiftRight mat 11120) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 420) 15) (Nat.land (Nat.shiftRight mat 10400) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 416) 15) (Nat.land (Nat.shiftRight mat 9680) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 412) 15) (Nat.land (Nat.shiftRight mat 8960) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 408) 15) (Nat.land (Nat.shiftRight mat 8240) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 404) 15) (Nat.land (Nat.shiftRight mat 7520) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 400) 15) (Nat.land (Nat.shiftRight mat 6800) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 396) 15) (Nat.land (Nat.shiftRight mat 11800) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 392) 15) (Nat.land (Nat.shiftRight mat 11080) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 388) 15) (Nat.land (Nat.shiftRight mat 10360) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 384) 15) (Nat.land (Nat.shiftRight mat 9640) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 380) 15) (Nat.land (Nat.shiftRight mat 8920) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 376) 15) (Nat.land (Nat.shiftRight mat 8200) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 372) 15) (Nat.land (Nat.shiftRight mat 7480) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 368) 15) (Nat.land (Nat.shiftRight mat 6760) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 364) 15) (Nat.land (Nat.shiftRight mat 6040) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 360) 15) (Nat.land (Nat.shiftRight mat 11760) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 356) 15) (Nat.land (Nat.shiftRight mat 11040) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 352) 15) (Nat.land (Nat.shiftRight mat 10320) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 348) 15) (Nat.land (Nat.shiftRight mat 9600) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 344) 15) (Nat.land (Nat.shiftRight mat 8880) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 340) 15) (Nat.land (Nat.shiftRight mat 8160) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 336) 15) (Nat.land (Nat.shiftRight mat 7440) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 332) 15) (Nat.land (Nat.shiftRight mat 6720) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 328) 15) (Nat.land (Nat.shiftRight mat 6000) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 324) 15) (Nat.land (Nat.shiftRight mat 5280) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 320) 15) (Nat.land (Nat.shiftRight mat 11720) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 316) 15) (Nat.land (Nat.shiftRight mat 11000) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 312) 15) (Nat.land (Nat.shiftRight mat 10280) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 308) 15) (Nat.land (Nat.shiftRight mat 9560) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 304) 15) (Nat.land (Nat.shiftRight mat 8840) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 300) 15) (Nat.land (Nat.shiftRight mat 8120) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 296) 15) (Nat.land (Nat.shiftRight mat 7400) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 292) 15) (Nat.land (Nat.shiftRight mat 6680) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 288) 15) (Nat.land (Nat.shiftRight mat 5960) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 284) 15) (Nat.land (Nat.shiftRight mat 5240) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 280) 15) (Nat.land (Nat.shiftRight mat 4520) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 276) 15) (Nat.land (Nat.shiftRight mat 11680) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 272) 15) (Nat.land (Nat.shiftRight mat 10960) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 268) 15) (Nat.land (Nat.shiftRight mat 10240) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 264) 15) (Nat.land (Nat.shiftRight mat 9520) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 260) 15) (Nat.land (Nat.shiftRight mat 8800) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 256) 15) (Nat.land (Nat.shiftRight mat 8080) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 252) 15) (Nat.land (Nat.shiftRight mat 7360) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 248) 15) (Nat.land (Nat.shiftRight mat 6640) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 244) 15) (Nat.land (Nat.shiftRight mat 5920) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 240) 15) (Nat.land (Nat.shiftRight mat 5200) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 236) 15) (Nat.land (Nat.shiftRight mat 4480) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 232) 15) (Nat.land (Nat.shiftRight mat 3760) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 228) 15) (Nat.land (Nat.shiftRight mat 11640) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 224) 15) (Nat.land (Nat.shiftRight mat 10920) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 220) 15) (Nat.land (Nat.shiftRight mat 10200) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 216) 15) (Nat.land (Nat.shiftRight mat 9480) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 212) 15) (Nat.land (Nat.shiftRight mat 8760) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 208) 15) (Nat.land (Nat.shiftRight mat 8040) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 204) 15) (Nat.land (Nat.shiftRight mat 7320) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 200) 15) (Nat.land (Nat.shiftRight mat 6600) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 196) 15) (Nat.land (Nat.shiftRight mat 5880) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 192) 15) (Nat.land (Nat.shiftRight mat 5160) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 188) 15) (Nat.land (Nat.shiftRight mat 4440) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 184) 15) (Nat.land (Nat.shiftRight mat 3720) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 180) 15) (Nat.land (Nat.shiftRight mat 3000) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 176) 15) (Nat.land (Nat.shiftRight mat 11600) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 172) 15) (Nat.land (Nat.shiftRight mat 10880) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 168) 15) (Nat.land (Nat.shiftRight mat 10160) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 164) 15) (Nat.land (Nat.shiftRight mat 9440) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 160) 15) (Nat.land (Nat.shiftRight mat 8720) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 156) 15) (Nat.land (Nat.shiftRight mat 8000) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 152) 15) (Nat.land (Nat.shiftRight mat 7280) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 148) 15) (Nat.land (Nat.shiftRight mat 6560) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 144) 15) (Nat.land (Nat.shiftRight mat 5840) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 140) 15) (Nat.land (Nat.shiftRight mat 5120) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 136) 15) (Nat.land (Nat.shiftRight mat 4400) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 132) 15) (Nat.land (Nat.shiftRight mat 3680) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 128) 15) (Nat.land (Nat.shiftRight mat 2960) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 124) 15) (Nat.land (Nat.shiftRight mat 2240) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 120) 15) (Nat.land (Nat.shiftRight mat 11560) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 116) 15) (Nat.land (Nat.shiftRight mat 10840) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 112) 15) (Nat.land (Nat.shiftRight mat 10120) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 108) 15) (Nat.land (Nat.shiftRight mat 9400) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 104) 15) (Nat.land (Nat.shiftRight mat 8680) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 100) 15) (Nat.land (Nat.shiftRight mat 7960) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 96) 15) (Nat.land (Nat.shiftRight mat 7240) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 92) 15) (Nat.land (Nat.shiftRight mat 6520) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 88) 15) (Nat.land (Nat.shiftRight mat 5800) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 84) 15) (Nat.land (Nat.shiftRight mat 5080) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 80) 15) (Nat.land (Nat.shiftRight mat 4360) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 76) 15) (Nat.land (Nat.shiftRight mat 3640) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 72) 15) (Nat.land (Nat.shiftRight mat 2920) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 68) 15) (Nat.land (Nat.shiftRight mat 2200) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 64) 15) (Nat.land (Nat.shiftRight mat 1480) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 60) 15) (Nat.land (Nat.shiftRight mat 11520) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 56) 15) (Nat.land (Nat.shiftRight mat 10800) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 52) 15) (Nat.land (Nat.shiftRight mat 10080) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 48) 15) (Nat.land (Nat.shiftRight mat 9360) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 44) 15) (Nat.land (Nat.shiftRight mat 8640) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 40) 15) (Nat.land (Nat.shiftRight mat 7920) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 36) 15) (Nat.land (Nat.shiftRight mat 7200) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 32) 15) (Nat.land (Nat.shiftRight mat 6480) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 28) 15) (Nat.land (Nat.shiftRight mat 5760) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 24) 15) (Nat.land (Nat.shiftRight mat 5040) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 20) 15) (Nat.land (Nat.shiftRight mat 4320) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 16) 15) (Nat.land (Nat.shiftRight mat 3600) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 12) 15) (Nat.land (Nat.shiftRight mat 2880) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 8) 15) (Nat.land (Nat.shiftRight mat 2160) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 4) 15) (Nat.land (Nat.shiftRight mat 1440) 1099511627775)) (op 
    (test (Nat.land (Nat.shiftRight slots 0) 15) (Nat.land (Nat.shiftRight mat 720) 1099511627775)) true))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem terms_eq (op : Bool → Bool → Bool) (test : ℕ → ℕ → Bool) (slots mat : ℕ) :
    terms op test slots mat = fold op (step test slots mat) 136 := rfl

def test (k v : ℕ) := Nat.blt k 11 && Nat.beq k v

def slotsOK (q slots : ℕ) :=
  Nat.blt q (Nat.pow 2 138) &&
  frcN (rows q) fun z => frcN (matRows z) (terms Bool.and test slots)

end T17.Screen6.Once
