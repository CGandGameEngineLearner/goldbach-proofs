module

public import EHP.Certificates.Generated.SignedVariance.Degree006
public import EHP.Certificates.StripAngleData
public import EHP.FirstDerivativeMomentTests

@[expose] public section
open Finset
namespace EHP.Certificates.SmallDegreeMomentStrips

def box6 : ℕ → ℚ
  | 1 => 603/512
  | 2 => 553/1000
  | 3 => 2/5
  | 4 => 2/5
  | 6 => 1
  | _ => 0

theorem boxVariance6 :
    variancePolynomialMajorant (fun i : Fin 4 => box6 (i.val+1)) SignedVariance.terms6 < 2 := by
  decide +kernel

def row6_0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def row6_1 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 5, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 12, 13, 15, 16, 17, 17, 18, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 25]

def row6_2 : Array ℕ := #[0, 0, 0, 1, 6, 8, 11, 12, 14, 15, 16, 17, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 27, 28, 29, 29, 30, 31, 32, 32, 33, 33, 34, 34, 34, 34, 35, 35, 35, 37]

def row6_3 : Array ℕ := #[0, 0, 3, 8, 12, 15, 17, 20, 21, 23, 24, 26, 27, 28, 29, 29, 30, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 40, 40, 40, 41, 41, 41, 41, 43]

def row6_4 : Array ℕ := #[0, 0, 6, 12, 16, 19, 22, 25, 27, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 47, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50]

def row6_5 : Array ℕ := #[0, 1, 8, 14, 18, 22, 26, 29, 31, 33, 35, 37, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 55, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58]

def row6_6 : Array ℕ := #[0, 2, 9, 15, 20, 24, 28, 31, 34, 36, 39, 41, 42, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 55, 56, 57, 57, 58, 59, 59, 60, 60, 61, 61, 61, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 64, 64]

def row6_7 : Array ℕ := #[0, 2, 9, 16, 21, 25, 29, 32, 35, 38, 40, 42, 44, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 60, 61, 61, 62, 63, 63, 64, 64, 64, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67]

def height6 (x y : ℕ) : ℕ :=
  match x with
  | 0 => row6_0[y]?.getD 0
  | 1 => row6_1[y]?.getD 0
  | 2 => row6_2[y]?.getD 0
  | 3 => row6_3[y]?.getD 0
  | 4 => row6_4[y]?.getD 0
  | 5 => row6_5[y]?.getD 0
  | 6 => row6_6[y]?.getD 0
  | 7 => row6_7[y]?.getD 0
  | _ => 0

def valid6 (x y : ℕ) : Prop :=
  0 < height6 x y → firstDerivativeMomentTest 5 box6 ((height6 x y : ℚ)/256)
    (stripSineLower 16 x) (box6 1*stripSineLower 96 y)

instance (x y : ℕ) : Decidable (valid6 x y) := by
  unfold valid6 firstDerivativeMomentTest
  infer_instance

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem valid6_row0 : ∀ y : Fin 96, valid6 0 y.val := by
  decide +kernel

private theorem valid6_row1 : ∀ y : Fin 96, valid6 1 y.val := by
  decide +kernel

private theorem valid6_row2 : ∀ y : Fin 96, valid6 2 y.val := by
  decide +kernel

private theorem valid6_row3 : ∀ y : Fin 96, valid6 3 y.val := by
  decide +kernel

private theorem valid6_row4 : ∀ y : Fin 96, valid6 4 y.val := by
  decide +kernel

private theorem valid6_row5 : ∀ y : Fin 96, valid6 5 y.val := by
  decide +kernel

private theorem valid6_row6 : ∀ y : Fin 96, valid6 6 y.val := by
  decide +kernel

private theorem valid6_row7 : ∀ y : Fin 96, valid6 7 y.val := by
  decide +kernel

theorem heightsChecked6 : ∀ x : Fin 16, ∀ y : Fin 96, valid6 x.val y.val := by
  rintro ⟨x,hx⟩ y
  interval_cases x
  · exact valid6_row0 y
  · exact valid6_row1 y
  · exact valid6_row2 y
  · exact valid6_row3 y
  · exact valid6_row4 y
  · exact valid6_row5 y
  · exact valid6_row6 y
  · exact valid6_row7 y
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]
  · simp [valid6, height6]

private theorem area6_phase0 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+0) 2) := by
  decide +kernel

private theorem area6_phase1 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+1) 2) := by
  decide +kernel

private theorem area6_phase2 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+2) 2) := by
  decide +kernel

private theorem area6_phase3 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+3) 2) := by
  decide +kernel

private theorem area6_phase4 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+4) 2) := by
  decide +kernel

private theorem area6_phase5 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+5) 2) := by
  decide +kernel

private theorem area6_phase6 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+6) 2) := by
  decide +kernel

private theorem area6_phase7 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+7) 2) := by
  decide +kernel

private theorem area6_phase8 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+8) 2) := by
  decide +kernel

private theorem area6_phase9 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+9) 2) := by
  decide +kernel

private theorem area6_phase10 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+10) 2) := by
  decide +kernel

private theorem area6_phase11 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+11) 2) := by
  decide +kernel

private theorem area6_phase12 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+12) 2) := by
  decide +kernel

private theorem area6_phase13 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+13) 2) := by
  decide +kernel

private theorem area6_phase14 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+14) 2) := by
  decide +kernel

private theorem area6_phase15 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+15) 2) := by
  decide +kernel

private theorem area6_phase16 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+16) 2) := by
  decide +kernel

private theorem area6_phase17 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+17) 2) := by
  decide +kernel

private theorem area6_phase18 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+18) 2) := by
  decide +kernel

private theorem area6_phase19 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+19) 2) := by
  decide +kernel

private theorem area6_phase20 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+20) 2) := by
  decide +kernel

private theorem area6_phase21 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+21) 2) := by
  decide +kernel

private theorem area6_phase22 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+22) 2) := by
  decide +kernel

private theorem area6_phase23 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+23) 2) := by
  decide +kernel

private theorem area6_phase24 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+24) 2) := by
  decide +kernel

private theorem area6_phase25 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+25) 2) := by
  decide +kernel

private theorem area6_phase26 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+26) 2) := by
  decide +kernel

private theorem area6_phase27 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+27) 2) := by
  decide +kernel

private theorem area6_phase28 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+28) 2) := by
  decide +kernel

private theorem area6_phase29 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+29) 2) := by
  decide +kernel

private theorem area6_phase30 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+30) 2) := by
  decide +kernel

private theorem area6_phase31 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+31) 2) := by
  decide +kernel

private theorem area6_phase32 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+32) 2) := by
  decide +kernel

private theorem area6_phase33 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+33) 2) := by
  decide +kernel

private theorem area6_phase34 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+34) 2) := by
  decide +kernel

private theorem area6_phase35 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+35) 2) := by
  decide +kernel

private theorem area6_phase36 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+36) 2) := by
  decide +kernel

private theorem area6_phase37 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+37) 2) := by
  decide +kernel

private theorem area6_phase38 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+38) 2) := by
  decide +kernel

private theorem area6_phase39 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+39) 2) := by
  decide +kernel

private theorem area6_phase40 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+40) 2) := by
  decide +kernel

private theorem area6_phase41 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+41) 2) := by
  decide +kernel

private theorem area6_phase42 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+42) 2) := by
  decide +kernel

private theorem area6_phase43 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+43) 2) := by
  decide +kernel

private theorem area6_phase44 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+44) 2) := by
  decide +kernel

private theorem area6_phase45 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+45) 2) := by
  decide +kernel

private theorem area6_phase46 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+46) 2) := by
  decide +kernel

private theorem area6_phase47 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+47) 2) := by
  decide +kernel

private theorem area6_phase48 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+48) 2) := by
  decide +kernel

private theorem area6_phase49 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+49) 2) := by
  decide +kernel

private theorem area6_phase50 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+50) 2) := by
  decide +kernel

private theorem area6_phase51 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+51) 2) := by
  decide +kernel

private theorem area6_phase52 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+52) 2) := by
  decide +kernel

private theorem area6_phase53 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+53) 2) := by
  decide +kernel

private theorem area6_phase54 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+54) 2) := by
  decide +kernel

private theorem area6_phase55 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+55) 2) := by
  decide +kernel

private theorem area6_phase56 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+56) 2) := by
  decide +kernel

private theorem area6_phase57 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+57) 2) := by
  decide +kernel

private theorem area6_phase58 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+58) 2) := by
  decide +kernel

private theorem area6_phase59 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+59) 2) := by
  decide +kernel

private theorem area6_phase60 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+60) 2) := by
  decide +kernel

private theorem area6_phase61 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+61) 2) := by
  decide +kernel

private theorem area6_phase62 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+62) 2) := by
  decide +kernel

private theorem area6_phase63 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+63) 2) := by
  decide +kernel

private theorem area6_phase64 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+64) 2) := by
  decide +kernel

private theorem area6_phase65 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+65) 2) := by
  decide +kernel

private theorem area6_phase66 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+66) 2) := by
  decide +kernel

private theorem area6_phase67 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+67) 2) := by
  decide +kernel

private theorem area6_phase68 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+68) 2) := by
  decide +kernel

private theorem area6_phase69 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+69) 2) := by
  decide +kernel

private theorem area6_phase70 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+70) 2) := by
  decide +kernel

private theorem area6_phase71 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+71) 2) := by
  decide +kernel

private theorem area6_phase72 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+72) 2) := by
  decide +kernel

private theorem area6_phase73 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+73) 2) := by
  decide +kernel

private theorem area6_phase74 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+74) 2) := by
  decide +kernel

private theorem area6_phase75 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+75) 2) := by
  decide +kernel

private theorem area6_phase76 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+76) 2) := by
  decide +kernel

private theorem area6_phase77 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+77) 2) := by
  decide +kernel

private theorem area6_phase78 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+78) 2) := by
  decide +kernel

private theorem area6_phase79 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+79) 2) := by
  decide +kernel

private theorem area6_phase80 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+80) 2) := by
  decide +kernel

private theorem area6_phase81 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+81) 2) := by
  decide +kernel

private theorem area6_phase82 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+82) 2) := by
  decide +kernel

private theorem area6_phase83 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+83) 2) := by
  decide +kernel

private theorem area6_phase84 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+84) 2) := by
  decide +kernel

private theorem area6_phase85 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+85) 2) := by
  decide +kernel

private theorem area6_phase86 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+86) 2) := by
  decide +kernel

private theorem area6_phase87 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+87) 2) := by
  decide +kernel

private theorem area6_phase88 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+88) 2) := by
  decide +kernel

private theorem area6_phase89 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+89) 2) := by
  decide +kernel

private theorem area6_phase90 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+90) 2) := by
  decide +kernel

private theorem area6_phase91 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+91) 2) := by
  decide +kernel

private theorem area6_phase92 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+92) 2) := by
  decide +kernel

private theorem area6_phase93 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+93) 2) := by
  decide +kernel

private theorem area6_phase94 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+94) 2) := by
  decide +kernel

private theorem area6_phase95 : 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+95) 2) := by
  decide +kernel

theorem areaChecked6 : ∀ k : Fin 96, 2871 ≤ ∑ i ∈ range 96, height6 (stripAngleMargin 16 i 1) (stripAngleMargin 96 (i+k.val) 2) := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_phase0
  · exact area6_phase1
  · exact area6_phase2
  · exact area6_phase3
  · exact area6_phase4
  · exact area6_phase5
  · exact area6_phase6
  · exact area6_phase7
  · exact area6_phase8
  · exact area6_phase9
  · exact area6_phase10
  · exact area6_phase11
  · exact area6_phase12
  · exact area6_phase13
  · exact area6_phase14
  · exact area6_phase15
  · exact area6_phase16
  · exact area6_phase17
  · exact area6_phase18
  · exact area6_phase19
  · exact area6_phase20
  · exact area6_phase21
  · exact area6_phase22
  · exact area6_phase23
  · exact area6_phase24
  · exact area6_phase25
  · exact area6_phase26
  · exact area6_phase27
  · exact area6_phase28
  · exact area6_phase29
  · exact area6_phase30
  · exact area6_phase31
  · exact area6_phase32
  · exact area6_phase33
  · exact area6_phase34
  · exact area6_phase35
  · exact area6_phase36
  · exact area6_phase37
  · exact area6_phase38
  · exact area6_phase39
  · exact area6_phase40
  · exact area6_phase41
  · exact area6_phase42
  · exact area6_phase43
  · exact area6_phase44
  · exact area6_phase45
  · exact area6_phase46
  · exact area6_phase47
  · exact area6_phase48
  · exact area6_phase49
  · exact area6_phase50
  · exact area6_phase51
  · exact area6_phase52
  · exact area6_phase53
  · exact area6_phase54
  · exact area6_phase55
  · exact area6_phase56
  · exact area6_phase57
  · exact area6_phase58
  · exact area6_phase59
  · exact area6_phase60
  · exact area6_phase61
  · exact area6_phase62
  · exact area6_phase63
  · exact area6_phase64
  · exact area6_phase65
  · exact area6_phase66
  · exact area6_phase67
  · exact area6_phase68
  · exact area6_phase69
  · exact area6_phase70
  · exact area6_phase71
  · exact area6_phase72
  · exact area6_phase73
  · exact area6_phase74
  · exact area6_phase75
  · exact area6_phase76
  · exact area6_phase77
  · exact area6_phase78
  · exact area6_phase79
  · exact area6_phase80
  · exact area6_phase81
  · exact area6_phase82
  · exact area6_phase83
  · exact area6_phase84
  · exact area6_phase85
  · exact area6_phase86
  · exact area6_phase87
  · exact area6_phase88
  · exact area6_phase89
  · exact area6_phase90
  · exact area6_phase91
  · exact area6_phase92
  · exact area6_phase93
  · exact area6_phase94
  · exact area6_phase95

end EHP.Certificates.SmallDegreeMomentStrips
