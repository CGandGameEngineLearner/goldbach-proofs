module

public import EHP.Certificates.Generated.SignedVariance.Degree006
public import EHP.Certificates.StripAngleData
public import EHP.SliceHeightTail

@[expose] public section
open Finset
namespace EHP.Certificates.SmallDegreeStrips

def box6 : ℕ → ℚ
  | 1 => 849/512
  | 2 => 3/5
  | 3 => 1/4
  | 4 => 1/4
  | 6 => 1
  | _ => 0

theorem boxVariance6 :
    variancePolynomialMajorant (fun i : Fin 4 => box6 (i.val+1)) SignedVariance.terms6 < 2 := by
  decide +kernel

def heights6 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 8, 10, 12, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 28, 28, 29,
    0, 0, 0, 0, 0, 0, 0, 1, 5, 8, 11, 13, 16, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 29, 30, 31, 31, 32, 32, 32, 32, 33, 33, 33, 33, 34,
    0, 0, 0, 0, 0, 0, 0, 4, 7, 11, 13, 16, 18, 20, 22, 24, 25, 26, 27, 29, 29, 30, 31, 32, 32, 33, 34, 34, 34, 35, 35, 35, 35, 35, 35, 36,
    0, 0, 0, 0, 0, 0, 1, 5, 9, 12, 15, 17, 20, 22, 23, 25, 26, 28, 29, 30, 31, 32, 32, 33, 34, 34, 35, 35, 36, 36, 36, 36, 37, 37, 37, 37,
    0, 0, 0, 0, 0, 0, 2, 6, 10, 13, 16, 18, 20, 22, 24, 26, 27, 28, 29, 31, 32, 32, 33, 34, 34, 35, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38]

def height6 (x y : ℕ) : ℕ :=
  if y < 36 then heights6[36*x+y]?.getD 0 else 0

def valid6 (x y : ℕ) : Prop :=
  0 < height6 x y → sliceProductTest 5 box6 ((height6 x y : ℚ)/128)
    (stripSineLower 12 x) (box6 1*stripSineLower 72 y)

instance (x y : ℕ) : Decidable (valid6 x y) := by
  unfold valid6 sliceProductTest
  infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
theorem heightsChecked6 : ∀ x : Fin 12, ∀ y : Fin 72, valid6 x.val y.val := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
theorem areaChecked6 : ∀ k : Fin 72, 1189 ≤ ∑ i ∈ range 72,
    height6 (stripAngleMargin 12 i 1) (stripAngleMargin 72 (i+k.val) 2) := by
  decide +kernel

end EHP.Certificates.SmallDegreeStrips
