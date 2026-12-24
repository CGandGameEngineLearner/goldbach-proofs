import Conjectures.TriangleLogSaving.Ny04.Pack0
import Conjectures.TriangleLogSaving.Ny04.Pack1
import Conjectures.TriangleLogSaving.Ny04.Pack2

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Kc05 by xc01, public goldbach-proofs commit
   f805fa5b3904ae6cbc1afb6685f223afa165c457.
   Modified for Ny04 with 179 rows and eight null vectors. -/
namespace XFour
open Finset
/- Complete the signed incidence matrix with unit columns at
   [117, 129, 136, 153, 158, 176, 177, 178]. Keep the first 171 rows of its scaled
   inverse. Normalize the last eight rows individually since they need
   only annihilate the original columns. Use 22 bits per entry
   and bias 2^21. Rank and Totals check the decoded integers. -/
def denominator : ℤ := 65208
def packed := block0 ++ block1 ++ block2
def totals : List ℤ := [-62244, 71136, 71136, -62244, -53352, 62244, 62244, -53352, -26676, 35568, 35568, -26676, -26676, 35568, 35568, -26676, -35568, 44460, 44460, -35568, -26676, 35568, 35568, -35568, 44460, 44460, -44460, 53352, 53352, -26676, 35568, 35568, -44460, 53352, 53352, -35568, 44460, 44460, -26676, 35568, 35568, -17784, 26676, 26676, -44460, 53352, 53352, -26676, 35568, 35568, -35568, 44460, 44460, -411276, 420168, 420168, -62244, 71136, 71136, -26676, 35568, 35568, -53352, 62244, 62244, -44460, 53352, 53352, -35568, 44460, 44460, -35568, 44460, 44460, -348192, 345228, 47352, 221472, -336336, 135612, 23784, -267450, 357084, -214962, -336336, 350598, -43578, -375156, -195120, -386166, 47352, 18936, 168444, -74028, 408690, -59352, 285948, 159570, 61884, -357084, -133020, -64650, 73542, 492516, 119340, -23784, 82920, 557154, -208260, -74028, -572544, -1025544, -74028, 350388, 394128, -430416, -1075722, -68244, -126720, -68244, 85434, 42948, 1040154, 286728, 68964, 368172, 98640, -160290, -385956, -194064, 262308, -509724, 286314, -354342, 38460, 38460, 229632, -306300, -38460, -65136, -333300, 421524, -430416, 180018, 29244, 152376, -660, -433626, -354852, 128232, 337392, 20676, 568800, 453942, -106218, -168588, 141912, -35208, -65136, 112938, -389166, -33396, -377550, 270732, -633972, 398058, -80580, 553944, -350760, -46866, 115830, 6, 54, 78, 30, 6, 7962, 957498, -821862]
def adj (j i : ℕ) : ℤ :=
  ↑(((packed.getD j 0) >>> (22 * i)) % 4194304) - 2097152
def entry (j x : ℕ) := totals.getD j 0 - 2 * ∑ i ∈ pts x, adj j i
def certCol (j x : ℕ) : Prop :=
  entry j x = if j = x then denominator else 0
instance (j x : ℕ) : Decidable (certCol j x) := by unfold certCol; infer_instance


end XFour
