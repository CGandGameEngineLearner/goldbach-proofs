import Conjectures.TriangleLogSaving.Nx01.Pack0
import Conjectures.TriangleLogSaving.Nx01.Pack1
import Conjectures.TriangleLogSaving.Nx01.Pack2

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Kc05 by xc01, public goldbach-proofs commit
   f805fa5b3904ae6cbc1afb6685f223afa165c457.
   Modified for Nx01 with 175 rows and four null vectors. -/
namespace XFour
open Finset
/- Complete the signed incidence matrix with unit columns at
   [155,161,164,174]. Keep the first 171 rows of its scaled
   inverse. Normalize the last four rows individually since they need
   only annihilate the original columns. Use 20 bits per entry
   and bias 2^19. Rank and Totals check the decoded integers. -/
def denominator : ℤ := 49632
def packed := block0 ++ block1 ++ block2
def totals : List ℤ := [-33840, 40608, 40608, -47376, -27072, 54144, 54144, 33840, 33840, -27072, 33840, -20304, 33840, 27072, 27072, -33840, 40608, 40608, -33840, 40608, 40608, -27072, -27072, 33840, 33840, -40608, 47376, 47376, -40608, 47376, 33840, 47376, -33840, 33840, 40608, 40608, -40608, 47376, -27072, -27072, 33840, 33840, -20304, 27072, 27072, -27072, 33840, 33840, -1030056, 116304, 163728, 453048, -446280, -516204, -215616, -186936, 854508, 193704, 193704, -231360, 238128, 238128, 159864, -153096, -153096, 211056, -204288, 150516, -204288, -480120, 486888, 486888, -870288, -212976, -218196, -1246404, 293772, 472332, 152064, 640584, 440664, 682668, -307416, 1276956, -446280, -190800, -589848, 813660, -562488, 492264, 108228, 153294, -146526, -146526, -184878, 191646, 191646, 164574, -157806, 137502, -157806, 153294, 194574, -187806, -187806, -146526, -221646, -173598, 180366, 228414, 180366, -180366, 187134, 187134, 228414, -1149342, -495042, -245790, -516462, -489690, -332478, 932298, 238098, -731226, 420942, -368418, 343758, 130734, -303030, -43122, 1196670, 222186, -1040586, -524046, 562086, -949146, -805182, -479058, -1018914, 16638, -9870, -9870, 595926, -589158, -715818, -622998, 629766, 629766, 3990, 2778, 2778, 37830, -31062, 37830, 76182, -69414, -69414, -257274, -2778, 9546, 9546, -31062, -17202, 37830, -384378, 357306, 1066038, 257106, 66138, 1031022, 1459794, 0, -6, -6, 21110]
def adj (j i : ℕ) : ℤ :=
  ↑(((packed.getD j 0) >>> (20 * i)) % 1048576) - 524288
def entry (j x : ℕ) := totals.getD j 0 - 2 * ∑ i ∈ pts x, adj j i
def certCol (j x : ℕ) : Prop :=
  entry j x = if j = x then denominator else 0
instance (j x : ℕ) : Decidable (certCol j x) := by unfold certCol; infer_instance


end XFour
