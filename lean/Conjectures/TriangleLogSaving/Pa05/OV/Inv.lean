import Conjectures.TriangleLogSaving.Pa05.OV.Pack0
import Conjectures.TriangleLogSaving.Pa05.OV.Pack1
import Conjectures.TriangleLogSaving.Pa05.OV.Pack2
import Conjectures.TriangleLogSaving.Pa05.OV.Pack3
import Conjectures.TriangleLogSaving.Pa05.OV.Pack4
import Conjectures.TriangleLogSaving.Pa05.OV.Pack5

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for the 181-row OV01 design with ten null relations. -/

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Kc05 by xc01, public goldbach-proofs commit
   f805fa5b3904ae6cbc1afb6685f223afa165c457.
   The intermediate Nx01 instance had 175 rows and four null vectors. -/
namespace XFour
open Finset
/- The first 171 measurements form an invertible matrix. We keep the
   scaled inverse in the first 171 rows with zero coefficients in the
   last ten coordinates. The last ten rows are integer null equations
   with a nonsingular diagonal block on coordinates 171 through 180.
   Every signed coefficient is stored in a 32-bit field with bias 2^31. -/
def denominator : ℤ := 13547760
def packed := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5
def totals : List ℤ := [-9811230, -12425688, 90833970, -87500052, 26606496, -17268072, -95001702, -2420046, 10160820, -78436794, -45614652, -24978246, -2493066, 28066236, -20327712, -33921882, -129244086, 12192984, -85404378, -39622134, 34255752, -25924878, 10506738, 67142856, -45565686, 58307160, 33121002, -50899374, 22026006, 37445952, -25143456, -46114176, -13240482, 37043652, -38553420, 95638548, -37187736, -10686870, -9150060, 21343044, -39175530, -2493066, 8065926, 45437142, -28604058, -24587820, -24197832, 7405938, 16257312, 18289476, -25032780, 53400678, 10091172, 16187430, 36780804, 6323544, 8674812, -23739042, 66483000, -16696812, 28889796, 13670298, 19366044, 39495288, 90833970, 16066770, -3108732, 37043652, 2819364, -32566416, 14273238, -50220522, 33121002, 48823728, -2493066, 5309292, 10160820, 13322598, -24587820, 36780804, -25270140, -3161778, -6144582, 16187430, 58307160, -46114176, 66477834, 19366044, -16696812, -37187736, -39175530, -25968048, 8663238, 8674812, -9150060, 12192984, 17102178, 21343044, 53400678, -5905950, 2587014, 28889796, 2819364, -6941358, -50220522, 22026006, 13670298, -3108732, -32566416, 39495288, 48823728, -25270140, 3529746, -13240482, 16066770, 13322598, 16257312, 14273238, -6144582, 8663238, 18289476, -31088838, -17333880, 17102178, -88801806, 5309292, 75479208, -56274996, 66477834, -8128656, -10160820, 39219900, -35011488, -6941358, -19993842, -14155266, 18728976, -26857632, 48146340, 15272646, 41207694, -6642648, 4525230, 11182224, -787200, 26619984, -34748640, -51368514, -554850, -14225148, -37463124, -16257312, 27302304, -11638134, 34598580, 52252686, 5140896, -3277128, -1497582, -64445670, -6631074, -15070014, -19310880, -46791564, 7938114, -14034606, -11290434, 8973522, -12241074, 5193942, 8176746, -18, -18, -6, -6, -12, -18, 6, -6, -18, 16359054]
def adj (j i : ℕ) : ℤ :=
  ↑(((packed.getD j 0) >>> (32 * i)) % 4294967296) - 2147483648
def entry (j x : ℕ) := totals.getD j 0 - 2 * ∑ i ∈ pts x, adj j i
def certCol (j x : ℕ) : Prop :=
  entry j x = if j = x then denominator else 0
instance (j x : ℕ) : Decidable (certCol j x) := by unfold certCol; infer_instance

end XFour
