import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletProjection
-- SPDX-License-Identifier: Apache-2.0

/- Ylines3 -/
section
namespace Linnik2.Butternut.Myrtle.Violet
noncomputable section
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedBatch3 :
((((Certified rateBook 1255 1273) ∧
((Certified rateBook 1273 1333) ∧
(Certified rateBook 1333 1393))) ∧
(((Certified rateBook 1393 1417) ∧
(Certified rateBook 1417 1463)) ∧
((Certified rateBook 1463 1505) ∧
(Certified rateBook 1505 1565)))) ∧
((((Certified rateBook 1565 1649) ∧
(Certified rateBook 1649 1657)) ∧
((Certified rateBook 1657 1705) ∧
(Certified rateBook 1705 1765))) ∧
(((Certified rateBook 1765 1801) ∧
(Certified rateBook 1801 1891)) ∧
((Certified rateBook 1891 1963) ∧
(Certified rateBook 1963 2047))))) :=
⟨⟨⟨(pass 1255 1273 (by decide +kernel)),
⟨(pass 1273 1333 (by decide +kernel)),
(pass 1333 1393 (by decide +kernel))⟩⟩,
⟨⟨(pass 1393 1417 (by decide +kernel)),
(pass 1417 1463 (by decide +kernel))⟩,
⟨(pass 1463 1505 (by decide +kernel)),
(pass 1505 1565 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(pass 1565 1649 (by decide +kernel)),
(pass 1649 1657 (by decide +kernel))⟩,
⟨(pass 1657 1705 (by decide +kernel)),
(pass 1705 1765 (by decide +kernel))⟩⟩,
⟨⟨(pass 1765 1801 (by decide +kernel)),
(pass 1801 1891 (by decide +kernel))⟩,
⟨(pass 1891 1963 (by decide +kernel)),
(pass 1963 2047 (by decide +kernel))⟩⟩⟩⟩

theorem coupon30 : Certified rateBook 1255 1273 := verifiedBatch3.1.1.1
theorem coupon31 : Certified rateBook 1273 1333 := verifiedBatch3.1.1.2.1
theorem coupon32 : Certified rateBook 1333 1393 := verifiedBatch3.1.1.2.2
theorem coupon33 : Certified rateBook 1393 1417 := verifiedBatch3.1.2.1.1
theorem coupon34 : Certified rateBook 1417 1463 := verifiedBatch3.1.2.1.2
theorem coupon35 : Certified rateBook 1463 1505 := verifiedBatch3.1.2.2.1
theorem coupon36 : Certified rateBook 1505 1565 := verifiedBatch3.1.2.2.2
theorem coupon37 : Certified rateBook 1565 1649 := verifiedBatch3.2.1.1.1
theorem coupon38 : Certified rateBook 1649 1657 := verifiedBatch3.2.1.1.2
theorem coupon39 : Certified rateBook 1657 1705 := verifiedBatch3.2.1.2.1
theorem coupon40 : Certified rateBook 1705 1765 := verifiedBatch3.2.1.2.2
theorem coupon41 : Certified rateBook 1765 1801 := verifiedBatch3.2.2.1.1
theorem coupon42 : Certified rateBook 1801 1891 := verifiedBatch3.2.2.1.2
theorem coupon43 : Certified rateBook 1891 1963 := verifiedBatch3.2.2.2.1
theorem coupon44 : Certified rateBook 1963 2047 := verifiedBatch3.2.2.2.2

end
end Linnik2.Butternut.Myrtle.Violet
end
