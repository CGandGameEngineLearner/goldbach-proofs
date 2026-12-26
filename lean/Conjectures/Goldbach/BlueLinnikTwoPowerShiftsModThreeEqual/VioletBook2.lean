import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletProjection
-- SPDX-License-Identifier: Apache-2.0

/- Ylines2 -/
section
namespace Linnik2.Butternut.Myrtle.Violet
noncomputable section
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedBatch2 :
((((Certified rateBook 721 745) ∧
((Certified rateBook 745 785) ∧
(Certified rateBook 785 811))) ∧
(((Certified rateBook 811 889) ∧
(Certified rateBook 889 919)) ∧
((Certified rateBook 919 959) ∧
(Certified rateBook 959 979)))) ∧
((((Certified rateBook 979 1015) ∧
(Certified rateBook 1015 1049)) ∧
((Certified rateBook 1049 1099) ∧
(Certified rateBook 1099 1141))) ∧
(((Certified rateBook 1141 1163) ∧
(Certified rateBook 1163 1189)) ∧
((Certified rateBook 1189 1241) ∧
(Certified rateBook 1241 1255))))) :=
⟨⟨⟨(pass 721 745 (by decide +kernel)),
⟨(pass 745 785 (by decide +kernel)),
(pass 785 811 (by decide +kernel))⟩⟩,
⟨⟨(pass 811 889 (by decide +kernel)),
(pass 889 919 (by decide +kernel))⟩,
⟨(pass 919 959 (by decide +kernel)),
(pass 959 979 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(pass 979 1015 (by decide +kernel)),
(pass 1015 1049 (by decide +kernel))⟩,
⟨(pass 1049 1099 (by decide +kernel)),
(pass 1099 1141 (by decide +kernel))⟩⟩,
⟨⟨(pass 1141 1163 (by decide +kernel)),
(pass 1163 1189 (by decide +kernel))⟩,
⟨(pass 1189 1241 (by decide +kernel)),
(pass 1241 1255 (by decide +kernel))⟩⟩⟩⟩

theorem coupon15 : Certified rateBook 721 745 := verifiedBatch2.1.1.1
theorem coupon16 : Certified rateBook 745 785 := verifiedBatch2.1.1.2.1
theorem coupon17 : Certified rateBook 785 811 := verifiedBatch2.1.1.2.2
theorem coupon18 : Certified rateBook 811 889 := verifiedBatch2.1.2.1.1
theorem coupon19 : Certified rateBook 889 919 := verifiedBatch2.1.2.1.2
theorem coupon20 : Certified rateBook 919 959 := verifiedBatch2.1.2.2.1
theorem coupon21 : Certified rateBook 959 979 := verifiedBatch2.1.2.2.2
theorem coupon22 : Certified rateBook 979 1015 := verifiedBatch2.2.1.1.1
theorem coupon23 : Certified rateBook 1015 1049 := verifiedBatch2.2.1.1.2
theorem coupon24 : Certified rateBook 1049 1099 := verifiedBatch2.2.1.2.1
theorem coupon25 : Certified rateBook 1099 1141 := verifiedBatch2.2.1.2.2
theorem coupon26 : Certified rateBook 1141 1163 := verifiedBatch2.2.2.1.1
theorem coupon27 : Certified rateBook 1163 1189 := verifiedBatch2.2.2.1.2
theorem coupon28 : Certified rateBook 1189 1241 := verifiedBatch2.2.2.2.1
theorem coupon29 : Certified rateBook 1241 1255 := verifiedBatch2.2.2.2.2

end
end Linnik2.Butternut.Myrtle.Violet
end
