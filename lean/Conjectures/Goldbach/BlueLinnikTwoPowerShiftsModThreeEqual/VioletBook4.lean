import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletProjection
-- SPDX-License-Identifier: Apache-2.0

/- Ylines4 -/
section
namespace Linnik2.Butternut.Myrtle.Violet
noncomputable section
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedBatch4 :
(((((Certified rateBook 2047 2113) ∧
(Certified rateBook 2113 2149)) ∧
((Certified rateBook 2149 2165) ∧
(Certified rateBook 2165 2261))) ∧
(((Certified rateBook 2261 2317) ∧
(Certified rateBook 2317 2359)) ∧
((Certified rateBook 2359 2465) ∧
(Certified rateBook 2465 2555)))) ∧
((((Certified rateBook 2555 2665) ∧
(Certified rateBook 2665 2731)) ∧
((Certified rateBook 2731 2795) ∧
(Certified rateBook 2795 3031))) ∧
(((Certified rateBook 3031 3133) ∧
(Certified rateBook 3133 3277)) ∧
((Certified rateBook 3277 3355) ∧
(Certified rateBook 3355 3367))))) :=
⟨⟨⟨⟨(pass 2047 2113 (by decide +kernel)),
(pass 2113 2149 (by decide +kernel))⟩,
⟨(pass 2149 2165 (by decide +kernel)),
(pass 2165 2261 (by decide +kernel))⟩⟩,
⟨⟨(pass 2261 2317 (by decide +kernel)),
(pass 2317 2359 (by decide +kernel))⟩,
⟨(pass 2359 2465 (by decide +kernel)),
(pass 2465 2555 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(pass 2555 2665 (by decide +kernel)),
(pass 2665 2731 (by decide +kernel))⟩,
⟨(pass 2731 2795 (by decide +kernel)),
(pass 2795 3031 (by decide +kernel))⟩⟩,
⟨⟨(pass 3031 3133 (by decide +kernel)),
(pass 3133 3277 (by decide +kernel))⟩,
⟨(pass 3277 3355 (by decide +kernel)),
(pass 3355 3367 (by decide +kernel))⟩⟩⟩⟩

theorem coupon45 : Certified rateBook 2047 2113 := verifiedBatch4.1.1.1.1
theorem coupon46 : Certified rateBook 2113 2149 := verifiedBatch4.1.1.1.2
theorem coupon47 : Certified rateBook 2149 2165 := verifiedBatch4.1.1.2.1
theorem coupon48 : Certified rateBook 2165 2261 := verifiedBatch4.1.1.2.2
theorem coupon49 : Certified rateBook 2261 2317 := verifiedBatch4.1.2.1.1
theorem coupon50 : Certified rateBook 2317 2359 := verifiedBatch4.1.2.1.2
theorem coupon51 : Certified rateBook 2359 2465 := verifiedBatch4.1.2.2.1
theorem coupon52 : Certified rateBook 2465 2555 := verifiedBatch4.1.2.2.2
theorem coupon53 : Certified rateBook 2555 2665 := verifiedBatch4.2.1.1.1
theorem coupon54 : Certified rateBook 2665 2731 := verifiedBatch4.2.1.1.2
theorem coupon55 : Certified rateBook 2731 2795 := verifiedBatch4.2.1.2.1
theorem coupon56 : Certified rateBook 2795 3031 := verifiedBatch4.2.1.2.2
theorem coupon57 : Certified rateBook 3031 3133 := verifiedBatch4.2.2.1.1
theorem coupon58 : Certified rateBook 3133 3277 := verifiedBatch4.2.2.1.2
theorem coupon59 : Certified rateBook 3277 3355 := verifiedBatch4.2.2.2.1
theorem coupon60 : Certified rateBook 3355 3367 := verifiedBatch4.2.2.2.2

end
end Linnik2.Butternut.Myrtle.Violet
end
