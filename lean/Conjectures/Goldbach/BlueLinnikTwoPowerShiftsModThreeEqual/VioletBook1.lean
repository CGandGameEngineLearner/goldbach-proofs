import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletProjection
-- SPDX-License-Identifier: Apache-2.0

/- Ylines1 -/
section
namespace Linnik2.Butternut.Myrtle.Violet
noncomputable section
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedBatch1 :
((((Certified rateBook 0 199) ∧
((Certified rateBook 199 271) ∧
(Certified rateBook 271 323))) ∧
(((Certified rateBook 323 367) ∧
(Certified rateBook 367 395)) ∧
((Certified rateBook 395 421) ∧
(Certified rateBook 421 451)))) ∧
((((Certified rateBook 451 479) ∧
(Certified rateBook 479 497)) ∧
((Certified rateBook 497 521) ∧
(Certified rateBook 521 569))) ∧
(((Certified rateBook 569 595) ∧
(Certified rateBook 595 643)) ∧
((Certified rateBook 643 689) ∧
(Certified rateBook 689 721))))) :=
⟨⟨⟨(pass 0 199 (by decide +kernel)),
⟨(pass 199 271 (by decide +kernel)),
(pass 271 323 (by decide +kernel))⟩⟩,
⟨⟨(pass 323 367 (by decide +kernel)),
(pass 367 395 (by decide +kernel))⟩,
⟨(pass 395 421 (by decide +kernel)),
(pass 421 451 (by decide +kernel))⟩⟩⟩,
⟨⟨⟨(pass 451 479 (by decide +kernel)),
(pass 479 497 (by decide +kernel))⟩,
⟨(pass 497 521 (by decide +kernel)),
(pass 521 569 (by decide +kernel))⟩⟩,
⟨⟨(pass 569 595 (by decide +kernel)),
(pass 595 643 (by decide +kernel))⟩,
⟨(pass 643 689 (by decide +kernel)),
(pass 689 721 (by decide +kernel))⟩⟩⟩⟩

theorem coupon0 : Certified rateBook 0 199 := verifiedBatch1.1.1.1
theorem coupon1 : Certified rateBook 199 271 := verifiedBatch1.1.1.2.1
theorem coupon2 : Certified rateBook 271 323 := verifiedBatch1.1.1.2.2
theorem coupon3 : Certified rateBook 323 367 := verifiedBatch1.1.2.1.1
theorem coupon4 : Certified rateBook 367 395 := verifiedBatch1.1.2.1.2
theorem coupon5 : Certified rateBook 395 421 := verifiedBatch1.1.2.2.1
theorem coupon6 : Certified rateBook 421 451 := verifiedBatch1.1.2.2.2
theorem coupon7 : Certified rateBook 451 479 := verifiedBatch1.2.1.1.1
theorem coupon8 : Certified rateBook 479 497 := verifiedBatch1.2.1.1.2
theorem coupon9 : Certified rateBook 497 521 := verifiedBatch1.2.1.2.1
theorem coupon10 : Certified rateBook 521 569 := verifiedBatch1.2.1.2.2
theorem coupon11 : Certified rateBook 569 595 := verifiedBatch1.2.2.1.1
theorem coupon12 : Certified rateBook 595 643 := verifiedBatch1.2.2.1.2
theorem coupon13 : Certified rateBook 643 689 := verifiedBatch1.2.2.2.1
theorem coupon14 : Certified rateBook 689 721 := verifiedBatch1.2.2.2.2

end
end Linnik2.Butternut.Myrtle.Violet
end
