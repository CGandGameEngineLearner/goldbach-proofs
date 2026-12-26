import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletTensor
-- SPDX-License-Identifier: Apache-2.0

/- Yid -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedYid :
(((∀ r i j, hh r i j = 144*H r i j + offset r i + offset r j) ∧
(∀ r i j k, tt r i j k = 1728*T r i j k + fixer r i j + fixer r i k + fixer r j k)) ∧
((∀ r i j, diff2 (gg r) i j = 144*hh r i j) ∧
(∀ r i j k, diff3 (kk r) i j k = 1728*tt r i j k))) :=
⟨⟨(by decide +kernel),
(by decide +kernel)⟩,
⟨(by decide +kernel),
(by decide +kernel)⟩⟩

theorem certBin : ∀ r i j, hh r i j = 144*H r i j + offset r i + offset r j := verifiedYid.1.1
theorem certTri : ∀ r i j k, tt r i j k = 1728*T r i j k + fixer r i j + fixer r i k + fixer r j k := verifiedYid.1.2
theorem certRate : ∀ r i j, diff2 (gg r) i j = 144*hh r i j := verifiedYid.2.1
theorem certSlope : ∀ r i j k, diff3 (kk r) i j k = 1728*tt r i j k := verifiedYid.2.2

end
end Linnik2.Larch.Violet
end
