import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletTensor
-- SPDX-License-Identifier: Apache-2.0

/- Ypsd -/
section
namespace Linnik2.Larch.Violet
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedYpsd :
(((∀ r, Test (hh r) (hhcert r) 5530 7346 10000) ∧
(∀ r, Test (gg r) (ggcert r) (5530*144) 184 1000)) ∧
((∀ r, Test (square (tt r)) (ttcert r) (8295^2*144) (2871^2) (10000^2)) ∧
((∀ r, Test (square (kk r)) (kkcert r) ((8295*1728)^2*144) (208^2) (1000^2)) ∧
(∀ r, Test (fun i j => -hh r i j) (negt r) 5530 51 1000)))) :=
⟨⟨(by decide +kernel),
(by decide +kernel)⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩

theorem certArea : ∀ r, Test (hh r) (hhcert r) 5530 7346 10000 := verifiedYpsd.1.1
theorem certBend : ∀ r, Test (gg r) (ggcert r) (5530*144) 184 1000 := verifiedYpsd.1.2
theorem certSpace : ∀ r, Test (square (tt r)) (ttcert r) (8295^2*144) (2871^2) (10000^2) := verifiedYpsd.2.1
theorem certSpeed : ∀ r, Test (square (kk r)) (kkcert r) ((8295*1728)^2*144) (208^2) (1000^2) := verifiedYpsd.2.2.1
theorem certMinus : ∀ r, Test (fun i j => -hh r i j) (negt r) 5530 51 1000 := verifiedYpsd.2.2.2

end
end Linnik2.Larch.Violet
end
