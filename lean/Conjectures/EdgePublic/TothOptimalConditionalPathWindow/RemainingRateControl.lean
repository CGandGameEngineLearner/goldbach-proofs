import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingNetworkBase

namespace TothOCW

noncomputable section

def RemRateControl {d : ℕ} (hd : 0 < d) (β : ℝ) (M K : ℕ) (η : ℝ) : Prop :=
  ∀ H : ℕ, ∃ L₀ : ℕ, ∀ {L : ℕ} [NeZero L] (hL : Even L), L₀ ≤ L →
    ∃ q b : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ 1/2 ≤ (1-q)^H ∧
    ∀ {N : ℕ} (hN : 0 < N), b ≤ (N : ℝ) → 12 ∣ N →
    ∀ {j : ℕ} {x y : Tor d L} (γ : GoodTraj d L N j hL hd hN x y M K), γ.remReturnRateStep2 β q ≤ η

def UniformRemRate {d : ℕ} (hd : 0 < d) : Prop :=
  ∃ (M : ℕ) (b C : ℝ), 4 ≤ M ∧ 1 < b ∧ 0 < C ∧
    ∀ {β : ℝ}, b ≤ β →
      let s := (d : ℝ)/2
      let K := ⌈(8 * (d : ℝ) * Real.exp 1) * β ^ s⌉₊
      ∃ η : ℝ, 0 ≤ η ∧ 2*η ≤ 1 ∧ η ≤ C * β ^ (-s) ∧ RemRateControl hd β M K η

end
end TothOCW
