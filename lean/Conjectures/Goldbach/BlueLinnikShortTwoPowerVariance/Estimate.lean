import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Truncation
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Quartic
-- SPDX-License-Identifier: Apache-2.0

/- The four-power moment bounds the fixed small-prime wheel. The reciprocal
order estimate is uniform over the remaining primes up to the cubic cutoff.
Primes larger than the cutoff have already been removed pointwise. -/
namespace Linnik2.Short
open Finset Real Filter
open scoped BigOperators Topology Classical
open KcDev.SingularWheel (Sq C2 C2_pos C2_le_one)
open GBLin.Alias (tailMoment)
noncomputable section

def WheelBound : Prop :=
  ∀ {Q : ℕ}, Odd Q → Squarefree Q → ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ l : ℕ in atTop,
      (∑ d ∈ pairs l, Sq (2*Q) (diff d)) ≤
        (2*(∑ q ∈ Q.divisors, tailMoment q 2) + ε)*((shifts l).card:ℝ)^2

lemma wheel_finite {Q : ℕ} (ho : Odd Q) (hs : Squarefree Q) :
    (∑ q ∈ Q.divisors, tailMoment q 2) ≤ 1.055153753766 := by
  apply quartic_sharp
  intro q hq
  have hd := (Nat.mem_divisors.mp hq).1
  refine ⟨?_,hs.squarefree_of_dvd hd⟩
  rw [←Nat.not_even_iff_odd,even_iff_two_dvd] at ho ⊢
  exact fun h => ho (h.trans hd)

lemma single_bound {l Y : ℕ} (hy : 2 ≤ Y) {d : ℕ × ℕ} (hd : d ∈ pairs l)
    (hu : singular (diff d) ≤ 1.0001 * (2 * (∏' p : ℕ, twin p) * small l (diff d))) :
    singular (diff d) ≤
      1.0001*(Sq (2*modulus Y) (diff d) + 2*rem Y l (diff d)) := by
  obtain ⟨he,hp⟩ := diff_ok hd
  have h₁ := mul_le_mul_of_nonneg_left (small_le Y l (diff d))
    (show 0 ≤ 2*C2 from mul_nonneg (by norm_num) C2_pos.le)
  have h₂ := mul_le_mul_of_nonneg_right C2_le_one (rem_nonneg Y l (diff d))
  change singular (diff d) ≤ 1.0001 * (2*C2 * small l (diff d)) at hu
  linarith only [hu,h₁,h₂,small_wheel hy he hp]

theorem singular_average (hw : WheelBound) :
    ∀ᶠ l : ℕ in atTop, (∑ d ∈ pairs l, singular (diff d)) ≤
      2.1106*((shifts l).card:ℝ)^2 := by
  obtain ⟨Y,hY,hr⟩ := rem_small (show 0 < (0.00001:ℝ) by norm_num)
  have hy : 2 ≤ Y := by omega
  obtain ⟨ho,hs⟩ := modulus_good hy
  have h0 := wheel_finite ho hs
  filter_upwards [hr,large_le,hw ho hs (show 0 < (0.00001:ℝ) by norm_num)] with l h₁ h₂ h₃
  have h := sum_le_sum (s:=pairs l) fun d hd => single_bound hy hd (h₂ d hd)
  rw [←mul_sum,sum_add_distrib,←mul_sum] at h
  have hn := sq_nonneg ((shifts l).card:ℝ)
  linarith only [h,h₁,h₃,hn,mul_le_mul_of_nonneg_right h0 hn]

end
end Linnik2.Short
