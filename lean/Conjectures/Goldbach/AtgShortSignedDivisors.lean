import Conjectures.Goldbach.AtgShortSignedDivisors.Tuples
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B : ℕ}

theorem numeric {M a b c d P v t : ℝ} (hM : 0 ≤ M)
    (ha : 0 < a) (hb : a ≤ b) (hc : 100000 ≤ c) (hd : 0 ≤ d)
    (hP : 1 ≤ P) (hd' : d ≤ 45/32*P) (hv : v*a ≤ 1/5*(M/3))
    (ht : t ≤ d*v+4*(M/b/c)) :
    t/a ≤ 3/10 * (M/(3*a^2)*P) := by
  have hb' := ha.trans_le hb
  have hc' : 0 < c := by linarith
  have h1 : M/b/c*a ≤ M/c := by
    have hh := mul_le_mul_of_nonneg_left hb hM
    field_simp
    <;> linarith only [hh,hb]
  have h2 : M/c ≤ M/100000 := div_le_div_of_nonneg_left hM (by norm_num) hc
  have h3 := mul_le_mul_of_nonneg_left hv hd
  have h4 := mul_le_mul_of_nonneg_right ht ha.le
  have h5 := mul_le_mul_of_nonneg_right hd' hM
  have h6 := mul_le_mul_of_nonneg_right hP hM
  have he : t*a ≤ 3/10 * (M/3*P) := by
    linarith only [h1,h2,h3,h4,h5,h6,hM]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
  convert he using 1 <;> field_simp

theorem finished : ∀ᶠ n : ℕ in atTop, Even n →
    (∑ x ∈ R n, v n x * lam (n-x) / l n) ≤ 3/10 * U n := by
  obtain ⟨B,hl⟩ := level_ev
  filter_upwards [hl,sparse_ev B,ready_ev (B+100),approx_ev,tail_ev,theta_eventually,bands_ev]
    with n h1 h h2 ha ht h3 h4 hn
  have h5 := signed_mass h.toSize h.den h3 h4
  have h6 := evaluation h h2 ha ht h1 hn
  obtain ⟨h7,h8⟩ := sigma_bounds h.toSize hn
  rw [← sum_div]
  exact numeric h.nr.le (by linarith only [h.lp] : 0 < l n) (l_le h.pos le_rfl)
    h.more h7 (local_one n) h8 h5 h6

end ShortSigned

open ShortSigned Filter in
theorem Conjectures.Goldbach.AtgShortSignedDivisors : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let v (n x : ℕ) := ∑ d ∈ x.divisors.filter (· ≤ cut n),
    (ArithmeticFunction.moebius d : ℝ) * (l (x/d) - ∑ e ∈ (x/d).divisors.filter (· ≤ cut n), ArithmeticFunction.vonMangoldt e)
  let I₁ (n : ℕ) := ∑ x ∈ R n, v n x * lam (n-x) / l n
  exact Ev fun n => I₁ n ≤ 3/10 * U n) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp ShortSigned.finished
  refine ⟨max 40003 N,le_max_left _ _,?_⟩
  intro n hn he
  exact hN n ((le_max_right _ _).trans hn) he
end
