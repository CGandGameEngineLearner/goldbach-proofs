import Conjectures.Bsd.ClosureHwCelltestsRadial.Part2

-- Adapted from OpenAI math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Accepted Window Part2 blob d63d3ddeafb6b3f5dcd38059274db0fd7f7911e2, L1590 and L2080-L2123.
-- SPDX-License-Identifier: Apache-2.0
-- [NEED-PC1] Direct continuous-kernel receiver from the actual wide tests.
-- Uses the accepted scalar and law estimates, with the kernel fixed to K.
-- The two wide inequalities below remain genuine inputs.
noncomputable section

namespace DotTwoBSDPrivate.LargeKernel

open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.SeedTests.Window.Lap
open Filter MeasureTheory Real
open scoped Topology Classical

def LargeBoundsK (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∃ c' ≥ c, ∃ k : ℕ, 11 ≤ k ∧
    ∀ᶠ X in atTop, ∃ z : ℝ, |z| ≤ X^11 ∧
      SepBound (X^(k+3)) (X^10) (testProf S X z (K S θ)) ∧
      SepBound (X^(k+3)) (X^k) (rankProf S X z c' (K S θ))

theorem short_score_K {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (hp : polyBound (K S θ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {U : ℝ}, X^13 ≤ U →
      (X^12)⁻¹ * lap (K S θ) (X^12)⁻¹ ≤
        score (X^12) U 0 (K S θ) + 4*ε := by
  obtain ⟨C,n,hC,hb⟩ := hp
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    cut_approx 11 n (A := 0) (B := C) le_rfl hC.le he] with X hX ha
  intro U hU
  have ht : 0 < X^12 := by positivity
  rw [← int_expo ht]
  apply sub_le_iff_le_add'.mp
  apply (le_abs_self _).trans
  rw [abs_sub_comm]
  refine (ha (continuous_K S θ) (continuous_K S θ) ?_ ?_).2
  · intro d hd
    unfold cut
    split
    · rw [sub_self, abs_zero]
      positivity
    · simp only [neg_zero, zero_sub, abs_neg, zero_add]
      exact (hb d hd).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hX))
  · rintro d ⟨hd,hd'⟩
    rw [cut, ite_eq_left (And.intro hd (hd'.trans hU)), sub_self, abs_zero]
    exact he.le

private lemma combine_K {s t ε P Q R W I J : ℝ}
    (hs : 0 < s) (ht : 4*s ≤ t) (he : 0 < ε)
    (h : P + Q + 2 * (s/(s+t)*R + t/(s+t)*W) ≤ 0)
    (hp : 0 + 1*I ≤ P + 6*ε)
    (hq : 0 + 1*J ≤ Q + 6*ε)
    (hr : 0 + -1*I ≤ R + 6*ε)
    (hw : 0 + -1*J ≤ W + 6*ε) :
    I ≤ J + 48*ε := by
  have hp' : 0 < t := by linarith
  have hd : 0 < t-s := by linarith
  field_simp at h
  apply le_of_mul_le_mul_left _ hd
  linarith only [h,
    mul_le_mul_of_nonneg_left (add_le_add hp hq) (add_nonneg hs.le hp'.le),
    mul_le_mul_of_nonneg_left hr hs.le, mul_le_mul_of_nonneg_left hw hp'.le,
    mul_le_mul_of_nonneg_right (show 3*s ≤ t by linarith) he.le]

private lemma scaled_K {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℕ}
    (hf : KernelFacts S) (hp : polyBound (K S θ)) (hb : LargeBoundsK S θ r)
    {c ε : ℝ} (hc : c < r) (he : 0 < ε) :
    ∀ᶠ X in atTop, (X^12)⁻¹ * lap (K S θ) (X^12)⁻¹ ≤ -(width^2)*c + 58*ε := by
  obtain ⟨c',hc',k,hk,h⟩ := hb c hc
  filter_upwards [h, Thin.lift_law (k+3), short_score_K hp he,
    scalar_score hf 11 0 he, scalar_score hf (k+1) 0 he,
    scalar_score hf (k+1) (width^2*c') he, eventually_ge_atTop 4]
    with X h lift short testS testT rankT hX
  obtain ⟨z,hz,htest,hrank⟩ := h
  have hx : 0 < X := by linarith only [hX]
  have hx1 : 1 ≤ X := by linarith only [hX]
  let s := X^12
  let t := X^(k+1+1)
  let U := X^(k+3)
  let J := K S θ
  have hJ : Continuous J := continuous_K S θ
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  have hu : X^13 ≤ U := pow_le_pow_right₀ hx1 (by omega)
  have hpow : X^11 ≤ X^(k+1) := pow_le_pow_right₀ hx1 (by omega)
  have hst : 4*s ≤ t := calc
    _ ≤ X*s := by gcongr
    _ = X^13 := by unfold s; ring
    _ ≤ t := pow_le_pow_right₀ hx1 (by omega)
  have hD (n : ℕ) : |X * X^n| ≤ X^(n+1) := by
    rw [abs_of_pos (by positivity), ← pow_succ']
  specialize testS hu (hD 10) hz hJ
  specialize testT (U := U) le_rfl ((hD 10).trans hpow) (hz.trans hpow) hJ
  specialize rankT (U := U) le_rfl (hD k) (hz.trans hpow) hJ 1
  have cont c i := cont_profile S hJ X z c i
  have hs' : score s U 0 J ≤ score t U 0 J + 48*ε :=
    combine_K hs hst he
      (law_test (cont 0 1) (cont 0 (-1)) (lift _ (by positivity) _ htest) hs ht)
      (testS 1) (testT 1) (testS (-1)) (testT (-1))
  have ht' := law_rank (cont (width^2*c') 1) (lift _ (by positivity) _ hrank) ht
  linarith only [hs',ht',rankT,short hu,
    mul_le_mul_of_nonneg_left hc' (sq_nonneg width)]

theorem radial_of_large_K {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℕ}
    (hf : KernelFacts S) (hp : polyBound (K S θ)) (hb : LargeBoundsK S θ r) :
    RadialScores S θ r := by
  refine ⟨hp, fun c hc => ?_⟩
  obtain ⟨c',hcc,hc'⟩ := exists_between hc
  have he : 0 < width^2*(c'-c)/58 :=
    div_pos (mul_pos (pow_pos width_pos _) (sub_pos.mpr hcc)) (by norm_num)
  have hl : Tendsto (fun σ : ℝ => σ⁻¹ ^ ((12:ℕ):ℝ)⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_inv_nhdsGT_zero
  filter_upwards [hl.eventually (scaled_K hf hp hb hc' he), self_mem_nhdsWithin] with σ h hσ
  rw [rpow_inv_natCast_pow (inv_nonneg.mpr (Set.mem_Ioi.mp hσ).le) (by decide), inv_inv] at h
  exact h.trans (by apply le_of_eq; ring)

end DotTwoBSDPrivate.LargeKernel
