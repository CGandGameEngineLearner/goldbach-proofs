module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Set

namespace EHP

/-- Contribution from the first Taylor coefficient of the Möbius factor for
the endpoints of a diameter chord, including the constant coefficient. -/
def chordMeanFactor (n : ℕ) (δ : ℝ) : ℝ := 1+((n:ℝ)⁻¹)^2*(1-δ^2)

theorem one_le_chordMeanFactor (n : ℕ) {δ : ℝ} (hδ : 0≤δ) (h₁ : δ≤1) :
    1 ≤ chordMeanFactor n δ := by
  have h := pow_le_pow_left₀ hδ h₁ 2
  dsimp only [chordMeanFactor]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by linarith only [h]))

/-- Expressing the half-diameter as t^n turns the estimate into the
polynomial (1+n⁻²)t - n⁻² t^(2n+1). -/
theorem chord_mean_contribution_mono (n : ℕ) (hn : 2≤n) :
    MonotoneOn (fun δ : ℝ => δ^(n:ℝ)⁻¹*chordMeanFactor n δ) (Icc 0 1) := by
  intro δ hδ ε hε hle
  let a := δ^(n:ℝ)⁻¹
  let b := ε^(n:ℝ)⁻¹
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hN : 0<(n:ℝ) := by linarith only [hnR]
  have ha : 0≤a := Real.rpow_nonneg hδ.1 _
  have hab : a≤b := Real.rpow_le_rpow hδ.1 hle (inv_nonneg.mpr hN.le)
  have hb : b≤1 := Real.rpow_le_one hε.1 hε.2 (inv_nonneg.mpr hN.le)
  have han : a^n=δ := Real.rpow_inv_natCast_pow hδ.1 (by omega)
  have hbn : b^n=ε := Real.rpow_inv_natCast_pow hε.1 (by omega)
  let k := 2*n+1
  have hpow : b^k-a^k≤(b-a)*(k:ℝ) := by
    have h := abs_pow_sub_pow_le b a k
    rw [abs_of_nonneg ha,abs_of_nonneg (ha.trans hab),max_eq_left hab,
      abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab k))] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (ha.trans hab) hb))
  have hscalar : (b-a)*(2*(n:ℝ)+1) ≤ ((n:ℝ)^2+1)*(b-a) := by
    have h₂ := mul_nonneg hN.le (sub_nonneg.mpr hnR)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) h₂]
  have hdiff : b^k-a^k ≤ ((n:ℝ)^2+1)*(b-a) := hpow.trans (by simpa [k] using hscalar)
  have hrewrite (t : ℝ) : t^k=t*(t^n)^2 := by
    dsimp [k]; rw [pow_succ, Nat.mul_comm 2 n, pow_mul]; ring
  rw [hrewrite a,hrewrite b,han,hbn] at hdiff
  change a*(1+((n:ℝ)⁻¹)^2*(1-δ^2)) ≤ b*(1+((n:ℝ)⁻¹)^2*(1-ε^2))
  field_simp [hN.ne']
  nlinarith only [hdiff]

end EHP
