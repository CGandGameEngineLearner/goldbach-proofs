module

public import EHP.MovedIntervalArea
public import EHP.SmallDegreeChordCoefficients

@[expose] public section
noncomputable section
open Complex Polynomial Filter Metric Set Finset
open scoped Topology BigOperators

namespace EHP
open Certificates.ExteriorTrace

private theorem scaled_remainder_bound (n N : ℕ) (K a : ℝ) (ha : 0<a)
    (R : (ℕ → ℂ) → ℂ) (G : ℕ → ℂ)
    (hh : R G=(a:ℂ)^n*R (fun j => G j/(a:ℂ)^j))
    (hb : ∀ U : ℕ → ℂ, ∑ j∈range N, (j+1:ℝ)*‖U (j+2)‖^2≤1 → ‖R U‖≤K)
    (he : ∑ j∈range N, (j+1:ℝ)*(‖G (j+2)‖/a^(j+2))^2≤1) :
    ‖R G‖≤K*a^n := by
  have he' := hb (fun j => G j/(a:ℂ)^j) (by
    simpa only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using he)
  rw [hh,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_comm K]
  exact mul_le_mul_of_nonneg_left he' (pow_nonneg ha.le _)

private theorem first_moment_im_le (n : ℕ) (hn : 2≤n) (R : (ℕ → ℂ) → ℂ)
    (htrace : LaurentFirstMoment n R) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hc : IsCentered p) (τ T : ℝ) (hi : ∀ ζ, IsCriticalPoint p ζ → (p.eval ζ).im≤τ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t)
    (hR : ‖R (fun j => PowerSeries.coeff j (analyticTaylorSeries g))‖≤T) :
    (iteratedDeriv n H 0/(n.factorial:ℂ)).im≤(1/(2*n):ℝ)*((n:ℝ)-1)*τ+T := by
  obtain ⟨ζ,hζ,hc₀⟩ := htrace p hp hd hc g H hg0 hga hg hH0 hHa hH
  have hs : ∑ i, (p.eval (ζ i)).im ≤ ∑ _i : Fin (n-1), τ := sum_le_sum fun i _ => hi _ (hζ i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega : 1≤n),
    Nat.cast_one] at hs
  have he := (Complex.im_le_norm _).trans hR
  rw [hc₀,add_im,smul_im,Complex.im_sum]
  change 1/(2*n:ℝ)*(∑ i, (p.eval (ζ i)).im) + _ ≤ _
  rw [mul_assoc (1/(2*n:ℝ))]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) he

/-- The imaginary part of the first critical-value moment is of order τ.
Only the nonlinear remainder pays the exterior area bound on the moved interval. -/
theorem moved_interval_first_moment_im_le (n : ℕ) (K : ℝ)
    (hnK : (n=5 ∧ K=9/50) ∨ (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (τ : ℝ) (ht : 0≤τ) (ht₁ : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧
      p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    max 0 (iteratedDeriv n H 0/(n.factorial:ℂ)).im ≤
      (1/(2*n):ℝ)*((n:ℝ)-1)*τ+K*(3/5) := by
  have hn : 2≤n := by rcases hnK with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have hK : 0≤K := by rcases hnK with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  apply max_le (by have hn' : (2:ℝ)≤n := by exact_mod_cast hn
                   have : 0≤(n:ℝ)-1 := by linarith
                   positivity)
  have hi (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : (p.eval ζ).im≤τ := by
    obtain ⟨r,hr,he⟩ := hcv ζ hζ
    rw [he]
    exact mobius_imaginary_real_im_le τ r ht hr
  let a := (3/5:ℝ)^((p.natDegree:ℝ)⁻¹)
  have ha : 0<a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₀ : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have han : a^n=3/5 := by rw [←hd]; exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  let G := fun j => PowerSeries.coeff j (analyticTaylorSeries g)
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hg' : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds h0) (fun t ht => hg t ht)
  have harea := moved_interval_exterior_area p hp (by omega) hc τ ht ht₁ hcv g hg0 (hga 0 h0) hg'
  rcases hnK with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply first_moment_im_le 5 (by decide) _ quintic_laurent_first_moment p hp hd hc τ _ hi
      g H hg0 hga hg hH0 hHa hH
    rw [←han]
    apply scaled_remainder_bound 5 2 (9/50) a ha _ G _ _ (harea 2 (by omega))
    · dsimp only [laurentRemainder5]
      field_simp
    · intro U hU
      apply (quintic_laurent_remainder_bound U hU).trans
      have hs : (7/5:ℝ) ≤ Real.sqrt 2 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg 2]
      apply (div_le_iff₀ (by positivity : 0<4*Real.sqrt 2)).mpr
      linarith only [hs]
  · apply first_moment_im_le 6 (by decide) _ sextic_laurent_first_moment p hp hd hc τ _ hi
      g H hg0 hga hg hH0 hHa hH
    rw [←han]
    apply scaled_remainder_bound 6 3 _ a ha _ G _ sextic_laurent_remainder_bound (harea 3 (by omega))
    dsimp only [laurentRemainder6]
    field_simp
  · apply first_moment_im_le 7 (by decide) _ septic_laurent_first_moment p hp hd hc τ _ hi
      g H hg0 hga hg hH0 hHa hH
    rw [←han]
    apply scaled_remainder_bound 7 4 _ a ha _ G _ septic_laurent_remainder_bound (harea 4 (by omega))
    dsimp only [laurentRemainder7]
    field_simp

theorem moved_interval_nth_coefficient_im_le (n : ℕ) (K : ℝ)
    (hnK : (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (τ : ℝ) (ht : 0≤τ) (ht₁ : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧
      p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    max 0 (iteratedDeriv n H 0/(n.factorial:ℂ)).im ≤
      (1/(2*n):ℝ)*((n:ℝ)-1)*τ+K*(3/5) :=
  moved_interval_first_moment_im_le n K (Or.inr hnK) p hp hd hc τ ht ht₁ hcv
    g H hg0 hga hg hH0 hHa hH

end EHP
