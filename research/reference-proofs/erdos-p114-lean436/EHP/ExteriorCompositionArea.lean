module

public import EHP.ExteriorCompositionJets

@[expose] public section
noncomputable section

open Complex Polynomial Filter Metric Set Finset
open scoped Topology BigOperators

namespace EHP

/-- Apply the polynomial exterior area theorem after a monic change of
target. If the critical values of the composite fit in the disk of
radius `a^(m*n)`, this controls the inverse coefficients of the original
polynomial through order `n-1`. Here `m` and `n` are the outer and inner
degrees, respectively. -/
theorem exterior_area_of_target_composition (p Q : ℂ[X])
    (hp : p.Monic) (hQ : Q.Monic) (hn : 2 ≤ p.natDegree) (hm : 0 < Q.natDegree)
    (hc : IsCentered p) (a : ℝ) (ha : 0<a) (ha1 : a≤1)
    (hcv : ∀ ζ, IsCriticalPoint (Q.comp p) ζ →
      ‖(Q.comp p).eval ζ‖ ≤ a^(Q.natDegree*p.natDegree))
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) (hN : N+1 < p.natDegree) :
    ∑ j∈range N, (j+1:ℝ)*(‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖/a^(j+2))^2 ≤ 1 := by
  let D := Q.comp p
  let q := affineNormalizedPolynomial D (a:ℂ) 0
  have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha_norm : ‖(a:ℂ)‖=a := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hd : D.natDegree = Q.natDegree * p.natDegree := natDegree_comp
  have hD : D.Monic := hQ.comp hp (by omega)
  have hdq : q.natDegree=D.natDegree := affineNormalizedPolynomial_natDegree D _ _ ha₀
  have hq : q.Monic := affineNormalizedPolynomial_monic D hD _ _ ha₀
  have hqn : 0 < q.natDegree := hdq ▸ hd ▸ Nat.mul_pos hm (by omega)
  have hcq : IsCentered q := affineNormalizedPolynomial_centered_zero D
    (centered_target_composition p Q hp hQ hn hm hc) _ ha₀
  have hv (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : ‖q.eval ζ‖ ≤ 1 := by
    have hz := (affineNormalizedPolynomial_critical D (a:ℂ) 0 ζ ha₀).mp hζ
    rw [add_zero] at hz
    change ‖(affineNormalizedPolynomial D (a:ℂ) 0).eval ζ‖ ≤ 1
    rw [affineNormalizedPolynomial_eval, add_zero, norm_mul, norm_inv, norm_pow, ha_norm,
      ← div_eq_inv_mul, div_le_one (pow_pos ha _), hd]
    exact hcv _ hz
  obtain ⟨gq,hgq0,hgqa,hgqp⟩ := exists_exterior_multiplier_on_unitDisk q hq hqn hv
  have hgq (t : ℂ) (ht : t∈ball 0 1) := (hgqp t ht).1
  let k : ℂ → ℂ := fun t => gq ((a:ℂ)*t)
  have hk0 : k 0=1 := by simp [k,hgq0]
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have has : ‖(a:ℂ)‖≤1 := ha_norm.le.trans ha1
  have hka : AnalyticAt ℂ k 0 :=
    (hgqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hk : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial D) t (k t)=1 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    by_cases ht₀ : t=0
    · simp [ht₀,hk0,homogenizedPolynomial_eval_zero D hD]
    have he := hgq ((a:ℂ)*t) (unit_disk_mul_mem has ht)
    rw [homogenizedPolynomial_eval_nonzero _ _ _ (mul_ne_zero ha₀ ht₀),hdq] at he
    change ((a:ℂ)*t)^D.natDegree*(affineNormalizedPolynomial D (a:ℂ) 0).eval
      (gq ((a:ℂ)*t)/((a:ℂ)*t))=1 at he
    rw [affineNormalizedPolynomial_eval,add_zero,mul_pow] at he
    have e : (a:ℂ)*(gq ((a:ℂ)*t)/((a:ℂ)*t))=k t/t := by dsimp only [k]; field_simp
    rw [e] at he
    rw [homogenizedPolynomial_eval_nonzero _ _ _ ht₀]
    convert he using 1
    field_simp
  have hcoeff (j : ℕ) (hj : j<p.natDegree) :
      ‖PowerSeries.coeff j (analyticTaylorSeries g)‖/a^j =
      ‖PowerSeries.coeff j (analyticTaylorSeries gq)‖ := by
    rw [exterior_multiplier_composition_coeff p Q hp hQ (by omega) hm g k
      hg0 hk0 hga hka hg hk hj]
    have he : PowerSeries.coeff j (analyticTaylorSeries k) =
        (a:ℂ)^j*PowerSeries.coeff j (analyticTaylorSeries gq) := by
      rw [analyticTaylorSeries_coeff,analyticTaylorSeries_coeff]
      dsimp only [k]
      rw [iteratedDeriv_unit_disk_dilation gq hgqa (a:ℂ) has j]
      ring
    rw [he,norm_mul,norm_pow,ha_norm,mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')]
  calc
    _ = ∑ j∈range N, (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries gq)‖^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [hcoeff (j+2) (by omega)]
    _ ≤ 1 := polynomial_exterior_area_bound q hq hqn hcq hv gq hgq0 hgqa hgq N

end EHP
