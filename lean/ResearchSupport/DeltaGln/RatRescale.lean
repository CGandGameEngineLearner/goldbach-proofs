import ResearchSupport.DeltaGln.DeltaCompleted
import ResearchSupport.DeltaGln.DeltaEulerDual
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Translate between a completion containing Q^s and a completion without it,
where Q is the positive square root of the finite conductor. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.Rational
open Filter Complex DeltaGamma DeltaEuler
open scoped ComplexConjugate

def unscale (Q : ℝ) (Ξ : ℂ → ℂ) (s : ℂ) : ℂ := Ξ s / (Q : ℂ)^s

private theorem absorb_linear {C δ : ℝ} (hc : 0 ≤ C) (hδ : 0 < δ) :
    ∃ A : ℝ, ∀ x : ℝ, 0 ≤ x →
      x ^ (1 + δ/2) + C*x ≤ A + x ^ (1 + δ) := by
  obtain ⟨N,hN,hn⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop (1+C))).exists
  have np : 0 < N := lt_of_lt_of_le zero_lt_one hN
  refine ⟨N^(1+δ/2) + C*N, fun x hx => ?_⟩
  rcases le_total x N with h | h
  · exact (add_le_add (Real.rpow_le_rpow hx h (show 0 ≤ 1 + δ/2 by positivity))
      (mul_le_mul_of_nonneg_left h hc)).trans (le_add_of_nonneg_right (by positivity))
  have xp := np.trans_le h
  have h1 : 1+C ≤ x ^ (δ/2) := hn.trans (Real.rpow_le_rpow np.le h (half_pos hδ).le)
  have h2 := Real.self_le_rpow_of_one_le (hN.trans h) (show 1 ≤ 1 + δ/2 by linarith)
  calc
    _ ≤ x^(1+δ/2) + C*x^(1+δ/2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hc)
    _ = (1+C)*x^(1+δ/2) := by ring
    _ ≤ x^(δ/2)*x^(1+δ/2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = x^(1+δ) := by rw [← Real.rpow_add xp, show δ/2 + (1+δ/2) = 1+δ by ring]
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem order_unscale {Q : ℝ} (hq : 0 < Q) {Ξ : ℂ → ℂ} (ho : OrderOne Ξ) :
    OrderOne (unscale Q Ξ) := by
  intro δ hδ
  obtain ⟨K,hK⟩ := ho (δ/2) (half_pos hδ)
  have hK0 : 0 ≤ K := by
    have v := (norm_nonneg _).trans (hK 0)
    simpa [Real.zero_rpow (by linarith : 1+δ/2 ≠ 0)] using v
  obtain ⟨A,hA⟩ := absorb_linear (abs_nonneg (Real.log Q)) hδ
  refine ⟨K * Real.exp A, fun z => ?_⟩
  have t : -(Real.log Q * z.re) ≤ |Real.log Q| * ‖z‖ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_re_le_norm z) (abs_nonneg _)
  rw [unscale, norm_div, norm_cpow_eq_rpow_re_of_pos hq, Real.rpow_def_of_pos hq]
  refine (div_le_div_of_nonneg_right (hK z) (Real.exp_pos _).le).trans ?_
  rw [mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hK0
  apply Real.exp_le_exp.mpr
  exact (show ‖z‖^(1+δ/2) - Real.log Q*z.re ≤ ‖z‖^(1+δ/2) + |Real.log Q| * ‖z‖ from
    by rw [sub_eq_add_neg]; exact add_le_add le_rfl t).trans (hA _ (norm_nonneg _))

theorem holo_unscale {Q : ℝ} (hq : 0 < Q) {Ξ : ℂ → ℂ} (h : Differentiable ℂ Ξ) :
    Differentiable ℂ (unscale Q Ξ) := by
  have hq' := ofReal_ne_zero.mpr hq.ne'
  intro s
  exact (h s).div (differentiableAt_id.const_cpow (Or.inl hq'))
    (cpow_ne_zero_iff.mpr (.inl hq'))

theorem reflected_unscale {C : ℝ} (hc : 0 < C) {Ξ : ℂ → ℂ} {η : ℂ}
    (he : ∀ z, Ξ z = η * conj (Ξ (1 - conj z))) (z : ℂ) :
    unscale (Real.sqrt C) Ξ z =
      η * ((C : ℂ)^(1/2-z)) * conj (unscale (Real.sqrt C) Ξ (conj (1-z))) := by
  have hq := Real.sqrt_pos.2 hc
  have hq' := ofReal_ne_zero.mpr hq.ne'
  have hπ : (Real.sqrt C : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hq.le]
    exact Real.pi_ne_zero.symm
  have hconj : conj (unscale (Real.sqrt C) Ξ (conj (1-z))) =
      conj (Ξ (1-conj z)) / (Real.sqrt C : ℂ)^(1-z) := by
    rw [unscale, map_div₀, ← Complex.conj_cpow _ _ hπ, conj_ofReal, map_sub, map_one]
  have hpow : (C : ℂ)^(1/2-z) =
      (Real.sqrt C : ℂ)^(1-z) / (Real.sqrt C : ℂ)^z := by
    rw [← cpow_sub _ _ hq', Real.sqrt_eq_rpow, ← cpow_mul_ofReal_nonneg hc.le]
    congr 1
    push_cast
    ring
  have hn : (Real.sqrt C : ℂ)^(1-z) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hq')
  rw [hconj, hpow, unscale, he z, ← mul_div_assoc η _ _, div_mul_div_comm,
    mul_right_comm η ((Real.sqrt C : ℂ)^(1-z)), mul_div_mul_right _ _ hn]

theorem dual_mixed {θ : ℕ → ℝ} {m d j : ℕ} {ψ : DirichletCharacter ℂ d} {Ξ : ℂ → ℂ}
    (h : EulerOn θ m ψ (fun z => Ξ z * mixedArch m j z)) :
    EulerOn θ m ψ⁻¹ (fun s => conj (Ξ (conj s)) * mixedArch m j s) := by
  intro s hs
  have v := h.dual s hs
  have hc : conj (mixedArch m j (conj s)) = mixedArch m j s := by
    simp only [← arch_shifts, arch, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_inv₀, ← Gammaℝ_conj, map_add, conj_conj, conj_ofReal]
  change HasProd (factor θ m ψ⁻¹ s) (conj (Ξ (conj s) * mixedArch m j (conj s))) at v
  rw [map_mul, hc] at v
  exact v

end GoldbachGL.Rational
