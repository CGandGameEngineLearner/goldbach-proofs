import ResearchSupport.DeltaGln.CtrGamma
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
The only part of the gln predicate OrderLeOne needed by the strip argument is
the case δ = 1. Cf. Results/Clauses/LFunctions/GrandRiemannHypothesis/Steps.lean.
The constants in the growth hypothesis of Phragmén–Lindelöf may depend on the
degree and the archimedean parameters. None enter its boundary maximum.
-/
set_option autoImplicit false
set_option linter.style.longLine false

namespace GoldbachGL
open Filter Complex
open scoped Topology

namespace Perron
theorem quadratic_add_linear {s : ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hs : -1/2 ≤ s.re) (hs' : s.re ≤ 3/2) :
    ‖s‖ ^ 2 + C * |s.im| ≤ (16 + 2 * C) * Real.exp ((1/2) * |s.im|) := by
  have hn : ‖s‖ ≤ 2 + |s.im| := by
    apply (norm_le_abs_re_add_abs_im s).trans
    exact add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl
  have ht : 2 + |s.im| ≤ 4 * Real.exp (|s.im| / 4) := by
    linarith [Real.add_one_le_exp (|s.im| / 4)]
  have he : Real.exp (|s.im| / 4) ^ 2 = Real.exp ((1/2) * |s.im|) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h1 : ‖s‖ ^ 2 ≤ 16 * Real.exp ((1/2) * |s.im|) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hn.trans ht) 2).trans ?_
    rw [mul_pow, he]
    norm_num
  have h2 : |s.im| ≤ 2 * Real.exp ((1/2) * |s.im|) := by
    linarith [Real.add_one_le_exp ((1/2) * |s.im|)]
  linarith [mul_le_mul_of_nonneg_left h2 hC]
end Perron

theorem strip_growth {D : ℕ} {μ : Fin D → ℝ} {Ξ : ℂ → ℂ}
    (ho : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ s, ‖Ξ s‖ ≤ K * Real.exp (‖s‖ ^ (1 + δ))) :
    ∃ c : ℝ, c < Real.pi / ((3 / 2 : ℝ) - (-1/2)) ∧ ∃ B : ℝ,
      (fun s : ℂ => Ξ s * ∏ j, (Complex.Gammaℝ (s + μ j))⁻¹)
        =O[Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1/2) (3/2))]
          (fun z => Real.exp (B * Real.exp (c * |z.im|))) := by
  obtain ⟨K,hK⟩ := ho 1 one_pos
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0)
    simpa using this
  have hp : Perron.ExpStrips (fun s : ℂ => ∏ j, (Complex.Gammaℝ (s + μ j))⁻¹) :=
    Perron.ExpStrips.prod Finset.univ (fun j => Perron.expStrips_inv_GammaReal.shift (μ j))
  obtain ⟨A,C,hA,hC,h⟩ := hp (-1/2) (3/2)
  refine ⟨1/2, ?_, 16 + 2 * C, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    linarith [Real.two_le_pi]
  · apply Asymptotics.IsBigO.of_bound (K * A)
    rw [Filter.eventually_inf_principal]
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hs1 : -1/2 ≤ s.re := hs.1.le
    have hs2 : s.re ≤ 3/2 := hs.2.le
    have hh := hK s
    rw [one_add_one_eq_two, Real.rpow_two] at hh
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul hh (h s hs1 hs2) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (Perron.quadratic_add_linear hC hs1 hs2)) (by positivity)

end GoldbachGL
