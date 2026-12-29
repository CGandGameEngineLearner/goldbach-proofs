import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! The small-neighbourhood argument in liuxiv:2612.0205v1, p. 9, Theorem 3.1.
Repeated squaring replaces the eigenvalue argument and works in real normed algebras. -/

namespace Liuxiv.ProfiniteLinearImage

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Squaring expands the distance from one inside the half-unit ball. -/
theorem norm_sq_sub_one (x : A) (hx : ‖x - 1‖ < 1 / 2) :
    3 / 2 * ‖x - 1‖ ≤ ‖x ^ 2 - 1‖ := by
  have e : (2 : ℝ) • (x - 1) = (x ^ 2 - 1) - (x - 1) * (x - 1) := by
    rw [two_smul]
    noncomm_ring
  have h := norm_sub_le (x ^ 2 - 1) ((x - 1) * (x - 1))
  rw [← e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  nlinarith [norm_mul_le (x - 1) (x - 1), norm_nonneg (x - 1)]

/-- No nontrivial cyclic submonoid lies inside this ball. -/
theorem eq_one_of_powers (x : A) (h : ∀ n : ℕ, ‖x ^ n - 1‖ < 1 / 2) : x = 1 := by
  by_contra hx
  have hp : 0 < ‖x - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 / 2) / ‖x - 1‖)
    (by norm_num : (1 : ℝ) < 3 / 2)
  have grow (m : ℕ) : (3 / 2 : ℝ) ^ m * ‖x - 1‖ ≤ ‖x ^ (2 ^ m : ℕ) - 1‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, pow_succ 2, pow_mul]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (norm_sq_sub_one _ (h _))
  exact (not_lt_of_ge ((grow n).trans (h _).le)) ((div_lt_iff₀ hp).mp hn)

variable {Γ H : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [ZeroDimensionalSpace Γ] [Group H]
  (ι : H →* A) (hι : Function.Injective ι) (ρ : Γ →* H)
  (hc : Continuous fun g => ι (ρ g))

include hι hc in
theorem exists_openNormal_le_ker :
    ∃ N : OpenNormalSubgroup Γ, N.toOpenSubgroup.toSubgroup ≤ ρ.ker := by
  let U := {g : Γ | ‖ι (ρ g) - 1‖ < 1 / 2}
  have ho : IsOpen U := isOpen_lt (hc.sub continuous_const).norm continuous_const
  have he : (1 : Γ) ∈ U := by simp [U]
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho he
  refine ⟨N, ?_⟩
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply hι
  rw [map_one]
  apply eq_one_of_powers
  intro n
  rw [← map_pow, ← map_pow]
  exact hN (N.toOpenSubgroup.toSubgroup.pow_mem hg n)

include hι hc in
theorem isOpen_ker : IsOpen (ρ.ker : Set Γ) := by
  obtain ⟨N, hN⟩ := exists_openNormal_le_ker ι hι ρ hc
  exact Subgroup.isOpen_mono hN N.toOpenSubgroup.isOpen

include hι hc in
theorem finite_range : (Set.range ρ).Finite := by
  let := ρ.ker.quotient_finite_of_isOpen (isOpen_ker ι hι ρ hc)
  exact Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange ρ).surjective

include hι in
theorem finite_ramification {V W : Type*} [Group W] (I : V → Subgroup Γ)
    (hI : ∀ N : OpenNormalSubgroup Γ, {v | ¬ I v ≤ N.toOpenSubgroup.toSubgroup}.Finite)
    (j : Γ →* W) (r : W →* H) (h : Continuous fun g => ι (r (j g))) :
    {v | ∃ g ∈ I v, r (j g) ≠ 1}.Finite := by
  obtain ⟨N, hN⟩ := exists_openNormal_le_ker ι hι (r.comp j) h
  apply (hI N).subset
  rintro v ⟨g, hg, hne⟩ hv
  exact hne (hN (hv hg))

/-- Apply the operator norm to a representation by invertible complex linear operators. -/
theorem finite_complex_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : Γ →* (E →L[ℂ] E)ˣ) (h : Continuous fun g => (σ g).val) :
    (Set.range σ).Finite :=
  finite_range (Units.coeHom _) Units.val_injective σ h

end Liuxiv.ProfiniteLinearImage
