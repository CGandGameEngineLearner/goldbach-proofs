module

public import EHP.SlicePhaseAlignment
public import EHP.SliceParameterContinuity
public import EHP.RealBinomialRoots
public import EHP.RealRootCountLocal

@[expose] public section

noncomputable section

open Polynomial Set Filter
open scoped Topology

namespace EHP

theorem realSlice_derivative_binomial (p : ℂ[X]) (hp : p.Monic) (m : ℕ)
    (hmn : m < p.natDegree)
    (hgap : ∀ j, m < j → j < p.natDegree → p.coeff j = 0) (u : ℂ) :
    derivative^[m] (realSlice p u 0) =
      C ((p.natDegree.descFactorial m : ℝ) * (u ^ p.natDegree).im) * X ^ (p.natDegree - m) +
      C ((m.factorial : ℝ) * (p.coeff m * u ^ m).im) := by
  ext j
  rw [coeff_iterate_derivative, realSlice_zero_coeff]
  simp only [nsmul_eq_mul, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  by_cases hj : j = 0
  · subst j
    simp [Nat.descFactorial_self, show 0 ≠ p.natDegree - m by omega]
  by_cases ht : j = p.natDegree - m
  · subst j
    simp [Nat.sub_add_cancel hmn.le, hp.coeff_natDegree,
      show p.natDegree - m ≠ 0 by omega]
  · have hz : p.coeff (j + m) = 0 := by
      by_cases hlt : j + m < p.natDegree
      · exact hgap (j + m) (by omega) hlt
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hj, ht, hz]

/-- A nonzero lower coefficient separated from the leading term yields an
open set of source lines on which at least one intersection is missing. -/
theorem exists_open_missing_intersections_of_coefficient (p : ℂ[X]) (hp : p.Monic)
    (m : ℕ) (hm : 0 < m) (hmn : m + 2 ≤ p.natDegree) (ha : p.coeff m ≠ 0)
    (hgap : ∀ j, m < j → j < p.natDegree → p.coeff j = 0) :
    ∃ θ ∈ Ioo 0 Real.pi, ∀ᶠ t : ℝ × ℝ in 𝓝 (θ, 0),
      realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2 ≠ 0 ∧
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).roots.toFinset.card
        ≤ p.natDegree - 1 := by
  obtain ⟨θ, hθ, hphase⟩ := exists_same_sign_slice_direction p.natDegree m
    (by omega) hm (by omega) (p.coeff m) ha
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let a : ℝ := (p.natDegree.descFactorial m : ℝ) * (u ^ p.natDegree).im
  let b : ℝ := (m.factorial : ℝ) * (p.coeff m * u ^ m).im
  let S : ℝ × ℝ → ℝ[X] := fun t =>
    realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2
  let P : ℝ × ℝ → ℝ[X] := fun t => derivative^[m] (S t)
  have hfac : 0 < (p.natDegree.descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : m ≤ p.natDegree)
  have hmfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hab : 0 < a * b := by
    have H := mul_pos (mul_pos hfac hmfac) hphase
    dsimp only [a, b, u]
    nlinarith [H]
  have hane : a ≠ 0 := (mul_ne_zero_iff.mp hab.ne').1
  have hbne : b ≠ 0 := (mul_ne_zero_iff.mp hab.ne').2
  have he : P (θ, 0) = C a * X ^ (p.natDegree - m) + C b :=
    realSlice_derivative_binomial p hp m (by omega) hgap u
  have hd (t : ℝ × ℝ) : (P t).natDegree ≤ p.natDegree - m :=
    (natDegree_iterate_derivative (S t) m).trans
      (Nat.sub_le_sub_right (realSlice_natDegree_le p _ _) m)
  have htop : (P (θ, 0)).coeff (p.natDegree - m) ≠ 0 := by
    rw [he]
    simpa only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C,
      ite_true, mul_one, ite_eq_right (by omega : p.natDegree - m ≠ 0), add_zero] using! hane
  have hlocal := eventually_real_root_count_le_nhds (θ, (0 : ℝ)) P
    (p.natDegree - m) hd (fun j => (continuous_realSlice_derivative_coeff p m j).continuousAt)
    htop (by rw [he]; exact binomial_real_roots_simple a b _ (by omega) hane hbne)
  have hone : (P (θ, 0)).roots.toFinset.card ≤ 1 := by
    rw [he]
    exact binomial_real_roots_card_le_one a b _ (by omega) hab
  have hs0 : (S (θ, 0)).coeff p.natDegree ≠ 0 := by
    change (realSlice p u 0).coeff p.natDegree ≠ 0
    rw [realSlice_top_coeff p hp (Complex.exp_ne_zero _) 0]
    exact (mul_ne_zero_iff.mp hphase.ne').1
  have hnonzero : ∀ᶠ t in 𝓝 (θ, (0 : ℝ)), S t ≠ 0 := by
    have h := (continuous_realSlice_coeff p p.natDegree).continuousAt.eventually_ne hs0
    exact h.mono (fun t ht hz => ht (by change (S t).coeff p.natDegree = 0; rw [hz]; simp))
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hlocal, hnonzero] with t ht hst
  refine ⟨hst, ?_⟩
  have hr := real_root_count_le_iterated_derivative (S t) m
  change (S t).roots.toFinset.card ≤ (P t).roots.toFinset.card + m at hr
  change (S t).roots.toFinset.card ≤ p.natDegree - 1
  change (P t).roots.toFinset.card ≤ (P (θ, 0)).roots.toFinset.card at ht
  omega

end EHP
