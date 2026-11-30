import Lib.CM.Integrality.ThetaExponentNormalForm
import Lib.GroupScheme.Tate.ScaledLogarithm
import New.Derivatives.FormalGroup.ThetaProducts

/-! # Coefficients of a normalized character in the additive Fock coordinates -/

noncomputable section

namespace ERH.VacuumDescent.CubicalFibreModel

open New MvPowerSeries

/-- In additive coordinates just the multiplication-by-`p` identity determines
all coefficients of the character from its differential. -/
theorem coeff_of_character_dilation {Λ : Type} [Fintype Λ] {p : ℕ} [Fact p.Prime]
    {F : MvPowerSeries Λ ℂ_[p]} (one : constantCoeff F = 1)
    (law : rescale (fun _ : Λ ↦ (p : ℂ_[p])) F = F ^ p) (m : Λ →₀ ℕ) :
    coeff m F = (∏ l, coeff (Finsupp.single l 1) F ^ m l) /
      ((∏ l, (m l).factorial : ℕ) : ℂ_[p]) := by
  classical
  let g := mvLogOf F
  let a (l : Λ) := coeff (Finsupp.single l 1) g
  have lp (n : ℕ) : mvLogOf (F ^ n) = n • g := by
    induction n with
    | zero =>
      have z := mvLogOf_mul (p := p) (σ := Λ) (f := 1) (g := 1) (by simp) (by simp)
      rw [one_mul] at z
      have h : mvLogOf (1 : MvPowerSeries Λ ℂ_[p]) = 0 := by linear_combination -z
      simpa using h
    | succ n ih => rw [pow_succ, mvLogOf_mul (by simp [one]) one, ih, succ_nsmul]
  have scaled : rescale (fun _ : Λ ↦ (p : ℂ_[p])) g = p • g :=
    (New.Raynaud.mvLogOf_rescale _ one).symm.trans ((congrArg mvLogOf law).trans (lp p))
  have lin : g = linearSeries a := by
    ext d
    by_cases h : d.degree = 1
    · obtain ⟨i,rfl⟩ := Tate.ScaledLogarithm.exists_eq_single_of_degree_eq_one h
      simp [linearSeries,coeff_X,Finsupp.single_left_inj one_ne_zero,a]
    · have eq := congrArg (coeff d) scaled
      rw [coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply] at eq
      have hne : (p : ℂ_[p]) ^ d.degree ≠ p := by
        intro hh
        have e : p ^ d.degree = p := by exact_mod_cast hh
        exact h (Nat.pow_right_injective (Fact.out : p.Prime).one_lt (e.trans (pow_one p).symm))
      have hd : coeff d g = 0 := by
        change (p : ℂ_[p]) ^ d.degree * coeff d g = _ at eq
        rw [map_nsmul,nsmul_eq_mul] at eq
        by_contra hn
        exact hne (mul_right_cancel₀ hn eq)
      have diff (i : Λ) : d ≠ Finsupp.single i 1 := fun e ↦ h (by simp [e])
      simp [hd,linearSeries,coeff_X,diff]
  have ef : expSubst (linearSeries a) = F := lin ▸ expSubst_mvLogOf one
  have cf (d : Λ →₀ ℕ) :
      coeff d F = (∏ l, a l ^ d l) / ((∏ l, (d l).factorial : ℕ) : ℂ_[p]) := by
    rw [← ef, expSubst, coeff_subst_linearSeries, PowerSeries.coeff_exp]
    simp [Nat.factorial_ne_zero]
  have first (l : Λ) : coeff (Finsupp.single l 1) F = a l := by
    have fac (i : Λ) : ((Finsupp.single l 1 : Λ →₀ ℕ) i).factorial = 1 := by
      by_cases h : l = i <;> simp [h]
    have h := cf (Finsupp.single l 1)
    simp only [fac, Finset.prod_const_one, Nat.cast_one, div_one] at h
    simpa [Finsupp.single_apply] using h
  simpa only [first] using cf m

end ERH.VacuumDescent.CubicalFibreModel
