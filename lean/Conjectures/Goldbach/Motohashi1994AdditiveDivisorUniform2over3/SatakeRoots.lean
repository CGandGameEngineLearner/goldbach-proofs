import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.CuspConditions
import Conjectures.Goldbach.BlueHeckeFiberLongDisplacements
-- SPDX-License-Identifier: Apache-2.0

/-! At level one the conductor condition holds at every finite prime.
Compare the two coefficients of the Hecke polynomial before normalizing.
The calculation by evaluations at zero and one follows the argument in
constantterm/gln, SatoTate/UpperHalfPlane. The public Delta
development supplies both the classical dictionary and the rank-two
theorem via BlueHeckeFiberLongDisplacements. -/

noncomputable section
namespace UniformDivisor.Spectral

open NumberField IsDedekindDomain Polynomial FiniteCoverTheory.Statement
open RankTwoForms.Statement GaussianFoundations.Ideles
open Automorphic.Example (pnorm_rat)
open scoped Real

lemma unit_roots (h : Claims) {a : ℕ → ℂ} {w : ℕ} {s : ℂ}
    (A : HasAdelicForm (1 : DirichletCharacter ℂ 1) a w s)
    (p : ℕ) (hp : p.Prime) :
    RootBound (a p / (√(p:ℝ):ℂ)^w) 1 := by
  obtain ⟨g, -, H⟩ := A
  let v : Place ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  have ep : v.asIdeal.absNorm = p := (pnorm_rat v).trans
    (congrArg Subtype.val (Equiv.apply_symm_apply ..))
  have nd : ¬v.asIdeal.absNorm ∣ 1 := by rw [ep]; exact hp.not_dvd_one
  obtain ⟨r,t⟩ := (h ℚ g).2.1 v (mt (H v).1.mp nd)
  refine ⟨g.α v, g.β v, ?_, ?_, r.le, t.le⟩
  all_goals
    have P := (H v).2 nd
    have sq : (p:ℂ)^(w:ℤ) = (√(p:ℝ):ℂ)^w * (√(p:ℝ):ℂ)^w := by
      rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), zpow_natCast]
      rfl
    simp only [polynomial, heckePolynomial, ep, sq, trivial_char] at P
    have n : (√(p:ℝ):ℂ)^w ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne')
    generalize (√(p:ℝ):ℂ)^w = q at P n ⊢
    have e₀ := congr(eval 0 $P)
    have e₁ := congr(eval 1 $P)
    simp [satake] at e₀ e₁
  · exact eq_div_of_mul_eq n (by linear_combination e₀ - e₁)
  · exact mul_right_cancel₀ (mul_ne_zero n n) (by linear_combination e₀)

lemma RootBound.raise {a : ℂ} {p : ℕ} (h : RootBound a 1) (hp : p.Prime)
    {θ : ℝ} (hθ : 0 ≤ θ) : RootBound a ((p:ℝ)^θ) := by
  have k := Real.one_le_rpow (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le) hθ
  obtain ⟨x,y,a,b,c,d⟩ := h
  exact ⟨x,y,a,b,c.trans k,d.trans k⟩

end UniformDivisor.Spectral
end
