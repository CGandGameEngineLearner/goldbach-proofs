import New.Colmez.MarkedPeriodCoordinates
import New.Derivatives.Vacuum.YuanZhangMarkedBridge

/-! # All marked means allowed by diagonal period data on one integral chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov
open scoped Classical
namespace ERH.Colmez

/-- Every vector with the geometric determinant sum is realized by diagonal
period data in this very chart. Thus the index and the Faltings height fix
exactly one linear relation on the means, even on an integral chart. -/
theorem exists_diagonal_period_means_iff
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [AddObj A]
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {w : ι → Γ(A.left,V)}
    {m : ℤ → Matrix ι ι (of L)} {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A.hom) (hw : IsLieChart A (genericBase L) V w m)
    (integ : ∀ i, (Pi.single i 1 : ι → L) ∈ lieLattice A w)
    {t : (L →ₐ[ℚ] ℂ) → ι → ℂ} (ht : ∀ e i, t e i ≠ 0)
    (hp : ∀ σ : L →+* ℂ, IsPeriodDatum A w σ (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))) 1)
    (v : ι → ℝ) :
    (∃ q : (L →ₐ[ℚ] ℂ) → ι → ℂ, (∀ e i, q e i ≠ 0) ∧
      (∀ σ : L →+* ℂ, IsPeriodDatum A w σ (Matrix.diagonal (q (RingHom.equivRatAlgHom L ℂ σ))) 1) ∧
      ∀ i, avgOverComplexEmbs L (fun e ↦ Real.log (‖q e i‖ ^ 2)) = v i) ↔
    ∑ i, v i = 2 * faltingsHeight A + 2 * Real.log
      ((Submodule.span (𝓞 L) (Set.range fun i : ι ↦ (Pi.single i 1 : ι → L))).toAddSubgroup.relIndex
        (lieLattice A w).toAddSubgroup : ℝ) / Module.finrank ℚ L := by
  constructor
  · rintro ⟨q, hq, hper, hv⟩
    simpa only [← hv] using sum_avgOverComplexEmbs_log_sq_norm_eq hsm hw hq hper integ
  · intro hv
    let μ i := avgOverComplexEmbs L (fun e ↦ Real.log (‖t e i‖ ^ 2))
    let δ i := (v i - μ i) / 2
    have hsum : ∑ i, δ i = 0 := by
      simp only [δ, ← Finset.sum_div, Finset.sum_sub_distrib]
      rw [hv, ← sum_avgOverComplexEmbs_log_sq_norm_eq hsm hw ht hp integ]
      simp [μ]
    let b i : ℂ := Real.exp (δ i)
    have hb : ∏ i, b i = 1 := by
      change ∏ i, ((Real.exp (δ i) : ℝ) : ℂ) = _
      exact_mod_cast (show ∏ i, Real.exp (δ i) = 1 by rw [← Real.exp_sum, hsum, Real.exp_zero])
    have hp' (e i) : b i * t e i ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (ht e i)
    refine ⟨fun e i ↦ b i * t e i, hp', fun σ ↦ diagonal_periodDatum_mul _ b hb (hp σ), fun i ↦ ?_⟩
    have scale (e) : Real.log (‖b i * t e i‖ ^ 2) = 2 * δ i + Real.log (‖t e i‖ ^ 2) := by
      have hb0 : b i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      rw [norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hb0))
        (pow_ne_zero _ (norm_ne_zero_iff.mpr (ht e i)))]
      simp [b, Real.log_pow]
    simp_rw [scale]
    change avgOverComplexEmbs L ((fun _ ↦ 2 * δ i) + (fun e ↦ Real.log (‖t e i‖ ^ 2))) = _
    rw [avgOverComplexEmbs_add, avgOverComplexEmbs_const]
    change 2 * ((v i - μ i) / 2) + μ i = _
    ring

end ERH.Colmez
