import New.Derivatives.Vacuum.MarkedJetIntegrality

/-! # The primitive discriminant in the log Hessian of a marked theta frame

The Rosati comparison bounds each difference of two embedding values times a
Hessian entry. Subtracting their columns in the integral embedding matrix and
multiplying that column by the Hessian proves the half-discriminant bound.
Two tangent factors then clear the Hessian with the prescribed integer.
-/

noncomputable section

namespace New

open NumberField Matrix

/-- An adjoint difference bound on the integers of the primitive field implies
that its discriminant times the square of the entry is integral at the reading. -/
theorem norm_discr_mul_sq_le_one_of_adjoint {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {σ ρ : F →+* ℂ} (hne : σ ≠ ρ)
    (H : ℂ_[p]) (hadj : ∀ b : 𝓞 F, ‖H * ιₚ (σ (b : F) - ρ (b : F))‖ ≤ 1) :
    ‖(NumberField.discr F : ℂ_[p]) * H ^ 2‖ ≤ 1 := by
  classical
  let b := NumberField.integralBasis F
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [AlgHom.card ℚ F ℂ, Module.finrank_eq_card_basis b])
  let B := Algebra.embeddingsMatrixReindex ℚ ℂ b e
  let M := B.map ιₚ
  let j := e.symm σ.toRatAlgHom
  let l := e.symm ρ.toRatAlgHom
  have hjl : j ≠ l := by
    intro h
    exact hne (congrArg AlgHom.toRingHom (e.symm.injective h))
  let col := fun i ↦ M i j - M i l
  let N := M.updateCol j (H • col)
  have hN (i v) : ‖N i v‖ ≤ 1 := by
    by_cases hv : v = j
    · subst v
      simpa [N, col, M, B, b, j, l, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
        ← map_sub] using hadj (RingOfIntegers.basis F i)
    · rw [show N i v = M i v from Matrix.updateCol_ne hv]
      simpa [M, B, b, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
        NumberField.integralBasis_apply] using
        norm_ringOfIntegers_le (ιₚ.comp (e v).toRingHom) (RingOfIntegers.basis F i)
  let N₀ : Matrix _ _ (valRingCp p) := fun i v ↦ ⟨N i v, hN i v⟩
  have hdet₀ : (valRingCp p).subtype.mapMatrix N₀ = N := rfl
  have hdet : ‖N.det‖ ≤ 1 := by
    rw [← hdet₀, ← RingHom.map_det]
    exact N₀.det.property
  have hcol : (M.updateCol j col).det = M.det := by
    simpa [col, sub_eq_add_neg] using M.det_updateCol_add_smul_self hjl (-1)
  have hsq : M.det ^ 2 = (NumberField.discr F : ℂ_[p]) := by
    have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
    rw [← NumberField.coe_discr] at hdisc
    change (ιₚ.mapMatrix B).det ^ 2 = _
    rw [← RingHom.map_det, ← map_pow]
    simpa using congrArg ιₚ hdisc.symm
  change ‖(M.updateCol j (H • col)).det‖ ≤ 1 at hdet
  rw [Matrix.det_updateCol_smul, hcol] at hdet
  rw [← hsq, ← mul_pow, mul_comm, norm_pow]
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hdet 2

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}

/-- Four copies of the tangent clearer contain the primitive discriminant
as an integer divisor, including its higher prime powers. -/
theorem natAbs_discr_dvd_markedDiscrClearer_pow_four (P : Parameters k) :
    (NumberField.discr P.F).natAbs ∣ P.markedDiscrClearer ^ 4 := by
  let m := (NumberField.discr P.F).natAbs
  have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero P.F)
  calc m = ∏ q ∈ m.primeFactors, q ^ m.factorization q := (Nat.prod_factorization_pow_eq_self hm).symm
       _ ∣ ∏ q ∈ m.primeFactors, (q ^ ((m.factorization q + 3) / 4)) ^ 4 := by
         apply Finset.prod_dvd_prod_of_dvd
         intro q _
         rw [← pow_mul]
         apply pow_dvd_pow
         omega
       _ = P.markedDiscrClearer ^ 4 := Finset.prod_pow _ _ _

/-- The two marked embeddings and the conjugate of a mark differ on the
primitive field itself. Their signs on the intrinsic square root separate them. -/
theorem marked_ne_conjugate (P : Parameters k) (s : ℕ) (τ υ : P.Φ s) :
    (Φ τ).comp (algebraMap P.F (P.E s)) ≠
      (starRingEnd ℂ).comp ((Φ υ).comp (algebraMap P.F (P.E s))) := by
  intro heq
  have h := DFunLike.congr_fun heq P.rF
  change Φ τ (P.rE s) = star (Φ υ (P.rE s)) at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith [P.phi_rE_im_pos s τ, P.phi_rE_im_pos s υ]

/-- Each pair of distinct primitive characters admits the same integer clearer at every
finite reading. This also applies within a conjugate CM-type block. -/
theorem norm_markedDiscrClearer_sq_mul_le_one_of_adjoint (P : Parameters k)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {σ ρ : P.F →+* ℂ} (hne : σ ≠ ρ)
    (H : ℂ_[p]) (hadj : ∀ b : 𝓞 P.F, ‖H * ιₚ (σ (b : P.F) - ρ (b : P.F))‖ ≤ 1) :
    ‖(P.markedDiscrClearer : ℂ_[p]) ^ 2 * H‖ ≤ 1 := by
  have hd := norm_discr_mul_sq_le_one_of_adjoint hne H hadj
  obtain ⟨r, hr⟩ : NumberField.discr P.F ∣ ((P.markedDiscrClearer : ℤ) ^ 4) := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using P.natAbs_discr_dvd_markedDiscrClearer_pow_four
  have hr' : (P.markedDiscrClearer : ℂ_[p]) ^ 4 = (NumberField.discr P.F : ℂ_[p]) * r := by
    exact_mod_cast hr
  have heq : ((P.markedDiscrClearer : ℂ_[p]) ^ 2 * H) ^ 2 =
      ((NumberField.discr P.F : ℂ_[p]) * H ^ 2) * r := by
    rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by decide, hr']
    ring
  have hprod := (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_intCast_le_one ℂ_[p] r)).trans hd
  rw [← norm_mul, ← heq, norm_pow] at hprod
  nlinarith [norm_nonneg ((P.markedDiscrClearer : ℂ_[p]) ^ 2 * H)]

/-- The constant log Hessian in the actual marked axes becomes integral after
scaling both tangents by the primitive clearer. The sole local input is the
adjoint comparison on integral primitive endomorphisms. -/
theorem norm_markedDiscrClearer_sq_mul_hessian_le_one (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (τ υ : P.Φ s) (H : ℂ_[p])
    (hadj : ∀ b : 𝓞 P.F,
      ‖H * ιₚ (Φ τ (algebraMap P.F (P.E s) (b : P.F)) -
        star (Φ υ (algebraMap P.F (P.E s) (b : P.F))))‖ ≤ 1) :
    ‖(P.markedDiscrClearer : ℂ_[p]) ^ 2 * H‖ ≤ 1 := by
  exact P.norm_markedDiscrClearer_sq_mul_le_one_of_adjoint (P.marked_ne_conjugate s τ υ) H hadj

end Parameters

open MvPowerSeries

/-- Construct the differential factorization on the scaled chart from the centered
cubical Hessian and the primitive Rosati comparisons. The factors `u` allow
integral adjoints of the translating level on the individual marked directions.
Different coordinate blocks of an external product may have zero mixed Hessian. -/
def IntegralFrameFactorization.ofCenteredHessian
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {X : Type}
    (S : Subring (MvPowerSeries X ℂ_[p]))
    (hconst : ∀ c : ℂ_[p], ‖c‖ ≤ 1 → C c ∈ S)
    (heval : ∀ H ∈ S, ‖constantCoeff H‖ ≤ 1)
    (hderiv : ∀ H ∈ S, ∀ i, pderiv i H ∈ S)
    (frame factor : MvPowerSeries X ℂ_[p]) (L : X → MvPowerSeries X ℂ_[p])
    (hfactor : factor ∈ S) (hframe : ‖constantCoeff frame‖ ≤ 1)
    (hlin : ∀ i, ‖constantCoeff (L i)‖ ≤ 1) (hdframe : ∀ i, pderiv i frame = frame * L i)
    (u : X → ℂ_[p]) (hu : ∀ i, ‖u i‖ ≤ 1) (H : X → X → ℂ_[p])
    (hcenter : ∀ i j, pderiv j (L i) -
      C (u i * u j * ((P.markedDiscrClearer : ℂ_[p]) ^ 2 * H i j)) ∈ S)
    (hadj : ∀ i j, H i j ≠ 0 → ∃ σ ρ : P.F →+* ℂ, σ ≠ ρ ∧
      ∀ b : 𝓞 P.F, ‖H i j * ιₚ (σ (b : P.F) - ρ (b : P.F))‖ ≤ 1) :
    IntegralFrameFactorization (frame * factor) where
  smooth := S
  eval_integral := heval
  deriv_mem := hderiv
  frame := frame
  factor := factor
  logGradient := L
  factor_mem := hfactor
  eq_mul := rfl
  frame_integral := hframe
  gradient_integral := hlin
  frame_deriv := hdframe
  hessian_mem i j := by
    have hint : ‖(P.markedDiscrClearer : ℂ_[p]) ^ 2 * H i j‖ ≤ 1 := by
      by_cases hz : H i j = 0
      · simp [hz]
      obtain ⟨σ, ρ, hne, hb⟩ := hadj i j hz
      exact P.norm_markedDiscrClearer_sq_mul_le_one_of_adjoint hne _ hb
    have hscalar : ‖u i * u j * ((P.markedDiscrClearer : ℂ_[p]) ^ 2 * H i j)‖ ≤ 1 := by
      rw [norm_mul]
      apply (mul_le_of_le_one_right (norm_nonneg _) hint).trans
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hu j)).trans (hu i)
    simpa only [sub_add_cancel] using S.add_mem (hcenter i j) (hconst _ hscalar)

end New
