import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.ArithmeticBound

section

noncomputable section
namespace Arithmetic.modularFormCard
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

theorem coeffIdentity_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalIdentity p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalIdentity, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem aevalNeZero_5 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem RelAevalAllRelData.completionIdentity {s m κ d t : ℕ} {h o : ℝ} {z : LtImpl (lamIdentityMatrix d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : RelAevalAllRelData d (lamIdentityMatrix d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : lamIdentityMatrix d t * o ≤ h) (j : ℕ) :
    gam d (lamIdentityMatrix d t) s (lamIdentity s d t) m κ (fun x => varLocalHeight (z x)) j + h ≤
      germFilter d s (lamIdentity s d t) m κ j * intLogHeight (Algebra.norm ℤ (z (mvPolynomialIffValuation (lamIdentityMatrix d t) j))) := by
  exact ExplicitBounds.arithmeticBound_16 hd fd ho hr j

theorem linearIndependentIdentity : MaxCandidateOrderCondition := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ finiteDimensionalInProof_43 x h0 h1
  by_contra hcon
  have hL := ExplicitBounds.oneLeArithmetic F
  have hN := abcStatementNonneg x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := unfoldLe d t
  have hr' : (2 : ℝ) ≤ lamIdentityMatrix d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * AbcStatement.logarithmicRadical x +
      (lamIdentityMatrix d t * (cF d (lamIdentityMatrix d t) * logDiscr F) + J₀ * logDiscr F + Q * logDiscr F + logDiscr F) < AbcStatement.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [matrixInProof_63, logDiscr]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (lamIdentityMatrix d t) * logDiscr F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have hONonneg_2 : 0 ≤ o := by rw [ho]; positivity
  have hMulEqLeMulOfOneLeRight_2 : (J₀ : ℝ) ≤ J₀ * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hLogLeJ : (Q : ℝ) ≤ Q * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hJ0Impl : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ lamIdentityMatrix d t * o := mul_le_mul_of_nonneg_right hr' hONonneg_2
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * AbcStatement.logarithmicRadical x := by positivity
  have hδ : AbcStatement.logarithmicRadical x ≤ (1 - 1 / (t + 2)) * AbcStatement.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (lamIdentityMatrix d t) finiteDimensionalInProof_43 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have hh1Impl : 1 ≤ h := by linarith
  have hDenLeH : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, hJImpl⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have hJpImpl : 0 < J := by linarith
  obtain ⟨k1Impl, k2Impl, k3⟩ := ExplicitBounds.powLeArithmetic s (lamIdentity s d t) m κ hd hr
  have matrixIdentity_41 : (50 * d : ℝ) ≤ powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) m κ := by exact_mod_cast k2Impl
  have mvPowerSeriesConstantCoeff_5 : ∀ y, 0 ≤ varLocalHeight (z y) / J := fun y => div_nonneg (ExplicitBounds.arithmeticNonneg _) hJpImpl.le
  have normLeHouse : ∀ y, intLogHeight (Algebra.norm ℤ (z y)) ≤ d * varLocalHeight (z y) := fun y => finiteDimensionalInProof_43 ▸ ExplicitBounds.arithmeticLeFinrank (z y)
  have notBallCountable : intLogHeight (Algebra.norm ℤ (z LtImpl.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show varLocalHeight (z LtImpl.c) ≤ 2 * h by linarith [fd.factorialBound LtImpl.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [normLeHouse LtImpl.c]
  have nm : intLogHeight (Algebra.norm ℤ (z LtImpl.m)) ≤ d * h :=
    (normLeHouse LtImpl.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, hPDvdM, hkp, hσ, hkill⟩ := hO F finiteDimensionalInProof_43 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (lamIdentityMatrix d t) i)) (mvPolynomialIffValuation _) (germFilter d s (lamIdentity s d t) m κ)
    (fun y => varLocalHeight (z y) / J) (gam d (lamIdentityMatrix d t) s (lamIdentity s d t) m κ fun y => varLocalHeight (z y) / J)
    (Algebra.norm ℤ (z LtImpl.c) * Algebra.norm ℤ (z LtImpl.m)) (by linarith) (by change Q * logDiscr F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ hJpImpl.ne').ge, by
      rw [div_le_iff₀ hJpImpl]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((ExplicitBounds.arithmeticRel hr i).1.trans k1Impl), fun a => by
      have := mul_le_mul_of_nonneg_left (ExplicitBounds.arithmeticBound_9 (F := F) ((ExplicitBounds.arithmeticRel hr i).2 a)) hAevalGtElim
      rw [coeff_map, eq_intCast]
      change Q * varLocalHeight _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨k3 j hj, by
      cases j with
      | zero => have := fd.hi; simp only [mvPolynomialIffValuation]; linarith
      | succ j => simp only [mvPolynomialIffValuation]; linarith, ExplicitBounds.arithmeticNonneg_2 hd _ _ _ _ _ mvPowerSeriesConstantCoeff_5 j, by
      have h2 := fd.completionIdentity (s := s) (m := m) (κ := κ) hd hONonneg_2 (by linarith) j
      have h3 : 1 / (powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) hJpImpl]
        nlinarith
      rw [ExplicitBounds.arithmeticIdentity_3 _ _ _ _ _ _ _ hJpImpl, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 hJpImpl.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((ExplicitBounds.arithmeticBound_4 _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (lamIdentity s d t) m κ d (lamIdentityMatrix d t) _ hc hd hr (ExplicitBounds.addLeArithmetic_2 s d t) le_rfl p hkp _ mvPowerSeriesConstantCoeff_5
  have evalEqMatrix_5 : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (LtImpl (lamIdentityMatrix d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => aevalIdentity p (fun _ : LtImpl (lamIdentityMatrix d t) × Fin d => m + 1) (ResidueGeometry.PrimeFieldClosure p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => aevalIdentity p (fun _ : LtImpl (lamIdentityMatrix d t) × Fin d => m + 1) (ResidueGeometry.PrimeFieldClosure p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [evalEqMatrix_5] at hkill
  have hz := hkill _ hmem
  have submoduleInProof_54 := aevalNeZero_5 (hσ (z LtImpl.c)) fun hdvd => hPDvdM (hdvd.mul_right _)
  have mulNotMemNonunits := aevalNeZero_5 (hσ (z LtImpl.m)) fun hdvd => hPDvdM (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, coeffIdentity_8] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (submoduleInProof_54 i)))
    (pow_ne_zero _ (pow_ne_zero _ (mulNotMemNonunits i)))) hz

theorem valueNonneg_15 (x : ℤ) : 0 ≤ intLogHeight x := Real.log_nonneg (le_max_left _ _)

end Arithmetic.modularFormCard
