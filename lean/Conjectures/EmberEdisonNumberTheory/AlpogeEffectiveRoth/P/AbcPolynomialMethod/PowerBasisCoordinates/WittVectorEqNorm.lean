import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittRootLifting.WittVectorEqInjective
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.InstCharZeroAdjoinRoot

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
  {co : 𝓞 F →+ (Fin d → ℤ)}

private def explicitBounds_92 (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)

private theorem aevalEqMul_7 (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co) (x : 𝓞 F) :
    aeval θ (explicitBounds_92 co x) = Δ * x := by
  simp [explicitBounds_92, hT.mulEqSupport, zsmul_eq_mul]

private theorem aevalEqZero_204 (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co)
    {R : Type*} [CommRing R] {β : R} (hβ : aeval β f = 0) {g : ℤ[X]} (hg : aeval θ g = 0) :
    aeval β g = 0 := by
  have hf : f ≠ 1 := fun h ↦ by
    have := hT.natDegree_eq
    have : 0 < d := hT.finrank_eq ▸ Module.finrank_pos
    simp_all
  have hlt : (g %ₘ f).natDegree < d := hT.natDegree_eq ▸ natDegree_modByMonic_lt g hT.monic hf
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.aeval_eq_zero, hg, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.linearIndependent _ hsum.symm
  have hr : g %ₘ f = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · simp [coeff_eq_zero_of_natDegree_lt (hlt.trans_le (not_lt.1 hn))]
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr, map_zero]

private def toFunAeval (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co) {R : Type*} [CommRing R]
    {β u : R} (hβ : aeval β f = 0) (hu : u * Δ = 1) : 𝓞 F →+* R where
  toFun x := u * aeval β (explicitBounds_92 co x)
  map_one' := by
    have h := aevalEqZero_204 hT hβ (g := explicitBounds_92 co 1 - C Δ)
      (by simp [aevalEqMul_7 hT])
    rw [map_sub, sub_eq_zero] at h
    simpa [h] using hu
  map_mul' x y := by
    have h := aevalEqZero_204 hT hβ
      (g := C Δ * explicitBounds_92 co (x * y) -
        explicitBounds_92 co x * explicitBounds_92 co y)
      (by simp [aevalEqMul_7 hT]; ring)
    simp only [map_sub, map_mul, eq_intCast, map_intCast, sub_eq_zero] at h
    linear_combination (u * u) * h - u * aeval β (explicitBounds_92 co (x * y)) * hu
  map_zero' := by simp [explicitBounds_92]
  map_add' x y := by simp [explicitBounds_92, Finset.sum_add_distrib, add_mul, mul_add]

private theorem mulEqAeval_14 (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co)
    {R : Type*} [CommRing R] {β u : R} (hβ : aeval β f = 0) (hu : u * Δ = 1) (x : 𝓞 F) :
    Δ * toFunAeval hT hβ hu x = aeval β (explicitBounds_92 co x) := by
  rw [toFunAeval, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← mul_assoc,
    mul_comm (Δ : R), hu, one_mul]

private theorem linearIndependentCompDefEq (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co) {L : Type}
    [Field L] [Algebra ℚ L] {τ τ' : F →ₐ[ℚ] L} (h : τ θ = τ' θ) : τ = τ' := by
  have hZImpl : LinearIndependent ℤ fun a : Fin d ↦ (θ : F) ^ (a : ℕ) := by
    simpa [Function.comp_def] using hT.linearIndependent.map'
      ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (IsFractionRing.injective (𝓞 F) F))
  have hQ := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hZImpl
  have : Nonempty (Fin d) := ⟨⟨0, hT.finrank_eq ▸ Module.finrank_pos⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hQ (by simp [hT.finrank_eq])
  exact AlgHom.toLinearMap_injective (B.ext fun a ↦ by simp [B, h])

private theorem prodEqNorm_7 (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co) {R L : Type} [CommRing R]
    [Field L] [CharZero L] [IsAlgClosed L] (ι : R →+* L) (hι : Function.Injective ι)
    {α : Fin d → R} (hα : f.map (algebraMap ℤ R) = ∏ i, (X - C (α i)))
    {σ : Fin d → (𝓞 F →+* R)} (hσ : ∀ i x, Δ * σ i x = aeval (α i) (explicitBounds_92 co x))
    (x : 𝓞 F) : ∏ i, σ i x = Algebra.norm ℤ x := by
  have hf : f.map (algebraMap ℤ L) = ∏ i, (X - C (ι (α i))) := by
    rw [← RingHom.ext_int (ι.comp (algebraMap ℤ R)) (algebraMap ℤ L), ← Polynomial.map_map, hα]
    simp [Polynomial.map_prod]
  have oneLeExpExp (τ : F →ₐ[ℚ] L) : ∃ i, τ θ = ι (α i) := by
    have h := aeval_algHom_apply (τ.toRingHom.comp (algebraMap (𝓞 F) F)).toIntAlgHom θ f
    rw [hT.aeval_eq_zero, map_zero, aeval_def, ← eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff] at h
    obtain ⟨i, -, hi⟩ := h
    exact ⟨i, by simpa [sub_eq_zero] using hi⟩
  choose Φ hΦ using oneLeExpExp
  have hAevalEqChart : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨fun τ τ' h ↦ ?_, ?_⟩
    · exact linearIndependentCompDefEq hT (by rw [hΦ, hΦ, h])
    · rw [AlgHom.card, hT.finrank_eq, Fintype.card_fin]
  have hΔ : (Δ : L) ≠ 0 := Int.cast_ne_zero.2 hT.ne_zero
  have hτ (τ : F →ₐ[ℚ] L) : τ x = ι (σ (Φ τ) x) := by
    apply mul_left_cancel₀ hΔ
    calc (Δ : L) * τ x = (τ.toRingHom.comp (algebraMap (𝓞 F) F)) (Δ * x) := by simp
      _ = aeval (τ θ) (explicitBounds_92 co x) := by
        rw [← aevalEqMul_7 hT]
        exact (aeval_algHom_apply (RingHom.toIntAlgHom _) θ _).symm
      _ = ι (Δ * σ (Φ τ) x) := by
        rw [hΦ, hσ]
        exact aeval_algHom_apply ι.toIntAlgHom _ _
      _ = Δ * ι (σ (Φ τ) x) := by simp
  apply hι
  rw [map_prod, map_intCast, ← Fintype.prod_bijective Φ hAevalEqChart _ _ hτ]
  exact_mod_cast (Algebra.norm_eq_prod_embeddings ℚ L (x : F)).symm.trans
    (by rw [← Algebra.coe_norm_int x]; simp)

theorem wittVectorEqNorm {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ) :
    ∃ σ : Fin d → (𝓞 F →+* WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) := by
  obtain ⟨A, B, hAB⟩ := hT.logDistinct
  have hΔ : (Δ : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ≠ 0 := fun h ↦
    hp ((CharP.intCast_eq_zero_iff (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p Δ).1 h)
  have hsep : ((f.map (algebraMap ℤ (WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)))).map
      WittVector.constantCoeff).Separable := by
    have h := congrArg (map (algebraMap ℤ (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, eq_intCast,
      Polynomial.map_intCast] at h
    rw [Polynomial.map_map, RingHom.ext_int (WittVector.constantCoeff.comp _)
      (algebraMap ℤ (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))]
    refine ⟨C (Δ : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)⁻¹ * A.map (algebraMap ℤ _),
      C (Δ : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)⁻¹ * B.map (algebraMap ℤ _), ?_⟩
    linear_combination C (Δ : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)⁻¹ * h +
      (by rw [← C_eq_intCast, ← C_mul, inv_mul_cancel₀ hΔ, C_1] :
        C (Δ : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)⁻¹ * (Δ : (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)[X]) = 1)
  have hdegImpl : (f.map (algebraMap ℤ (WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)))).natDegree = d := by
    rw [hT.monic.natDegree_map, hT.natDegree_eq]
  obtain ⟨Θ, hΘ, -⟩ := ExplicitBounds.WittVectorSubfieldCarrier.wittVectorEqInjective _ (hT.monic.map _) hsep
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p),
      f.map (algebraMap ℤ _) = ∏ i, (X - C (α i)) :=
    ⟨fun i ↦ Θ (i.cast hdegImpl.symm), hΘ.trans (Fintype.prod_equiv (finCongr hdegImpl) _ _ fun _ ↦ rfl)⟩
  have oneLeExpExp (i : Fin d) : aeval (α i) f = 0 := by
    rw [aeval_def, ← eval_map, hα, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hu := ExplicitBounds.WittVectorSubfieldCarrier.isUnitWittVector_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) Δ hp
  have := ExplicitBounds.WittVectorSubfieldCarrier.instCharZeroAdjoinRoot p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)
  let K := FractionRing (WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))
  let ι : WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) →+* AlgebraicClosure K :=
    (algebraMap K (AlgebraicClosure K)).comp (algebraMap _ K)
  have hι : Function.Injective ι :=
    (algebraMap K (AlgebraicClosure K)).injective.comp (IsFractionRing.injective _ K)
  have : CharZero (AlgebraicClosure K) := (RingHom.charZero_iff hι).1 inferInstance
  exact ⟨fun i ↦ toFunAeval hT (oneLeExpExp i) hu.val_inv_mul,
    prodEqNorm_7 hT ι hι hα fun i ↦ mulEqAeval_14 hT (oneLeExpExp i) _⟩

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory
