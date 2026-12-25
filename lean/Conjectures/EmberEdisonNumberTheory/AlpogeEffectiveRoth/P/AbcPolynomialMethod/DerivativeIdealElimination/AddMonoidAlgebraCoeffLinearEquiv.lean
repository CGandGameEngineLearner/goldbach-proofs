import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section
variable {d n : ℕ}

private theorem injectiveInProof_43 (l : Fin d) : Function.Injective (elimInr_7 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, hvImpl⟩ h
  have hj : j = j' := congrArg (fun v : elimInr (depInProof d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem injectiveShift (l : Fin d) (b : ProjectiveVarietiesCondition (depInProof d n)) :
    Function.Injective fun I : ProjectiveVarietiesCondition (depInProof 1 n) => b + mapDomain (elimInr_7 l) I :=
  (add_right_injective b).comp (mapDomain_injective (injectiveInProof_43 l))

private theorem mapDomainEqZero_2 {l : Fin d} (I : ProjectiveVarietiesCondition (depInProof 1 n)) {v : elimInr (depInProof d n)} (hvImpl : v.1.1 ≠ l) :
    mapDomain (elimInr_7 l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => hvImpl (hu ▸ rfl)

private theorem mapDomainIff {l : Fin d} {e b : ProjectiveVarietiesCondition (depInProof d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : ProjectiveVarietiesCondition (depInProof 1 n)} :
    e + mapDomain (elimInr_7 l) J = b + mapDomain (elimInr_7 l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : ProjectiveVarietiesCondition (depInProof d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (elimInr_7 l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have hJImpl : J = I := by
    ext u
    have := DFunLike.congr_fun h (elimInr_7 l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (injectiveInProof_43 l)] using this
  subst hJImpl
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem monomialEqCoeff {K : Type} [Field K] {l : Fin d} {e b : ProjectiveVarietiesCondition (depInProof d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : idealMvPowerSeries K (depInProof 1 n))
    (I : ProjectiveVarietiesCondition (depInProof 1 n)) :
    (monomial e r * rename (elimInr_7 l) R).coeff (b + mapDomain (elimInr_7 l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    mapDomainIff he hb]
  by_cases getDInProof_2 : e = b
  · simp only [getDInProof_2, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [getDInProof_2]

private theorem aEqFilter (l : Fin d) (a : ProjectiveVarietiesCondition (depInProof d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (elimInr_7 l) (comapDomain (elimInr_7 l) a (injectiveInProof_43 l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases hvImpl : v.1.1 = l
  · let u : elimInr (depInProof 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : elimInr_7 l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at hvImpl
      subst hvImpl
      rfl
    simp only [hvImpl, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (injectiveInProof_43 l), comapDomain_apply]
  · simp only [hvImpl, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [mapDomainEqZero_2 _ hvImpl, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem singleIdentity_78 {l : Fin d} (z : ℤ) {v : elimInr (depInProof d n)} (hvImpl : v.1.1 ≠ l) :
    algebraicIndependentEqZero _ K (wittVector_2 p K (Pi.single l z)) (X v) = X v := by
  rw [algebraicIndependentEqZero, depEqCoeff, Pi.add_apply, Pt.wittVectorIdentity_4, wittVector_2, Pi.single_eq_of_ne hvImpl, Int.cast_zero, zero_add, aevalIdentity,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem singleEqMonomial {l : Fin d} (z : ℤ) {e : ProjectiveVarietiesCondition (depInProof d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : algebraicIndependentEqZero _ K (wittVector_2 p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v hvImpl => by rw [map_pow, singleIdentity_78 z (he v hvImpl)]

private theorem singleEqRename (l : Fin d) (z : ℤ) (R : idealMvPowerSeries K (depInProof 1 n)) :
    algebraicIndependentEqZero _ K (wittVector_2 p K (Pi.single l z)) (rename (elimInr_7 l) R) =
      rename (elimInr_7 l) (algebraicIndependentEqZero _ K (wittVector_2 p K fun _ => z) R) := by
  have key : (algebraicIndependentEqZero (depInProof d n) K (wittVector_2 p K (Pi.single l z))).comp (rename (elimInr_7 (n := n) l)) =
      (rename (elimInr_7 (n := n) l)).comp (algebraicIndependentEqZero (depInProof 1 n) K (wittVector_2 p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, algebraicIndependentEqZero, algebraicIndependentEqZero, depEqCoeff, depEqCoeff]
    have hw : WittVector.map (rename (elimInr_7 (n := n) l) : idealMvPowerSeries K (depInProof 1 n) →ₐ[K] idealMvPowerSeries K (depInProof d n)).toRingHom
        ((Pt.map (C : K →+* idealMvPowerSeries K (depInProof 1 n)) (wittVector_2 p K fun _ => z) + aevalIdentity p (depInProof 1 n) K : Pt p (Fin 1) _) u.1.1) =
        (Pt.map (C : K →+* idealMvPowerSeries K (depInProof d n)) (wittVector_2 p K (Pi.single l z)) + aevalIdentity p (depInProof d n) K : Pt p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, Pt.wittVectorIdentity_4, Pt.wittVectorIdentity_4, wittVector_2, wittVector_2, map_intCast, Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, aevalIdentity, aevalIdentity, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (elimInr_7 l) _
      · exact map_zero (rename (elimInr_7 (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem addMonoidAlgebraCoeffLinearEquiv : PrimeSupportCondition := by
  intro p _ K _ d n l b hb
  let c : idealMvPowerSeries K (depInProof d n) →ₗ[K] idealMvPowerSeries K (depInProof 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : ProjectiveVarietiesCondition (depInProof 1 n) => b + mapDomain (elimInr_7 l) I) (injectiveShift l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : ProjectiveVarietiesCondition (depInProof d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : idealMvPowerSeries K (depInProof 1 n)),
      c (monomial e r * rename (elimInr_7 l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (elimInr_7 l) R).coeff (b + mapDomain (elimInr_7 l) I) = _
    rw [monomialEqCoeff he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := aEqFilter l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v hvImpl
      rw [support_filter, Finset.mem_filter] at hvImpl
      exact hvImpl.2
    have hmonImpl : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (elimInr_7 l) (monomial (comapDomain (elimInr_7 l) a (injectiveInProof_43 l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [hmonImpl, map_mul, singleEqMonomial z hoff, singleEqRename, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end Arithmetic.WittCoordinateVanishing
