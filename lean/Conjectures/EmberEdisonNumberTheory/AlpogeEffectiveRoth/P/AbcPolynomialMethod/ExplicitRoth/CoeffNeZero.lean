import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.EvalEqCoeff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.MvPolynomialPolynomial

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem coeffNeZero_9 (p : ℕ) [Fact p.Prime] (d : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d) (hp : ¬ (p : ℤ) ∣ optionEquivLeftEqAeval_2 F 1 0)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) F)) :
    ∃ α β : Fin d → WittVector p (ResidueGeometry.PrimeFieldClosure p),
      MvPolynomial.map (Int.castRingHom (WittVector p (ResidueGeometry.PrimeFieldClosure p))) F =
        ∏ i, (C (α i) * X 0 + C (β i) * X 1) ∧
      (∀ i, (α i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0 := by
  classical
  have hφ : ∀ x : WittVector p (ResidueGeometry.PrimeFieldClosure p), WittVector.constantCoeff x = x.coeff 0 :=
      fun _ => rfl
  have hφc : (WittVector.constantCoeff : WittVector p (ResidueGeometry.PrimeFieldClosure p) →+* ResidueGeometry.PrimeFieldClosure p).comp
      (Int.castRingHom (WittVector p (ResidueGeometry.PrimeFieldClosure p))) = Int.castRingHom (ResidueGeometry.PrimeFieldClosure p) :=
    RingHom.ext_int _ _
  have hc : (mvPolynomialPolynomial_10 ℤ F).coeff d = optionEquivLeftEqAeval_2 F 1 0 := by
    rw [coeffIdentity_72 hF le_rfl, optionEquivLeftEqAeval_2, evalEqCoeff_4 hF]
    simp
  have hunit : Int.castRingHom (ResidueGeometry.PrimeFieldClosure p) (optionEquivLeftEqAeval_2 F 1 0) ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p]
    exact hp
  obtain ⟨fkImpl, hPolynomialSubfield⟩ : ∃ g : Polynomial (ResidueGeometry.PrimeFieldClosure p), g = (mvPolynomialPolynomial_10 ℤ F).map
      (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) :=
    ⟨_, rfl⟩
  have iteratedDerivInProof_2 : (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) F).IsHomogeneous d := hF.map _
  have hfkImpl : mvPolynomialPolynomial_10 (ResidueGeometry.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) F) =
      fkImpl := by
    rw [mvPolynomialIdentity_89, hPolynomialSubfield]
  have hContinuousOnIdentity_5 : Squarefree fkImpl := by rw [← hfkImpl]; exact squarefreeInProof_2 iteratedDerivInProof_2 hsq
  have hCoeffNePolynomial_2 : fkImpl.coeff d ≠ 0 := by rw [hPolynomialSubfield, Polynomial.coeff_map, hc]; exact hunit
  have hMapRingHomEqNatDegree : fkImpl.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (by rw [← hfkImpl]; exact natDegreeLeD_4 iteratedDerivInProof_2) hCoeffNePolynomial_2
  have hsep : fkImpl.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr hContinuousOnIdentity_5
    | exact (PerfectField.separable_iff_squarefree (f := fkImpl)).2 hContinuousOnIdentity_5
  have hnd : fkImpl.roots.Nodup := Polynomial.nodup_roots hsep
  have hPolynomialDistinct_16 : fkImpl ≠ 0 := fun h => hCoeffNePolynomial_2 (by rw [h, Polynomial.coeff_zero])
  have hcard : Multiset.card fkImpl.roots = d := by
    rw [← hMapRingHomEqNatDegree]
    first
    | exact IsAlgClosed.card_roots_eq_natDegree
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits fkImpl)
    | exact (Polynomial.polynomialIsAlgClosed (IsAlgClosed.splits fkImpl)).symm
  have hcardS : fkImpl.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  obtain ⟨r, maxInProof_116⟩ : ∃ r : Fin d → ResidueGeometry.PrimeFieldClosure p,
      r = fun i => ((fkImpl.roots.toFinset.equivFinOfCardEq hcardS).symm i : ResidueGeometry.PrimeFieldClosure p) := ⟨_, rfl⟩
  have hInjectiveEqBy_9 : Function.Injective r := by
    intro i j h
    rw [maxInProof_116] at h
    exact (fkImpl.roots.toFinset.equivFinOfCardEq hcardS).symm.injective (Subtype.ext h)
  have hIsRootEqBy_3 : ∀ i, fkImpl.IsRoot (r i) := by
    intro i
    have hm := ((fkImpl.roots.toFinset.equivFinOfCardEq hcardS).symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPolynomialDistinct_16] at hm
    rw [maxInProof_116]
    exact hm
  have hDerivativeDistinct_2 : ∀ i, fkImpl.derivative.eval (r i) ≠ 0 := fun i =>
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) hsep (hIsRootEqBy_3 i)
  obtain ⟨fWImpl, hPolynomialWittVector_2⟩ : ∃ g : Polynomial (WittVector p (ResidueGeometry.PrimeFieldClosure p)),
      g = (mvPolynomialPolynomial_10 ℤ F).map (Int.castRingHom (WittVector p (ResidueGeometry.PrimeFieldClosure p))) := ⟨_, rfl⟩
  have hWittVectorIdentity_19 : fWImpl.map WittVector.constantCoeff = fkImpl := by
    rw [hPolynomialWittVector_2, Polynomial.map_map, hφc, hPolynomialSubfield]
  have hcWImpl : fWImpl.coeff d = Int.castRingHom (WittVector p (ResidueGeometry.PrimeFieldClosure p)) (optionEquivLeftEqAeval_2 F 1 0) := by
    rw [hPolynomialWittVector_2, Polynomial.coeff_map, hc]
  have hCoeffEqCastRingHom : (fWImpl.coeff d).coeff 0 = Int.castRingHom (ResidueGeometry.PrimeFieldClosure p) (optionEquivLeftEqAeval_2 F 1 0) := by
    rw [hcWImpl, ← hφ, ← RingHom.comp_apply, hφc]
  have hIsUnitEqBy_11 : IsUnit (fWImpl.coeff d) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := ResidueGeometry.PrimeFieldClosure p) _ ?_
    rw [hCoeffEqCastRingHom]
    exact hunit
  have hNatDegreeIdentity_12 : fWImpl.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [hPolynomialWittVector_2]; exact Polynomial.natDegree_map_le.trans (natDegreeLeD_4 hF))
          hIsUnitEqBy_11.ne_zero
  have hLeadingCoeffEqCoeff : fWImpl.leadingCoeff = fWImpl.coeff d := by rw [Polynomial.leadingCoeff, hNatDegreeIdentity_12]
  have hlift : ∀ i, ∃ ρ : WittVector p (ResidueGeometry.PrimeFieldClosure p), fWImpl.eval ρ = 0 ∧ ρ.coeff 0 = r i := by
    intro i
    refine PrimeCharPCondition_82.evalEqCoeff_5 p fWImpl (by rw [hLeadingCoeffEqCoeff]; exact hIsUnitEqBy_11)
        (r i) ?_ ?_
    · rw [hWittVectorIdentity_19]; exact hIsRootEqBy_3 i
    · rw [hWittVectorIdentity_19]; exact hDerivativeDistinct_2 i
  choose ρ hρ hρr using hlift
  have hInjectiveEqRenameInjective : Function.Injective ρ := fun i j h => hInjectiveEqBy_9 (by rw [← hρr i, ← hρr j, h])
  have hNeZeroDistinct_6 : fWImpl ≠ 0 := fun h => hIsUnitEqBy_11.ne_zero (by rw [h, Polynomial.coeff_zero])
  have hle : Finset.univ.val.map ρ ≤ fWImpl.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map hInjectiveEqRenameInjective)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots hNeZeroDistinct_6).mpr (hρ i)
  have hMultisetIdentity_2 : Multiset.card (Finset.univ.val.map ρ) = d := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hroots : fWImpl.roots = Finset.univ.val.map ρ := by
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    rw [hMultisetIdentity_2, ← hNatDegreeIdentity_12]
    exact Polynomial.card_roots' fWImpl
  have hfactImpl : fWImpl = Polynomial.C (fWImpl.coeff d) * ∏ i, (Polynomial.X - Polynomial.C (ρ i)) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := fWImpl)
        (by rw [hroots, hMultisetIdentity_2, hNatDegreeIdentity_12])
    rw [hroots, Multiset.map_map, hLeadingCoeffEqCoeff] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (ResidueGeometry.PrimeFieldClosure p),
      α = fun i => if i = ⟨0, hd⟩ then fWImpl.coeff d else 1 := ⟨_, rfl⟩
  have hα0 : ∀ i, (α i).coeff 0 ≠ 0 := by
    intro i
    by_cases hi : i = ⟨0, hd⟩
    · have e : α i = fWImpl.coeff d := by rw [hα]; exact if_pos hi
      rw [e, hCoeffEqCastRingHom]
      exact hunit
    · have e : α i = 1 := by rw [hα]; exact if_neg hi
      rw [e, ← hφ, map_one]
      exact one_ne_zero
  have hProdEqCoeff : ∏ i, α i = fWImpl.coeff d := by
    rw [hα]
    simp [Finset.prod_ite_eq']
  have hlinImpl : ∀ i, mvPolynomialPolynomial_10 (WittVector p (ResidueGeometry.PrimeFieldClosure p))
      (C (α i) * X 0 + C (-(α i * ρ i)) * X 1) =
      Polynomial.C (α i) * (Polynomial.X - Polynomial.C (ρ i)) := by
    intro i
    simp [mvPolynomialPolynomial_10, Polynomial.algebraMap_apply] <;> ring
  refine ⟨α, fun i => -(α i * ρ i), ?_, hα0, ?_⟩
  · refine fEqG_10 (hF.map _) ?_ ?_
    · have h := IsHomogeneous.prod Finset.univ
        (fun i => (C (α i) * X 0 + C (-(α i * ρ i)) * X 1 : MvPolynomial (Fin 2)
            (WittVector p (ResidueGeometry.PrimeFieldClosure p))))
        (fun _ => 1)
        (fun i _ => (isHomogeneous_C_mul_X _ (0 : Fin 2)).add (isHomogeneous_C_mul_X _ (1 : Fin 2)))
      simpa using h
    · rw [mvPolynomialIdentity_89, ← hPolynomialWittVector_2, map_prod]
      simp only [hlinImpl]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, hProdEqCoeff]
      exact hfactImpl
  · intro i j hij
    show (α i * -(α j * ρ j) - α j * -(α i * ρ i)).coeff 0 ≠ 0
    have e : α i * -(α j * ρ j) - α j * -(α i * ρ i) = α i * α j * (ρ i - ρ j) := by ring
    rw [e, ← hφ, map_mul, map_mul, map_sub]
    simp only [hφ, hρr]
    exact mul_ne_zero (mul_ne_zero (hα0 i) (hα0 j)) (sub_ne_zero.mpr (hInjectiveEqBy_9.ne hij))

end ExplicitBounds.RothTheorem
