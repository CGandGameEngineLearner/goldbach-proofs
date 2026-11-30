import New.Colmez.KernelCharacterCoefficients

/-! # The dual coordinate algebra represents characters over arbitrary algebras -/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety Module Algebra.TensorProduct
open scoped TensorProduct Classical
namespace ERH.Colmez

variable {R B D T : Type} [CommRing R] [CommRing B] [CommRing D] [CommRing T]
  [Algebra R B] [Algebra R D] [Algebra R T] {ι : Type} [Fintype ι]
  (b : Basis ι R B) (d : Basis ι R D)

private theorem coeff_basis_sum (c : ι → T) (i : ι) :
    kernelCoeffs b (∑ k, b k ⊗ₜ[R] c k) i = c i := by
  simp [kernelCoeffs, Finsupp.single_apply]

/-- Perfection specifies the coefficient basis of the universal tensor. -/
theorem eq_basisTensor_of_perfect (E : D ≃ₗ[R] Module.Dual R B) {w : B ⊗[R] D}
    (hw : dualTensorHom R B B (E.toLinearMap.rTensor B (TensorProduct.comm R B D w)) = LinearMap.id) :
    w = kernelBasisTensor b (b.dualBasis.map E.symm) := by
  apply (TensorProduct.comm R B D).injective
  apply (E.rTensor B).injective
  apply (dualTensorHomEquivOfBasis (N := B) b).injective
  exact hw.trans (kernelBasisTensor_identity b (b.dualBasis.map E.symm) E (by
    intro i j
    simp [Finsupp.single_apply])).symm

variable {A Y : Over (Spec (CommRingCat.of R))} [AddObj A] [AddObj Y] {f : A ⟶ Y}
  [IsAdditive f] {j : specOver R B ⟶ A}
  (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j)

include ker in
/-- Every character tensor over an arbitrary test algebra is the specialization
of the universal character along a unique algebra map. -/
theorem existsUnique_kernelCharacter_parameter
    (hw : IsKernelEvaluationTensor j (kernelBasisTensor b d))
    {v : B ⊗[R] T} (hv : IsKernelEvaluationTensor j v) :
    ∃! g : D →ₐ[R] T, Algebra.TensorProduct.map (AlgHom.id R B) g (kernelBasisTensor b d) = v := by
  let c := kernelCoeffs b v
  let l := d.constr R c
  have basis (i) : l (d i) = c i := d.constr_basis R c i
  have wcoeff (i : ι) : kernelCoeffs b (kernelBasisTensor b d) i = d i := coeff_basis_sum b d i
  let lft : B →ₐ[R] B ⊗[R] B := includeLeft
  let rgt : B →ₐ[R] B ⊗[R] B := includeRight
  obtain ⟨s,hs⟩ := ker.exists_comp_eq (specOver.map lft ≫ j + specOver.map rgt ≫ j) (by
    simp [add_comp,Category.assoc,ker.comp_eq_zero])
  obtain ⟨Δ,rfl⟩ := specOver.map_bijective.surjective s
  obtain ⟨z,hz⟩ := ker.exists_comp_eq (0 : specOver R R ⟶ A) (by rw [AddMonObj.zero_comp])
  obtain ⟨ε,rfl⟩ := specOver.map_bijective.surjective z
  have unit : l 1 = 1 := by
    have h := congrArg l (kernelCoeffs_unit b ε (kernelTensor_counit hw ε hz))
    simp only [wcoeff,map_sum,map_smul,basis] at h
    exact h.symm.trans (kernelCoeffs_unit b ε (kernelTensor_counit hv ε hz))
  have mb (i j') : l (d i * d j') = l (d i) * l (d j') := by
    have h := congrArg l (kernelCoeffs_multiplication b Δ (kernelTensor_comul hw Δ hs) i j')
    simp only [wcoeff,map_sum,map_smul,basis] at h
    rw [basis,basis]
    exact h.symm.trans (kernelCoeffs_multiplication b Δ (kernelTensor_comul hv Δ hs) i j')
  have mul (x y : D) : l (x*y) = l x * l y := by
    conv_lhs => rw [← d.sum_repr x, ← d.sum_repr y]
    conv_rhs => rw [← d.sum_repr x, ← d.sum_repr y]
    simp only [map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,mb]
  let g := AlgHom.ofLinearMap l unit mul
  have specialize (h : D →ₐ[R] T) : Algebra.TensorProduct.map (AlgHom.id R B) h (kernelBasisTensor b d) =
      ∑ i, b i ⊗ₜ[R] h (d i) := by simp [kernelBasisTensor]
  refine ⟨g,?_,?_⟩
  · change Algebra.TensorProduct.map (AlgHom.id R B) g (kernelBasisTensor b d) = v
    rw [specialize]
    exact (show ∑ i, b i ⊗ₜ[R] l (d i) = _ by simp only [basis]; exact kernelCoeffs_sum b v)
  · intro h hh
    apply AlgHom.toLinearMap_injective
    apply d.ext
    intro i
    change Algebra.TensorProduct.map (AlgHom.id R B) h (kernelBasisTensor b d) = v at hh
    change h (d i) = l (d i)
    have eq := congrArg (fun x ↦ kernelCoeffs b x i) hh
    simpa only [specialize,coeff_basis_sum] using eq.trans (basis i).symm

/-- Specializing the coefficient ring of a character preserves its values on every
test point, even when the test ring has nilpotents. -/
theorem IsKernelEvaluationTensor.specialize {w : B ⊗[R] D} (hw : IsKernelEvaluationTensor j w)
    (g : D →ₐ[R] T) :
    IsKernelEvaluationTensor j (Algebra.TensorProduct.map (AlgHom.id R B) g w) := by
  refine ⟨hw.1.map _,?_⟩
  intro U _ _ a b c t eq
  have eval (p : B →ₐ[R] U) (v : B ⊗[R] D) :
      productMap p t (Algebra.TensorProduct.map (AlgHom.id R B) g v) =
        productMap p (t.comp g) v := by
    induction v using TensorProduct.inductionOn with
    | tmul x y => simp [productMap_apply_tmul]
    | add v u hv hu => simp only [map_add,hv,hu]
  simpa only [eval] using hw.2 U a b c (t.comp g) eq

include ker b in
/-- The dual algebra represents the entire character functor once the evaluation
tensor identifies its underlying finite free module with the full linear dual. -/
theorem kernelCharacterParameter_bijective (E : D ≃ₗ[R] Module.Dual R B) {w : B ⊗[R] D}
    (pw : dualTensorHom R B B (E.toLinearMap.rTensor B (TensorProduct.comm R B D w)) = LinearMap.id)
    (hw : IsKernelEvaluationTensor j w) :
    Function.Bijective (fun g : D →ₐ[R] T ↦
      (⟨Algebra.TensorProduct.map (AlgHom.id R B) g w, hw.specialize g⟩ :
        {v : B ⊗[R] T // IsKernelEvaluationTensor j v})) := by
  obtain rfl := eq_basisTensor_of_perfect b E pw
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨v,hv⟩
  simpa only [Subtype.ext_iff] using existsUnique_kernelCharacter_parameter b (b.dualBasis.map E.symm) ker hw hv

end ERH.Colmez
