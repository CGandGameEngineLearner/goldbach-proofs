import Mathlib

set_option synthInstance.maxHeartbeats 200000 in
theorem Conjectures.CenterManuscripts.FieldPlaceResidueDegree : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let D := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | let m := Ideal.span {x : ↥v.1 | ¬ IsUnit x}; Module.rank K (↥v.1 ⧸ m) = 1}; ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] , R K F = D K F) := by
  classical
  intro V R D K F _ _ _ _
  apply Set.ext
  intro v
  let W : ValuationSubring F := ⟨v.1.toSubring, v.2.2⟩
  let : IsLocalRing ↥v.1 := W.isLocalRing
  let m := IsLocalRing.maximalIdeal ↥v.1
  have he : Ideal.span {x : ↥v.1 | ¬ IsUnit x} = m := by
    change Ideal.span (m : Set ↥v.1) = m
    exact Ideal.span_eq m
  change Nonempty (↥v.1 →ₐ[K] K) ↔ Module.rank K (↥v.1 ⧸ Ideal.span {x : ↥v.1 | ¬ IsUnit x}) = 1
  rw [he]
  constructor
  · rintro ⟨f⟩
    have hf : Function.Surjective f := fun k => ⟨algebraMap K _ k, f.commutes k⟩
    have hk : RingHom.ker f = m := IsLocalRing.ker_eq_maximalIdeal f.toRingHom hf
    rw [← hk, (Ideal.quotientKerAlgEquivOfSurjective hf).toLinearEquiv.rank_eq]
    exact Module.rank_self K
  · intro h
    have h1 : Module.finrank K (↥v.1 ⧸ m) = 1 := by
      simp [Module.finrank, h]
    have hb := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1
    let e := AlgEquiv.ofBijective (Algebra.ofId K (↥v.1 ⧸ m)) hb
    exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)⟩
