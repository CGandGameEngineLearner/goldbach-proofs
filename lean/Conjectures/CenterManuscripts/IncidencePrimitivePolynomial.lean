import Mathlib

open scoped nonZeroDivisors IntermediateField

namespace FiniteCovers

theorem primitive (R S B : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CharZero R] [CommRing S] [CommRing B] [IsDomain B] [Algebra R S] [Algebra R B]
    [Algebra S B] [IsScalarTower R S B] [Module.Free S B] [Module.Finite S B]
    (b : R) (hb : b ≠ 0) [IsLocalization.Away b S] (hd : 0 < Module.finrank S B) :
    ∃ (y : B) (P : Polynomial R), P.Monic ∧ Irreducible P ∧ P.natDegree =
      Module.finrank S B ∧ Polynomial.aeval y P = 0 := by
  let F := FractionRing R
  let E := FractionRing B
  have : IsDomain S := IsLocalization.Away.isDomain S hb
  have hu : IsUnit (algebraMap R F b) :=
    isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp hb)
  let : Algebra S F := (IsLocalization.Away.lift (S := S) b hu).toAlgebra
  have : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.Away.lift_eq (S := S) b hu r).symm
  have : IsFractionRing S F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers b) S F
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr <| by
    intro x y ex
    apply IsFractionRing.injective R F
    rw [IsScalarTower.algebraMap_apply R S F, IsScalarTower.algebraMap_apply R S F y, ex]
  have : FaithfulSMul R B := FaithfulSMul.trans R S B
  have : FaithfulSMul R E := FaithfulSMul.trans R B E
  let : Algebra F E := FractionRing.liftAlgebra R E
  have : IsScalarTower R F E := by infer_instance
  have : IsScalarTower S F E := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    rw [← IsScalarTower.algebraMap_eq R S E, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R S F, ← IsScalarTower.algebraMap_eq R F E]
  have hdeg := IsFractionRing.finrank_eq S F B E
  have : Module.Finite F E := Module.finite_of_finrank_pos (by rw [hdeg]; exact hd)
  have : Algebra.IsAlgebraic R S := IsLocalization.isAlgebraic S (Submonoid.powers b)
  have : Algebra.IsAlgebraic R B := Algebra.IsAlgebraic.trans R S B
  obtain ⟨z, hz⟩ := Field.exists_primitive_element F E
  let f := IsScalarTower.toAlgHom R B E
  obtain ⟨⟨x, a⟩, ha⟩ := IsLocalizedModule.surj R⁰ f.toLinearMap z
  obtain ⟨c, hc, hi⟩ := IsAlgebraic.iff_exists_smul_integral.mp (Algebra.IsAlgebraic.isAlgebraic (R := R) x)
  let y := c • x
  have hm : f y = algebraMap R E (c * a.val) * z := by
    change a.val • z = f x at ha
    rw [show y = c • x from rfl, map_smul, ← ha, ← mul_smul, Algebra.smul_def]
  have ny : algebraMap R E (c * a.val) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R E)).mpr
      (mul_ne_zero hc (nonZeroDivisors.ne_zero a.property))
  have htop : F⟮f y⟯ = ⊤ := by
    apply top_unique
    rw [← hz, IntermediateField.adjoin_simple_le_iff]
    have hmem := IntermediateField.mem_adjoin_simple_self F (f y)
    have hq : algebraMap R E (c * a.val) ∈ F⟮f y⟯ := by
      rw [IsScalarTower.algebraMap_apply R F E]
      exact IntermediateField.algebraMap_mem _ _
    have hm' : algebraMap R E (c * a.val) * z ∈ F⟮f y⟯ := by rwa [← hm]
    have hz' := F⟮f y⟯.div_mem hm' hq
    rwa [mul_div_cancel_left₀ _ ny] at hz'
  refine ⟨y, minpoly R y, minpoly.monic hi, minpoly.irreducible hi, ?_, minpoly.aeval _ _⟩
  have hf : Function.Injective f := IsFractionRing.injective B E
  rw [← minpoly.algHom_eq f hf, ← Polynomial.natDegree_map_eq_of_injective
    (IsFractionRing.injective R F), ← minpoly.isIntegrallyClosed_eq_field_fractions' F
    (hi.map f), ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) (f y)),
    htop, IntermediateField.finrank_top', hdeg]

end FiniteCovers

theorem Conjectures.CenterManuscripts.IncidencePrimitivePolynomial : (by
  classical
  exact ∀ n : ℕ, let R := MvPolynomial (Fin n) ℚ; ∀ b : R, b ≠ 0 → let S := Localization.Away b; ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B] [Algebra R B] [Algebra S B] [IsScalarTower ℚ R B] [IsScalarTower R S B] [Module.Free S B] [Module.Finite S B], let d := Module.finrank S B; 2 ≤ d → ∃ (y : B) (P : Polynomial R), P.Monic ∧ Irreducible P ∧ P.natDegree = d ∧ Polynomial.aeval y P = 0) := by
  intro n R b hb S B _ _ _ _ _ _ _ _ _ d hd
  exact FiniteCovers.primitive R S B b hb (lt_of_lt_of_le (by decide) hd)
