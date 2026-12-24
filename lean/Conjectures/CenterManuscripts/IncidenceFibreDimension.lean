import Mathlib

open Module

private theorem fibre_basis {S B ι : Type} [CommRing S] [CommRing B]
    [Algebra S B] [Algebra ℚ B] [Fintype ι]
    (e : S →+* ℚ) (he : Function.Surjective e)
    (b : Basis ι S B) (I : Ideal B)
    (hI : I = Ideal.map (algebraMap S B) (RingHom.ker e)) :
    FiniteDimensional ℚ (B ⧸ I) ∧ finrank ℚ (B ⧸ I) = Fintype.card ι := by
  classical
  let f : B →+ (ι → ℚ) := {
    toFun := fun z i => e (b.repr z i)
    map_zero' := by ext; simp
    map_add' := by intro a c; ext; simp }
  let F := f.toRatLinearMap
  have hF (z : B) (i : ι) : F z i = e (b.repr z i) := rfl
  have sur : Function.Surjective F := by
    intro v
    choose w hw using fun i => he (v i)
    refine ⟨b.equivFun.symm w, ?_⟩
    ext i
    rw [hF]
    change e (b.equivFun (b.equivFun.symm w) i) = v i
    rw [LinearEquiv.apply_symm_apply,hw]
  have ke : I.restrictScalars ℚ = LinearMap.ker F := by
    ext z
    change z ∈ I ↔ F z = 0
    rw [hI]
    constructor
    · intro hz
      have H : ∀ w : B, F (w*z) = 0 := by
        refine Submodule.span_induction (p := fun a _ => ∀ w : B, F (w*a) = 0) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨c,hc,rfl⟩ w
          change e c = 0 at hc
          ext i
          rw [hF,mul_comm,← Algebra.smul_def,map_smul]
          simp [hc]
        · simp
        · intro a b _ _ ha hb w
          rw [mul_add,map_add,ha,hb,add_zero]
        · intro c a _ ha w
          rw [smul_eq_mul,← mul_assoc,ha]
      simpa using H 1
    · intro hz
      nth_rw 1 [← b.sum_repr z]
      apply Submodule.sum_mem
      intro i _
      have hi := congrFun hz i
      rw [hF] at hi
      rw [Algebra.smul_def,mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hi))
  let l := (Submodule.quotEquivOfEq _ _ ke).trans (F.quotKerEquivOfSurjective sur)
  exact ⟨Module.Finite.equiv l.symm, l.finrank_eq.trans (finrank_pi ℚ)⟩

private theorem eval_away_ker {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b : R) [IsLocalization.Away b S] (r : R →+* ℚ) (e : S →+* ℚ)
    (he : ∀ a, e (algebraMap R S a) = r a) :
    Ideal.map (algebraMap R S) (RingHom.ker r) = RingHom.ker e := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact RingHom.mem_ker.mpr ((he _).trans (RingHom.mem_ker.mp ha))
  · intro z hz
    obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers b) z
    change z * algebraMap R S s.val = algebraMap R S a at hs
    have ha : a ∈ RingHom.ker r := by
      rw [RingHom.mem_ker,← he,← hs,map_mul,RingHom.mem_ker.mp hz,zero_mul]
    have h := Ideal.mem_map_of_mem (algebraMap R S) ha
    rw [← hs] at h
    obtain ⟨v,hv⟩ := IsLocalization.map_units S s
    rw [← hv] at h
    simpa [mul_assoc] using Ideal.mul_mem_right (↑v⁻¹ : S) _ h

set_option maxHeartbeats 550000 in
theorem Conjectures.CenterManuscripts.IncidenceFibreDimension : (by
  classical
  exact ∀ n : ℕ, let R := MvPolynomial (Fin n) ℚ; ∀ b : R, b ≠ 0 → let S := Localization.Away b; ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B] [Algebra R B] [Algebra S B] [IsScalarTower ℚ R B] [IsScalarTower R S B] [Module.Free S B] [Module.Finite S B], let d := Module.finrank S B; 2 ≤ d → ∀ x : Fin n → ℚ, MvPolynomial.eval x b ≠ 0 → let I := Ideal.map (algebraMap R B) (RingHom.ker (MvPolynomial.eval x)); FiniteDimensional ℚ (B ⧸ I) ∧ Module.finrank ℚ (B ⧸ I) = d) := by

  classical
  intro n R b hb S B _ _ _ _ _ _ _ _ _ d hd x hx I
  let r : R →+* ℚ := MvPolynomial.eval x
  have hu : IsUnit (r b) := isUnit_iff_ne_zero.mpr hx
  let e : S →+* ℚ := IsLocalization.Away.lift b hu
  have he (a : R) : e (algebraMap R S a) = r a := IsLocalization.Away.lift_eq b hu a
  have hsur : Function.Surjective e := by
    intro y
    exact ⟨algebraMap R S (MvPolynomial.C y), (he _).trans (MvPolynomial.eval_C _)⟩
  have hi : I = Ideal.map (algebraMap S B) (RingHom.ker e) := by
    rw [← eval_away_ker b r e he,Ideal.map_map,← IsScalarTower.algebraMap_eq R S B]
  haveI : Nontrivial S := ⟨0,1,fun h => zero_ne_one (α := ℚ) (by simpa using congrArg e h)⟩
  let t := Module.Free.chooseBasis S B
  obtain ⟨hf,hr⟩ := fibre_basis e hsur t I hi
  exact ⟨hf,hr.trans (Module.finrank_eq_card_basis t).symm⟩
