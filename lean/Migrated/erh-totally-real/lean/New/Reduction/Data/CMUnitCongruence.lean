import New.Reduction.Data.RealUnitCongruence

/-! # Congruence levels for powers of global CM units

Reduction at one level first forces an integral CM unit to be real: its
quotient by its conjugate takes only finitely many values. Restriction of
a ray level to the maximal real subfield then detects arbitrary powers. -/

noncomputable section
open NumberField Set
open scoped Classical
namespace New
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

/-- At one fixed rational ray level all congruent global units are real. -/
theorem exists_level_real_principals :
    ∃ q : ℕ, q ≠ 0 ∧ ∀ x : Eˣ, principalIdele x ∈ finiteRayUnits E q → star x.val = x.val := by
  let B := {z : E | IsIntegral ℤ z ∧ ∀ φ : E →+* ℂ, ‖φ z‖ ≤ 1}
  let A := algebraMap E (𝔸f E) '' (B \ {1})
  have hA : IsClosed A :=
    (((Embeddings.finite_of_norm_le E ℂ 1).sdiff (t := {1})).image (algebraMap E (𝔸f E))).isClosed
  let ratio (a : (𝔸f E)ˣ) := a.val * star a⁻¹.val
  have hratio : Continuous ratio := by dsimp [ratio]; fun_prop
  have h1 : ratio 1 ∉ A := by
    rintro ⟨z,⟨_,hz⟩,he⟩
    exact hz ((algebraMap E (𝔸f E)).injective (by simpa [ratio] using he : algebraMap E (𝔸f E) z = algebraMap E (𝔸f E) 1))
  obtain ⟨q,hq,h⟩ := exists_finiteRayUnits_subset E ((hA.isOpen_compl.preimage hratio).mem_nhds h1)
  refine ⟨q,hq,fun x hx ↦ ?_⟩
  have hu : principalIdele x ∈ (Ô E).units := by
    rw [← idelesUnitOff_empty]
    exact mem_idelesUnitOff.mpr fun v _ ↦ (hx v).1
  let z := x.val * star (x⁻¹).val
  have hd : algebraMap E (𝔸f E) z = ratio (principalIdele x) := by
    simp only [z,ratio,map_mul,← star_algebraMap_finAdele]
    rfl
  have hi : IsIntegral ℤ z := algebraMap_mem_Ô.mp (hd ▸
    (Ô E).mul_mem hu.1 (star_mem_Ô hu.2))
  have hb : z ∈ B := by
    refine ⟨hi,fun φ ↦ ?_⟩
    simp [z,map_star_complex,Units.val_inv_eq_inv_val]
  have he : z = 1 := by
    by_contra hn
    exact h hx ⟨z,⟨hb,hn⟩,hd⟩
  have he' : x.val / star x.val = 1 := by simpa [z,div_eq_mul_inv,Units.val_inv_eq_inv_val] using he
  exact (div_eq_one_iff_eq (star_ne_zero.mpr x.ne_zero)).mp he' |>.symm

/-- Every positive power subgroup of the global CM units contains a ray
congruence subgroup. The root is in the field and integral at every prime. -/
theorem exists_level_principal_powers (m : ℕ) [NeZero m] :
    ∃ q : ℕ, q ≠ 0 ∧ ∀ x : Eˣ, principalIdele x ∈ finiteRayUnits E q → ∃ y : Eˣ, y^m = x := by
  let F := maximalRealSubfield E
  let _ := (Ω.fieldEmb F).toAlgebra
  obtain ⟨r,hr,hreal⟩ := exists_level_real_principals E
  obtain ⟨s,hs,hpow⟩ := exists_level_unit_powers_of_real_place (K := F) (m := m) Set.finite_empty
    (IsTotallyReal.isReal (Classical.choice (inferInstance : Nonempty (InfinitePlace F))))
  refine ⟨r*s,mul_ne_zero hr hs,fun x hx ↦ ?_⟩
  have hxr := hreal x (finiteRayUnits_antitone E (dvd_mul_right r s) hx)
  let y : Fˣ := Units.mkOfMulEqOne ⟨x.val,mem_maximalRealSubfield_iff_star_eq.mpr hxr⟩
    ⟨x⁻¹.val,mem_maximalRealSubfield_iff_star_eq.mpr (by simp [Units.val_inv_eq_inv_val,hxr])⟩
    (Subtype.ext x.val_inv)
  have hy : principalIdele y ∈ finiteRayUnits F s := by
    apply (adeleMap_mem_finiteRayUnits_iff (algebraMap F E) s _).mp
    have he : (principalIdele y).map (finAdeleIncl F E) = principalIdele x :=
      Units.ext (adeleMap_algebraMap (algebraMap F E) y.val)
    rw [he]
    exact finiteRayUnits_antitone E (dvd_mul_left s r) hx
  have hy' : y ∈ (∅ : Set (FinPlace F)).unit F :=
    principalIdele_mem_idelesUnitOff.mp (mem_idelesUnitOff.mpr fun v _ ↦ (hy v).1)
  obtain ⟨u,hu⟩ := hpow ⟨y,hy'⟩ hy
  refine ⟨u.val.map (algebraMap F E).toMonoidHom,?_⟩
  rw [← map_pow]
  exact congrArg (Units.map (algebraMap F E).toMonoidHom) (congrArg Subtype.val hu)

end New
