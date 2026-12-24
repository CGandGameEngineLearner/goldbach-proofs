import Mathlib
namespace ModelPlace
open IsDedekindDomain
variable {F : Type} [Field F]

/-- Any nontrivial valuation overring of a Dedekind model is the local
    valuation ring at its centre. -/
theorem center (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A F]
    [IsFractionRing A F] (V : ValuationSubring F) (nt : V ≠ ⊤)
    (incl : ∀ x : A, algebraMap A F x ∈ V) :
    ∃ v : HeightOneSpectrum A, V = (v.valuation F).valuationSubring := by
  let i : A →+* V := (algebraMap A F).codRestrict V incl
  let P := Ideal.comap i (IsLocalRing.maximalIdeal V)
  have invert (a : A) (h : a ∉ P) : (algebraMap A F a)⁻¹ ∈ V := by
    have u : IsUnit (i a) := of_not_not h
    obtain ⟨z,hz⟩ := u.exists_right_inv
    have eq : algebraMap A F a * z.val = 1 := congrArg Subtype.val hz
    rw [← eq_inv_of_mul_eq_one_right eq]
    exact z.property
  have hP : P ≠ ⊥ := by
    intro z
    apply nt
    apply top_unique
    intro x _
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A x
    have nn : b ∉ P := by simpa [z] using nonZeroDivisors.ne_zero hb
    rw [div_eq_mul_inv]
    exact V.toSubring.mul_mem (incl a) (invert b nn)
  let v : HeightOneSpectrum A := ⟨P,inferInstance,hP⟩
  have le : v.valuationSubringAtPrime F ≤ V := by
    intro x hx
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff] at hx
    obtain ⟨a,b,e⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
    have nz : algebraMap A F b.val ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp
      (nonZeroDivisors.ne_zero (v.asIdeal.primeCompl_le_nonZeroDivisors b.property))
    rw [(eq_div_iff nz).mpr e,div_eq_mul_inv]
    exact V.toSubring.mul_mem (incl a) (invert b.val b.property)
  exact ⟨v,(ValuationSubring.eq_of_le_of_ne_top _ le nt).symm.trans
    v.valuationSubringAtPrime_eq_valuationSubring⟩

lemma parameter (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A F]
    [IsFractionRing A F] (V : ValuationSubring F) (nt : V ≠ ⊤)
    (incl : ∀ x : A, algebraMap A F x ∈ V) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z*t ∈ V := by
  obtain ⟨v,rfl⟩ := center A V nt incl
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer F
  refine ⟨π⁻¹,?_,?_⟩
  · rw [Valuation.mem_valuationSubring_iff,map_inv₀,hπ,WithZero.exp_neg,inv_inv,
      ← WithZero.exp_zero,WithZero.exp_le_exp]
    decide
  intro z _ hz
  rw [Valuation.mem_valuationSubring_iff,map_inv₀] at hz
  rw [Valuation.mem_valuationSubring_iff,map_mul,map_inv₀,hπ,WithZero.exp_neg,inv_inv]
  have hn : v.valuation F z ≠ 0 := by intro e; simp [e] at hz
  rw [← WithZero.exp_log hn,← WithZero.exp_add,← WithZero.exp_zero,
    WithZero.exp_le_exp]
  rw [← WithZero.exp_log hn,← WithZero.exp_neg,← WithZero.exp_zero,
    WithZero.exp_le_exp] at hz
  omega

end ModelPlace


namespace ModelPlace

theorem finiteCover (A K : Type) [CommRing A] [IsDedekindDomain A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    [Algebra A F] [IsScalarTower A K F] (V : ValuationSubring F)
    (nt : V ≠ ⊤) (incl : ∀ x : A, algebraMap A F x ∈ V) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z*t ∈ V := by
  let C := integralClosure A F
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A K F C
  have : IsFractionRing C F :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K F C
  apply parameter C V nt
  intro x
  let i : A →+* V := (algebraMap A F).codRestrict V incl
  let : Algebra A V := i.toAlgebra
  have : IsScalarTower A V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : IsIntegral V x.val := IsIntegral.tower_top (R := A) x.property
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  change x.val ∈ V
  rw [← hy]
  exact y.property

lemma extend (A K : Type) [CommRing A] [IsDedekindDomain A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    (V : ValuationSubring F) (nt : V ≠ ⊤)
    (incl : ∀ x : A, algebraMap K F (algebraMap A K x) ∈ V) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z*t ∈ V := by
  let : Algebra A F := ((algebraMap K F).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact finiteCover A K V nt incl

theorem affineChart (K : Type) [Field K] [Algebra ℚ K] [CharZero K]
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    [Algebra ℚ F] [IsScalarTower ℚ K F] (V : ValuationSubring F)
    (nt : V ≠ ⊤) (R : Subalgebra ℚ F) (inc : ∀ x ∈ R, x ∈ V)
    (b : K) (gen : IntermediateField.adjoin ℚ ({b} : Set K) = ⊤)
    (hb : algebraMap K F b ∈ R) :
    ∃ t : F, t ∉ V ∧ ∀ z ∈ V, z⁻¹ ∉ V → z*t ∈ V := by
  let A := Algebra.adjoin ℚ ({b} : Set K)
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval (R := ℚ) b).rangeRestrict_surjective
  have : IsFractionRing A K := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin ℚ ({b} : Set K) := by rw [gen]; trivial
    obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,e⟩
  apply extend A K V nt
  have le : A ≤ R.comap (IsScalarTower.toAlgHom ℚ K F) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hb)
  exact fun x => inc _ (le x.property)

end ModelPlace

theorem Conjectures.CenterManuscripts.PlaceUniformizerInverse : (by
  classical
  exact let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (F : Type) [Field F] [Algebra ℚ F] => {v : V F | Nonempty (↥v.1 →ₐ[ℚ] ℚ)}; let genus := fun (F : Type) [Field F] [Algebra ℚ F] => let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank ℚ (A ⧸ B.comap A.subtype); let localParam := fun {F : Type} [Field F] [Algebra ℚ F] (v : V F) (t : F) => t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1; ∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], ∀ v ∈ R F, ∃ t : F, localParam v t) := by
  classical
  intro V R genus localParam F _ _ _ _ _ v _
  let W : ValuationSubring F := ⟨v.1.toSubring,v.2.2⟩
  have nt : W ≠ ⊤ := by
    intro h
    apply v.2.1
    apply top_unique
    intro z _
    change z ∈ W
    rw [h]
    trivial
  let X : RatFunc ℚ := RatFunc.X
  have gen : IntermediateField.adjoin ℚ ({X} : Set (RatFunc ℚ)) = ⊤ := by
    let std (K : Type) [Field K] := (inferInstance : Algebra K (RatFunc K))
    have aux (a : Algebra ℚ (RatFunc ℚ)) :
        @IntermediateField.adjoin ℚ _ (RatFunc ℚ) _ a {X} = ⊤ := by
      rw [Subsingleton.elim a (std ℚ)]
      exact RatFunc.adjoin_X (K := ℚ)
    exact aux _
  rcases v.2.2 (algebraMap (RatFunc ℚ) F X) with h|h
  · exact ModelPlace.affineChart _ W nt v.1 (fun _ hz => hz) X gen h
  have gen' : IntermediateField.adjoin ℚ ({X⁻¹} : Set (RatFunc ℚ)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have a := (IntermediateField.adjoin ℚ ({X⁻¹} : Set (RatFunc ℚ))).inv_mem
      (IntermediateField.mem_adjoin_simple_self ℚ X⁻¹)
    rwa [inv_inv] at a
  exact ModelPlace.affineChart _ W nt v.1 (fun _ hz => hz) X⁻¹ gen' (by rwa [map_inv₀])
