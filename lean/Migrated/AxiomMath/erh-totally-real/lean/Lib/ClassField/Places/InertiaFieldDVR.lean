import Lib.ClassField.Places.DecompositionCompletion

/-! # Discreteness of the valuation on the inertia field -/

noncomputable section
namespace New

variable {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  {v : FinPlace K} {A : ClosurePlace}

/-- The inertia field of a finite place has discrete value group. A
uniformiser of the number field generates it, because every inertia-fixed
element has integral normalized order. -/
theorem IsPlaceOver.isDiscreteValuationRing_inertiaField (h : IsPlaceOver A v) :
    IsDiscreteValuationRing (A.comap (IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)).val.toRingHom) := by
  let F := IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)
  let w := A.valuation.comap F.val.toRingHom
  obtain ⟨π,hπ,hu⟩ := h.exists_uniformiser Gal(Ω/K)
  let π' := π.map (algebraMap K F).toMonoidHom
  let γ := π'.map w.toMonoidWithZeroHom.toMonoidHom
  have : Valuation.IsRankOneDiscrete w := by
    refine ⟨⟨γ,le_antisymm ?_ ?_,?_⟩⟩
    · apply Subgroup.zpowers_le.mpr
      exact MonoidWithZeroHom.mem_valueGroup _ ⟨(π' : F),rfl⟩
    · intro z hz
      have mem : (z : A.ValueGroup) ∈ Set.range w := by
        have im : (z : A.ValueGroup) ∈ Units.val '' w.valueGroup := ⟨z,hz,rfl⟩
        rw [MonoidWithZeroHom.valueGroup_eq_range] at im
        exact im.1
      obtain ⟨x,hx⟩ := mem
      have nx : x ≠ 0 := fun e ↦ z.ne_zero (hx.symm.trans (e ▸ map_zero w))
      let y : DiscreteUnits Ω := Additive.ofMul ((Units.mk0 x nx).map F.val.toMonoidHom)
      obtain ⟨n,hn⟩ := h.exists_ordRat_eq_intCast (Γ := Gal(Ω/K)) (x := y) fun σ hσ ↦
        Units.ext ((IntermediateField.mem_fixedField_iff _ _).mp x.property σ hσ)
      have ord := (hu.valuation_pow_eq_zpow_iff_mul_ordRat_eq (h.isLocalGalois_decompGroup Gal(Ω/K)) (x := y) 1 n).mpr
        (by rw [h.ordRat_fixedFieldOf_decompGroup Gal(Ω/K),hn]; simp)
      refine ⟨n,Units.ext ?_⟩
      rw [Units.val_zpow_eq_zpow_val, ← hx]
      rw [pow_one] at ord
      exact ord.symm
    · change w (π' : F) < 1
      exact (h.isUniformiser_iff.mpr hπ).valuationVia_lt_one
  have eqV : A.comap F.val.toRingHom = w.valuationSubring :=
    SetLike.ext fun x ↦ (A.valuation_le_one_iff _).symm
  rw [show A.comap (IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)).val.toRingHom = w.valuationSubring from eqV]
  exact w.valuationSubring_isDiscreteValuationRing

end New
