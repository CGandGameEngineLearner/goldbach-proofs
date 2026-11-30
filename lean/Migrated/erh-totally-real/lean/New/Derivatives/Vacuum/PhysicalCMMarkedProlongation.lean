import New.Derivatives.Vacuum.PhysicalCMWeakNeron
import Lib.Shimura.WeakNeron.Birational.ModelMaps

/-! # One inertia field for projectivity and torsion of a specified marked descent -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory New New.Variety New.ModelDescent NumberField IsLocalRing
namespace ERH.CMReduction

private theorem projective_of_inclusion {K Ω O ι : Type} [Field K] [Field Ω] [Algebra K Ω] [CommRing O]
    {D F : IntermediateField K Ω} (le : D ≤ F) (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj O X]
    (L : LineBundle ((Over.pullback (specMap (algebraMap K D))).obj X).left ι)
    (emb : L.IsProjEmbedding ((Over.pullback (specMap (algebraMap K D))).obj X).hom) :
    let Y := (Over.pullback (specMap (algebraMap K F))).obj X
    ∃ N : LineBundle Y.left ι, N.IsProjEmbedding Y.hom := by
  let j := IntermediateField.inclusion le
  obtain ⟨u,hu,_⟩ := factor_linear_base_change (specMap j.toRingHom) (specMap (algebraMap K D))
    (spMap_comp_eq j.comp_algebraMap) (isGroupBaseChange_counit (O := O) (A := X) (specMap (algebraMap K F)))
  exact ⟨L.pull u.left,emb.of_isPullback hu.isPullback⟩

/-- Choose one inertia field on which the projective group has a weak Néron model
and all auxiliary division points are rational. -/
theorem marked_prolongation_of_unramified_division {K : IntermediateField ℚ ℂ} [NumberField K] {E : Type} [Field E] [NumberField E]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {C : Over (Spec (.of ℂ))} [IsAbelianScheme C] [ModuleObj (𝓞 E) C]
    {π : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X} (hp : IsGroupBaseChange (R := 𝓞 E) _ π)
    {ι : Type} [Finite ι] (L : LineBundle C.left ι) (emb : L.IsProjEmbedding C.hom)
    {V : Type} [FinComplexSpace V] (u : Uniformisation C V)
    {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom) (rank : Module.finrank ℂ V = g)
    [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace} (hv : IsPlaceOver A v)
    (unram : ∀ ℓ : ℕ, 0 < ℓ → A.valuation (ℓ : Ω) = 1 →
      ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
        ∀ σ : Gal(Ω/T), σ ∈ inertiaGroup Gal(Ω/T) A →
          ∀ n : ℕ, divisionGalois (O := 𝓞 E) X (ℓ ^ (n + 1)) (σ.restrictScalars K) = 1) :
    ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
      let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
      let V := A.comap F.val.toRingHom
      let Y := (Over.pullback (specMap (algebraMap K F))).obj X
      WeakNeron.SH V F ∧
      {m : ℕ | (m : ResidueField V) ≠ 0 ∧ Nat.card {x : 𝟙_ _ ⟶ Y // m • x = 0} =
        m ^ (2 * g)}.Infinite ∧
      (∃ (ι : Type) (_ : Finite ι) (N : LineBundle Y.left ι), N.IsProjEmbedding Y.hom) ∧
      ∃ (n : ℕ) (M : Fin n → WeakNeron.Model V Y),
        (∀ i, (M i).Irr) ∧ WeakNeron.HasWeakNeronLifting M := by
  obtain ⟨D,finD,L,emb⟩ := exists_projective_finite_baseChange X C hp L emb Ω
  let ℓ := v.q + 1
  have hℓ : 1 < ℓ := by have := v.one_lt_q; dsimp [ℓ]; omega
  have unit : A.valuation (ℓ : Ω) = 1 := by
    rw [show (ℓ : Ω) = v.q + 1 by simp [ℓ],
      A.valuation.map_add_eq_of_lt_right (by simpa using hv.valuation_q_lt_one), map_one]
  obtain ⟨T,finT,fixed⟩ := unram ℓ (by omega) unit
  let U := T ⊔ D
  have fin : FiniteDimensional K U := IntermediateField.finiteDimensional_sup _ _
  let H := inertiaGroup Gal(Ω/U) A
  let F := (IntermediateField.fixedField H).restrictScalars K
  let V := A.comap F.val.toRingHom
  let Y := (Over.pullback (specMap (algebraMap K F))).obj X
  have : NumberField U := NumberField.of_module_finite K U
  have : IsGalois K Ω := {}
  obtain ⟨w,hw⟩ := exists_isPlaceOver_of_val_ne_one U (x := (v.q : Ω))
    (Nat.cast_ne_zero.mpr v.one_lt_q.ne_zero) hv.valuation_q_lt_one.ne
  have hs : WeakNeron.SH V F := ⟨hw.isDiscreteValuationRing_inertiaField,
    henselianLocalRing_inertiaField (K := U) A, hw.isAlgClosed_residue_inertiaField, inferInstance⟩
  have hUF : U ≤ F := fun x hx =>
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ => σ.commutes (⟨x,hx⟩ : U)
  obtain ⟨N,hN⟩ := projective_of_inclusion (O := 𝓞 E) ((show D ≤ U from le_sup_right).trans hUF) X L emb
  have := hs.1
  have := hs.2.2.1
  have := hs.2.2.2
  refine ⟨U,fin,hs,?_,⟨_,inferInstance,N,hN⟩,WeakNeron.exists_weakNeron V F inferInstance Y
    (inferInstanceAs (Smooth (pullback.snd X.hom (specMap (algebraMap K F))))) hN⟩
  have inj : Function.Injective (fun n : ℕ => ℓ ^ (n+1)) := fun _ _ e => by
    have := pow_right_injective₀ (by omega : 0 < ℓ) hℓ.ne' e
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  let m := ℓ ^ (n+1)
  have hm : 0 < m := pow_pos (by omega : 0 < ℓ) _
  have bij : Function.Bijective (divisionMap (O := 𝓞 E) X F.val m) := by
    refine ⟨divisionMap_injective X F.val m, fun x => (division_fixedField X dim U H m hm x).mp ?_⟩
    intro σ hσ
    let j := IntermediateField.inclusion (show T ≤ U from le_sup_left)
    let τ : Gal(Ω/T) := { σ.toRingEquiv with commutes' := fun t => σ.commutes (j t) }
    exact LinearMap.congr_fun (fixed τ hσ n) x
  refine ⟨?_,(card_baseChange_torsion (O := 𝓞 E) (L := F) X m).trans
    ((Nat.card_congr (Equiv.ofBijective _ bij)).trans (card_geometric_division_of_uniformisation hp u dim rank Ω m hm))⟩
  change ((ℓ ^ (n+1) : ℕ) : ResidueField V) ≠ 0
  rw [Nat.cast_pow]
  apply pow_ne_zero
  intro hz
  rw [← map_natCast (residue V), residue_eq_zero_iff, V.valuation_lt_one_iff] at hz
  have small := comap_apply_lt_one_iff.mp hz
  change A.valuation (F.val ((ℓ : V) : F)) < 1 at small
  simp [unit] at small

/-- For the given marked descent and the given prolongation of a finite place, the
same inertia field carries a projective embedding, all the required rational torsion,
and a weak Néron family of the specified base change. -/
theorem physicalCM_marked_prolongation {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) X.hom)
    [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace} (hA : IsPlaceOver A v) :
    ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
      let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
      let V := A.comap F.val.toRingHom
      let Y := (Over.pullback (specMap (algebraMap K F))).obj X
      WeakNeron.SH V F ∧
      {m : ℕ | (m : ResidueField V) ≠ 0 ∧ Nat.card {x : 𝟙_ _ ⟶ Y // m • x = 0} =
        m ^ (2 * Fintype.card (InfinitePlace (P.E s)))}.Infinite ∧
      (∃ (ι : Type) (_ : Finite ι) (N : LineBundle Y.left ι), N.IsProjEmbedding Y.hom) ∧
      ∃ (n : ℕ) (M : Fin n → WeakNeron.Model V Y),
        (∀ i, (M i).Irr) ∧ WeakNeron.HasWeakNeronLifting M :=
  marked_prolongation_of_unramified_division hp (P.cmVarietyBundle s) (P.isProjEmbedding_cmVarietyBundle s)
    (P.cmVarietyUniformisation s) dim (by simp [Module.finrank_fintype_fun_eq_card]) hA
    (physicalDivision_potentially_unramified P s hp dim hA)

end ERH.CMReduction
