import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantProjectiveMatrices
import New.Derivatives.Vacuum.PhysicalCMNeutralModel
import Lib.Shimura.WeakNeron.ProperTorsion.AdditiveCriterion
import Lib.Shimura.WeakNeron.ProperTorsion.CocharacterQuotient

/-! # Completed models of the specified marked arithmetic fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory New New.Variety New.WeakNeron NumberField IsLocalRing
namespace ERH.CMReduction

/-- The unramified division tower of the given projective complex fibre yields
potential good reduction with the full order action at this finite place. -/
theorem completedModel_of_unramified_division (degree : ProperTorsion.AbelianTorsionDegree) {K : IntermediateField ℚ ℂ} [NumberField K] {E : Type} [Field E] [NumberField E]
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
    ModelDescent.HasCompleteGoodModelAt X v := by
  obtain ⟨T, _, hs, G, _, π, _, _, conn, dim, finish, B, counts⟩ :=
    neutral_special_torsion_of_unramified_division hp L emb u dim rank hv unram
  let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
  let V := A.comap F.val.toRingHom
  let κ := ResidueField V
  let f := specMap (residue V)
  let H := (Over.pullback f).obj G.Y
  have := hs.2.2.1
  have := G.qc
  have := G.sep
  have : IsSeparated H.hom := inferInstanceAs (IsSeparated (CategoryTheory.Limits.pullback.snd G.Y.hom f))
  have : QuasiCompact H.hom := inferInstanceAs (QuasiCompact (CategoryTheory.Limits.pullback.snd G.Y.hom f))
  have : GeometricallyConnected H.hom :=
    inferInstanceAs (GeometricallyConnected (CategoryTheory.Limits.pullback.snd G.Y.hom f))
  have char : (v.q : κ) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, V.valuation_lt_one_iff]
    apply comap_apply_lt_one_iff.mpr
    simpa using hv.valuation_q_lt_one
  have hpos : ringChar κ ≠ 0 := fun he => v.one_lt_q.ne_zero
    (zero_dvd_iff.mp (he ▸ (CharP.cast_eq_zero_iff κ (ringChar κ) v.q).mp char))
  have : Fact (ringChar κ).Prime := ⟨(CharP.char_is_prime_or_zero κ _).resolve_right hpos⟩
  have d := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (IsPullback.of_hasPullback G.Y.hom f) dim
  obtain ⟨m, ⟨hm, S, ht, hc⟩, hBm⟩ := counts.exists_gt B
  have pos : 0 < S.card := by
    by_contra! zero
    have : m ≠ 0 := fun e => hm (e ▸ Nat.cast_zero)
    rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at hc
    exact (pow_ne_zero _ this) (Nat.eq_zero_of_le_zero hc)
  exact finish (ProperTorsion.isProper_of_many_add_torsion ProperTorsion.cocharacterQuotient degree κ (ringChar κ) H
    _ d m hm S ht (hc.trans_lt (Nat.mul_lt_mul_of_pos_right hBm pos)))

/-- A prime-to-characteristic torsion bound for proper groups implies completed good
reduction for each place of the specified number-field descent. -/
theorem physicalCM_completedModel_of_torsion_bounds
    (degree : ProperTorsion.AbelianTorsionDegree)
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) (v : FinPlace K) :
    ModelDescent.HasCompleteGoodModelAt X v := by
  let _ := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom.toAlgebra
  have : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  have hv : IsPlaceOver (placeOver v) v := FinPlace.isPlaceOver_placeOver v
  have dim := ModelDescent.relativeDimension_of_complex_fibre X hp.isPullback (P.smoothOfRelativeDimension_cmVariety s)
  exact completedModel_of_unramified_division degree hp (P.cmVarietyBundle s) (P.isProjEmbedding_cmVarietyBundle s)
    (P.cmVarietyUniformisation s) dim (by simp [Module.finrank_fintype_fun_eq_card]) hv
    (physicalDivision_potentially_unramified P s hp dim hv)

/-- At each place of the specified descent of the physical CM group, a complete DVR
centred at that place carries an abelian scheme with the given full order action
and a Cartesian comparison with the original group. -/
theorem physicalCM_completedModel
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) (v : FinPlace K) :
    ModelDescent.HasCompleteGoodModelAt X v :=
  physicalCM_completedModel_of_torsion_bounds TorsionPolarization.abelianTorsionDegree P s hp v

end ERH.CMReduction
