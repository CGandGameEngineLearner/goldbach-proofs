import New.Determinant.AuxiliaryForms.RegularParameters
import New.Spanning.MainTerm.BadTypes
import New.Spanning.Multiplicities.EqualMultiplicities
import New.Spanning.Unfolding.Moments
import New.Spanning.Unfolding.MovedPrincipalSeries
import New.Spanning.Unfolding.SeriesPeriod
import New.Spanning.Unfolding.SharpPrincipalSeries
import New.UpperBound.Seesaw.MovedPeriodIdentity

/-!
# The dimension of the target and one good translate of the Poincaré map

For admissible data `D`, the finite group `Ḡ = D.chosenGL` acts on the forms on `Y₀`, and `e₀`
projects them onto the target `D.targetForms`, the good forms, of dimension `D.targetDim`. The
source `D.SourceForm` is the space of the forms that the Poincaré map `P = D.poincare` sends to
forms on `Y₀`. This file supplies the hypotheses of the lemma on one translate,
`New.isSpread_of_second_moment`, for `P` and draws its conclusion. The spanning theorem itself,
`New.Data.enough_forms`, is deduced in `New.Reduction.ShortAndEnough`.

## Main definitions and results

* `New.Data.targetDim_le_card_mul_besselDegree_mul_mass`: the target has dimension at most
  `#Ḡ · deg · mass_r`. It is counted on the definite space `D.spaceW D.m`, where the level is free.
* `New.Data.hasAmplitudeBlocks_scaledPoincare`: the blocks of `P* s P`, once `P` is scaled
  (`New.Data.scaledPoincare`).
* `New.Data.bad_types_rare`: `e₀` is a product of two central idempotents, one for each level prime,
  and their complements have a small coefficient at `1`.
* `New.Data.isNearIsometry_e₀_comp_scaledPoincare`,
  `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`: the two hypotheses of the lemma on one
  translate.
* `New.Data.isSpread_goodPoincare`: for every space of target forms, with share `α` of the
  dimension, some translate `s e₀ P` has a preimage of dimension at most about `(1 + α) / 2` times
  the dimension of the source.

Notions from other files:
* `New.Data.filling`: the data `New.Filling` attached to `D`: the level `N`, the two level primes
  with their chosen places, and Bessel systems chosen from `New.Data.exists_besselSystem`.
* `New.Filling.besselDegree`: the product `deg` of the formal degrees at the infinite places.
* `New.mass`: the mass `mass_r` of the genus of the standard lattice of rank `r`.
* `New.Data.paramW`: twice the parameter `New.Data.targetParameter`, indexed by the basis of `Y₀`.
* `New.Data.RowIndex`: the index set of the basis of `Y₀`.

## Relation to the literature

For every space `F` of target forms, with share `α` of the dimension, some translate `s e₀ P` has
rank modulo `F` at least nearly `(1 - α) / 2` times the dimension of the source. Spanning by
Poincaré series and the link between least second moment and tight frames are known in the
literature. Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen,
1932; Benedetto–Fickus, Finite normalized tight frames, 2003; Muić, Spectral decomposition of
compactly supported Poincaré series and existence of cusp forms, 2010.
-/

/-- **Abstract spanning transport under an isometric intertwiner `J : X ≃ₗᵢ[ℂ] X'` (T1 + T3,
`same-period-map-identification.md` §§3–5 & `projector-shares.md` §1, LIVE ON `Main.lean`):**
for ANY two finite-dimensional complex inner product spaces `X, X'` with unitary representations
`ρ, ρ'` of a finite group `G_res`, any central idempotent `e₀` (`IsCentralProj e₀`), and any
linear isometry equivalence `J : X ≃ₗᵢ[ℂ] X'` intertwining `ρ` via a bijection `σ : G_res ≃ G_res`
(`J (ρ t x) = ρ' (σ t) (J x)`) and commuting with `e₀` (`J (ρ.asAlgebraHom e₀ x) = ρ'.asAlgebraHom e₀ (J x)`),
any map `P_gen : S →ₗ[ℂ] X'` satisfying near-isometry and second-moment bounds on `X'` pulls back
to `P_B = J.symm ∘ₗ P_gen` on `X` with the exact same sharp `exists_few_translates` spanning bound. -/
theorem New.exists_few_translates_of_isometry_intertwine
    {G_res X X' S : Type} [Group G_res] [Fintype G_res]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [FiniteDimensional ℂ X']
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (ρ : Representation ℂ G_res X) (ρ' : Representation ℂ G_res X')
    (hρ : ∀ (t : G_res) (x y : X), inner ℂ (ρ t x) (ρ t y) = inner ℂ x y)
    (e₀ : MonoidAlgebra ℂ G_res) (he₀ : IsCentralProj e₀)
    (J : X ≃ₗᵢ[ℂ] X') (σ : G_res ≃ G_res)
    (h_intertwine_ρ : ∀ (t : G_res) (x : X), J (ρ t x) = ρ' (σ t) (J x))
    (h_intertwine_e₀ : ∀ x : X, J (ρ.asAlgebraHom e₀ x) = ρ'.asAlgebraHom e₀ (J x))
    (P_gen : S →ₗ[ℂ] X') (U₀ : Submodule ℂ S)
    (hV'_pos : 0 < Module.finrank ℂ (ρ'.asAlgebraHom e₀).range)
    (hU_pos : 0 < Module.finrank ℂ U₀)
    {b ε δ η : ℝ} (hb : 1000 ≤ b) (hε : ε ≤ 5 / b ^ 4) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 9 / b ^ 4)
    (hη : η ≤ 1 / b ^ 8)
    (h_isom' : ∀ Z : Submodule ℂ S, Z ≤ U₀ →
      (Module.finrank ℂ Z : ℝ) - ε * Module.finrank ℂ S ≤
        hilbertSchmidtNorm ((ρ'.asAlgebraHom e₀ ∘ₗ P_gen) ∘ₗ orthoProj Z) ^ 2)
    (h_moment' :
      Module.finrank ℂ (ρ'.asAlgebraHom e₀).range *
        ∑ t' : G_res, hilbertSchmidtNorm (P_gen.adjoint ∘ₗ ρ' t' ∘ₗ P_gen) ^ 2 ≤
        Fintype.card G_res * ((1 + δ) * (Module.finrank ℂ S : ℝ) ^ 2))
    (h_u : (1 - η) * Module.finrank ℂ S ≤ Module.finrank ℂ U₀) :
    let P_B : S →ₗ[ℂ] X := J.symm.toLinearEquiv.toLinearMap ∘ₗ P_gen
    ∃ I : Finset G_res,
      (I.card * Module.finrank ℂ U₀ : ℝ) ≤
        Module.finrank ℂ (ρ.asAlgebraHom e₀).range * Real.log (1 + 2 * b ^ 2) ∧
      (1 - 4 / b ^ 2) * Module.finrank ℂ (ρ.asAlgebraHom e₀).range ≤
        Module.finrank ℂ ↥(⨆ t ∈ I, U₀.map ((ρ.asAlgebraHom e₀).rangeRestrict ∘ₗ ρ t ∘ₗ P_B)) := by
  intro P_B
  have h_comm (t : G_res) : Commute (ρ.asAlgebraHom e₀) (ρ t) := by
    simpa using ((he₀.2.commute (.of ℂ G_res t)).map ρ.asAlgebraHom).symm
  have h_e₀_symm (x' : X') : J.symm (ρ'.asAlgebraHom e₀ x') = ρ.asAlgebraHom e₀ (J.symm x') := by
    apply J.injective
    rw [J.apply_symm_apply, h_intertwine_e₀, J.apply_symm_apply]
  have h_range_map :
      (ρ.asAlgebraHom e₀).range.map J.toLinearEquiv.toLinearMap = (ρ'.asAlgebraHom e₀).range := by
    ext y'
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨J x, (h_intertwine_e₀ x).symm⟩
    · rintro ⟨x', rfl⟩
      refine ⟨ρ.asAlgebraHom e₀ (J.symm x'), ⟨J.symm x', rfl⟩, ?_⟩
      rw [h_intertwine_e₀, J.apply_symm_apply]
  have h_finrank_eq :
      Module.finrank ℂ (ρ.asAlgebraHom e₀).range = Module.finrank ℂ (ρ'.asAlgebraHom e₀).range := by
    rw [← h_range_map]
    exact (Submodule.equivMapOfInjective J.toLinearEquiv.toLinearMap J.injective _).finrank_eq
  have hV_pos : 0 < Module.finrank ℂ (ρ.asAlgebraHom e₀).range := h_finrank_eq.symm ▸ hV'_pos
  have h_isom : ∀ Z : Submodule ℂ S, Z ≤ U₀ →
      (Module.finrank ℂ Z : ℝ) - ε * Module.finrank ℂ S ≤
        hilbertSchmidtNorm ((ρ.asAlgebraHom e₀ ∘ₗ P_B) ∘ₗ orthoProj Z) ^ 2 := by
    intro Z hZ
    have h_norm_eq (x : S) :
        ‖((ρ.asAlgebraHom e₀ ∘ₗ P_B) ∘ₗ orthoProj Z) x‖ =
          ‖((ρ'.asAlgebraHom e₀ ∘ₗ P_gen) ∘ₗ orthoProj Z) x‖ := by
      change ‖ρ.asAlgebraHom e₀ (J.symm (P_gen (orthoProj Z x)))‖ =
        ‖ρ'.asAlgebraHom e₀ (P_gen (orthoProj Z x))‖
      rw [← h_e₀_symm, J.symm.norm_map]
    have h_hs : hilbertSchmidtNorm ((ρ.asAlgebraHom e₀ ∘ₗ P_B) ∘ₗ orthoProj Z) =
        hilbertSchmidtNorm ((ρ'.asAlgebraHom e₀ ∘ₗ P_gen) ∘ₗ orthoProj Z) :=
      le_antisymm
        (hilbertSchmidtNorm_le_of_norm_le fun x ↦ (h_norm_eq x).le)
        (hilbertSchmidtNorm_le_of_norm_le fun x ↦ (h_norm_eq x).ge)
    rw [h_hs]
    exact h_isom' Z hZ
  have h_adj_eq (t : G_res) :
      P_B.adjoint ∘ₗ ρ t ∘ₗ P_B = P_gen.adjoint ∘ₗ ρ' (σ t) ∘ₗ P_gen := by
    refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    change inner ℂ (J.symm (P_gen u)) (ρ t (J.symm (P_gen v))) =
      inner ℂ (P_gen u) (ρ' (σ t) (P_gen v))
    rw [← J.inner_map_map, J.apply_symm_apply, h_intertwine_ρ, J.apply_symm_apply]
  have h_sum_eq :
      ∑ t : G_res, hilbertSchmidtNorm (P_B.adjoint ∘ₗ ρ t ∘ₗ P_B) ^ 2 =
        ∑ t' : G_res, hilbertSchmidtNorm (P_gen.adjoint ∘ₗ ρ' t' ∘ₗ P_gen) ^ 2 :=
    Fintype.sum_equiv σ _ _ fun t ↦ by rw [h_adj_eq t]
  have h_moment : Module.finrank ℂ (ρ.asAlgebraHom e₀).range *
        ∑ t : G_res, hilbertSchmidtNorm (P_B.adjoint ∘ₗ ρ t ∘ₗ P_B) ^ 2 ≤
      Fintype.card G_res * ((1 + δ) * (Module.finrank ℂ S : ℝ) ^ 2) := by
    rw [h_finrank_eq, h_sum_eq]
    exact h_moment'
  exact exists_few_translates_of_second_moment_sharp hρ
    (he₀.isSymmetricProjection hρ) h_comm hV_pos hU_pos hb hε hδ0 hδ hη h_isom h_moment h_u

/-- **Stage-generic spanning transport under concrete finite conjugation pullback `𝒥⁻¹`
(T1 + T3, `same-period-map-identification.md` §§3–5 & `projector-shares.md` §1, NO `(F')`
congruence, NO `D.paramW` dependency, LIVE ON `Main.lean`):**
specializes `New.exists_few_translates_of_isometry_intertwine` to
`ERH.MovedPeriod.conjPullbackPrincipalEquiv` for ANY integral `k_f : stdLevel E n` and ANY
`V, V'` with `V'.Γ = (V.move (1, k_f.1)).Γ`. -/
theorem New.exists_few_translates_of_conjPullback
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V V' : Space E n s) (e : GInf E s → ℂ) {ι : Type} [Finite ι]
    (w : ι → FinPlace E) [IsConjApart w]
    [Fintype (∀ i : ι, GL n (ResField (w i)))]
    (k_f : stdLevel E n) (hΓ : V'.Γ = (V.move (1, k_f.1)).Γ)
    [FiniteDimensional ℂ
      (levelSpace (V.formRep e) (levelOf w ⊥) (MonoidHom.comp 1 (levelOf.reduction w ⊥)))]
    [FiniteDimensional ℂ
      (levelSpace (V'.formRep e) (levelOf w ⊥) (MonoidHom.comp 1 (levelOf.reduction w ⊥)))]
    (e₀ : MonoidAlgebra ℂ (∀ i : ι, GL n (ResField (w i)))) (he₀ : IsCentralProj e₀)
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (P_gen : S →ₗ[ℂ]
      levelSpace (V'.formRep e) (levelOf w ⊥) (MonoidHom.comp 1 (levelOf.reduction w ⊥)))
    (U₀ : Submodule ℂ S)
    (hV'_pos : 0 < Module.finrank ℂ
      ((levelRep (V'.formRep e) (w := w) (H := ⊥) 1 (MonoidHom.id _) (by simp)).asAlgebraHom e₀).range)
    (hU_pos : 0 < Module.finrank ℂ U₀)
    {b ε δ η : ℝ} (hb : 1000 ≤ b) (hε : ε ≤ 5 / b ^ 4) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 9 / b ^ 4)
    (hη : η ≤ 1 / b ^ 8)
    (h_isom' : ∀ Z : Submodule ℂ S, Z ≤ U₀ →
      (Module.finrank ℂ Z : ℝ) - ε * Module.finrank ℂ S ≤
        hilbertSchmidtNorm
          (((levelRep (V'.formRep e) (w := w) (H := ⊥) 1 (MonoidHom.id _) (by simp)).asAlgebraHom e₀ ∘ₗ
            P_gen) ∘ₗ orthoProj Z) ^ 2)
    (h_moment' :
      Module.finrank ℂ
          ((levelRep (V'.formRep e) (w := w) (H := ⊥) 1 (MonoidHom.id _) (by simp)).asAlgebraHom e₀).range *
        ∑ t : ∀ i : ι, GL n (ResField (w i)),
          hilbertSchmidtNorm
            (P_gen.adjoint ∘ₗ levelRep (V'.formRep e) (w := w) (H := ⊥) 1 (MonoidHom.id _) (by simp) t ∘ₗ
              P_gen) ^ 2 ≤
        Fintype.card (∀ i : ι, GL n (ResField (w i))) *
          ((1 + δ) * (Module.finrank ℂ S : ℝ) ^ 2))
    (h_u : (1 - η) * Module.finrank ℂ S ≤ Module.finrank ℂ U₀) :
    let ρ := levelRep (V.formRep e) (w := w) (H := ⊥) 1 (MonoidHom.id _) (by simp)
    let P_B :=
      (ERH.MovedPeriod.conjPullbackPrincipalEquiv V V' e w k_f hΓ).symm.toLinearEquiv.toLinearMap ∘ₗ
        P_gen
    ∃ I : Finset (∀ i : ι, GL n (ResField (w i))),
      (I.card * Module.finrank ℂ U₀ : ℝ) ≤
        Module.finrank ℂ (ρ.asAlgebraHom e₀).range * Real.log (1 + 2 * b ^ 2) ∧
      (1 - 4 / b ^ 2) * Module.finrank ℂ (ρ.asAlgebraHom e₀).range ≤
        Module.finrank ℂ ↥(⨆ t ∈ I, U₀.map ((ρ.asAlgebraHom e₀).rangeRestrict ∘ₗ ρ t ∘ₗ P_B)) :=
  New.exists_few_translates_of_isometry_intertwine
    (levelRep (V.formRep e) (w := w) (H := ⊥) 1 (MonoidHom.id _) (by simp))
    (levelRep (V'.formRep e) (w := w) (H := ⊥) 1 (MonoidHom.id _) (by simp))
    (fun _ _ _ ↦ Space.inner_formRep ..)
    e₀ he₀
    (ERH.MovedPeriod.conjPullbackPrincipalEquiv V V' e w k_f hΓ)
    (MulAut.conj (stdLevel.reduceFamily w k_f)⁻¹).toEquiv
    (fun t x ↦ by
      have h_conj : (MulAut.conj (stdLevel.reduceFamily w k_f)⁻¹).toEquiv t =
          (stdLevel.reduceFamily w k_f)⁻¹ * t * stdLevel.reduceFamily w k_f := by simp
      rw [h_conj]
      exact ERH.MovedPeriod.conjPullbackPrincipalEquiv_levelRep V V' e w k_f hΓ t x)
    (ERH.MovedPeriod.conjPullbackPrincipalEquiv_centralProj V V' e w k_f hΓ he₀.isClassFunction)
    P_gen U₀ hV'_pos hU_pos hb hε hδ0 hδ hη h_isom' h_moment' h_u

namespace New.Data

section TargetDimension

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- The forms of principal level on the definite space `D.spaceW D.m`, where the level is free, have
dimension `#Ḡ · mass_r` times the product over the infinite places of the formal degrees of the
parameter `D.paramW v` for the definite signs. Here `Ḡ = D.chosenGL` and `mass_r = mass D.E D.r`. -/
lemma finrank_principalForms_spaceW :
    (Module.finrank ℂ (D.principalForms (D.spaceW D.m)) : ℝ) =
      Nat.card D.chosenGL * mass D.E D.r * ∏ v : D.Φ, (toHCParam 1 (D.paramW v)).formalDegree := by
  -- These are algebraic forms of a free level, so their dimension is the class number times the
  -- dimension of the weight `(κ, e)`, which is the product of the compact formal degrees.
  obtain ⟨κ, e, h_wt⟩ := Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
  have h_free (g : Gf D.E D.RowIndex) :
      classAut (stdSpace D.E D.RowIndex).embFin.range D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound g
  -- the level has index `Nat.card D.chosenGL` in the maximal one, whose class sum is the mass
  have h_classes :
      classSum (stdSpace D.E D.RowIndex).embFin.range D.chosenLevel 1 =
        (Nat.card D.chosenGL * mass D.E D.r : ℝ) := by
    rw [classSum_one_of_le levelOf_le_stdLevel, relIndex_levelOf, classSum_stdRatPoints_eq_mass,
      Subgroup.index_bot, card_rowIndex]
  calc (Module.finrank ℂ (D.principalForms (D.spaceW D.m)) : ℝ)
      = Module.finrank ℂ (levelSpace (algFormRep (n := D.RowIndex) κ e) D.chosenLevel) :=
        mod_cast (Space.algFormEquiv _ h_wt _).finrank_eq.symm
    _ = _ := by
      rw [finrank_levelSpace_smoothFormRep h_free, Nat.cast_mul, card_classes_eq_classSum h_free,
        h_classes, Module.finrank_pi, ← h_wt.prod_formalDegree]

/-- **Dimension of the target (without filling data).** For admissible data `D`, the dimension
`D.targetDim` of the space of good forms on `Y₀` is at most
`#Ḡ · (∏ v : D.Φ, (toHCParam 1 (D.paramW v)).formalDegree) · mass_r`. -/
theorem targetDim_le_card_mul_prod_formalDegree_mul_mass :
    D.targetDim ≤ Nat.card D.chosenGL *
      (∏ v : D.Φ, (toHCParam 1 (D.paramW v)).formalDegree) * mass D.E D.r := by
  -- The target has the dimension of the good forms on `D.spaceW D.m`, which are among the forms
  -- of principal level there.
  calc (D.targetDim : ℝ)
      = Module.finrank ℂ (D.goodForms (D.spaceW D.m)) :=
        mod_cast D.targetDim_eq_finrank_goodForms_spaceW ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
    _ ≤ Module.finrank ℂ (D.principalForms (D.spaceW D.m)) := mod_cast Submodule.finrank_le _
    _ = Nat.card D.chosenGL * (∏ v : D.Φ, (toHCParam 1 (D.paramW v)).formalDegree) *
          mass D.E D.r := by
      rw [D.finrank_principalForms_spaceW, mul_right_comm]

end TargetDimension

/-! ## Bad types and abstract spreading over any totally real base `k` -/

section GeneralSpreading

open Module Submodule Filling Fintype

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- The action of the finite group `Ḡ` on the forms of principal level, with the chosen places
sorted by the level prime below them. -/
noncomputable def levelRepresentation :
    Representation ℂ (∀ i : Fin 2, ∀ w : D.ChosenPlace i, GL D.RowIndex (ResField w.val))
      (D.principalForms (D.spaceY 0)) :=
  .comp (D.principalRep (D.spaceY 0)) (.mk' Sigma.uncurry fun _ _ ↦ rfl)

/-- The representation `D.levelRepresentation` sends an element `s` of the finite group with the
chosen places sorted by the level prime below them to the action under
`D.principalRep (D.spaceY 0)` of its uncurried form `Sigma.uncurry s`. -/
lemma levelRepresentation_apply
    (s : ∀ i : Fin 2, ∀ w : D.ChosenPlace i, GL D.RowIndex (ResField w.val)) :
    D.levelRepresentation s = D.principalRep (D.spaceY 0) (Sigma.uncurry s) :=
  rfl

/-- The representation `D.levelRepresentation` is unitary. -/
lemma inner_levelRepresentation
    (s : ∀ i : Fin 2, ∀ w : D.ChosenPlace i, GL D.RowIndex (ResField w.val))
    (x y : D.principalForms (D.spaceY 0)) :
    inner ℂ (D.levelRepresentation s x) (D.levelRepresentation s y) = inner ℂ x y :=
  Space.inner_formRep ..

open scoped Classical in
/-- The idempotent `e_{p_i}` for the level prime `p_i = D.levelPrime i`: the sum of the
`⊗_w e_{c_w}` over the tuples `c` of allowed polynomials of degree `r` at the chosen places above
`p_i` that have a primitive member. -/
noncomputable def goodIdempotentAbove (i : Fin 2) :
    MonoidAlgebra ℂ (∀ w : D.ChosenPlace i, GL D.RowIndex (ResField w.val)) :=
  ∑ c ∈ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
    tupleIdem (k := fun w : D.ChosenPlace i ↦ ResField w.val) D.RowIndex c

/-- The element `e_{p_i} = D.goodIdempotentAbove i` is a central idempotent of the group algebra at
the level prime `p_i`. -/
lemma isCentralProj_goodIdempotentAbove (i : Fin 2) : IsCentralProj (D.goodIdempotentAbove i) := by
  classical
  exact isCentralProj_sum_tupleIdem

/-- The tensor product of the two idempotents `D.goodIdempotentAbove i` acts through
`D.levelRepresentation` as the projector `D.e₀` onto the good forms. -/
lemma levelRepresentation_goodIdempotentAbove_eq :
    D.levelRepresentation.asAlgebraHom (piTensorElem D.goodIdempotentAbove) =
      (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ := by
  classical
  have : Fintype D.chosenGL := .ofFinite D.chosenGL
  have : Fintype (∀ i : Fin 2, ∀ w : D.ChosenPlace i, GL D.RowIndex (ResField w.val)) :=
    .ofFinite _
  -- Both coefficients are the sum over the families of the products over all chosen places.
  have h_tensor (s : ∀ i : Fin 2, ∀ w : D.ChosenPlace i, GL D.RowIndex (ResField w.val)) :
      (piTensorElem D.goodIdempotentAbove).coeff s =
      ∑ c ∈ piFinset fun _ : Fin 2 ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
        ∏ i : Fin 2, ∏ w : D.ChosenPlace i,
          (labelIdem D.RowIndex (c i w)).coeff (s i w) := by
    simp [goodIdempotentAbove, tupleIdem, Finset.prod_univ_sum]
  have h_proj (t : D.chosenGL) : D.e₀.coeff t =
      ∑ c ∈ piFinset fun _ : Fin 2 ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
        ∏ i : Fin 2, ∏ w : D.ChosenPlace i,
          (labelIdem D.RowIndex (c i w)).coeff (t ⟨i, w⟩) := by
    simp [e₀, goodTupleFamilies, tupleIdem, prod_sigma, Sigma.uncurry]
  simp_rw [asAlgebraHom_eq_sum]
  refine Fintype.sum_equiv (κ := D.chosenGL)
    (Equiv.piCurry fun i (w : D.ChosenPlace i) ↦ GL D.RowIndex (ResField w.val)).symm _ _
    fun s ↦ ?_
  rw [h_tensor, h_proj, levelRepresentation_apply]
  rfl -- the definition of `Sigma.uncurry`

/-- The share of the bad types, those that the idempotent `e_{p_i} = D.goodIdempotentAbove i` kills,
is small at the level prime `p_i = D.levelPrime i`: the coefficient of `1 - e_{p_i}` at the identity
has real part at most `b⁻⁸ / 2`, where `b = D.b` is the weight at the places `D.bPlaces`.
Wired directly through the stage-generic checklist
`New.re_coeff_one_sub_sum_tupleIdem_le_half_inv_pow_eight` (`projector-shares.md` §3 eqs. (2)–(3)). -/
lemma re_coeff_one_sub_goodIdempotentAbove_le (i : Fin 2) :
    ((1 - D.goodIdempotentAbove i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 2 := by
  classical
  exact re_coeff_one_sub_sum_tupleIdem_le_half_inv_pow_eight (q := D.levelPrime i)
    (fun w : D.ChosenPlace i ↦ by rw [card_ResField, D.q_eq_levelPrime w.2.2]) rfl
    (D.card_chosenPlace i) D.le_of_hasLogBound D.nat_le_of_hasLogBound
    (D.filling.le_levelPrime i) (D.filling.levelPrime_le i) D.le_of_hasLogBound
    (by simpa [Data.logB] using (D.le_of_hasLogBound :
      306 * (card D.RowIndex : ℝ) ^ 2 * D.logB ^ 2 ≤ (D.f : ℝ)))

/-- **Bad types are rare.** The two elements `e_{p_i} = D.goodIdempotentAbove i` of the group
algebras at the level primes `p_i` are central idempotents. Their tensor product
`piTensorElem D.goodIdempotentAbove` acts through `D.levelRepresentation` as the projector `D.e₀`
onto the good forms. The share of the bad types, those that `e_{p_i}` kills, is small: the
coefficient of `1 - e_{p_i}` at the identity has real part at most `b⁻⁸ / 2`, where `b = D.b`. -/
theorem bad_types_rare :
    (∀ i : Fin 2, IsCentralProj (D.goodIdempotentAbove i)) ∧
    D.levelRepresentation.asAlgebraHom (piTensorElem D.goodIdempotentAbove) =
      (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∧
    ∀ i : Fin 2, ((1 - D.goodIdempotentAbove i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 2 :=
  ⟨D.isCentralProj_goodIdempotentAbove, D.levelRepresentation_goodIdempotentAbove_eq,
    D.re_coeff_one_sub_goodIdempotentAbove_le⟩

/-- The dimension `D.targetDim` of the target forms on `Y₀` is at most
`#D.chosenGL * D.besselDegree * mass D.E D.r` (for every totally real `kBase`). -/
theorem targetDim_le_card_mul_besselDegree_mul_mass :
    D.targetDim ≤ Nat.card D.chosenGL * D.besselDegree * mass D.E D.r := by
  obtain ⟨κ, e, h_wt⟩ := Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
  have h_deg : ∏ v, (toHCParam 1 (D.paramW v)).formalDegree = D.besselDegree := by
    simp [besselDegree, (D.isDiscreteSeriesBessel_besselSystem _).deg_eq,
      Orbital.harish_chandra_degree_and_orbital, h_wt.hasGap]
  simpa [h_deg] using D.targetDim_le_card_mul_prod_formalDegree_mul_mass

/-- The space of source forms `D.SourceForm` is nontrivial over any totally real base `kBase`. -/
lemma nontrivial_sourceForm : Nontrivial D.SourceForm := by
  have h_nonempty (v : D.Φ) : Nonempty (WeylIndex (D.X 0) fun _ : Unit ↦ D.columnCount v) := by
    obtain ⟨A, A', hAA', hA'A, -⟩ :=
      (D.isDiscreteSeriesBessel_besselSystem v).exists_conj_rep_eq_schur
    rw [← Fintype.card_pos_iff, ← A'.square_of_invertible A hA'A hAA']
    exact Fintype.card_pos
  have : Nonempty (WeylIndex (D.X 0) D.columnCount) := ⟨fun v ↦ (h_nonempty v).some ()⟩
  have h_classes_pos : 0 < Nat.card (DoubleCosets (stdSpace D.E (D.X 0)).Γf (D.levelX 0)) := by
    have : (0 : ℝ) < Nat.card (DoubleCosets (stdSpace D.E D.shape.κ).Γf (D.levelX 0)) := by
      rw [D.card_classes_levelX_zero_eq]
      have : (0 : ℝ) < Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i,
          GL (D.X 0) (ResField (D.chosenPlace x))) := Nat.cast_pos.2 Nat.card_pos
      positivity [D.pow_sub_one_pos, mass_pos D.E D.k]
    exact_mod_cast this
  have h_fin : 0 < finrank ℂ D.SourceForm := by
    rw [SourceForm, finrank_levelSpace_smoothFormRep D.classAut_levelX_zero_eq_bot,
      Module.finrank_pi]
    exact mul_pos h_classes_pos Fintype.card_pos
  exact Module.finrank_pos_iff.1 h_fin

/-- The factor `(vol J · ν) ^ (-1/2)` that makes the Poincaré map almost an isometry. Here `J` is
the principal level and `ν` the covolume of its unipotent points. -/
noncomputable def poincareScale : ℝ :=
  √(MeasureTheory.volume.real D.filling.stdPrincipalLevel.carrier * D.filling.unipotentCovolume)⁻¹

/-- The scale of the Poincaré map is positive, as the principal level has positive volume. -/
lemma poincareScale_pos : 0 < D.poincareScale :=
  Real.sqrt_pos.2 (inv_pos.2
    (mul_pos (measureReal_pos_of_isLevel (K := D.chosenLevel)) D.filling.unipotentCovolume_pos))

/-- The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source
forms, whose standard inner product serves as the inner product of the source. -/
noncomputable def scaledPoincare :
    EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ]
      D.principalForms (D.spaceY 0) :=
  (D.poincareScale : ℂ) • D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap

open scoped Classical in
/-- The rational series on the centrally translated source is absolutely convergent to the
Riesz principal form at the datum’s chosen Bessel point and covector. -/
theorem hasSum_poincare (φ : D.SourceForm) (g : New.G D.E (D.signsY 0)) :
    let F := fun γ : (D.spaceY 0).Γ ↦
      ∑ a, D.sourceFormCoords φ a * D.filling_fits.cutBessel a (γ * g)
    Summable (fun γ ↦ ‖F γ‖) ∧ HasSum F ((D.poincare φ).val g) := by
  have hφ : D.poincare φ = D.filling_fits.poincareMap (D.sourceFormCoords φ) :=
    LinearMap.congr_fun D.poincare_eq_poincareMap_comp φ
  rw [hφ]
  obtain ⟨_, hM⟩ := D.filling_fits.exists_principalSeries_allCutoffs (D.sourceFormCoords φ)
  have h1 := (hM D.filling.classCutoff D.filling.tsum_classCutoff_eq_one g).1
  have hF : (fun γ : (D.spaceY 0).Γ ↦
      ∑ a, D.sourceFormCoords φ a *
        D.filling_fits.cutBesselWith D.filling.classCutoff a (γ * g)) =
      fun γ : (D.spaceY 0).Γ ↦
        ∑ a, D.sourceFormCoords φ a * D.filling_fits.cutBessel a (γ * g) :=
    funext fun γ ↦ Finset.sum_congr rfl fun a _ ↦
      congrArg _ (D.filling_fits.cutBesselWith_classCutoff a (γ * g))
  refine ⟨?_, ?_⟩
  · convert h1.1 using 1
    exact congrArg (fun f : (D.spaceY 0).Γ → ℂ ↦ fun γ ↦ ‖f γ‖) hF.symm
  · convert h1.2 using 1
    exact hF.symm

/-- **Unfolding.** Let `S = D.filling` and let `P = D.scaledPoincare` be the scaled Poincaré map.
Let `s` lie in `S.ResidueGL`, the product of the general linear groups over the residue fields at
the chosen places above each of the two level primes. For classes `c, c'` and Bessel coordinates
`i, j`, with basis vectors `e` of the source, `⟪s P e_(c', j), P e_(c, i)⟫ = ν⁻¹ ∑_γ A_γ(i, j)`. The
sum is over the rational `γ` such that `h_c⁻¹ γ h_c'` is integral with reduction `s` (`S.termsOver`,
where `h_c = S.classRep c`). The amplitude `A_γ = S.amplitude .full c c' γ` is an integral over the
infinite places of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs, where `.full` selects the Bessel function
`W` itself and not its cut. The explicit number `ν = S.unipotentCovolume` is the covolume, the same
for all `c`, of the group `S.classUnipotent c` of rational unipotent points in the real unipotent
group. -/
theorem hasAmplitudeBlocks_scaledPoincare :
    D.filling.HasAmplitudeBlocks D.levelRepresentation D.scaledPoincare := by
  have h_series :
      D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap = D.filling_fits.poincareMap := by
    apply D.filling_fits.eq_poincareMap_of_hasSum
    intro φ g
    have h := (D.hasSum_poincare (D.sourceFormCoords.symm φ) g).2
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h
  rw [scaledPoincare, h_series]
  exact hasAmplitudeBlocks_smul_of_inner_eq (measureReal_pos_of_isLevel (K := D.chosenLevel))
    fun _ ⟨c, i⟩ ⟨c', i'⟩ ↦ D.filling_fits.petersson_poincare c c' i i'
      (reduceFamily_liftResidue (w := D.chosenPlace) _)

/-- **Good forms.** The composite `e₀ P` of the scaled Poincaré map `P = D.scaledPoincare` with the
projector `e₀ = D.e₀` onto the good forms on `Y₀` is almost an isometry in mean square
(`IsNearIsometry`): `‖e₀ P pr_U‖² ≥ dim U - 5 b⁻⁴ D_X` for every subspace `U` of the source. Here
`‖·‖` is the Hilbert–Schmidt norm, `pr_U` the orthogonal projection onto `U`, `b = D.b`, and `D_X`
is the dimension of the source. -/
theorem isNearIsometry_e₀_comp_scaledPoincare :
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare)
      (5 * (D.b ^ 4)⁻¹) := by
  obtain ⟨h_central, h_proj_eq, h_bad⟩ := D.bad_types_rare
  rw [← h_proj_eq]
  exact D.hasAmplitudeBlocks_scaledPoincare.isNearIsometry_piTensorElem_comp
    D.inner_levelRepresentation
    h_central h_bad

/-- **Second moment.** For the scaled Poincaré map `P = D.scaledPoincare`, the sum over `s` in
`Ḡ = D.chosenGL` of the squared Hilbert–Schmidt norm `hilbertSchmidtNorm` of `P* s P` is at most
`1 + 9 b⁻⁴` times `D.filling.mainSecondMoment = D_X² / (deg · mass_r)`, where `D_X` is the dimension
of the source. -/
theorem sum_hilbertSchmidtNorm_scaledPoincare_sq_le [Fintype D.chosenGL] :
    ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
          D.scaledPoincare) ^ 2 ≤
      (1 + 9 / D.b ^ 4) * D.filling.mainSecondMoment := by
  -- The bound holds for the group with the chosen places sorted by primes; uncurry the index.
  refine le_of_eq_of_le (Eq.symm ?_)
    (D.hasAmplitudeBlocks_scaledPoincare.sum_hilbertSchmidtNorm_sq_le D.inner_levelRepresentation)
  refine Finset.sum_equiv (κ := D.chosenGL)
    (Equiv.piCurry fun i (w : D.ChosenPlace i) ↦ GL D.RowIndex (ResField w.val)).symm (by simp)
    fun (s : ∀ i : Fin 2, ∀ w : D.ChosenPlace i, GL D.RowIndex (ResField w.val)) _ ↦ ?_
  change hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.levelRepresentation s ∘ₗ
      D.scaledPoincare) ^ 2 = _
  rw [D.levelRepresentation_apply]
  -- `congr` compares only the two group elements; a plain `rfl` unfolds the representation.
  congr 4

/-- The second moment with the bound for the dimension of the target: `D.targetDim` times the sum
over `s` in `D.chosenGL` of `‖L* s L‖²` is at most
`#D.chosenGL (1 + 9 / D.b ^ 4) D.filling.sourceDim²`. Here `L = D.scaledPoincare` is the Poincaré
map times `D.poincareScale`, and `L*` is its adjoint. `‖·‖` is the Hilbert–Schmidt norm, `D.b` is
the scale `b` of the data, and `D.filling.sourceDim` is the dimension of the source. -/
lemma targetDim_mul_sum_hilbertSchmidtNorm_sq_le [Fintype D.chosenGL] :
    D.targetDim * ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
          D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + 9 / D.b ^ 4) * D.filling.sourceDim ^ 2) := by
  -- The factor `deg · mass_r` in the bound for the dimension cancels the denominator of
  -- `mainSecondMoment = D_X² / (deg · mass_r)`.
  have h_deg : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have h_mass : 0 < mass D.E D.r := mass_pos D.E D.r
  have h_deg_eq : ∏ v : D.Φ, (toHCParam 1 (D.paramW v)).formalDegree = D.filling.besselDegree := by
    obtain ⟨κ, e, h_wt⟩ := Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
    simp [Filling.besselDegree, (D.isDiscreteSeriesBessel_filling_besselSystem _).deg_eq,
      Orbital.harish_chandra_degree_and_orbital, h_wt.hasGap]
  have h_dim : D.targetDim ≤ Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r := by
    simpa [h_deg_eq] using D.targetDim_le_card_mul_prod_formalDegree_mul_mass
  calc _ ≤ (Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r) *
        ((1 + 9 / D.b ^ 4) * D.filling.mainSecondMoment) :=
      mul_le_mul h_dim
        D.sum_hilbertSchmidtNorm_scaledPoincare_sq_le (by positivity) (by positivity)
    _ = _ := by
      rw [Filling.mainSecondMoment, Shape.r, card_rowIndex, Nat.card_eq_fintype_card]
      field

/-- Let `s` lie in the finite group `D.chosenGL`, let `e₀ = D.e₀` be the projector onto the target
forms and let `P = D.scaledPoincare` be the scaled Poincaré map. A space `F` of target forms has the
same preimage under `e₀ s P` as under `D.goodProjTranslate s ∘ₗ D.poincare` read in the coordinates
`D.sourceFormCoords` of the source: the two maps differ only by nonzero factors. -/
lemma comap_scaledPoincare_eq_comap_goodPoincare (s : D.chosenGL) (F : Submodule ℂ D.targetForms) :
    F.comap (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) s ∘ₗ D.scaledPoincare) =
      (F.comap (D.goodProjTranslate s ∘ₗ D.poincare)).comap D.sourceFormCoords.symm.toLinearMap := by
  have h_scale : (D.poincareScale : ℂ) ≠ 0 := mod_cast D.poincareScale_pos.ne'
  have h_card : (Nat.card D.chosenGL : ℂ) ≠ 0 := mod_cast Nat.card_pos.ne'
  ext φ
  set e := ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict
  let y : D.targetForms := e (D.principalRep (D.spaceY 0) s
    (D.poincare (D.sourceFormCoords.symm φ)))
  have h_scaled : (e ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ D.scaledPoincare) φ =
      (D.poincareScale : ℂ) • y := by
    rw [scaledPoincare, LinearMap.comp_smul, LinearMap.comp_smul]
    rfl
  -- by definition `D.goodProjTranslate s ∘ₗ D.poincare` takes the value `#Ḡ • y` here
  change _ ∈ F ↔ (Nat.card D.chosenGL : ℂ) • y ∈ F
  rw [h_scaled, F.smul_mem_iff h_scale, F.smul_mem_iff h_card]

/-- The map `#Ḡ · e₀ s P` from all source forms to the target forms over any totally real base
`kBase`. -/
noncomputable def goodPoincare (s : D.chosenGL) : D.SourceForm →ₗ[ℂ] D.targetForms :=
  D.goodProjTranslate s ∘ₗ D.poincare

/-- The target is not zero over any totally real base `kBase` (unconditional). -/
lemma finrank_targetForms_ne_zero : finrank ℂ D.targetForms ≠ 0 := by
  have : Nonempty D.filling.Classes := ⟨Quotient.mk _ 1⟩
  have : Nonempty D.filling.BesselCoord :=
    Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_left D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2)
  exact (D.isNearIsometry_e₀_comp_scaledPoincare.finrank_range_pos D.lt_of_hasLogBound).ne'

/-- **Concrete finite conjugation pullback Petersson isometry on `D.principalForms` (NO `(F')`
congruence, `same-period-map-identification.md` §3 eqs. (8)–(9)):**
for any space `V'` on the same stage with `hΓ : V'.Γ = ((D.spaceY 0).move (1, k_f.1)).Γ` (including
eq. (8) `V'.x = D_λ * (D.spaceY 0).x * (1, k_f)` for any rational string isometry `D_λ` and ANY
integral `k_f : stdLevel D.E D.RowIndex`, without requiring `k_f ≡ 1 mod M`),
`𝒥 : D.principalForms (D.spaceY 0) ≃ₗᵢ[ℂ] D.principalForms V'` sends `(𝒥 Y)(g') = Y((1, k_f) g' (1, k_f)⁻¹)`. -/
noncomputable def conjPullbackPrincipalEquiv (V' : Space D.E D.RowIndex (D.signsY 0))
    (k_f : stdLevel D.E D.RowIndex) (hΓ : V'.Γ = ((D.spaceY 0).move (1, k_f.1)).Γ) :
    D.principalForms (D.spaceY 0) ≃ₗᵢ[ℂ] D.principalForms V' :=
  ERH.MovedPeriod.conjPullbackPrincipalEquiv (D.spaceY 0) V'
    (typeKernel D.paramW (D.signsY 0)) D.chosenPlace k_f hΓ

/-- **Equation (10) on `D.principalRep`:** for ANY integral `k_f : stdLevel D.E D.RowIndex` with
residue reduction `g_k = stdLevel.reduceFamily D.chosenPlace k_f`,
`𝒥 (ρ(s) Y) = ρ'(g_k⁻¹ * s * g_k) (𝒥 Y)`. -/
lemma conjPullbackPrincipalEquiv_principalRep (V' : Space D.E D.RowIndex (D.signsY 0))
    (k_f : stdLevel D.E D.RowIndex) (hΓ : V'.Γ = ((D.spaceY 0).move (1, k_f.1)).Γ)
    (s : D.chosenGL) (Y : D.principalForms (D.spaceY 0)) :
    D.conjPullbackPrincipalEquiv V' k_f hΓ (D.principalRep (D.spaceY 0) s Y) =
      D.principalRep V'
        ((stdLevel.reduceFamily D.chosenPlace k_f)⁻¹ * s * stdLevel.reduceFamily D.chosenPlace k_f)
        (D.conjPullbackPrincipalEquiv V' k_f hΓ Y) :=
  ERH.MovedPeriod.conjPullbackPrincipalEquiv_levelRep (D.spaceY 0) V'
    (typeKernel D.paramW (D.signsY 0)) D.chosenPlace k_f hΓ s Y

/-- **Equation (10) central good-projector preservation on `D.e₀` (NO `(F')` congruence):**
`D.conjPullbackPrincipalEquiv` commutes identically with the central good projector `D.e₀` for
ANY integral `k_f : stdLevel D.E D.RowIndex`. -/
lemma conjPullbackPrincipalEquiv_e₀ (V' : Space D.E D.RowIndex (D.signsY 0))
    (k_f : stdLevel D.E D.RowIndex) (hΓ : V'.Γ = ((D.spaceY 0).move (1, k_f.1)).Γ)
    (Y : D.principalForms (D.spaceY 0)) :
    D.conjPullbackPrincipalEquiv V' k_f hΓ ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ Y) =
      (D.principalRep V').asAlgebraHom D.e₀ (D.conjPullbackPrincipalEquiv V' k_f hΓ Y) := by
  have : Fintype D.chosenGL := .ofFinite D.chosenGL
  exact ERH.MovedPeriod.conjPullbackPrincipalEquiv_centralProj (D.spaceY 0) V'
    (typeKernel D.paramW (D.signsY 0)) D.chosenPlace k_f hΓ
    D.isCentralProj_e₀.isClassFunction Y

/-- **Equation (8) discrete-subgroup transport on `D.spaceY 0`:** for any totally real `λ ∈ (D.E^+)ˣ`
(`star λ = λ`), any integral `k_f : stdLevel D.E D.RowIndex` (NO `(F')` congruence), and any space
`V'` with `V'.J = (D.spaceY 0).J` and `V'.x = toAdele(D_λ) * (D.spaceY 0).x * (1, k_f)`, we have
`V'.Γ = ((D.spaceY 0).move (1, k_f.1)).Γ`. -/
lemma Γ_eq_move_of_stringIsometry_and_rightMove
    (lam : D.Eˣ) (h_star : star lam.val = lam.val)
    (k_f : stdLevel D.E D.RowIndex) (V' : Space D.E D.RowIndex (D.signsY 0))
    (hJ : V'.J = (D.spaceY 0).J)
    (hx : V'.x = (U.map toAdele (by simp) rfl
        (⟨Filling.stringDiag D.shape lam, by
          rw [D.filling_fits.J_eq_ratGram]
          exact D.filling.stringDiag_mem_G lam h_star⟩ :
          U (D.spaceY 0).J)).1 * (D.spaceY 0).x *
      (G.toUnitary (((1 : GInf D.E (D.signsY 0)), k_f.1) : New.G D.E (D.signsY 0))).1) :
    V'.Γ = ((D.spaceY 0).move (1, k_f.1)).Γ :=
  ERH.MovedPeriod.Γ_eq_Γ_move_of_ratLeft_right (D.spaceY 0) V'
    ⟨Filling.stringDiag D.shape lam, by
      rw [D.filling_fits.J_eq_ratGram]
      exact D.filling.stringDiag_mem_G lam h_star⟩
    k_f.1 hJ hx

/-- **General intrinsic Poincaré map `P_raw_gen` on `V'` (`same-period-map-identification.md`
§§3–4, Endpoint Test 1):** for any totally real `λ ∈ (D.E^+)ˣ` (`star λ = λ`, mixed signs allowed),
any integral `k_f : stdLevel D.E D.RowIndex` (NO `(F')` congruence), any space `V'` with
`V'.J = (D.spaceY 0).J` and `V'.x = toAdele(D_λ) * (D.spaceY 0).x * (1, k_f)` (eq. (8)), and any
cutoff `β'` on `S' = D.filling.rescaleSkew lam h_star` with orbit sum `1` over each
`S'.classUnipotent c` (including `S'.classCutoff` when `[S'.IsAdmissible]` and
`D.filling.classCutoff` unconditionally), constructs the linear map
`EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ] D.principalForms V'`
whose underlying function on `New.G D.E (D.signsY 0)` is **definitionally** the intrinsic raw
Poincaré series `S'.poincareSeriesOn V' (hJ.trans D.filling_fits.J_eq_ratGram) η β' φ`. -/
noncomputable def movedPoincareMap
    (lam : D.Eˣ) (h_star : star lam.val = lam.val)
    (k_f : stdLevel D.E D.RowIndex) (V' : Space D.E D.RowIndex (D.signsY 0))
    (hJ : V'.J = (D.spaceY 0).J)
    (hx : V'.x = (U.map toAdele (by simp) rfl
        (⟨Filling.stringDiag D.shape lam, by
          rw [D.filling_fits.J_eq_ratGram]
          exact D.filling.stringDiag_mem_G lam h_star⟩ :
          U (D.spaceY 0).J)).1 * (D.spaceY 0).x *
      (G.toUnitary (((1 : GInf D.E (D.signsY 0)), k_f.1) : New.G D.E (D.signsY 0))).1)
    (β' : D.filling.Classes →
      (NumberField.InfinitePlace D.E → D.shape.G₁) → ENNReal)
    (hβ' : ∀ (c : D.filling.Classes)
        (y : NumberField.InfinitePlace D.E → D.shape.G₁),
      ∑' u' : (D.filling.rescaleSkew lam h_star).classUnipotent c,
        β' c ((D.filling.rescaleSkew lam h_star).ratToInf u'.1 * y) = 1) :
    EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ] D.principalForms V' :=
  D.filling_fits.poincareMapOn_rescaleSkew lam h_star k_f V' hJ hx
    (D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k_f V' hJ hx) β' hβ'

section MovedSeries

open scoped Classical ENNReal
open MeasureTheory

/-- A single bound for the absolute length tail of the intrinsic moved map, uniform in
the skew rescaling, integral frame, normalized cutoff and adelic evaluation point. -/
theorem exists_movedPoincareMap_tail
    (φ : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) :
    ∃ M : NNReal, ∀ (lam : D.Eˣ) (h_star : star lam.val = lam.val)
      (k_f : stdLevel D.E D.RowIndex) (V' : Space D.E D.RowIndex (D.signsY 0))
      (hJ : V'.J = (D.spaceY 0).J)
      (hx : V'.x = (U.map toAdele (by simp) rfl
        (⟨Filling.stringDiag D.shape lam, by
          rw [D.filling_fits.J_eq_ratGram]
          exact D.filling.stringDiag_mem_G lam h_star⟩ :
          U (D.spaceY 0).J)).1 * (D.spaceY 0).x *
      (G.toUnitary (((1 : GInf D.E (D.signsY 0)), k_f.1) : New.G D.E (D.signsY 0))).1)
      (β' : D.filling.Classes →
        (NumberField.InfinitePlace D.E → D.shape.G₁) → ENNReal)
      (hβ' : ∀ (c : D.filling.Classes)
          (y : NumberField.InfinitePlace D.E → D.shape.G₁),
        ∑' u' : (D.filling.rescaleSkew lam h_star).classUnipotent c,
          β' c ((D.filling.rescaleSkew lam h_star).ratToInf u'.1 * y) = 1),
      ∀ g : New.G D.E (D.signsY 0),
        let S' := D.filling.rescaleSkew lam h_star
        let hJ' := hJ.trans D.filling_fits.J_eq_ratGram
        let η := (scalarFin D.shape.κ (D.latticeScale 0))⁻¹
        let F := fun γ : V'.Γ ↦ ∑ a, φ a * S'.cutBesselOn V' hJ' η β' a (γ * g)
        let L := fun γ : V'.Γ ↦ S'.scaledBesselLengthProd (S'.realHomeomorphOn V' hJ' (γ * g).1)
        let P := D.movedPoincareMap lam h_star k_f V' hJ hx β' hβ'
        (Summable (fun γ ↦ ‖F γ‖) ∧ HasSum F ((P φ).val g)) ∧
          ∀ B : ℝ, ENNReal.ofReal B ^ (2 * (D.shape.r ^ 3 * Core.numInfPlaces D.E)) *
            (∑' γ, if B ≤ L γ then ‖F γ‖ₑ else 0) ≤ M := by
  obtain ⟨M, hM⟩ := D.filling_fits.exists_principalSeries_rescaleSkew φ
  refine ⟨M, fun lam h_star k_f V' hJ hx β' hβ' g ↦ ?_⟩
  obtain ⟨⟨ha, hs⟩, ht⟩ := hM lam h_star k_f V' hJ hx β' hβ' g
  refine ⟨⟨ha, ?_⟩, ht⟩
  have he := D.filling_fits.poincareMapOn_rescaleSkew_apply_eq lam h_star k_f V' hJ hx
    (D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k_f V' hJ hx) β' hβ' φ g
  rw [show ((D.movedPoincareMap lam h_star k_f V' hJ hx β' hβ' φ).val g) = _ from he]
  exact hs

/-- The Petersson inner product of a test form with the moved principal series unfolds
to the coordinate integrals on the full adelic group, for the chosen measurable cutoff. -/
theorem petersson_movedPoincareMap
    (lam : D.Eˣ) (h_star : star lam.val = lam.val)
    (k_f : stdLevel D.E D.RowIndex) (V' : Space D.E D.RowIndex (D.signsY 0))
    (hJ : V'.J = (D.spaceY 0).J)
    (hx : V'.x = (U.map toAdele (by simp) rfl
        (⟨Filling.stringDiag D.shape lam, by
          rw [D.filling_fits.J_eq_ratGram]
          exact D.filling.stringDiag_mem_G lam h_star⟩ :
          U (D.spaceY 0).J)).1 * (D.spaceY 0).x *
      (G.toUnitary (((1 : GInf D.E (D.signsY 0)), k_f.1) : New.G D.E (D.signsY 0))).1)
    (β' : D.filling.Classes →
      (NumberField.InfinitePlace D.E → D.shape.G₁) → ENNReal)
    (hβ' : ∀ (c : D.filling.Classes)
        (y : NumberField.InfinitePlace D.E → D.shape.G₁),
      ∑' u' : (D.filling.rescaleSkew lam h_star).classUnipotent c,
        β' c ((D.filling.rescaleSkew lam h_star).ratToInf u'.1 * y) = 1)
    (hβm : ∀ c, Measurable (β' c))
    (φ : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord))
    (z : D.principalForms V') :
    let S' := D.filling.rescaleSkew lam h_star
    let hJ' := hJ.trans D.filling_fits.J_eq_ratGram
    let η := (scalarFin D.shape.κ (D.latticeScale 0))⁻¹
    let P := D.movedPoincareMap lam h_star k_f V' hJ hx β' hβ'
    inner ℂ z (P φ) =
      ∑ a, φ a * ∫ x, star (z.val x) * S'.cutBesselOn V' hJ' η β' a x :=
  (D.filling_fits.integral_poincareMapOn_rescaleSkew lam h_star k_f V' hJ hx
    (D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k_f V' hJ hx)
    β' hβ' hβm φ z.val.property.conj).2

end MovedSeries

/-- **Unconditional exact period-map identification `𝒥 ∘ P_B^♯ = P_gen ∘ C` on the actual paper
stage `D : Data P` (Endpoint Test 1, `same-period-map-identification.md` §§1–4 eqs. (1), (6)–(13),
ZERO `h_match` hypothesis, LIVE ON `Main.lean`):**
on the single source chart `C = D.sourceFormCoords.toLinearMap` (applying the central translate
`D.centralRep (D.latticeScale 0)` = `η⁻¹` ONCE), for ANY totally real `λ ∈ (D.E^+)ˣ` (`star λ = λ`),
ANY integral `k_f : stdLevel D.E D.RowIndex` (NO `(F')` congruence), ANY space `V'` with
`V'.J = (D.spaceY 0).J` and `V'.x = toAdele(D_λ) * (D.spaceY 0).x * (1, k_f)` (eq. (8)), and ANY
cutoff `β'` on `S' = D.filling.rescaleSkew lam h_star` with orbit sum `1` over each
`S'.classUnipotent c` (including `S'.classCutoff` when `[S'.IsAdmissible]` and
`D.filling.classCutoff` unconditionally):
setting `hΓ := D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k_f V' hJ hx`,
`P_raw_gen := D.movedPoincareMap lam h_star k_f V' hJ hx β' hβ'` (whose underlying function is
definitionally the intrinsic Poincaré series `S'.poincareSeriesOn V' ... β'`),
`P_B^♯ = (D.poincareScale : ℂ) • D.poincare`, and `P_gen = (D.poincareScale : ℂ) • P_raw_gen`,
we **PROVE** `h_match` unconditionally and obtain ALL FOUR identities with **scalar one**:
1. `P_B^♯ = D.poincareAt D.besselPoint ((D.poincareScale : ℂ) • D.besselForm)` (eq. (6)),
2. **`𝒥 ∘ₗ P_B^♯ = P_gen ∘ₗ D.sourceFormCoords.toLinearMap`** (eq. (13)),
3. `𝒥⁻¹ ∘ₗ (P_gen ∘ₗ D.sourceFormCoords.toLinearMap) = D.poincareAt D.besselPoint ((D.poincareScale : ℂ) • D.besselForm)`,
4. `S'.unipotentCovolume = D.filling.unipotentCovolume` (eq. (12), exact product-formula invariance
   confirming `(v · ν')^(-1/2) = D.poincareScale`).
(Supersedes `conjPullback_of_stringIsometry_and_rightMove`, which assumed `h_match`.) -/
theorem conjPullback_comp_poincareScale_smul_poincare_eq
    (lam : D.Eˣ) (h_star : star lam.val = lam.val)
    (k_f : stdLevel D.E D.RowIndex) (V' : Space D.E D.RowIndex (D.signsY 0))
    (hJ : V'.J = (D.spaceY 0).J)
    (hx : V'.x = (U.map toAdele (by simp) rfl
        (⟨Filling.stringDiag D.shape lam, by
          rw [D.filling_fits.J_eq_ratGram]
          exact D.filling.stringDiag_mem_G lam h_star⟩ :
          U (D.spaceY 0).J)).1 * (D.spaceY 0).x *
      (G.toUnitary (((1 : GInf D.E (D.signsY 0)), k_f.1) : New.G D.E (D.signsY 0))).1)
    (β' : D.filling.Classes →
      (NumberField.InfinitePlace D.E → D.shape.G₁) → ENNReal)
    (hβ' : ∀ (c : D.filling.Classes)
        (y : NumberField.InfinitePlace D.E → D.shape.G₁),
      ∑' u' : (D.filling.rescaleSkew lam h_star).classUnipotent c,
        β' c ((D.filling.rescaleSkew lam h_star).ratToInf u'.1 * y) = 1) :
    let hΓ : V'.Γ = ((D.spaceY 0).move (1, k_f.1)).Γ :=
      D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k_f V' hJ hx
    let P_raw_gen : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ]
        D.principalForms V' :=
      D.movedPoincareMap lam h_star k_f V' hJ hx β' hβ'
    let P_B_sharp : D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
      (D.poincareScale : ℂ) • D.poincare
    let P_gen : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ]
        D.principalForms V' :=
      (D.poincareScale : ℂ) • P_raw_gen
    P_B_sharp = D.poincareAt D.besselPoint ((D.poincareScale : ℂ) • D.besselForm) ∧
    (D.conjPullbackPrincipalEquiv V' k_f hΓ).toLinearEquiv.toLinearMap ∘ₗ P_B_sharp =
      P_gen ∘ₗ D.sourceFormCoords.toLinearMap ∧
    (D.conjPullbackPrincipalEquiv V' k_f hΓ).symm.toLinearEquiv.toLinearMap ∘ₗ
      (P_gen ∘ₗ D.sourceFormCoords.toLinearMap) =
        D.poincareAt D.besselPoint ((D.poincareScale : ℂ) • D.besselForm) ∧
    (D.filling.rescaleSkew lam h_star).unipotentCovolume = D.filling.unipotentCovolume := by
  let hΓ : V'.Γ = ((D.spaceY 0).move (1, k_f.1)).Γ :=
    D.Γ_eq_move_of_stringIsometry_and_rightMove lam h_star k_f V' hJ hx
  let P_raw_gen : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ]
      D.principalForms V' :=
    D.movedPoincareMap lam h_star k_f V' hJ hx β' hβ'
  have h_raw_eq (ψ : EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) :
      P_raw_gen ψ = D.conjPullbackPrincipalEquiv V' k_f hΓ (D.filling_fits.poincareMap ψ) :=
    Subtype.ext (Subtype.ext (funext fun g' ↦
      D.filling_fits.poincareMapOn_rescaleSkew_apply_eq lam h_star k_f V' hJ hx hΓ β' hβ' ψ g'))
  have h_match (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) :
      inner ℂ (D.conjPullbackPrincipalEquiv V' k_f hΓ y) (P_raw_gen (D.sourceFormCoords φ)) =
        inner ℂ y (D.filling_fits.poincareMap (D.sourceFormCoords φ)) := by
    rw [h_raw_eq (D.sourceFormCoords φ)]
    exact (D.conjPullbackPrincipalEquiv V' k_f hΓ).inner_map_map y _
  let v : ℝ := MeasureTheory.volume.real D.filling.stdPrincipalLevel.carrier
  let ν₀ : ℝ := D.filling.unipotentCovolume
  have hv_pos : 0 < v := measureReal_pos_of_isLevel (K := D.chosenLevel)
  have hν₀_pos : 0 < ν₀ := D.filling.unipotentCovolume_pos
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv_pos.ne'
  let P_weak : ((WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ]
      (D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0)) :=
    { toFun := fun t ↦ D.poincareAt D.besselPoint t
      map_add' := fun t₁ t₂ ↦ LinearMap.ext fun φ ↦ ext_inner_left ℂ fun y ↦ by
        rw [LinearMap.add_apply, inner_add_right, D.inner_poincareAt, D.inner_poincareAt,
          D.inner_poincareAt]
        have h_int (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
            MeasureTheory.Integrable
              (fun r : (D.gradingY 0).besselGroup ↦
                (D.gradingY 0).sourceFn t φ.1 r * star (y.1 (r.1 * (D.besselPoint, 1))))
              (D.gradingY 0).besselMeasure :=
          (D.isEquivariant_sourceFn t φ).integrable_mul y.1.2.toIsAutomorphic.conj (D.besselPoint, 1)
        have h_add :
            (fun r : (D.gradingY 0).besselGroup ↦
              (D.gradingY 0).sourceFn (t₁ + t₂) φ.1 r * star (y.1 (r.1 * (D.besselPoint, 1)))) =
            fun r : (D.gradingY 0).besselGroup ↦
              (D.gradingY 0).sourceFn t₁ φ.1 r * star (y.1 (r.1 * (D.besselPoint, 1))) +
              (D.gradingY 0).sourceFn t₂ φ.1 r * star (y.1 (r.1 * (D.besselPoint, 1))) := by
          funext r
          change (D.gradingY 0).unipotentChar _ * (t₁ + t₂) _ * _ =
            (D.gradingY 0).unipotentChar _ * t₁ _ * _ + (D.gradingY 0).unipotentChar _ * t₂ _ * _
          rw [LinearMap.add_apply, mul_add, add_mul]
        exact (congrArg (fun f ↦ ∫ r, f r ∂(D.gradingY 0).besselMeasure) h_add).trans
          (MeasureTheory.integral_add (h_int t₁) (h_int t₂))
      map_smul' := fun c t ↦ D.poincareAt_smul D.besselPoint t c }
  let S_sum (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) : ℂ :=
    (v : ℂ)⁻¹ * inner ℂ y (D.filling_fits.poincareMap (D.sourceFormCoords φ))
  have h_raw_sharp (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) :
      inner ℂ y (D.filling_fits.poincareMap (D.sourceFormCoords φ)) = (v : ℂ) * S_sum φ y := by
    dsimp only [S_sum]; field_simp [hvC]
  have h_raw_gen (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) :
      inner ℂ (D.conjPullbackPrincipalEquiv V' k_f hΓ y) (P_raw_gen (D.sourceFormCoords φ)) =
        (v : ℂ) * S_sum φ y :=
    (h_match φ y).trans (h_raw_sharp φ y)
  have h_weak (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) :
      inner ℂ y (P_weak D.besselForm φ) = (((1 : ℝ) * v : ℝ) : ℂ) * S_sum φ y := by
    have h_p : P_weak D.besselForm φ = D.filling_fits.poincareMap (D.sourceFormCoords φ) := by
      change D.poincare φ = _
      rw [D.poincare_eq_poincareMap_comp]
      rfl
    rw [h_p, one_mul]
    exact h_raw_sharp φ y
  obtain ⟨h1, h2, h3⟩ := ERH.MovedPeriod.samePeriodMap_eq_of_conjPullback
    (D.conjPullbackPrincipalEquiv V' k_f hΓ) D.sourceFormCoords.toLinearMap
    D.filling_fits.poincareMap P_raw_gen P_weak D.besselForm S_sum
    hv_pos hv_pos hν₀_pos zero_lt_one (div_one ν₀).symm
    h_raw_sharp h_raw_gen h_weak
  have h_scale_eq : (Real.sqrt (v * (ν₀ / 1)))⁻¹ = D.poincareScale := by
    rw [div_one, ← Real.sqrt_inv]
    rfl
  have h_scale_eq' : (Real.sqrt (v * ν₀))⁻¹ = D.poincareScale := by
    rw [← Real.sqrt_inv]
    rfl
  have h_coeff_eq : (1 : ℝ) ^ (-(1 / 2 : ℝ)) * (v / (v * Real.sqrt (v * ν₀))) = D.poincareScale := by
    rw [Real.one_rpow, one_mul, div_mul_eq_div_div, div_self hv_pos.ne', one_div, ← Real.sqrt_inv]
    rfl
  have h_pm : D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap = D.poincare :=
    D.poincare_eq_poincareMap_comp.symm
  have h1' : (D.poincareScale : ℂ) • D.poincare =
      D.poincareAt D.besselPoint ((D.poincareScale : ℂ) • D.besselForm) := by
    rw [h_scale_eq, h_coeff_eq] at h1
    exact (congrArg ((D.poincareScale : ℂ) • ·) h_pm).symm.trans h1
  have h2' : (D.conjPullbackPrincipalEquiv V' k_f hΓ).toLinearEquiv.toLinearMap ∘ₗ
        ((D.poincareScale : ℂ) • D.poincare) =
      ((D.poincareScale : ℂ) • P_raw_gen) ∘ₗ D.sourceFormCoords.toLinearMap := by
    rw [h_scale_eq, h_scale_eq'] at h2
    exact (congrArg
      (fun f ↦ (D.conjPullbackPrincipalEquiv V' k_f hΓ).toLinearEquiv.toLinearMap ∘ₗ
        ((D.poincareScale : ℂ) • f)) h_pm).symm.trans h2
  have h3' : (D.conjPullbackPrincipalEquiv V' k_f hΓ).symm.toLinearEquiv.toLinearMap ∘ₗ
        (((D.poincareScale : ℂ) • P_raw_gen) ∘ₗ D.sourceFormCoords.toLinearMap) =
      D.poincareAt D.besselPoint ((D.poincareScale : ℂ) • D.besselForm) := by
    rw [h_scale_eq', h_coeff_eq] at h3
    exact h3
  exact ⟨h1', h2', h3', D.filling.unipotentCovolume_rescaleSkew lam h_star⟩

/-- Base-point specialization (`λ = 1`, `k_f = 1`) of the eq. (8) point relation on `D.spaceY 0`. -/
lemma spaceY_zero_x_eq_stringDiag_one :
    (D.spaceY 0).x = (U.map toAdele (by simp) rfl
        (⟨Filling.stringDiag D.shape (1 : D.Eˣ), by
          rw [D.filling_fits.J_eq_ratGram]
          exact D.filling.stringDiag_mem_G 1 (by simp)⟩ :
          U (D.spaceY 0).J)).1 * (D.spaceY 0).x *
      (G.toUnitary (((1 : GInf D.E (D.signsY 0)), (1 : stdLevel D.E D.RowIndex).1) :
        New.G D.E (D.signsY 0))).1 := by
  have hD₁ : Filling.stringDiag D.shape (1 : D.Eˣ) = 1 := by
    apply Units.ext; apply Matrix.ext; intro i j
    rcases i with a | (a | a) | a <;> rcases j with b | (b | b) | b <;>
      simp [Filling.stringDiag, diagGL, Matrix.diagonal_apply, Matrix.one_apply]
  have h1 : (U.map toAdele (by simp) rfl
      (⟨Filling.stringDiag D.shape (1 : D.Eˣ), by
        rw [D.filling_fits.J_eq_ratGram]
        exact D.filling.stringDiag_mem_G 1 (by simp)⟩ : U (D.spaceY 0).J)).1 = 1 := by
    change Matrix.GeneralLinearGroup.map toAdele (Filling.stringDiag D.shape (1 : D.Eˣ)) = 1
    rw [hD₁, map_one]
  have h2 : (G.toUnitary (((1 : GInf D.E (D.signsY 0)), (1 : stdLevel D.E D.RowIndex).1) :
      New.G D.E (D.signsY 0))).1 = 1 := by
    have h_one : (((1 : GInf D.E (D.signsY 0)), (1 : stdLevel D.E D.RowIndex).1) :
        New.G D.E (D.signsY 0)) = 1 := Prod.mk_one_one
    rw [h_one, map_one, Subgroup.coe_one]
  rw [h1, h2, one_mul, mul_one]

private lemma conjPullbackPrincipalEquiv_one_eq_self
    (hΓ₁ : (D.spaceY 0).Γ = ((D.spaceY 0).move (1, (1 : stdLevel D.E D.RowIndex).1)).Γ)
    (z : D.principalForms (D.spaceY 0)) :
    D.conjPullbackPrincipalEquiv (D.spaceY 0) 1 hΓ₁ z = z :=
  Subtype.ext (Subtype.ext (funext fun g ↦ by
    change z.1 (((1 : GInf D.E (D.signsY 0)), (1 : Gf D.E D.RowIndex)) * g *
      ((1 : GInf D.E (D.signsY 0)), (1 : Gf D.E D.RowIndex))⁻¹) = z.1 g
    simp [Prod.mk_one_one]))

/-- **One translate (unconditional over every totally real base `kBase`).**
For `s` in the finite group `Ḡ = D.chosenGL`, the maps `D.goodPoincare s = #Ḡ · e₀ s Π` spread
with error `(3 / 2) * (8 b²)⁻¹`. -/
theorem isSpread_goodPoincare :
    IsSpread D.goodPoincare (3 / 2 * (8 * D.b ^ 2)⁻¹) := by
  have : Fintype D.chosenGL := .ofFinite D.chosenGL
  let ρ : Representation ℂ D.chosenGL (D.principalForms (D.spaceY 0)) := D.principalRep (D.spaceY 0)
  have h_unitary (s : D.chosenGL) (x y : D.principalForms (D.spaceY 0)) :
      inner ℂ (ρ s x) (ρ s y) = inner ℂ x y := Space.inner_formRep ..
  have h_comm (s : D.chosenGL) : Commute (ρ.asAlgebraHom D.e₀) (ρ s) := by
    simpa using ((D.isCentralProj_e₀.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  have h_isom : IsNearIsometry (ρ.asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare) (8 * D.b ^ 2)⁻¹ :=
    D.isNearIsometry_e₀_comp_scaledPoincare.mono D.le_of_hasLogBound
  have h_moment : finrank ℂ (ρ.asAlgebraHom D.e₀).range *
      ∑ s : D.chosenGL, hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ ρ s ∘ₗ D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + (8 * D.b ^ 2)⁻¹) *
        finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) ^ 2) := by
    have h_error : 9 / D.b ^ 4 ≤ (8 * D.b ^ 2)⁻¹ := D.le_of_hasLogBound
    have h_finrank :
        finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) =
          D.filling.sourceDim := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Filling.sourceDim]
    rw [h_finrank]
    exact D.targetDim_mul_sum_hilbertSchmidtNorm_sq_le.trans (by gcongr)
  intro F α
  obtain ⟨s, hs⟩ := isSpread_of_second_moment h_unitary
    (D.isCentralProj_e₀.isSymmetricProjection h_unitary) h_comm (by positivity) h_isom h_moment F
  refine ⟨s, ?_⟩
  rwa [D.comap_scaledPoincare_eq_comap_goodPoincare s F,
    (D.sourceFormCoords.symm.ofSubmodule' _).finrank_eq, ← D.sourceFormCoords.finrank_eq] at hs

/-- **Direct finite-group spectral selection on `D.goodPoincare` (PR `#1401` §§2–3, eq. (1)).**
For every totally real base `kBase` and every source subspace `U ≤ D.SourceForm` of share
`(1 - η) dim(D.SourceForm) ≤ dim U` with `η ≤ 1 / D.b ^ 8` (no freeness of terminal scalar orbits
needed), there exists a finite translate set `I : Finset D.chosenGL` achieving the 5× sharper budget
`#I · dim U ≤ D.targetDim · log (1 + 2 b²)` and spanning at least `(1 - 4 / b²) D.targetDim`
dimensions of `D.targetForms`. -/
theorem exists_few_translates_goodPoincare_sharp
    (U : Submodule ℂ D.SourceForm)
    {η : ℝ} (hη : η ≤ 1 / D.b ^ 8)
    (hU : (1 - η) * finrank ℂ D.SourceForm ≤ finrank ℂ U) :
    ∃ I : Finset D.chosenGL,
      (I.card * finrank ℂ U : ℝ) ≤ D.targetDim * Real.log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ I, U.map (D.goodPoincare s)) := by
  have : Fintype D.chosenGL := .ofFinite D.chosenGL
  let ρ : Representation ℂ D.chosenGL (D.principalForms (D.spaceY 0)) := D.principalRep (D.spaceY 0)
  let U₀ : Submodule ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) :=
    U.map D.sourceFormCoords.toLinearMap
  have hU₀_dim : finrank ℂ U₀ = finrank ℂ U :=
    (D.sourceFormCoords.submoduleMap U).symm.finrank_eq
  have hS_dim :
      finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) =
        finrank ℂ D.SourceForm := D.sourceFormCoords.symm.finrank_eq
  have hS_filling :
      finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) =
        D.filling.sourceDim := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Filling.sourceDim]
  have hb : (1000 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hU_pos : 0 < finrank ℂ U₀ := by
    rw [hU₀_dim]
    have hS_pos : (0 : ℝ) < finrank ℂ D.SourceForm := by
      have := D.nontrivial_sourceForm
      exact Nat.cast_pos.2 Module.finrank_pos
    have h1_sub : (0 : ℝ) < 1 - η := by
      have hb8 : (2 : ℝ) ≤ D.b ^ 8 := by
        have h1000 : (1000 : ℝ) ^ 8 ≤ D.b ^ 8 := pow_le_pow_left₀ (by norm_num) hb 8
        norm_num at h1000
        linarith
      have : 1 / D.b ^ 8 ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hb8
      linarith
    have hpos : (0 : ℝ) < finrank ℂ U := (mul_pos h1_sub hS_pos).trans_le hU
    exact Nat.cast_pos.1 hpos
  have hV_pos : 0 < finrank ℂ (ρ.asAlgebraHom D.e₀).range :=
    Nat.pos_of_ne_zero D.finrank_targetForms_ne_zero
  have h_isom : ∀ Z : Submodule ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)),
      Z ≤ U₀ → (finrank ℂ Z : ℝ) - (5 / D.b ^ 4) *
        finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) ≤
      hilbertSchmidtNorm (((ρ.asAlgebraHom D.e₀) ∘ₗ D.scaledPoincare) ∘ₗ orthoProj Z) ^ 2 := by
    intro Z _
    simpa [div_eq_mul_inv] using D.isNearIsometry_e₀_comp_scaledPoincare Z
  have h_moment : finrank ℂ (ρ.asAlgebraHom D.e₀).range *
      ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ ρ s ∘ₗ D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + 9 / D.b ^ 4) *
        (finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) : ℝ) ^ 2) := by
    rw [hS_filling]
    exact D.targetDim_mul_sum_hilbertSchmidtNorm_sq_le
  have h_u : (1 - η) * finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) ≤
      finrank ℂ U₀ := by
    rw [hS_dim, hU₀_dim]
    exact hU
  have hΓ₁ : (D.spaceY 0).Γ = ((D.spaceY 0).move (1, (1 : stdLevel D.E D.RowIndex).1)).Γ := by
    have hm : (D.spaceY 0).move (1, (1 : stdLevel D.E D.RowIndex).1) = D.spaceY 0 := by
      cases hV : D.spaceY 0
      simp [Space.move, Prod.mk_one_one]
    rw [hm]
  let J₁ := D.conjPullbackPrincipalEquiv (D.spaceY 0) 1 hΓ₁
  have h_PB_eq : J₁.symm.toLinearEquiv.toLinearMap ∘ₗ D.scaledPoincare = D.scaledPoincare := by
    ext v
    have h1 : J₁.symm (D.scaledPoincare v) = D.scaledPoincare v := by
      apply J₁.injective
      rw [J₁.apply_symm_apply, D.conjPullbackPrincipalEquiv_one_eq_self hΓ₁]
    exact congrArg Subtype.val h1
  obtain ⟨I, hI_cost, hI_span⟩ := New.exists_few_translates_of_isometry_intertwine ρ ρ
    (fun _ _ _ ↦ Space.inner_formRep ..) D.e₀ D.isCentralProj_e₀ J₁
    (MulAut.conj (stdLevel.reduceFamily D.chosenPlace (1 : stdLevel D.E D.RowIndex))⁻¹).toEquiv
    (fun t x ↦ by
      have h_conj : (MulAut.conj (stdLevel.reduceFamily D.chosenPlace
          (1 : stdLevel D.E D.RowIndex))⁻¹).toEquiv t =
        (stdLevel.reduceFamily D.chosenPlace (1 : stdLevel D.E D.RowIndex))⁻¹ * t *
          stdLevel.reduceFamily D.chosenPlace (1 : stdLevel D.E D.RowIndex) := by simp
      rw [h_conj]
      exact D.conjPullbackPrincipalEquiv_principalRep (D.spaceY 0) 1 hΓ₁ t x)
    (D.conjPullbackPrincipalEquiv_e₀ (D.spaceY 0) 1 hΓ₁)
    D.scaledPoincare U₀ hV_pos hU_pos hb le_rfl (by positivity) le_rfl hη h_isom h_moment h_u
  rw [h_PB_eq] at hI_span
  have h_map_eq (s : D.chosenGL) :
      U₀.map ((ρ.asAlgebraHom D.e₀).rangeRestrict ∘ₗ ρ s ∘ₗ D.scaledPoincare) =
        U.map (D.goodPoincare s) := by
    have h_scale : (D.poincareScale : ℂ) ≠ 0 := mod_cast D.poincareScale_pos.ne'
    have h_card : (Nat.card D.chosenGL : ℂ) ≠ 0 := mod_cast Nat.card_pos.ne'
    have h_apply (x : D.SourceForm) :
        ((ρ.asAlgebraHom D.e₀).rangeRestrict ∘ₗ ρ s ∘ₗ D.scaledPoincare) (D.sourceFormCoords x) =
          ((D.poincareScale : ℂ) * (Nat.card D.chosenGL : ℂ)⁻¹) • D.goodPoincare s x := by
      let y : D.targetForms :=
        (ρ.asAlgebraHom D.e₀).rangeRestrict (ρ s (D.poincare x))
      have hlhs : ((ρ.asAlgebraHom D.e₀).rangeRestrict ∘ₗ ρ s ∘ₗ D.scaledPoincare)
          (D.sourceFormCoords x) = (D.poincareScale : ℂ) • y := by
        have h_id := (D.conjPullback_comp_poincareScale_smul_poincare_eq 1 (by simp) 1
          (D.spaceY 0) rfl D.spaceY_zero_x_eq_stringDiag_one D.filling.classCutoff
          (D.filling.tsum_classCutoff_rescaleSkew_eq_one 1 (by simp))).2.1
        have h_sp : D.scaledPoincare (D.sourceFormCoords x) = (D.poincareScale : ℂ) • D.poincare x := by
          have h1 := LinearMap.congr_fun h_id x
          have h_m1 : D.movedPoincareMap 1 (by simp) 1 (D.spaceY 0) rfl
              D.spaceY_zero_x_eq_stringDiag_one D.filling.classCutoff
              (D.filling.tsum_classCutoff_rescaleSkew_eq_one 1 (by simp))
              (D.sourceFormCoords x) =
              D.filling_fits.poincareMap (D.sourceFormCoords x) :=
            Subtype.ext (Subtype.ext (funext fun g' ↦
              (D.filling_fits.poincareMapOn_rescaleSkew_apply_eq 1 (by simp) 1 (D.spaceY 0) rfl
                D.spaceY_zero_x_eq_stringDiag_one _ D.filling.classCutoff
                (D.filling.tsum_classCutoff_rescaleSkew_eq_one 1 (by simp))
                (D.sourceFormCoords x) g').trans (by
                  have h_one : (((1 : GInf D.E (D.signsY 0)), (1 : stdLevel D.E D.RowIndex).1) :
                      New.G D.E (D.signsY 0)) = 1 := Prod.mk_one_one
                  rw [h_one, one_mul, inv_one, mul_one])))
          have h2 : ((D.poincareScale : ℂ) • D.movedPoincareMap 1 (by simp) 1 (D.spaceY 0) rfl
              D.spaceY_zero_x_eq_stringDiag_one D.filling.classCutoff
              (D.filling.tsum_classCutoff_rescaleSkew_eq_one 1 (by simp)))
              (D.sourceFormCoords x) =
              D.scaledPoincare (D.sourceFormCoords x) := by
            rw [LinearMap.smul_apply, h_m1, scaledPoincare, LinearMap.smul_apply,
              LinearMap.comp_apply, LinearEquiv.coe_coe, D.sourceFormCoords.symm_apply_apply,
              D.poincare_eq_poincareMap_comp]
            rfl
          rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
            LinearMap.smul_apply, D.conjPullbackPrincipalEquiv_one_eq_self] at h1
          exact h2.symm.trans h1.symm
        apply Subtype.ext
        rw [Submodule.coe_smul]
        change ((ρ.asAlgebraHom D.e₀) (ρ s (D.scaledPoincare (D.sourceFormCoords x)))) =
          (D.poincareScale : ℂ) • y.1
        rw [h_sp, map_smul, map_smul]
        rfl
      have hrhs : D.goodPoincare s x = (Nat.card D.chosenGL : ℂ) • y := rfl
      rw [hlhs, hrhs, smul_smul, mul_assoc, inv_mul_cancel₀ h_card, mul_one]
    ext v
    conv_lhs =>
      rw [show U₀ = U.map D.sourceFormCoords.toLinearMap from rfl,
        ← Submodule.map_comp D.sourceFormCoords.toLinearMap]
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨((D.poincareScale : ℂ) * (Nat.card D.chosenGL : ℂ)⁻¹) • x,
        U.smul_mem _ hx, ?_⟩
      rw [map_smul]
      exact (h_apply x).symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨((Nat.card D.chosenGL : ℂ) * (D.poincareScale : ℂ)⁻¹) • x,
        U.smul_mem _ hx, ?_⟩
      change ((ρ.asAlgebraHom D.e₀).rangeRestrict ∘ₗ ρ s ∘ₗ D.scaledPoincare)
        (D.sourceFormCoords (((Nat.card D.chosenGL : ℂ) * (D.poincareScale : ℂ)⁻¹) • x)) = _
      rw [h_apply, map_smul, smul_smul]
      have h1 : (D.poincareScale : ℂ) * (Nat.card D.chosenGL : ℂ)⁻¹ *
          ((Nat.card D.chosenGL : ℂ) * (D.poincareScale : ℂ)⁻¹) = 1 := by
        field_simp [h_scale, h_card]
      rw [h1, one_smul]
  refine ⟨I, ?_, ?_⟩
  · rw [hU₀_dim] at hI_cost
    exact hI_cost
  · have h_sup : (⨆ s ∈ I, U₀.map ((ρ.asAlgebraHom D.e₀).rangeRestrict ∘ₗ ρ s ∘ₗ D.scaledPoincare)) =
        ⨆ s ∈ I, U.map (D.goodPoincare s) :=
      iSup_congr fun s ↦ iSup_congr fun _ ↦ h_map_eq s
    rw [h_sup] at hI_span
    exact hI_span

/-- **Normalized same-functional period join on `D.filling` (`finish-line.md` Item 35,
`sharp-period-join.md` eq. (8), `filling-period-conflicts.md` Q1 Item 1):**
for every totally real `kBase`, `P : Parameters kBase`, and `D : Data P`, the normalized Poincaré
series `(D.poincareScale : ℂ) • (D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap)`
equals the weak Bessel period `D.poincareAt D.besselPoint ((D.poincareScale : ℂ) • D.besselForm)`
identically (where `D.besselForm` carries the finite volume ratio `volJ / volJ'` from
`SeriesPeriod.exists_integral_poincareSeries_eq_period`). -/
theorem poincareScale_smul_poincare_eq_poincareAt :
    (D.poincareScale : ℂ) • (D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap) =
      D.poincareAt D.besselPoint ((D.poincareScale : ℂ) • D.besselForm) := by
  have h1 := (D.conjPullback_comp_poincareScale_smul_poincare_eq 1 (by simp) 1
    (D.spaceY 0) rfl D.spaceY_zero_x_eq_stringDiag_one D.filling.classCutoff
    (D.filling.tsum_classCutoff_rescaleSkew_eq_one 1 (by simp))).1
  rwa [D.poincare_eq_poincareMap_comp] at h1

/-- **Unconditional nonvanishing of the common seesaw scalar & kernel identification on `D.filling`
(`finish-line.md` Item 35, `sharp-period-join.md` §6 eqs. (9)–(10)):**
for every totally real `kBase`, `P : Parameters kBase`, `D : Data P`, and high-share source
subspace `U ≤ D.SourceForm` (`(1 - η) dim(D.SourceForm) ≤ dim U`, `η ≤ 1 / D.b ^ 8`), if a family
of lower-chain maps `T_lift i` and upper-chain maps `C_up i` satisfy the common-scalar period
identity `T_lift i (D.poincare φ) = H • C_up i φ` for all `i` and `φ : U`, and `T_lift i₀` is
injective for some `i₀`, then:
1. `H ≠ 0` unconditionally (via `D.exists_few_translates_goodPoincare_sharp` +
   `ERH.MovedPeriod.commonScalar_ne_zero_of_pos_finrank`), and
2. `LinearMap.ker (C_up i) = LinearMap.ker (D.poincare ∘ₗ U.subtype)` for every `i` where
   `T_lift i` is injective (via `ERH.MovedPeriod.ker_upper_eq_ker_period_of_injective`). -/
theorem commonScalar_ne_zero_and_ker_eq_of_poincare_identity
    (U : Submodule ℂ D.SourceForm) {η : ℝ} (hη : η ≤ 1 / D.b ^ 8)
    (hU : (1 - η) * finrank ℂ D.SourceForm ≤ finrank ℂ U)
    {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (T_lift : ∀ i, D.principalForms (D.spaceY 0) →ₗ[ℂ] W i)
    (C_up : ∀ i, U →ₗ[ℂ] W i) {H : ℂ}
    (h_id : ∀ (i : ι) (φ : U), T_lift i (D.poincare φ) = H • C_up i φ)
    (h_inj₀ : ∃ i₀ : ι, Function.Injective (T_lift i₀)) :
    H ≠ 0 ∧ ∀ i : ι, Function.Injective (T_lift i) →
      LinearMap.ker (C_up i) = LinearMap.ker (D.poincare ∘ₗ U.subtype) := by
  obtain ⟨I, -, hI_span⟩ := D.exists_few_translates_goodPoincare_sharp U hη hU
  have h_pos_I : 0 < finrank ℂ ↥(⨆ s ∈ I, U.map (D.goodPoincare s)) := by
    have hb : (1000 : ℝ) ≤ D.b := D.le_of_hasLogBound
    have h1 : (0 : ℝ) < 1 - 4 / D.b ^ 2 := by
      have hb2 : (1000 : ℝ) ^ 2 ≤ D.b ^ 2 := pow_le_pow_left₀ (by norm_num) hb 2
      have h4 : 4 / D.b ^ 2 ≤ 4 / (1000 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hb2
      linarith
    have hV : (0 : ℝ) < D.targetDim :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero D.finrank_targetForms_ne_zero)
    exact Nat.cast_pos.1 ((mul_pos h1 hV).trans_le hI_span)
  let incl : D.targetForms →ₗ[ℂ] D.principalForms (D.spaceY 0) := Submodule.subtype _
  let ρI : I → D.principalForms (D.spaceY 0) →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
    fun s ↦ incl ∘ₗ D.goodProjTranslate s.1
  have h_sup_eq :
      (⨆ s : I, LinearMap.range (LinearMap.id ∘ₗ ρI s ∘ₗ (D.poincare ∘ₗ U.subtype))) =
        (⨆ s ∈ I, U.map (D.goodPoincare s)).map incl := by
    rw [Submodule.map_iSup]
    trans (⨆ s : I, (U.map (D.goodPoincare s.1)).map incl)
    · refine iSup_congr fun s ↦ ?_
      ext v
      simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply, LinearMap.id_apply,
        Submodule.coe_subtype, ρI, goodPoincare]
      constructor
      · rintro ⟨⟨u, hu⟩, rfl⟩
        exact ⟨D.goodProjTranslate s.1 (D.poincare u), ⟨u, hu, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨⟨u, hu⟩, rfl⟩
    · simp only [Submodule.map_iSup, iSup_subtype]
  have h_rank :
      0 < finrank ℂ ↥(⨆ s : I, LinearMap.range (LinearMap.id ∘ₗ ρI s ∘ₗ (D.poincare ∘ₗ U.subtype))) := by
    rw [h_sup_eq, (Submodule.equivMapOfInjective incl (Submodule.injective_subtype _) _).symm.finrank_eq]
    exact h_pos_I
  obtain ⟨i₀, hi₀⟩ := h_inj₀
  have hH : H ≠ 0 :=
    ERH.MovedPeriod.commonScalar_ne_zero_of_pos_finrank (T_lift i₀)
      (D.poincare ∘ₗ U.subtype) (C_up i₀) ρI LinearMap.id (h_id i₀) hi₀ h_rank
  exact ⟨hH, fun i hi ↦
    ERH.MovedPeriod.ker_upper_eq_ker_period_of_injective (T_lift i) (D.poincare ∘ₗ U.subtype)
      (C_up i) hH (LinearMap.ext (h_id i)) hi⟩

end GeneralSpreading

end New.Data
