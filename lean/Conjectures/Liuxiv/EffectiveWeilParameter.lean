import Conjectures.Liuxiv.WeilTransferSemisimplicity
import Conjectures.Liuxiv.AdmissibleSatakeTransfer

/-!
# The effective Weil parameter on the full good locus

Liu, 2612.0205v2, Setting 2.1, Proposition 2.5 and (25.11), pp. 7–9, 15–16, 391.
Use a test representation of the effective quotient throughout descent. The
reciprocity interface is indexed by actual homomorphisms admitting a certificate
over a nonempty cofinite set. Its representation-theoretic inputs remain explicit.
-/

open Liuxiv.WeilGroupDegree Liuxiv.ProfiniteCocycleFiniteness
open Liuxiv.CuspidalSupportReductivity Liuxiv.ParameterTransferReductivity
open Liuxiv.AutomorphicParameterReduction
open SemidirectProduct Liuxiv.LGroupHomomorphism
open Liuxiv.QuasiSplitReciprocityReduction Liuxiv.EffectiveSplittingAction
open Liuxiv.RegularRepresentationJordan Liuxiv.AlgebraicJordanDecomposition
open Liuxiv.FunctorialityFromReciprocity Liuxiv.SplittingCentralizerReciprocity
open Liuxiv.SplittingQuotientJordan Liuxiv.CommonSplittingTransport

namespace Liuxiv.EffectiveWeilParameter
open RegularRepresentationJordan FiniteIndexCompleteReducibility CommutingTwistReducibility
open ParameterTransferReductivity FunctorialityFromReciprocity WeilGroupDegree LGroupHomomorphism
open SemidirectProduct UnipotentRadicalCriterion RegularRepresentationReducibility
open WeilTransferContinuity WeilIntegralTopology WeilContinuousExtension ProfiniteCocycleFiniteness
open AdmissibleSatakeTransfer WeilTransferSemisimplicity
open SimpleFactorOrbitCentralizer

section Coefficients

variable {K G H V U Z : Type*} [Field K] [Group G] [Group H]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup Z] [Module K Z]

theorem regular_composite (f : G →* H) (B : G →* Module.End K V)
    (C : H →* Module.End K U) (T : H →* Module.End K Z)
    (hf : RegularOver B (C.comp f)) (ht : RegularOver C T) :
    RegularOver B (T.comp f) := by
  -- The second set of generators evaluates the first set on inverse elements.
  have inv : ∀ x ∈ coefficientAlgebra B, (fun g => x g⁻¹) ∈ coefficientAlgebra B := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨v, l, rfl | rfl⟩ := hy
      · exact Algebra.subset_adjoin ⟨v, l, Or.inr rfl⟩
      · exact Algebra.subset_adjoin ⟨v, l, Or.inl (by simp)⟩
    | algebraMap c => exact (coefficientAlgebra B).algebraMap_mem c
    | add _ _ _ _ h k => exact (coefficientAlgebra B).add_mem h k
    | mul _ _ _ _ h k => exact (coefficientAlgebra B).mul_mem h k
  have sub : ∀ x ∈ coefficientAlgebra C, (fun g => x (f g)) ∈ coefficientAlgebra B := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨v, l, rfl | rfl⟩ := hy
      · exact hf v l
      · simpa only [MonoidHom.comp_apply, map_inv] using inv _ (hf v l)
    | algebraMap c => exact (coefficientAlgebra B).algebraMap_mem c
    | add _ _ _ _ h k => exact (coefficientAlgebra B).add_mem h k
    | mul _ _ _ _ h k => exact (coefficientAlgebra B).mul_mem h k
  exact fun v l => sub _ (ht v l)

end Coefficients

theorem center_surjective {H Δ W W' : Type*} [Group H] [Group Δ] [Group W] [Group W']
    (τ : Δ →* MulAut H) (σ : W' →* H ⋊[τ] Δ) (q : W →* W') (hq : Function.Surjective q) :
    FiniteModCenter τ (σ.comp q) ↔ FiniteModCenter τ σ := by
  have he : dualCentralizer (σ.comp q) = dualCentralizer σ := by
    ext z
    rw [mem_dualCentralizer_commute, mem_dualCentralizer_commute]
    constructor
    · intro h w
      obtain ⟨x, rfl⟩ := hq w
      exact h x
    · exact fun h w => h (q w)
  unfold FiniteModCenter
  rw [he]

variable {Γ Δ G H : Type} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)
  (d : WeilCocycleData (φ.comp p) (τ.comp p))
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ] [T2Space Γ]
  [TopologicalSpace Δ] [DiscreteTopology Δ]
  {ℓ : ℕ} [Fact ℓ.Prime] {V U : Type} {ι : Type*}
  [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [AddCommGroup U] [Module (PadicAlgCl ℓ) U]
  [Fintype ι] [DecidableEq ι] [FiniteDimensional (PadicAlgCl ℓ) U]
  (b : Module.Basis ι (PadicAlgCl ℓ) V)
  (B : (G ⋊[φ] Δ) →* Module.End (PadicAlgCl ℓ) V) (C : (H ⋊[τ] Δ) →* Module.End (PadicAlgCl ℓ) U)
  {U' ξ : Type} [Fintype ξ] [DecidableEq ξ] [AddCommGroup U'] [Module (PadicAlgCl ℓ) U'] [FiniteDimensional (PadicAlgCl ℓ) U']
  (t : Module.Basis ξ (PadicAlgCl ℓ) U')
  (T : (H ⋊[effective τ] (Δ ⧸ τ.ker)) →* Module.End (PadicAlgCl ℓ) U')

variable {Place GroupH LeviM ParamM TwistB SimpleTriple RepM RepH Satake : Type*}

def IsEffectiveParameter (hc : ContinuousResidues c) (I : Place → Subgroup Γ) (L : Set Place)
    (hi : ∀ v ∈ L, I v ≤ c.ker) (σ : weilSubgroup (quotientDegree c I L hc hi) →* H ⋊[effective τ] (Δ ⧸ τ.ker)) : Prop :=
      WeilContinuous _ ((matRep t T).toHomUnits.comp σ) ∧
      WeilContinuous _ (rightHom.comp σ) ∧
      (rightHom.comp σ).comp (restrictToOpen c I L hc hi) = (QuotientGroup.mk' τ.ker).comp p ∧
      IsCompletelyReducibleOn (T.comp σ) ⊤ ∧
      TrivialUnipotentRadical (T.comp σ) ∧
      ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
        ∀ w, (∀ a b, matRep t T (σ w) a b ∈ E) ∧ (∀ a b, (matRep t T (σ w))⁻¹ a b ∈ E)

theorem effective_descent_iff [Finite Δ]
    (ιℂ : PadicAlgCl ℓ ≃+* ℂ)
    {N : Type*} [NormedRing N] [NormedAlgebra ℝ N]
    (hc : ContinuousResidues c)
    (j : H ⋊[τ] Δ →* N) (hj : Function.Injective j)
    (hcont : Continuous fun g => j (cocycleSectionHom c p φ τ d (geomKerToWeil c g)))
    (hf : RegularOver (B.comp inl) (C.comp (inl.comp d.f)))
    (hCT : RegularOver (C.comp inl) (T.comp inl))
    (hTC : RegularOver (T.comp inl) (C.comp inl))
    (ρ : weilSubgroup c →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w)
    (hρ : Continuous fun g => matRep b B (ρ (geom c g)))
    (hs : IsCompletelyReducibleOn (B.comp ρ) ⊤)
    (ha : ∀ w : weilSubgroup c, (C ⟨d.a w, p w⟩).IsSemisimple)
    (hiT : Function.Injective (T.comp inl))
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    (I : Place → Subgroup Γ) (L : Set Place)
    (hi : ∀ v ∈ L, I v ≤ c.ker)
    (hI : ∀ v ∈ L, ∀ w : weilSubgroup c, w.val ∈ I v → ρ w = 1) :
    (∀ v ∈ L, ∀ w : weilSubgroup c, w.val ∈ I v → d.a w = 1) ↔
    ∃! σ : weilSubgroup (quotientDegree c I L hc hi) →* H ⋊[effective τ] (Δ ⧸ τ.ker),
      IsEffectiveParameter c p τ t T hc I L hi σ ∧
      σ.comp (restrictToOpen c I L hc hi) = (projection τ).comp (transferParam p φ τ d ρ hr) ∧
      (FiniteModCenter (effective τ) σ ↔ FiniteModCenter τ (transferParam p φ τ d ρ hr)) := by
  let q := restrictToOpen c I L hc hi
  -- Pull back the effective test, so the finite coefficient field is for T itself.
  let S := T.comp (projection τ)
  have hiS : S.comp inl = T.comp inl := by
    apply MonoidHom.ext
    intro z
    exact congrArg T (show projection τ (inl z) = inl z from
      SemidirectProduct.ext rfl (map_one (QuotientGroup.mk' τ.ker)))
  have hfS : RegularOver (B.comp inl) (S.comp (inl.comp d.f)) := by
    rw [← MonoidHom.comp_assoc, hiS]
    exact regular_composite d.f _ _ _ hf hCT
  have hss (x : H) : (C (inl x)).IsSemisimple ↔ (T (inl x)).IsSemisimple :=
    ⟨(jordan_transport _ _ hCT x).1, (jordan_transport _ _ hTC x).1⟩
  have haS (w : weilSubgroup c) : (S ⟨d.a w, p w⟩).IsSemisimple :=
    (EffectiveSplittingAction.semisimple_iff τ C T hss _).mp (ha w)
  constructor
  · intro hu
    obtain ⟨x, ⟨hm, hd, hx, hp, hcr, hrad, hfield⟩, _⟩ :=
      (padic_semisimple_transfer_iff c p φ τ d b t B S ιℂ hc j hj hcont hfS ρ hr hρ hs haS
        (hiS.symm ▸ hiT) w₁ hw₁ I L hi hI).mp hu
    let σ := (projection τ).comp x
    have he : σ.comp q = (projection τ).comp (transferParam p φ τ d ρ hr) := by
      rw [← hx]
      rfl
    refine ⟨σ, ⟨⟨hm, ?_, ?_, hcr, hrad, hfield⟩, he, ?_⟩, ?_⟩
    · exact (continuous_of_discreteTopology (f := QuotientGroup.mk' τ.ker)).comp hd
    · exact MonoidHom.ext fun w => congrArg (QuotientGroup.mk' τ.ker) (DFunLike.congr_fun hp w)
    · rw [← center_surjective _ σ q (restrictToOpen_surjective c I L hc hi), he]
      exact finiteModCenter_project_iff τ (le_refl τ.ker) _
    · intro y hy
      apply MonoidHom.ext
      intro u
      obtain ⟨w, rfl⟩ := restrictToOpen_surjective c I L hc hi u
      exact DFunLike.congr_fun (hy.2.1.trans he.symm) w
  · rintro ⟨σ, ⟨_, he, _⟩, _⟩ v hv w hw
    have hk := (ker_restrictToOpen c I L hc hi w).mpr (inertia_le I L v hv hw)
    have he' := DFunLike.congr_fun he w
    rw [MonoidHom.comp_apply, hk, map_one] at he'
    have ht := congrArg SemidirectProduct.left he'.symm
    change d.f (ρ w).left * d.a w = 1 at ht
    simpa [hI v hv w hw] using ht

/-- Store the homomorphism, making the choice of a locus and a descent proof irrelevant. -/
def EffectiveParameter (hc : ContinuousResidues c) (I : Place → Subgroup Γ) :=
  {η : weilSubgroup c →* H ⋊[effective τ] (Δ ⧸ τ.ker) //
    ∃ (L : Set Place) (hi : ∀ v ∈ L, I v ≤ c.ker)
      (σ : weilSubgroup (quotientDegree c I L hc hi) →* H ⋊[effective τ] (Δ ⧸ τ.ker)),
      L.Nonempty ∧ Lᶜ.Finite ∧ IsEffectiveParameter c p τ t T hc I L hi σ ∧
        η = σ.comp (restrictToOpen c I L hc hi)}

variable (hc : ContinuousResidues c) (I : Place → Subgroup Γ)
  {D : QuasiSplitReductionData Place GroupH (EffectiveParameter c p τ t T hc I)
    LeviM ParamM TwistB SimpleTriple RepM RepH Satake}
  {A : GroupH} (R : Realization D A p τ (le_refl τ.ker))

theorem cofinite_lift [Finite Δ] [Infinite Place]
    (ιℂ : PadicAlgCl ℓ ≃+* ℂ)
    {N : Type*} [NormedRing N] [NormedAlgebra ℝ N]
    (j : H ⋊[τ] Δ →* N) (hj' : Function.Injective j)
    (hcont : Continuous fun g => j (cocycleSectionHom c p φ τ d (geomKerToWeil c g)))
    (hf : RegularOver (B.comp inl) (C.comp (inl.comp d.f)))
    (ρ : weilSubgroup c →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w)
    (hρ : Continuous fun g => matRep b B (ρ (geom c g)))
    (hsrc : IsCompletelyReducibleOn (B.comp ρ) ⊤)
    (ha : ∀ w : weilSubgroup c, (C ⟨d.a w, p w⟩).IsSemisimple)
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    (hiB : Function.Injective (B.comp inl)) (hiC : Function.Injective (C.comp inl))
    (hiT : Function.Injective (T.comp inl))
    (hcB : ClosedInUnits (Set.range (B.comp inl)))
    (hcC : ClosedInUnits (Set.range (C.comp inl)))
    (hCT : RegularOver (C.comp inl) (T.comp inl))
    (hTC : RegularOver (T.comp inl) (C.comp inl))
    (h₂ : Part2ClassicalHypotheses D.simpleType D.occurrence)
    (h₅ : Part5ExceptionalHypotheses D.simpleType D.occurrence)
    (hread : ∀ x s u, IsJordan T x s u → R.ssQ x = s)
    (hj : φ.ker ⊓ τ.ker = ⊥)
    (GUnram splitUnram piSph : Place → Prop)
    (hG : ∀ v, GUnram v → R.inertia v ≤ (φ.comp p).ker)
    (hH : ∀ v, R.HUnram v → R.inertia v ≤ (τ.comp p).ker)
    (hs : ∀ v, R.inertia v ≤ p.ker → splitUnram v)
    (hI : ∀ v ∈ goodPlacesPi GUnram splitUnram piSph, ∀ w ∈ R.inertia v, ρ w = 1)
    (F : Place → weilSubgroup c) (halign : R.frob = F)
    (sπ : (v : Place) → Quot (TwistedConj φ (p (F v))))
    (hl : ∀ v ∈ goodPlacesPi GUnram splitUnram piSph, ∃ s u : G,
      IsJordan B (ρ (F v)) ⟨s, p (F v)⟩ u ∧ sπ v = Quot.mk (TwistedConj φ (p (F v))) s)
    (hgeo : ∀ v, I v ≤ c.ker)
    (heq : ∀ v (w : weilSubgroup c), w.val ∈ I v ↔ w ∈ R.inertia v)
    (hfin : ∀ N : OpenNormalSubgroup c.ker,
      {v | ¬ (I v).comap c.ker.subtype ≤ N.toOpenSubgroup.toSubgroup}.Finite)
    (hg : {v | ¬ GUnram v}.Finite) (hh : {v | ¬ R.HUnram v}.Finite)
    (hπ : {v | ¬ piSph v}.Finite)
    (hreadParam : ∀ η, R.param η = η.val) :
    let L := goodPlaces12 GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) piSph
    let hi : ∀ v ∈ L, I v ≤ c.ker := fun v _ => hgeo v
    L.Nonempty ∧ Lᶜ.Finite ∧ ∃ σ η, IsEffectiveParameter c p τ t T hc I L hi σ ∧
    σ.comp (restrictToOpen c I L hc hi) = (projection τ).comp (transferParam p φ τ d ρ hr) ∧
    (FiniteModCenter (effective τ) σ ↔ FiniteModCenter τ (transferParam p φ τ d ρ hr)) ∧
    R.param η = σ.comp (restrictToOpen c I L hc hi) ∧
    goodPlaces12 GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) piSph =
      goodPlacesPi GUnram splitUnram piSph ∩ D.goodPlaces A η ∧
    ∃ Pi, (FiniteModCenter (effective τ) σ → D.HCuspidal A Pi) ∧
      ∀ v ∈ goodPlaces12 GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) piSph,
        D.HSpherical A Pi v ∧ R.satake Pi v =
          rFrobClass p φ τ d (R.frob v) (alongFrob p φ R.frob F halign sπ v) := by
  intro L hi
  have : FiniteDimensional (PadicAlgCl ℓ) V := Module.Finite.of_basis b
  have hsplit := split_of_unramified p φ τ hj R.inertia GUnram R.HUnram splitUnram hG hH hs
  have hsub : L ⊆ goodPlacesPi GUnram splitUnram piSph :=
    goodPlaces12_subset_pi _ _ _ _ _ hsplit
  have hI' : ∀ v ∈ L, ∀ w : weilSubgroup c, w.val ∈ I v → ρ w = 1 :=
    fun v hv w hw => hI v (hsub hv) w ((heq v w).mp hw)
  have ha' : ∀ v ∈ L, ∀ w : weilSubgroup c, w.val ∈ I v → d.a w = 1 :=
    fun v hv w hw => hv.2.2.1 w ((heq v w).mp hw)
  obtain ⟨σ, ⟨hproof, hσ, hcenter⟩, _⟩ :=
    (effective_descent_iff c p φ τ d b B C t T ιℂ hc j hj' hcont hf hCT hTC ρ hr hρ hsrc ha hiT
      w₁ hw₁ I L hi hI').mp ha'
  -- Obtain the fourth finiteness statement from geometric inertia.
  have hb := (cocycle_unramified_cofinite c p φ τ d (closed_ker c hc) j hj' hcont
    (fun v => (I v).comap c.ker.subtype) hfin).2
  have hfL : Lᶜ.Finite := by
    apply (hg.union (hh.union (hb.union hπ))).subset
    intro v hv
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hv
    refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
    intro w hw
    have hiw := (heq v w).mpr hw
    let g : c.ker := ⟨w.val, hgeo v hiw⟩
    by_contra hn
    exact h.2.2.1 ⟨g, hiw, hn⟩
  have hnL : L.Nonempty := by simpa using hfL.infinite_compl.nonempty
  let η : EffectiveParameter c p τ t T hc I :=
    ⟨σ.comp (restrictToOpen c I L hc hi), L, hi, σ, hnL, hfL, hproof, rfl⟩
  have hη : R.param η = σ.comp (restrictToOpen c I L hc hi) :=
    hreadParam η
  refine ⟨hnL, hfL, σ, η, hproof, hσ, hcenter, hη, ?_⟩
  rw [hσ] at hη
  rw [hcenter]
  exact satake_lift p φ τ d B C T R hf ha hiB hiC hiT hcB hcC hCT hTC h₂ h₅ hread hj ρ hr
    GUnram splitUnram piSph hG hH hs hI F halign sπ hl η hη

end Liuxiv.EffectiveWeilParameter
