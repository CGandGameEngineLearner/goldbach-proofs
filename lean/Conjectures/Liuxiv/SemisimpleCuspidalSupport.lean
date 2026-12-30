import Conjectures.Liuxiv.WeilParameterOpenLocus

/-!
# From one cuspidal witness to two open Weil parameters

Liu 2612.0205v2, Proposition 2.4(1), pp. 13–14, Proposition 2.5, pp. 15–16,
and (25.11), p. 391. The two groups use different inertia quotients.
The original cuspidal input and the occurrence hypotheses remain explicit.
-/

open Liuxiv.WeilGroupDegree Liuxiv.ProfiniteCocycleFiniteness
open Liuxiv.CuspidalSupportReductivity Liuxiv.ParameterTransferReductivity
open Liuxiv.AutomorphicParameterReduction
open SemidirectProduct Liuxiv.LGroupHomomorphism
open Liuxiv.QuasiSplitReciprocityReduction Liuxiv.EffectiveSplittingAction
open Liuxiv.RegularRepresentationJordan Liuxiv.AlgebraicJordanDecomposition
open Liuxiv.FunctorialityFromReciprocity Liuxiv.SplittingCentralizerReciprocity
open Liuxiv.SplittingQuotientJordan Liuxiv.CommonSplittingTransport

namespace Liuxiv.SemisimpleCuspidalSupport
open EffectiveWeilParameter WeilParameterOpenLocus WeilParameterFieldOfDefinition
open RegularRepresentationJordan FiniteIndexCompleteReducibility CommutingTwistReducibility
open ParameterTransferReductivity FunctorialityFromReciprocity WeilGroupDegree LGroupHomomorphism
open SemidirectProduct UnipotentRadicalCriterion RegularRepresentationReducibility
open WeilTransferContinuity WeilIntegralTopology WeilContinuousExtension ProfiniteCocycleFiniteness
open AdmissibleSatakeTransfer WeilTransferSemisimplicity
open SimpleFactorOrbitCentralizer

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

variable {M N : Type} [Group M] [AddCommGroup N] [Module (PadicAlgCl ℓ) N]
  {ν : Type*} [Fintype ν] [DecidableEq ν] (n : Module.Basis ν (PadicAlgCl ℓ) N)
  (φM : Δ →* MulAut M) (i : M →* G) (he : ∀ δ m, i (φM δ m) = φ δ (i m))
  (A₀ : M ⋊[φM] Δ →* Module.End (PadicAlgCl ℓ) N)

omit [CompactSpace Γ] [ZeroDimensionalSpace Γ] [T2Space Γ] in
theorem normalize [Finite Δ] (hproj : WeilContinuous c p) (ιℂ : PadicAlgCl ℓ ≃+* ℂ)
    (hf : RegularOver (A₀.comp inl) (B.comp (inl.comp i)))
    (z : CentralInvariant φM) (hz : (B (inl (i z.val))).IsSemisimple)
    (σ : weilSubgroup c →* M ⋊[φM] Δ) (hσ : ∀ w, (σ w).right = p w)
    (hcon : Continuous fun g => matRep n A₀ (σ (geom c g)))
    (hcr : IsCompletelyReducibleOn (A₀.comp σ) ⊤) :
    let ρ := (leviLift φM φ i he).comp (centralTwistParam φM c p z σ hσ)
    (Continuous fun g => matRep b B (ρ (geom c g))) ∧
      IsCompletelyReducibleOn (B.comp ρ) ⊤ := by
  intro ρ
  let S := B.comp (leviLift φM φ i he)
  have : FiniteDimensional (PadicAlgCl ℓ) N := Module.Finite.of_basis n
  have : FiniteDimensional (PadicAlgCl ℓ) V := Module.Finite.of_basis b
  constructor
  -- Separate the discrete component before using regularity on the dual Levi.
  · let x := fun g : c.ker => (σ (geom c g)).left
    let y := fun g : c.ker => (inr (p (geom c g)) : M ⋊[φM] Δ)
    have hp := (weilContinuous_iff c p).mp hproj
    have hyv : Continuous fun g => matRep n A₀ (y g) :=
      (continuous_of_discreteTopology (f := fun δ => matRep n A₀ (inr δ))).comp hp
    have hyi : Continuous fun g => matRep n A₀ (y g)⁻¹ :=
      (continuous_of_discreteTopology (f := fun δ => matRep n A₀ (inr δ)⁻¹)).comp hp
    have heq (g : c.ker) : (inl (x g) : M ⋊[φM] Δ) * y g = σ (geom c g) := by
      dsimp [x, y]
      rw [← hσ, inl_left_mul_inr_right]
    have hx : Continuous fun g => matRep n (A₀.comp inl) (x g) := by
      apply (hcon.mul hyi).congr
      intro g
      change matRep n A₀ _ * matRep n A₀ _ = matRep n A₀ (inl (x g))
      rw [← map_mul, ← heq g, mul_inv_cancel_right]
    have hxi : Continuous fun g => matRep n (A₀.comp inl) (x g)⁻¹ := by
      apply (hyv.mul (hcon.comp continuous_inv)).congr
      intro g
      change matRep n A₀ _ * matRep n A₀ (σ (geom c g⁻¹)) = matRep n A₀ (inl (x g)⁻¹)
      rw [← map_mul, map_inv, map_inv, ← heq g, mul_inv_rev, mul_inv_cancel_left,
        map_inv (inl : M →* M ⋊[φM] Δ)]
    have hm := regular_continuous n b _ _ hf x hx hxi
    have hs : Continuous fun g => matRep b S (y g) :=
      (continuous_of_discreteTopology (f := fun δ => matRep b S (inr δ))).comp hp
    apply (hm.mul hs).congr
    intro g
    change matRep b S (inl (x g)) * matRep b S (y g) =
      matRep b S (centralTwistParam φM c p z σ hσ (geom c g))
    rw [← map_mul, heq, centralTwistParam_apply,
      show degInt c (geom c g) = 0 from degInt_geomKerToWeil c g, zpow_zero, one_mul, ← hσ]
  -- Pass to the kernel, then recover the full action by finite-index averaging.
  · have hsub := restrict_normal (A₀.comp σ) p.ker hcr
    let k := kernelPart c p φM σ hσ
    have heq (w : p.ker) : (inl (k w) : M ⋊[φM] Δ) = σ w.val :=
      SemidirectProduct.ext rfl (hσ w.val |>.trans w.property).symm
    have hk : IsCompletelyReducibleOn ((A₀.comp inl).comp k) ⊤ := by
      have h : (A₀.comp inl).comp k = (A₀.comp σ).comp p.ker.subtype :=
        MonoidHom.ext (fun w => congrArg A₀ (heq w))
      rw [h]
      intro X hx
      obtain ⟨Y, hy, hcmp⟩ := hsub X (fun x h => hx ⟨x, h⟩ trivial)
      exact ⟨Y, fun w _ => hy w.val w.property, hcmp⟩
    have hker := regular_pullback ιℂ _ _ hf k hk
    have hbase : IsCompletelyReducibleOn (S.comp σ) ⊤ := by
      have : Finite (weilSubgroup c ⧸ p.ker) := Finite.of_injective _
        (QuotientGroup.quotientKerEquivRange p).injective
      apply completelyReducible_of_normal_charZero _ p.ker
      have h : (B.comp (inl.comp i)).comp k = (S.comp σ).comp p.ker.subtype :=
        MonoidHom.ext (fun w => congrArg S (heq w))
      rw [h] at hker
      intro X hx
      obtain ⟨Y, hy, hcmp⟩ := hker X (fun w _ => hx w.val w.property)
      exact ⟨Y, fun x h => hy ⟨x, h⟩ trivial, hcmp⟩
    apply twist_zpowers S (inl z.val) (S.comp σ) (B.comp ρ) ⊤ hbase hz
    · intro w _
      apply Commute.map _ S
      apply SemidirectProduct.ext
      · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, z.fixed, z.comm]
      · simp only [mul_right, right_inl, one_mul, mul_one]
    · intro w _
      refine ⟨(inl z.val) ^ degInt c w, ⟨degInt c w, rfl⟩, ?_⟩
      change S (centralTwistParam φM c p z σ hσ w) = S (σ w) * S _
      rw [← map_mul, ← map_zpow]
      apply congrArg S
      apply SemidirectProduct.ext
      · simp only [centralTwistParam_apply, mul_left, left_inl, z.map_zpow, z.zpow_comm]
      · simp only [centralTwistParam_apply, mul_right, right_inl, mul_one, hσ]

variable {CuspRep Rep : Type*}
  (ctx : Prop24SupportData Place CuspRep Rep c p φM φ i he)

def CuspInput : Prop :=
  ∀ μ : CuspRep, ∃ (z : CentralInvariant φM) (σ : weilSubgroup c →* M ⋊[φM] Δ),
    RawCusp c p φM φ i he ctx μ z σ ∧
    (Continuous fun g => matRep n A₀ (σ (geom c g))) ∧
    IsCompletelyReducibleOn (A₀.comp σ) ⊤

omit [CompactSpace Γ] [ZeroDimensionalSpace Γ] [T2Space Γ] in
theorem source [Finite Δ] (hproj : WeilContinuous c p) (ιℂ : PadicAlgCl ℓ ≃+* ℂ)
    (hf : RegularOver (A₀.comp inl) (B.comp (inl.comp i)))
    (hone : ctx.cusp.IsSemisimpleM 1)
    (hB : ∀ x, ctx.IsSemisimpleG x → (B x).IsSemisimple)
    (raw : CuspInput c p φ n φM i he A₀ ctx) (π : Rep) :
    ∃ ρ : weilSubgroup c →* G ⋊[φ] Δ, (∀ w, (ρ w).right = p w) ∧
      (Continuous fun g => matRep b B (ρ (geom c g))) ∧
      IsCompletelyReducibleOn (B.comp ρ) ⊤ ∧
      TrivialUnipotentRadical (B.comp ρ) ∧ LocalMatch c p φM φ i he ctx π ρ := by
  have : FiniteDimensional (PadicAlgCl ℓ) V := Module.Finite.of_basis b
  obtain ⟨μ, hsub, hsupp⟩ := ctx.cuspidal_support π
  obtain ⟨z, σ, ⟨hσ, hin, hz, hlocal⟩, hcon, hcr⟩ := raw μ
  have hsem : ctx.cusp.IsSemisimpleM (inl z.val) := by
    have h := hz 1 1 1 hone
    rw [zpow_one, mul_one] at h
    exact h
  have htz : (B (inl (i z.val))).IsSemisimple :=
    hB _ (ctx.map_semisimple _ hsem)
  obtain ⟨hc, hs⟩ := normalize c p φ b B n φM i he A₀ hproj ιℂ hf z htz σ hσ hcon hcr
  let ρ := (leviLift φM φ i he).comp (centralTwistParam φM c p z σ hσ)
  refine ⟨ρ, centralTwistParam_right φM c p z σ hσ, hc, hs, radical_trivial _ hs, ?_, ?_⟩
  · intro v hv w hw
    have h := centralTwistParam_unramified φM c p z σ hσ _ (ctx.cusp.inertia_le_ker v)
      (hin v (hsub hv)) w hw
    exact (congrArg (leviLift φM φ i he) h).trans (map_one _)
  · intro v hv
    obtain ⟨s, u, hd, hc, hss, hu, heval⟩ := hlocal v (hsub hv)
    rw [ctx.cusp.ssM_unique _ _ _ hd hc hss hu] at heval
    have hclass := centralShiftClass_cancel φM z (p (ctx.cusp.frob v))
      (degInt c (ctx.cusp.frob v)) (ctx.cusp.satakeM μ v)
    rw [← heval] at hclass
    obtain ⟨hd', hc'⟩ := centralTwistParam_jordan_decomp φM c p z σ hσ (ctx.cusp.frob v) s u hd hc
    obtain ⟨hd'', hc''⟩ := leviLift_jordan_decomp φM φ i he _ _ _ _ hd' hc'
    refine ⟨_, i u, hd'', hc'', ctx.map_semisimple _ (hz _ _ _ hss), ctx.map_unipotent u hu, ?_⟩
    rw [hsupp v hv, ← hclass]
    rfl

variable (hc : ContinuousResidues c) (I : Place → Subgroup Γ)
  {D : QuasiSplitReductionData Place GroupH (EffectiveParameter c p τ t T hc I)
    LeviM ParamM TwistB SimpleTriple RepM RepH Satake}
  {A : GroupH} (R : Realization D A p τ (le_refl τ.ker))

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]
  [T2Space Γ] [TopologicalSpace Δ] [DiscreteTopology Δ] in
theorem descend_cocycle {W : Type} [Group W]
    (q : weilSubgroup c →* W) (hq : Function.Surjective q)
    (ρ : weilSubgroup c →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w)
    (ψ : W →* G ⋊[φ] Δ) (hψ : ψ.comp q = ρ)
    (σ : W →* H ⋊[effective τ] (Δ ⧸ τ.ker))
    (hσ : σ.comp q = (projection τ).comp (transferParam p φ τ d ρ hr)) :
    let p' := rightHom.comp ψ
    ∃! d' : WeilCocycleData (φ.comp p') (τ.comp p'),
      d'.f = d.f ∧ (∀ w, d'.a (q w) = d.a w) ∧
      σ = (projection τ).comp (transferParam p' φ τ d' ψ (fun _ => rfl)) := by
  intro p'
  -- The effective projection leaves the dual group coordinate unchanged.
  let a := fun w => (d.f (ψ w).left)⁻¹ * (σ w).left
  have eq (w) : ψ (q w) = ρ w := DFunLike.congr_fun hψ w
  have ep (w) : p' (q w) = p w := (congrArg rightHom (eq w)).trans (hr w)
  have es (w) : σ (q w) = projection τ (transferParam p φ τ d ρ hr w) :=
    DFunLike.congr_fun hσ w
  have ea (w) : a (q w) = d.a w := by
    dsimp only [a]
    rw [eq, es]
    exact inv_mul_cancel_left _ _
  have hco : ∀ x y, a (x * y) = a x * (τ.comp p') x (a y) := by
    intro x y
    obtain ⟨w, rfl⟩ := hq x
    obtain ⟨u, rfl⟩ := hq y
    rw [← map_mul, ea, ea, ea, MonoidHom.comp_apply, ep]
    exact d.cocycle w u
  have hint : ∀ x g, d.f ((φ.comp p') x g) = a x * (τ.comp p') x (d.f g) * (a x)⁻¹ := by
    intro x g
    obtain ⟨w, rfl⟩ := hq x
    rw [ea, MonoidHom.comp_apply φ, MonoidHom.comp_apply τ, ep]
    exact d.intertwine w g
  let d' : WeilCocycleData (φ.comp p') (τ.comp p') := ⟨d.f, a, hco, hint⟩
  refine ⟨d', ⟨rfl, ea, ?_⟩, ?_⟩
  · apply MonoidHom.ext
    intro x
    obtain ⟨w, rfl⟩ := hq x
    rw [es, MonoidHom.comp_apply]
    apply congrArg (projection τ)
    change (⟨d.f (ρ w).left * d.a w, p w⟩ : H ⋊[τ] Δ) =
      ⟨d.f (ψ (q w)).left * a (q w), p' (q w)⟩
    rw [eq, ea, ep]
  · intro y hy
    apply WeilCocycleData.ext hy.1
    funext x
    obtain ⟨w, rfl⟩ := hq x
    exact (hy.2.1 w).trans (ea w).symm

theorem enlarge {Λ Z D X κ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
    [Group Z] [Group D] [TopologicalSpace D] [AddCommGroup X] [Module (PadicAlgCl ℓ) X]
    [Fintype κ] [DecidableEq κ] (c' : Λ →* Multiplicative ProfiniteInt) (α : D →* MulAut Z)
    (e : Module.Basis κ (PadicAlgCl ℓ) X) (S : Z ⋊[α] D →* Module.End (PadicAlgCl ℓ) X)
    (E F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (θ : weilSubgroup c' →* Z ⋊[α] D)
    (hle : E ≤ F) (hF : FiniteDimensional ℚ_[ℓ] F) (h : MatrixConditions c' α e S E θ) :
    MatrixConditions c' α e S F θ :=
  ⟨h.1, h.2.1, hF, fun w => ⟨fun a k => hle ((h.2.2.2.1 w).1 a k),
    fun a k => hle ((h.2.2.2.1 w).2 a k)⟩, h.2.2.2.2⟩

theorem from_support [Finite Δ] [Infinite Place]
    (ιℂ : PadicAlgCl ℓ ≃+* ℂ)
    {J : Type*} [NormedRing J] [NormedAlgebra ℝ J]
    (j : H ⋊[τ] Δ →* J) (hj' : Function.Injective j)
    (hcont : Continuous fun g => j (cocycleSectionHom c p φ τ d (geomKerToWeil c g)))
    (hf : RegularOver (B.comp inl) (C.comp (inl.comp d.f)))
    (hA : RegularOver (A₀.comp inl) (B.comp (inl.comp i)))
    (hone : ctx.cusp.IsSemisimpleM 1)
    (hB : ∀ x, ctx.IsSemisimpleG x → (B x).IsSemisimple)
    (hU : ∀ x, ctx.IsUnipotentG x → IsNilpotent (B (inl x) - 1))
    (raw : CuspInput c p φ n φM i he A₀ ctx) (π : Rep)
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
    (hG : ∀ v, ctx.GUnram v → R.inertia v ≤ (φ.comp p).ker)
    (hH : ∀ v, R.HUnram v → R.inertia v ≤ (τ.comp p).ker)
    (hs : ∀ v, R.inertia v ≤ p.ker → ctx.cusp.splitUnram v)
    (hIeq : R.inertia = ctx.cusp.inertia) (halign : R.frob = ctx.cusp.frob)
    (hgeo : ∀ v, I v ≤ c.ker)
    (heq : ∀ v (w : weilSubgroup c), w.val ∈ I v ↔ w ∈ R.inertia v)
    (hfin : ∀ N : OpenNormalSubgroup c.ker,
      {v | ¬ (I v).comap c.ker.subtype ≤ N.toOpenSubgroup.toSubgroup}.Finite)
    (hg : {v | ¬ ctx.GUnram v}.Finite) (hh : {v | ¬ R.HUnram v}.Finite)
    (hπ : {v | ¬ (ctx.piSphG π) v}.Finite)
    (hreadParam : ∀ η, R.param η = η.val) :
    ∃ (ρ : weilSubgroup c →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w),
    (Continuous fun g => matRep b B (ρ (geom c g))) ∧
    IsCompletelyReducibleOn (B.comp ρ) ⊤ ∧ TrivialUnipotentRadical (B.comp ρ) ∧
    LocalMatch c p φM φ i he ctx π ρ ∧
    (let L := goodPlaces12 ctx.GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) (ctx.piSphG π)
    let hi : ∀ v ∈ L, I v ≤ c.ker := fun v _ => hgeo v
    let P := goodPlacesPi ctx.GUnram ctx.cusp.splitUnram (ctx.piSphG π)
    let hp : ∀ v ∈ P, I v ≤ c.ker := fun v _ => hgeo v
    L.Nonempty ∧ Lᶜ.Finite ∧ L ⊆ P ∧ P.Nonempty ∧ Pᶜ.Finite ∧
    ∃ (r : weilSubgroup (quotientDegree c I L hc hi) →* weilSubgroup (quotientDegree c I P hc hp))
      (ψ : weilSubgroup (quotientDegree c I P hc hp) →* G ⋊[φ] Δ), ∃ σ η,
    r.comp (restrictToOpen c I L hc hi) = restrictToOpen c I P hc hp ∧
    Function.Surjective r ∧ (∀ w, degInt _ (r w) = degInt _ w) ∧
    ψ.comp (restrictToOpen c I P hc hp) = ρ ∧ IsCompletelyReducibleOn (B.comp ψ) ⊤ ∧
    (∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
      MatrixConditions _ φ b B E ψ ∧ MatrixConditions _ (effective τ) t T E σ) ∧
    IsEffectiveParameter c p τ t T hc I L hi σ ∧
    σ.comp (restrictToOpen c I L hc hi) = (projection τ).comp (transferParam p φ τ d ρ hr) ∧
    (let p' := rightHom.comp (ψ.comp r)
     ∃! d' : WeilCocycleData (φ.comp p') (τ.comp p'),
      d'.f = d.f ∧ (∀ w, d'.a (restrictToOpen c I L hc hi w) = d.a w) ∧
      σ = (projection τ).comp (transferParam p' φ τ d' (ψ.comp r) (fun _ => rfl))) ∧
    (FiniteModCenter (effective τ) σ ↔ FiniteModCenter τ (transferParam p φ τ d ρ hr)) ∧
    R.param η = σ.comp (restrictToOpen c I L hc hi) ∧
    goodPlaces12 ctx.GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) (ctx.piSphG π) =
      goodPlacesPi ctx.GUnram ctx.cusp.splitUnram (ctx.piSphG π) ∩ D.goodPlaces A η ∧
    ∃ Pi, (FiniteModCenter (effective τ) σ → D.HCuspidal A Pi) ∧
      ∀ v ∈ goodPlaces12 ctx.GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) (ctx.piSphG π),
        D.HSpherical A Pi v ∧ R.satake Pi v =
          rFrobClass p φ τ d (R.frob v) (alongFrob p φ R.frob ctx.cusp.frob halign (ctx.satakeG π) v)) := by
  have hproj : WeilContinuous c p := by
    apply (weilContinuous_iff c _).mpr
    exact section_continuous c p φ τ d hc j hj' hcont (fun z => z.right)
  obtain ⟨ρ, hr, hρ, hcr, hrad, hl⟩ := source c p φ b B n φM i he A₀ ctx hproj ιℂ hA hone hB raw π
  refine ⟨ρ, hr, hρ, hcr, hrad, hl, ?_⟩
  intro L hi P hp
  have hsplit := split_of_unramified p φ τ hj R.inertia ctx.GUnram R.HUnram ctx.cusp.splitUnram hG hH hs
  have hsub : L ⊆ P := goodPlaces12_subset_pi _ _ _ _ _ hsplit
  let r := between c I hc hgeo hsub
  have hrq := between_comp c I hc hgeo hsub
  have hsur := between_surjective c I hc hgeo hsub
  have hdg (w) : degInt _ (r w) = degInt _ w := by
    obtain ⟨x, rfl⟩ := restrictToOpen_surjective c I L hc hi w
    change degInt _ ((r.comp (res c I hc hgeo L)) x) = degInt _ (restrictToOpen c I L hc hi x)
    rw [show r.comp (res c I hc hgeo L) = res c I hc hgeo P from hrq]
    exact (degree_integralMap c _ _ (quotientDegree_comp c I P hc hp) x).trans
      (degree_integralMap c _ _ (quotientDegree_comp c I L hc hi) x).symm
  have hinertia : ∀ v ∈ P, ∀ w ∈ R.inertia v, ρ w = 1 := by
    rw [hIeq]
    exact hl.1
  obtain ⟨E, hE, heE⟩ := padic_weil_coefficients c hc w₁ hw₁ ((matRep b B).comp ρ)
    (fun a k => hρ.matrix_elem a k)
  have hp' : rightHom.comp ρ = p := MonoidHom.ext hr
  have hmat : MatrixConditions c φ b B E ρ :=
    ⟨continuous_matrix_units c (matRep b B) ρ hρ, hp'.symm ▸ hproj, hE, heE, hrad⟩
  obtain ⟨ψ, ⟨hm, hψ⟩, _⟩ := (on_open_iff c φ b B E I P hc hp hiB w₁ hw₁ ρ).mp
    ⟨hmat, fun v hv w hw => hinertia v hv w ((heq v w).mp hw)⟩
  have hcr' : IsCompletelyReducibleOn (B.comp ψ) ⊤ := by
    rw [← hψ] at hcr
    exact (reducible_comp_iff _ (restrictToOpen_surjective c I P hc hp) (B.comp ψ)).mp hcr
  obtain ⟨hn, hfinL, σ, η, hpar, hσ, hrest⟩ :=
    cofinite_lift c p φ τ d b B C t T hc I R ιℂ j hj' hcont hf ρ hr hρ hcr ha w₁ hw₁
      hiB hiC hiT hcB hcC hCT hTC h₂ h₅ hread hj _ _ _ hG hH hs hinertia _ halign (ctx.satakeG π)
      (by
        intro v hv
        obtain ⟨s, u, hd, hcomm, hss, hu, heq'⟩ := hl.2 v hv
        exact ⟨s, u, ⟨hd, hcomm, hB _ hss, hU _ hu⟩, heq'⟩)
      hgeo heq hfin hg hh hπ hreadParam
  obtain ⟨F, hF, hFm⟩ := hpar.2.2.2.2.2
  have hσm : MatrixConditions _ (effective τ) t T F σ :=
    ⟨hpar.1, hpar.2.1, hF, hFm, hpar.2.2.2.2.1⟩
  have hEF : FiniteDimensional ℚ_[ℓ] ↥(E ⊔ F) := by infer_instance
  refine ⟨hn, hfinL, hsub, hn.mono hsub, hfinL.subset (Set.compl_subset_compl.mpr hsub),
    r, ψ, σ, η, hrq, hsur, hdg, hψ, hcr', ⟨E ⊔ F,
      enlarge _ _ _ _ _ _ _ le_sup_left hEF hm, enlarge _ _ _ _ _ _ _ le_sup_right hEF hσm⟩, hpar, hσ, ?_, hrest⟩
  exact descend_cocycle c p φ τ d _ (restrictToOpen_surjective c I L hc hi) ρ hr
    (ψ.comp r) (by
      change ψ.comp ((between c I hc hgeo hsub).comp (res c I hc hgeo L)) = ρ
      rw [hrq]
      exact hψ) σ hσ

end Liuxiv.SemisimpleCuspidalSupport
