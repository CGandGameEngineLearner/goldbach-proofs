import Conjectures.Liuxiv.AutomorphicParameterReduction
import Conjectures.Liuxiv.ParameterTransferReductivity

/-!
# Cuspidal support and reductivity

Liu, liuxiv:2612.0205v2, Propositions 2.4 and 2.5. The same cuspidal
witness gives both the local matching and the reductive source for transfer.
-/

open Liuxiv.WeilGroupDegree Liuxiv.LGroupHomomorphism
  Liuxiv.FunctorialityFromReciprocity Liuxiv.AutomorphicParameterReduction
  Liuxiv.ParameterTransferReductivity SemidirectProduct

namespace Liuxiv.CuspidalSupportReductivity

variable {Γ Δ M G : Type*} [Group Γ] [Group Δ] [Group M] [Group G]
  (c : Γ →* Multiplicative ProfiniteInt)
  (p : weilSubgroup c →* Δ) (φM : Δ →* MulAut M) (φG : Δ →* MulAut G)
  (iM : M →* G) (heq : ∀ δ m, iM (φM δ m) = φG δ (iM m))

section Twist
variable (z : CentralInvariant φM)

noncomputable def leviTwist (c : Γ →* Multiplicative ProfiniteInt)
    (p : weilSubgroup c →* Δ) (φM : Δ →* MulAut M) (φG : Δ →* MulAut G)
    (iM : M →* G) (heq : ∀ δ m, iM (φM δ m) = φG δ (iM m))
    (z : CentralInvariant φM) : WeilCocycleData (φM.comp p) (φG.comp p) where
  f := iM
  a w := iM (z.val ^ degInt c w)
  cocycle w u := by
    rw [degInt_mul, zpow_add, map_mul, MonoidHom.comp_apply, ← heq, z.map_zpow]
  intertwine w x := by
    simp only [MonoidHom.comp_apply, ← heq, ← map_mul, ← map_inv]
    rw [z.zpow_comm, mul_inv_cancel_right]

theorem leviTwist_apply (w : weilSubgroup c) (x : M) :
    cosetMap (leviTwist c p φM φG iM heq z) w x =
      iM (z.val ^ degInt c w * x) := by
  change iM x * iM (z.val ^ degInt c w) = _
  rw [z.zpow_comm, map_mul]

theorem transfer_eq_lift (σ : weilSubgroup c →* M ⋊[φM] Δ)
    (hσ : ∀ w, (σ w).right = p w) :
    transferParam p φM φG (leviTwist c p φM φG iM heq z) σ hσ =
      (leviLift φM φG iM heq).comp (centralTwistParam φM c p z σ hσ) := by
  apply MonoidHom.ext
  intro w
  exact SemidirectProduct.ext (leviTwist_apply c p φM φG iM heq z w (σ w).left) rfl

theorem geometric_image :
    (geomSubgroup c).map (alphaHom c p φM φG (leviTwist c p φM φG iM heq z)) =
      ((geomSubgroup c).map p).map (inr : Δ →* G ⋊[φG] Δ) := by
  have h (w : weilSubgroup c) (hw : w ∈ geomSubgroup c) :
      alphaHom c p φM φG (leviTwist c p φM φG iM heq z) w = inr (p w) := by
    refine SemidirectProduct.ext ?_ rfl
    change iM (z.val ^ degInt c w) = 1
    rw [(mem_geomSubgroup_iff c w).mp hw, zpow_zero, map_one]
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨p w, ⟨w, hw, rfl⟩, (h w hw).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, h w hw⟩

theorem twist_geometric_finite [Finite Δ] :
    Finite ((geomSubgroup c).map
      (alphaHom c p φM φG (leviTwist c p φM φG iM heq z))) := by
  rw [geometric_image]
  exact Finite.of_surjective _ ((inr : Δ →* G ⋊[φG] Δ).subgroupMap_surjective
    ((geomSubgroup c).map p))

variable (w₁ : weilSubgroup c) (m : ℕ) (hpm : p (w₁ ^ m) = 1)

theorem lift_reductive [Finite Δ]
    (hw₁ : degInt c w₁ = 1) (hm : 0 < m)
    (R : ReductivityTransferData c p φM φG (leviTwist c p φM φG iM heq z) w₁ m hpm)
    (σ : weilSubgroup c →* M ⋊[φM] Δ) (hσ : ∀ w, (σ w).right = p w)
    (hr : R.IsReductiveGFull σ.range) :
    R.IsReductiveH ((leviLift φM φG iM heq).comp (centralTwistParam φM c p z σ hσ)).range := by
  rw [← transfer_eq_lift]
  exact prop25_step2_reductive c p φM φG _ w₁ hw₁ m hm hpm
    (twist_geometric_finite c p φM φG iM heq z) R σ hσ hr

end Twist

variable {Place CuspRep Rep : Type*}
  (ctx : Prop24SupportData Place CuspRep Rep c p φM φG iM heq)
  (w₁ : weilSubgroup c) (m : ℕ) (hpm : p (w₁ ^ m) = 1)

def RawCusp (π' : CuspRep) (z : CentralInvariant φM)
    (σ : weilSubgroup c →* M ⋊[φM] Δ) : Prop :=
  (∀ w, (σ w).right = p w) ∧
  (∀ v ∈ goodPlacesPi ctx.cusp.MUnram ctx.cusp.splitUnram (ctx.cusp.piSph π'),
    ∀ w ∈ ctx.cusp.inertia v, σ w = 1) ∧
  (∀ (n : ℤ) (s : M) (δ : Δ), ctx.cusp.IsSemisimpleM ⟨s, δ⟩ →
    ctx.cusp.IsSemisimpleM ⟨z.val ^ n * s, δ⟩) ∧
  ∀ v ∈ goodPlacesPi ctx.cusp.MUnram ctx.cusp.splitUnram (ctx.cusp.piSph π'),
    ∃ s u : M,
      σ (ctx.cusp.frob v) = (⟨s, p (ctx.cusp.frob v)⟩ : M ⋊[φM] Δ) * inl u ∧
      Commute (⟨s, p (ctx.cusp.frob v)⟩ : M ⋊[φM] Δ) (inl u) ∧
      ctx.cusp.IsSemisimpleM ⟨s, p (ctx.cusp.frob v)⟩ ∧ ctx.cusp.IsUnipotentM u ∧
      Quot.mk (TwistedConj φM (p (ctx.cusp.frob v))) (ctx.cusp.ssM (σ (ctx.cusp.frob v))).left =
        centralShiftClass φM z (p (ctx.cusp.frob v)) (-(degInt c (ctx.cusp.frob v)))
          (ctx.cusp.satakeM π' v)

def JointCusp (redM : Subgroup (M ⋊[φM] Δ) → Prop)
    (redG : Subgroup (G ⋊[φG] Δ) → Prop) : Prop :=
  ∀ π' : CuspRep, ∃ (z : CentralInvariant φM) (σ : weilSubgroup c →* M ⋊[φM] Δ),
    RawCusp c p φM φG iM heq ctx π' z σ ∧ redM σ.range ∧
    ∃ R : ReductivityTransferData c p φM φG (leviTwist c p φM φG iM heq z) w₁ m hpm,
      R.IsReductiveGFull = redM ∧ R.IsReductiveH = redG

def LocalMatch (π : Rep) (ρ : weilSubgroup c →* G ⋊[φG] Δ) : Prop :=
  (∀ v ∈ goodPlacesPi ctx.GUnram ctx.cusp.splitUnram (ctx.piSphG π),
    ∀ w ∈ ctx.cusp.inertia v, ρ w = 1) ∧
  ∀ v ∈ goodPlacesPi ctx.GUnram ctx.cusp.splitUnram (ctx.piSphG π), ∃ s u : G,
    ρ (ctx.cusp.frob v) = (⟨s, p (ctx.cusp.frob v)⟩ : G ⋊[φG] Δ) * inl u ∧
    Commute (⟨s, p (ctx.cusp.frob v)⟩ : G ⋊[φG] Δ) (inl u) ∧
    ctx.IsSemisimpleG ⟨s, p (ctx.cusp.frob v)⟩ ∧ ctx.IsUnipotentG u ∧
    ctx.satakeG π v = Quot.mk (TwistedConj φG (p (ctx.cusp.frob v))) s

theorem prop24_reductive [Finite Δ] (hw₁ : degInt c w₁ = 1) (hm : 0 < m)
    (redM : Subgroup (M ⋊[φM] Δ) → Prop) (redG : Subgroup (G ⋊[φG] Δ) → Prop)
    (joint : JointCusp c p φM φG iM heq ctx w₁ m hpm redM redG) (π : Rep) :
    ∃ ρ : weilSubgroup c →* G ⋊[φG] Δ, (∀ w, (ρ w).right = p w) ∧
      redG ρ.range ∧ LocalMatch c p φM φG iM heq ctx π ρ := by
  obtain ⟨π', hsub, hlocal⟩ := ctx.cuspidal_support π
  obtain ⟨z, σ, ⟨hσ, hI, hcentral, hF⟩, hr, R, hM, hG⟩ := joint π'
  let ρM := centralTwistParam φM c p z σ hσ
  refine ⟨(leviLift φM φG iM heq).comp ρM, centralTwistParam_right φM c p z σ hσ,
    ?_, ?_, ?_⟩
  · rw [← hG]
    apply lift_reductive c p φM φG iM heq z w₁ m hpm hw₁ hm R σ hσ
    rw [hM]
    exact hr
  · intro v hv
    exact leviLift_res_unramified φM φG iM heq (MonoidHom.id _) ρM _ _
      (fun _ hw => hw) (centralTwistParam_unramified φM c p z σ hσ _
        (ctx.cusp.inertia_le_ker v) (hI v (hsub hv)))
  intro v hv
  obtain ⟨s, u, hd, hc, hs, hu, hsat⟩ := hF v (hsub hv)
  let w := ctx.cusp.frob v
  let s' := z.val ^ degInt c w * s
  obtain ⟨ht, htcomm⟩ := centralTwistParam_jordan_decomp φM c p z σ hσ w s u hd hc
  obtain ⟨hl, hlcomm⟩ := leviLift_jordan_decomp φM φG iM heq _ s' u _ ht htcomm
  refine ⟨iM s', iM u, hl, hlcomm, ctx.map_semisimple _ (hcentral _ _ _ hs),
    ctx.map_unipotent u hu, ?_⟩
  rw [ctx.cusp.ssM_unique _ _ _ hd hc hs hu] at hsat
  have hshift : Quot.mk (TwistedConj φM (p w)) s' = ctx.cusp.satakeM π' v :=
    (congrArg (centralShiftClass φM z (p w) (degInt c w)) hsat).trans
      (centralShiftClass_cancel φM z _ _ _)
  rw [hlocal v hv, ← hshift, leviFrobClass_mk]

theorem prop24_to_prop25 {H : Type*} [Group H] [Finite Δ]
    (hw₁ : degInt c w₁ = 1) (hm : 0 < m)
    (φH : Δ →* MulAut H) (d : WeilCocycleData (φG.comp p) (φH.comp p))
    (hfin : Finite ((geomSubgroup c).map (alphaHom c p φG φH d)))
    (S : ReductivityTransferData c p φG φH d w₁ m hpm)
    (redM : Subgroup (M ⋊[φM] Δ) → Prop)
    (joint : JointCusp c p φM φG iM heq ctx w₁ m hpm redM S.IsReductiveGFull)
    (π : Rep) :
    ∃ (ρ : weilSubgroup c →* G ⋊[φG] Δ) (hρ : ∀ w, (ρ w).right = p w),
      LocalMatch c p φM φG iM heq ctx π ρ ∧ S.IsReductiveGFull ρ.range ∧
      S.IsReductiveH (transferParam p φG φH d ρ hρ).range := by
  obtain ⟨ρ, hρ, hr, hmatch⟩ := prop24_reductive c p φM φG iM heq ctx w₁ m hpm
    hw₁ hm redM S.IsReductiveGFull joint π
  exact ⟨ρ, hρ, hmatch, hr,
    prop25_step2_reductive c p φG φH d w₁ hw₁ m hm hpm hfin S ρ hρ hr⟩

end Liuxiv.CuspidalSupportReductivity
