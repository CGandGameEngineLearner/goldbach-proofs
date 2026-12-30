import Conjectures.Liuxiv.AutomorphicParameterReduction
import Conjectures.Liuxiv.ParameterTransferReductivity

/-!
# Reductivity and the local classes of one cuspidal support parameter

Liu 2612.0205v2, Proposition 2.4(1) and Proposition 2.5, pp. 14–16.
The degree twist followed by Levi inclusion is itself a cocycle transfer.
Its section on the geometric subgroup factors through the splitting group.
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
  cocycle w v := by
    rw [degInt_mul, zpow_add, map_mul, MonoidHom.comp_apply, ← heq, z.map_zpow]
  intertwine w x := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← heq, ← map_mul, z.zpow_comm,
      map_mul, mul_inv_cancel_right]

theorem leviTwist_apply (w : weilSubgroup c) (x : M) :
    cosetMap (leviTwist c p φM φG iM heq z) w x =
      iM (z.val ^ degInt c w * x) := by
  change iM x * iM (z.val ^ degInt c w) = _
  rw [← map_mul, z.zpow_comm]

theorem transfer_eq_lift (σ : weilSubgroup c →* M ⋊[φM] Δ)
    (hσ : ∀ w, (σ w).right = p w) :
    transferParam p φM φG (leviTwist c p φM φG iM heq z) σ hσ =
      (leviLift φM φG iM heq).comp (centralTwistParam φM c p z σ hσ) := by
  apply MonoidHom.ext
  intro w
  apply SemidirectProduct.ext
  · exact leviTwist_apply c p φM φG iM heq z w _
  · rfl

theorem geometric_image :
    (geomSubgroup c).map (alphaHom c p φM φG (leviTwist c p φM φG iM heq z)) =
      ((geomSubgroup c).map p).map (inr : Δ →* G ⋊[φG] Δ) := by
  have he (w : weilSubgroup c) (hw : w ∈ geomSubgroup c) :
      alphaHom c p φM φG (leviTwist c p φM φG iM heq z) w = inr (p w) := by
    rw [alphaHom_apply]
    change (⟨iM (z.val ^ degInt c w), p w⟩ : G ⋊[φG] Δ) = _
    rw [(mem_geomSubgroup_iff c w).mp hw, zpow_zero, map_one]
    rfl
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨p w, ⟨w, hw, rfl⟩, (he w hw).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, he w hw⟩

theorem twist_geometric_finite [Finite Δ] :
    Finite ((geomSubgroup c).map
      (alphaHom c p φM φG (leviTwist c p φM φG iM heq z))) := by
  rw [geometric_image]
  exact Set.finite_coe_iff.mpr (Set.toFinite _ |>.image _)

variable (w₁ : weilSubgroup c) (m : ℕ) (hpm : p (w₁ ^ m) = 1)

theorem lift_reductive [Finite Δ]
    (hw₁ : degInt c w₁ = 1) (hm : 0 < m)
    (R : ReductivityTransferData c p φM φG (leviTwist c p φM φG iM heq z) w₁ m hpm)
    (σ : weilSubgroup c →* M ⋊[φM] Δ) (hσ : ∀ w, (σ w).right = p w)
    (hr : R.IsReductiveGFull σ.range) :
    R.IsReductiveH ((leviLift φM φG iM heq).comp (centralTwistParam φM c p z σ hσ)).range := by
  rw [← transfer_eq_lift c p φM φG iM heq z σ hσ]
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
  obtain ⟨μ, hsub, hsupp⟩ := ctx.cuspidal_support π
  obtain ⟨z, σ, ⟨hσ, hin, hz, hlocal⟩, hr, R, hM, hG⟩ := joint μ
  let ρ := (leviLift φM φG iM heq).comp (centralTwistParam φM c p z σ hσ)
  refine ⟨ρ, centralTwistParam_right φM c p z σ hσ, ?_, ?_, ?_⟩
  · rw [← hG]
    apply lift_reductive c p φM φG iM heq z w₁ m hpm hw₁ hm R σ hσ
    rwa [hM]
  · intro v hv w hw
    have h := centralTwistParam_unramified φM c p z σ hσ _ (ctx.cusp.inertia_le_ker v)
      (hin v (hsub hv)) w hw
    exact (congrArg (leviLift φM φG iM heq) h).trans (map_one _)
  · intro v hv
    obtain ⟨s, u, hd, hc, hss, hu, he⟩ := hlocal v (hsub hv)
    rw [ctx.cusp.ssM_unique _ _ _ hd hc hss hu] at he
    have hclass := centralShiftClass_cancel φM z (p (ctx.cusp.frob v))
      (degInt c (ctx.cusp.frob v)) (ctx.cusp.satakeM μ v)
    rw [← he] at hclass
    obtain ⟨hd', hc'⟩ := centralTwistParam_jordan_decomp φM c p z σ hσ (ctx.cusp.frob v) s u hd hc
    obtain ⟨hd'', hc''⟩ := leviLift_jordan_decomp φM φG iM heq _ _ _ _ hd' hc'
    refine ⟨_, iM u, hd'', hc'', ctx.map_semisimple _ (hz _ _ _ hss), ctx.map_unipotent u hu, ?_⟩
    rw [hsupp v hv, ← hclass]
    rfl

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
  obtain ⟨ρ, hρ, hr, hlocal⟩ := prop24_reductive c p φM φG iM heq ctx w₁ m hpm
    hw₁ hm redM S.IsReductiveGFull joint π
  exact ⟨ρ, hρ, hlocal, hr, prop25_step2_reductive c p φG φH d w₁ hw₁ m hm hpm hfin S ρ hρ hr⟩

end Liuxiv.CuspidalSupportReductivity
