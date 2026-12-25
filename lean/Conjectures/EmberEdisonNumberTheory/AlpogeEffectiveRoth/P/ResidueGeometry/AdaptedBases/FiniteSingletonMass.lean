module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry FiniteMassSubmoduleSystem
variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem)
  (h : ∀ A : Ω.Sub Unit, rank (M := M) (φ.app Unit A) = rank A)

theorem distEqEq (x : Ω.F) : radius (mapFiltration φ h x) = radius x := by
  rw [radius, ← FiniteMassSubmoduleSystem.coneEqZero φ h, (isometryCone φ h).dist_eq, radius]

theorem coneIff_2 {x : Ω.F} : SubMatrixLowRelEqCases (mapFiltration φ h x) ↔ SubMatrixLowRelEqCases x := by
  rw [SubMatrixLowRelEqCases, SubMatrixLowRelEqCases, FiniteMassSubmoduleSystem.coneIdentity_3, distEqEq]

theorem Cone.coneInProof {gen : Set Ω.F} {vEqAdd : Set M.F} (e : ∀ y ∈ gen, mapFiltration φ h y ∈ vEqAdd) {y : Ω.F} (hy : Cone gen y) :
    Cone vEqAdd (mapFiltration φ h y) := by
  induction hy with
  | gen hy => exact .gen (e _ hy)
  | zero => rw [FiniteMassSubmoduleSystem.coneEqZero]; exact .zero
  | box _ _ a b => rw [FiniteMassSubmoduleSystem.coneIdentity]; exact .box a b
  | smul c _ a => rw [FiniteMassSubmoduleSystem.coneIdentity_2]; exact .smul c a

theorem coneIdentity_45 (a b c : Ω.F) :
    (fun v => mapFiltration φ h (onePointZMod_8 a b c v)) = onePointZMod_8 (mapFiltration φ h a) (mapFiltration φ h b) (mapFiltration φ h c) := by
  funext v
  simp only [onePointZMod_8, apply_ite (mapFiltration φ h)]

theorem supportMonomialInjectiveEq {N : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → Ω.F}
    (e : submoduleInProof_34 p N (fun v => mapFiltration φ h (z v)) = submoduleInProof_34 p N fun v => mapFiltration φ h (z' v)) : submoduleInProof_34 p N z = submoduleInProof_34 p N z' :=
  BinaryForms.submonoidEnd.submonoidEndStepEq _ _ fun s => (isometryCone φ h).injective <| by
    rw [submoduleIdentity_2, submoduleIdentity_2, ← appRangeCondition, ← appRangeCondition, ← submoduleIdentity_2, ← submoduleIdentity_2, e]

omit [Fact p.Prime] in
theorem submoduleSpanInProof_15 {s : Set (VectorModPow p m)} (hs : s.Finite) : ModulesCondition (Submodule.span _ s : subringInProof_5 p m) :=
  .inl (Submodule.fg_span hs)

omit [Fact p.Prime] in
theorem subringInProof_248 (g : stableGLModPow p m) (s : ZMod (p ^ (m + 1))) : ModulesCondition (subringInProof_63 g s) := submoduleSpanInProof_15 (Set.toFinite _)

variable {κ : ℝ} {isOfFinOrderInProof_8 : subringInProof_5 p m → Ω.F} {ζ : subringInProof_5 p m → M.F} (e : ∀ N, ModulesCondition N → mapFiltration φ h (isOfFinOrderInProof_8 N) = ζ N)
include e

theorem SubfieldSubringMassModulesData.pull (mass : Ω.mass = M.mass) (z : SubfieldSubringMassModulesData m κ ζ) : SubfieldSubringMassModulesData m κ isOfFinOrderInProof_8 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := (isometryCone φ h).injective (by rw [e _ (.inl Submodule.fg_bot), z.bot, FiniteMassSubmoduleSystem.coneEqZero])
  top := (isometryCone φ h).injective (by rw [e _ (.inr ofForallFilterUpwards), z.top, FiniteMassSubmoduleSystem.coneEqZero])
  mod N N' a b := (isometryCone φ h).injective <| by
    rw [FiniteMassSubmoduleSystem.coneIdentity, FiniteMassSubmoduleSystem.coneIdentity, e _ a, e _ b, e _ (a.submoduleEqTop b), e _ (a.degreeOfLeN b), z.mod N N' a b]
  hMatrixEqBot N N' a b := by rw [← FiniteMassSubmoduleSystem.matrixIdentity_20 φ h, e _ (.inl a), e _ (.inl b), z.hMatrixEqBot N N' a b]
  matrixEqMul_10 N N' a b := by rw [← FiniteMassSubmoduleSystem.matrixIdentity_20 φ h, e _ (.inl a), e _ (.inr b), z.matrixEqMul_10 N N' a b]
  matrixEqTop N N' a b := by rw [← FiniteMassSubmoduleSystem.matrixIdentity_20 φ h, e _ (.inr a), e _ (.inr b), z.matrixEqTop N N' a b]

theorem coneInProof_28 (g : stableGLModPow p m) {y : Ω.F} (hy : Cone (isOfFinOrderInProof_8 '' {N | ArithmeticCondition g N}) y) :
    Cone (ζ '' {N | ArithmeticCondition g N}) (mapFiltration φ h y) :=
  hy.coneInProof φ h (by rintro _ ⟨N, hN, rfl⟩; exact ⟨N, hN, (e N hN.inlInr_11).symm⟩)

theorem SubfieldSubringFlatModulesData.pull (mass : Ω.mass = M.mass) (z : SubfieldSubringFlatModulesData m κ ζ) : SubfieldSubringFlatModulesData m κ isOfFinOrderInProof_8 where
  toSubfieldSubringMassModulesData := z.toSubfieldSubringMassModulesData.pull φ h e mass
  flat g :=
    { zero := .zero
      smul := fun a _ hx => .smul a hx
      box := fun _ hx _ hy => .box hx hy
      add := fun x hx y hy w hw => by
        rw [← FiniteMassSubmoduleSystem.matrixIdentity_20 φ h, ← FiniteMassSubmoduleSystem.matrixIdentity_20 φ h w x, ← FiniteMassSubmoduleSystem.matrixIdentity_20 φ h w y, FiniteMassSubmoduleSystem.coneIdentity]
        exact (z.flat g).add _ (coneInProof_28 φ h e g hx) _ (coneInProof_28 φ h e g hy) _ (coneInProof_28 φ h e g hw) }
  normal g y hy := (coneIff_2 φ h).1 (z.normal g _ (coneInProof_28 φ h e g hy))
  base g := by
    refine supportMonomialInjectiveEq φ h ?_
    rw [coneIdentity_45, coneIdentity_45, e _ (subringInProof_248 g 0), e _ (subringInProof_248 g 1), e _ (submoduleSpanInProof_15 (Set.finite_singleton _)),
      e _ (submoduleSpanInProof_15 (Set.finite_singleton _)), e _ (submoduleSpanInProof_15 (Set.finite_singleton _))]
    exact z.base g
  zMod_43 g s := by
    refine (isometryCone φ h).injective ?_
    rw [← appRangeCondition, coneIdentity_45, FiniteMassSubmoduleSystem.coneIdentity, e _ (subringInProof_248 g _), e _ (subringInProof_248 g _),
      e _ (submoduleSpanInProof_15 (Set.finite_singleton _)), e _ (submoduleSpanInProof_15 (Set.finite_singleton _)),
      e _ (submoduleSpanInProof_15 (Set.toFinite _))]
    exact z.zMod_43 g s

end ArithmeticProofFramework.PrimePowerModules
