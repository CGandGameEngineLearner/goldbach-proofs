module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LabDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
open RadialMetricAction ResidueGeometry DependsOnIndATheory
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def starIdentity (x : (MixedSampleSpace → Γ) → W.M.F) (y : (MixedSampleSpace → Δ) → W.M.F) (E : MixedSampleSpace → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem equivProdProdProdComm {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {A' : MixedSampleSpace → Γ'} {B' : MixedSampleSpace → Δ'}
    (h : IsUniformLocal (pairVariables (pairVariables A B) (pairVariables A' B'))) :
    IsUniformLocal (pairVariables (pairVariables A A') (pairVariables B B')) := h.comp (uniqueApplySymmApply (Equiv.prodProdProdComm _ _ _ _))

variable {x x' : (MixedSampleSpace → Γ) → W.M.F} {y y' : (MixedSampleSpace → Δ) → W.M.F}
theorem eqvStarIdentity (hx : Eqv x) (hy : Eqv y) : Eqv (starIdentity x y) := fun g E hE => by
  have u : IsUniformLocal (pairVariables (fun ω => (E ω).1) fun ω => (E ω).2) := hE
  rw [starIdentity, isometrySmulLipschitzWithEq, hx g _ u.computableGt, hy g _ u.snd]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem limBound {xs : ℕ → (MixedSampleSpace → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, IsUniformLocal E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) : Le x x' := fun E E' hE => by
  have box : ∀ L, IsUniformLocal L → Tendsto (fun n => xs n L ⊞₂ x' E') atTop (𝓝 (x L ⊞₂ x' E')) := fun L hL => by
    simpa only [Function.comp_def] using
      (continuousGt.tendsto (x L, x' E')).comp ((lim L hL).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (box _ (hE.addGt id).computableGt) ((box E hE.computableGt).congr fun n => (h n E E' hE).symm)
theorem invSmulSmulSmul {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) : Le x x' := by
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹
theorem xInProof {x'' : (MixedSampleSpace → Γ) → W.M.F} (h : Le x x') (e : ∀ E, IsUniformLocal E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' hE.snd ▸ h E E' hE
variable [AddCommGroup Δ]
theorem compDefMapAddGt (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) := fun E E' hE => by
  simpa only [Function.comp_def, map_add] using
    h (e ∘ E) (e ∘ E') (hE.comp (uniqueApplySymmApply (e.toEquiv.prodCongr e.toEquiv)))
theorem compDefAddEquiv (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) : Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using compDefMapAddGt e.symm h
end Limits

variable [W.IsDense]
theorem topEqv (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} (u : IsUniformLocal (pairVariables A B)) : IsPolarToInvariants (x A ⊞₂ y B) :=
  (polynomialIffMatrixCondition u.pEqZero (hx.isCentered _ u.computableGt) (hx.eqv.aevalEqU u.computableGt) (hy.eqv.aevalEqU u.snd)).2 (hy.isCentered _ u.snd)
theorem starIdentity_8 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) : IsCenteredEquivariant (starIdentity x y) :=
  ⟨eqvStarIdentity hx.eqv hy.eqv, fun E hE => topEqv hx hy (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE⟩

theorem indTopEq (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : Eqv y') {A A' : MixedSampleSpace → Γ} {B B' : MixedSampleSpace → Δ}
    (h : IsUniformLocal (pairVariables (pairVariables A B) (pairVariables A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', ind⟩ := indepIff.1 h
  exact (distIdentity_2 ind (hx.isCentered _ u.computableGt) (hy.isCentered _ u.snd) (topEqv hx hy u)
    ((hx.eqv.aevalEqU u.computableGt).mono (submoduleInjective A B)) ((hy.eqv.aevalEqU u.snd).mono (submoduleInjective_2 A B))
    ((hx'.aevalEqU u'.computableGt).mono (submoduleInjective A' B')) ((hy'.aevalEqU u'.snd).mono (submoduleInjective_2 A' B'))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem starIdentity_6 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') :
    Le (starIdentity x y) (starIdentity x' y') := fun E E' hE => by
  have cross := equivProdProdProdComm (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE
  refine (indTopEq hx hy hx' hy' (hE.addGt id)).trans (.trans ?_ (indTopEq hx hy hx' hy' hE).symm)
  exact congrArg₂ (· ⊞₂ ·) (h₁ _ _ cross.computableGt) (h₂ _ _ cross.snd)

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem crossFixEq (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : IsCenteredEquivariant y') {A A' : MixedSampleSpace → Γ} {B B' : MixedSampleSpace → Δ}
    (h : IsUniformLocal (pairVariables (pairVariables A B) (pairVariables A' B'))) :
    projFixedByStabilizer (pairVariables A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  have cross := equivProdProdProdComm h
  have fix : IsFixedByStabilizer (pairVariables A A') (x A ⊞₂ x' A') := (eqvStarIdentity hx.eqv hx').aevalEqU cross.computableGt
  have fix' : IsFixedByStabilizer (pairVariables B B') (y B ⊞₂ y' B') := (eqvStarIdentity hy.eqv hy'.eqv).aevalEqU cross.snd
  rw [indTopEq hx hy hx' hy'.eqv h, boxMidIdentityEq,
    projectionToBaseCongrMatrixEq cross.pEqZero.symm (submoduleInjectiveSubmodule _) (topEqv hy hy' cross.snd) fix' fix]
  exact IsCompleteCAT0.projEqX ((submoduleMatrixIsClosed _).1.projIdentitySmul (submoduleMatrixIsClosed _).2) fix

omit [Fintype Γ] [W.IsDense] in
theorem addIdentity_128 (A A' : MixedSampleSpace → Γ) (u : W.M.F) : projFixedByStabilizer (pairVariables (fun ω => A ω + A' ω) A') u = projFixedByStabilizer (pairVariables A A') u :=
  projMonoEq (dependsOnGt (fun c : Γ × Γ => (c.1 + c.2, c.2)) (pairVariables A A')) (fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂) u

theorem indAllInProof (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : IsCenteredEquivariant y') (h : Le (starIdentity x y) (starIdentity x' y')) :
    Le x x' := fun A A' hA => by
  obtain ⟨B, hB, ind⟩ := isRatLeSqrt (Δ × Δ) hA.1
  have all : IsUniformLocal (pairVariables (pairVariables A fun ω => (B ω).1) (pairVariables A' fun ω => (B ω).2)) :=
    equivProdProdProdComm (indepIff.2 ⟨hA, (hB :), ind.symm⟩ : IsUniformLocal (pairVariables (pairVariables A A') B))
  have existsMatrixFull : IsUniformLocal (pairVariables (pairVariables (fun ω => A ω + A' ω) fun ω => (B ω).1 + (B ω).2) (pairVariables A' fun ω => (B ω).2)) :=
    all.addGt id
  rw [← crossFixEq hx hy hx' hy' all, ← crossFixEq hx hy hx' hy' existsMatrixFull, addIdentity_128]
  have fixed := h _ _ all
  exact congrArg (projFixedByStabilizer (pairVariables A A')) fixed

end ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
