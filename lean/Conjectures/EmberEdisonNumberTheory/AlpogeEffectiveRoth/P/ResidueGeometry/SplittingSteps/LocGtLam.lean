module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.LowOrbitRangeActionData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Θ}

theorem indepGt_7 (hX : IsUniformLocal X) (hi : Indep X Z) (f : Θ → ℤ) :
    IsUniformLocal (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ∧ Indep (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) Z :=
  hi.mvPolynomialDvdAeval hX fun c => Equiv.addRight (f c : ZMod q)

omit [NeZero q] in
theorem injGt (f : Θ → ℤ) : IsDeterminedBy (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) (pairVariables X Z) := fun _ _ e => by
  simp only [mvPolynomialPolynomial_2, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem submoduleInjective {A : MixedSampleSpace → Γ} : IsDeterminedBy A (pairVariables A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem submoduleInjective_2 {A : MixedSampleSpace → Γ} : IsDeterminedBy Z (pairVariables A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem submoduleInjectiveSubmodule : IsDeterminedBy Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstantsImpl W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (MixedSampleSpace → ZMod q) → W.M.F} {Θ : Type} {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Θ}

theorem distBound_176 (h : submoduleInProof_7 T j δ yo) (hX : IsUniformLocal X) (hi : Indep X Z) {X' : MixedSampleSpace → ZMod q} (hX' : IsUniformLocal X')
    (hi' : Indep X' (pairVariables X Z)) {g : mixedRenamingGroup} (mvPolynomialInl : moveVar g X = fun ω => X ω + X' ω) (hLocIdentity_13 : moveVar g X' = X') (dualNumberModel_2 : moveVar g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : IsFixedByStabilizer Z y) :
    dist (g • (hiN η lam • entropyFiltration W X' ⊞₂ (yo (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ⊞₂ y)))
      (hiN η lam • entropyFiltration W X' ⊞₂ (yo (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  have zMemF : IsFixedByStabilizer X' (hiN η lam • entropyFiltration W X') := submoduleMatrix_7 (submoduleMatrix_3 hX'.1) _
  have existsMatrixFull : moveVar g (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) = fun ω => (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun mvPolynomialInl ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun dualNumberModel_2 ω
    simp only [mvPolynomialPolynomial_2, Function.comp, e₁, e₂, add_right_comm]
  rw [(distIdentity_3 hi' ((matrixCondition hX'.1).smul _) zMemF ((h.eqv.aevalEqU hV).mono (injGt f)) (hy.mono submoduleInjective_2)).2,
    isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, zMemF g hLocIdentity_13, hy g dualNumberModel_2, h.eqv g _ hV, existsMatrixFull]
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero, boxMidIdentityEq, boxMidIdentityEq _ (yo (mvPolynomialPolynomial_2 _ _))]
  exact h.up _ _ (indepIff.2 ⟨hV, hX', (hi'.mono submoduleInjectiveSubmodule (injGt f)).symm⟩)

theorem locGtLam (h : submoduleInProof_7 T j δ yo) (hX : IsUniformLocal X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : IsFixedByStabilizer Z y) {L : SubBoundedLatticeHomData W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : IsFixedByStabilizer (pairVariables X Z) u) (hs : LowOrbitRangeActionData L ν ϑ R τ D (pairVariables X Z) (fun i => yo (mvPolynomialPolynomial_2 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (hiN η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : MixedSampleSpace → ZMod q, IsUniformLocal X' → hiN η lam * dist (entropyFiltration W X') ((entropyFiltration W X').truncate a) ≤ τ) :
    DistSubmoduleCondition (δ + 2 * τ + D) (locInProof_3 X (projFixedByStabilizer X u)) fun X => hiN η lam • entropyFiltration W X := by
  obtain ⟨X', hX', hi'⟩ := isRatLeSqrt (ZMod q) (hX.1.evalEqZero hi.2.1)
  obtain ⟨g, mvPolynomialInl, dualNumberModel_2⟩ := locIdentity_5 hX (hi'.elimInProof hi).2 fun c => Equiv.addRight c.1
  have hLocIdentity_13 : moveVar g X' = X' := congrArg (Prod.fst ∘ ·) dualNumberModel_2
  set x := hiN η lam • entropyFiltration W X'
  set pointSubmodule := hiN η lam • (entropyFiltration W X').truncate a
  have topInProof_2 : IsPolarToInvariants x := (matrixCondition hX'.1).smul _
  have fix : IsFixedByStabilizer X' x := submoduleMatrix_7 (submoduleMatrix_3 hX'.1) _
  have range : StepCondition pointSubmodule R := ((stepCondition_2 a _).smul _).mono ha
  have isOpenMemTarget : dist pointSubmodule x ≤ τ := by rw [RadialMetricAction.distIdentity, dist_comm]; exact clip X' hX'
  have existsMatrixFull := hs X' (fun _ => x) (fun _ => pointSubmodule) x (L.constantCoeffIdentity_2 pointSubmodule) g (δ + 2 * τ) hX' hi' (fun _ => ⟨topInProof_2, fix, range, isOpenMemTarget⟩)
    topInProof_2 fix ((L.stepConditionIff 0).1 (by rwa [L.evalIdentityEqX])) (by simp [L.valueEqZero_192]) (by simp [L.valueEqZero_192])
    (fun _ => by rw [L.evalIdentityEqX]; linarith) (by rw [L.evalIdentityEqX]; linarith) fun i => by
      have hDistBoundIdentity := distBound pointSubmodule (yo (mvPolynomialPolynomial_2 X fun ω => f i (Z ω)) ⊞₂ y) x (yo (mvPolynomialPolynomial_2 X fun ω => f i (Z ω)) ⊞₂ y)
      rw [dist_self] at hDistBoundIdentity
      linarith [distBound_51 g (pointSubmodule ⊞₂ (yo (mvPolynomialPolynomial_2 X fun ω => f i (Z ω)) ⊞₂ y)) (x ⊞₂ (yo (mvPolynomialPolynomial_2 X fun ω => f i (Z ω)) ⊞₂ y)),
        distBound_176 h hX hi hX' hi' mvPolynomialInl hLocIdentity_13 (congrArg (Prod.snd ∘ ·) dualNumberModel_2) (f i) hy]
  have hLocEqAdd_4 : moveVar g (pairVariables X' X) = pairVariables X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun hLocIdentity_13 ω) (congrFun mvPolynomialInl ω)
  have proj := (distBound_70 (g := g) (Z := pairVariables X' X) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (x ⊞₂ u)).trans existsMatrixFull
  obtain ⟨eqv, self⟩ := eqvEqY hX (submoduleMatrix_11 X u)
  rw [distBoundUIdentityEq hi' submoduleInjective topInProof_2 fix hu, isometrySmulLipschitzWithEq, fix g hLocIdentity_13, ← self, eqv g X hX, mvPolynomialInl, boxMidIdentityEq, boxMidIdentityEq x] at proj
  exact sumInProof_3 eqv (fun g E hE => by rw [smul_comm, locIdentity g hE.1])
    (indepIff.2 ⟨hX, hX', (hi'.mono submoduleInjectiveSubmodule submoduleInjective).symm⟩) proj

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
