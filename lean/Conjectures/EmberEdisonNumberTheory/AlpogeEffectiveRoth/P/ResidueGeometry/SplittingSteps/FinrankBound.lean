module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.LocGtLam

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

variable {Γ Δ Θ : Type}

theorem zInProof {Γ' : Type} {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Γ'} (hA : IsDeterminedBy A Z) (hB : IsDeterminedBy B Z) :
    IsDeterminedBy (pairVariables A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem submoduleMatrixMonoEq {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ}
    (hA : Indep A (pairVariables B Z)) (hB : Indep B Z) {a b y d : W.M.F} (sumLeMul : IsPolarToInvariants a) (fa : IsFixedByStabilizer A a) (nb : IsPolarToInvariants b)
    (fb : IsFixedByStabilizer B b) (xEqZero : IsFixedByStabilizer Z y) (fd : IsFixedByStabilizer Z d) : (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have modelInProof_50 : IsFixedByStabilizer (pairVariables B Z) b := fb.mono submoduleInjective
  have closeInProof : IsFixedByStabilizer (pairVariables B Z) y := xEqZero.mono submoduleInjective_2
  have hFiniteDimensionalIdentity_3 : IsFixedByStabilizer (pairVariables B Z) d := fd.mono submoduleInjective_2
  rw [← (distIdentity_3 hA sumLeMul fa modelInProof_50 (submoduleMatrixGt closeInProof hFiniteDimensionalIdentity_3)).2, ← (distIdentity_3 hA sumLeMul fa closeInProof (submoduleMatrixGt modelInProof_50 hFiniteDimensionalIdentity_3)).2,
    boxMidIdentityEq y (b ⊞₂ d), ← (distIdentity_3 hB nb fb fd xEqZero).2, boxMidIdentityEq d]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstantsImpl W n lam η}
  {j : ℕ} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

abbrev polynomialInProof_2 (T : TowerConstantsImpl W n lam η) (j : ℕ) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ hiN η lam • T.G j E₂

omit [Fact p.Prime] in
theorem indepInProof_22 {Z : MixedSampleSpace → Θ} (h₁ : IsUniformLocal E₁) (hi : Indep E₁ (pairVariables E₂ Z)) (s : ℤ) :
    IsUniformLocal (isHomogeneousMemAlgebraMap E₁ E₂ s) ∧ Indep (isHomogeneousMemAlgebraMap E₁ E₂ s) (pairVariables E₂ Z) :=
  hi.mvPolynomialDvdAeval h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem shiftZMod (h : IsUniformLocal (pairVariables E₁ E₂)) (s : ℤ) : IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := indepIff.1 h
  obtain ⟨u, i⟩ := indepInProof_22 h₁ (hi.mono submoduleInjectiveSubmodule (zInProof submoduleInjectiveSubmodule submoduleInjectiveSubmodule)) s
  exact indepIff.2 ⟨u, h₂, i.mono submoduleInjectiveSubmodule submoduleInjective⟩

theorem matrixConditionPolynomial (hj : j < n) (h : IsUniformLocal (pairVariables E₁ E₂)) (s : ℤ) :
    IsPolarToInvariants (polynomialInProof_2 T j E₁ E₂ s) ∧ IsFixedByStabilizer (pairVariables E₁ E₂) (polynomialInProof_2 T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := indepIff.1 (shiftZMod h s)
  have algebraMapIdentity_5 := (T.hLtInProof_2 j hj).eqv.aevalEqU u
  have subgroupInProof_16 := submoduleMatrix_7 ((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU h₂) (hiN η lam)
  refine ⟨(polynomialIffMatrixCondition i ((T.hLtInProof_2 j hj).isCentered _ u) algebraMapIdentity_5 subgroupInProof_16).2 (((T.eqvReflSubmoduleMatrix j hj.le).isCentered _ h₂).smul _),
    submoduleMatrixGt (algebraMapIdentity_5.mono fun _ _ e => ?_) (subgroupInProof_16.mono submoduleInjective_2)⟩
  simp only [isHomogeneousMemAlgebraMap, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (MixedSampleSpace → ZMod q) → W.M.F} {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Θ}

abbrev finrankBound (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem distLeAdd_30 (hj : j < n) (h : submoduleInProof_7 T j δ yo) (hX : IsUniformLocal X) (hi : Indep X Z) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E)
    (submoduleZMod : IsDeterminedBy E Z) (h₁ : IsUniformLocal E₁) (h₂ : IsUniformLocal E₂) (i₁ : Indep E₁ (pairVariables E₂ (pairVariables X Z))) (i₂ : Indep E₂ (pairVariables X Z))
    {g : mixedRenamingGroup} (g₁ : moveVar g E₁ = fun ω => E₁ ω + finrankBound p n (X ω)) (g₂ : moveVar g E₂ = fun ω => E₂ ω + E ω)
    (dualNumberModel_2 : moveVar g (pairVariables X Z) = pairVariables X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : eventProbability (fun ω => finrankBound p n (X ω) + s * E ω ≠ finrankBound p n (mvPolynomialPolynomial_2 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', IsUniformLocal L → IsUniformLocal L' → eventProbability (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (polynomialInProof_2 T j E₁ E₂ s ⊞₂ (yo (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ⊞₂ hiN η lam • T.G j E)))
      (polynomialInProof_2 T j E₁ E₂ s ⊞₂ (yo (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ⊞₂ hiN η lam • T.G j E)) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  obtain ⟨hL, iL⟩ := indepInProof_22 h₁ i₁ s
  set V := mvPolynomialPolynomial_2 X fun ω => f (Z ω)
  have fVImpl : IsDeterminedBy V (pairVariables X Z) := injGt f
  have hAdjoinIdentity : IsDeterminedBy E (pairVariables X Z) := fun _ _ e => submoduleZMod _ _ (Prod.mk.inj e).2
  have iVImpl : Indep (isHomogeneousMemAlgebraMap E₁ E₂ s) V := iL.mono submoduleInjectiveSubmodule fun _ _ e => fVImpl _ _ (Prod.mk.inj e).2
  have q := T.hLtInProof_2 j hj
  have G := T.eqvReflSubmoduleMatrix j hj.le
  have xEqZero : IsFixedByStabilizer (pairVariables X Z) (yo V) := (h.eqv.aevalEqU hV).mono fVImpl
  have fd : IsFixedByStabilizer (pairVariables X Z) (hiN η lam • T.G j E) := submoduleMatrix_7 ((G.eqv.aevalEqU hE).mono hAdjoinIdentity) _
  have flat := (T.hLe_15 j hj.le).smul (hiN η lam) E₂ E (indepIff.2 ⟨h₂, hE, i₂.mono submoduleInjectiveSubmodule hAdjoinIdentity⟩)
  rw [submoduleMatrixMonoEq iL i₂ (q.isCentered _ hL) (q.eqv.aevalEqU hL) ((G.isCentered _ h₂).smul _) (submoduleMatrix_7 (G.eqv.aevalEqU h₂) _) xEqZero fd,
    isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, xEqZero g dualNumberModel_2, fd g dualNumberModel_2, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (distBound _ _ _ _).trans ?_
  have shift := h.totalDegreeIffEval V hV _ hL iVImpl
  have hL' : IsUniformLocal fun ω => isHomogeneousMemAlgebraMap E₁ E₂ s ω + finrankBound p n (V ω) := (iVImpl.mvPolynomialDvdAeval hL fun c => Equiv.addRight (finrankBound p n c)).1
  have isOpenMemTarget := mod _ _ (hL.locInProof g) hL' (le_of_eq_of_le (congrArg eventProbability (funext fun ω => ?_)) wrap)
  · have triImpl := distBound (T.q j (moveVar g (isHomogeneousMemAlgebraMap E₁ E₂ s))) (yo V) (T.q j fun ω => isHomogeneousMemAlgebraMap E₁ E₂ s ω + finrankBound p n (V ω)) (yo V)
    rw [dist_self] at triImpl ⊢
    linarith [dist_triangle (T.q j (moveVar g (isHomogeneousMemAlgebraMap E₁ E₂ s)) ⊞₂ yo V)
      ((T.q j fun ω => isHomogeneousMemAlgebraMap E₁ E₂ s ω + finrankBound p n (V ω)) ⊞₂ yo V) (T.q j (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ yo V)]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + finrankBound p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : moveVar g (isHomogeneousMemAlgebraMap E₁ E₂ s) ω = isHomogeneousMemAlgebraMap E₁ E₂ s ω + (finrankBound p n (X ω) + s * E ω) := by
      simp only [isHomogeneousMemAlgebraMap, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]

omit [NeZero q] in
theorem distBound_181 (hj : j < n) (h₁ : IsUniformLocal E₁) (h₂ : IsUniformLocal E₂) (i₁ : Indep E₁ (pairVariables E₂ (pairVariables X Z)))
    (i₂ : Indep E₂ (pairVariables X Z)) {g : mixedRenamingGroup} (g₁ : moveVar g E₁ = fun ω => E₁ ω + finrankBound p n (X ω)) (mvPolynomialInl : moveVar g X = X)
    {u : W.M.F} (hu : IsFixedByStabilizer (pairVariables X Z) u) :
    dist (T.q j (fun ω => E₁ ω + finrankBound p n (X ω)) ⊞₂ projFixedByStabilizer X u) (T.q j E₁ ⊞₂ projFixedByStabilizer X u) ≤
      dist (g • (polynomialInProof_2 T j E₁ E₂ 0 ⊞₂ u)) (polynomialInProof_2 T j E₁ E₂ 0 ⊞₂ u) := by
  have q := T.hLtInProof_2 j hj
  have G := T.eqvReflSubmoduleMatrix j hj.le
  have subgroupInProof_16 : IsFixedByStabilizer E₂ (hiN η lam • T.G j E₂) := submoduleMatrix_7 (G.eqv.aevalEqU h₂) _
  have zero : isHomogeneousMemAlgebraMap E₁ E₂ 0 = E₁ := funext fun ω => by simp [isHomogeneousMemAlgebraMap]
  have hLocEqAdd_4 : moveVar g (pairVariables E₁ X) = pairVariables (fun ω => E₁ ω + finrankBound p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun mvPolynomialInl ω)
  have proj := distBound_70 (g := g) (Z := pairVariables E₁ X) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (polynomialInProof_2 T j E₁ E₂ 0 ⊞₂ u)
  refine le_of_eq_of_le ?_ proj
  rw [polynomialInProof_2, zero, ← (distIdentity_3 i₁ (q.isCentered _ h₁) (q.eqv.aevalEqU h₁) (subgroupInProof_16.mono submoduleInjective) (hu.mono submoduleInjective_2)).2,
    boxMonoEq i₁ i₂ submoduleInjective (q.isCentered _ h₁) (q.eqv.aevalEqU h₁) ((G.isCentered _ h₂).smul _) subgroupInProof_16 hu, isometrySmulLipschitzWithEq, q.eqv g _ h₁, g₁,
    submoduleMatrix_11 X u g mvPolynomialInl]

theorem finrankBoundLoc (hj : j < n) (h : submoduleInProof_7 T j δ yo) (hX : IsUniformLocal X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : SubBoundedLatticeHomData W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : IsFixedByStabilizer (pairVariables X Z) u)
    (hs : LowOrbitRangeActionData L ν ϑ R τ D (pairVariables X Z) (fun i => yo (mvPolynomialPolynomial_2 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (hiN η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, IsUniformLocal (pairVariables E₁ E₂) → dist (polynomialInProof_2 T j E₁ E₂ s) ((polynomialInProof_2 T j E₁ E₂ s).truncate a) ≤ τ)
    (aevalEqAlgebraMap : ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) → ∃ χ : L2Filtration L.S, StepCondition χ R ∧ L.stepSub_2 χ ≠ ∞ ∧ ϑ * (L.stepSub_2 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.evalIdentity_14 (s : AlgebraicClosure (ZMod p)) χ) (polynomialInProof_2 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, eventProbability (fun ω => finrankBound p n (X ω) + c i * ε (Z ω) ≠ finrankBound p n (mvPolynomialPolynomial_2 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', IsUniformLocal L → IsUniformLocal L' → eventProbability (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : MixedSampleSpace → ZMod q) (hX' : IsUniformLocal X') :
    IndepDistCondition (δ + κ + 4 * τ + D) (T.q j) X' (finrankBound p n) (locInProof_3 X (projFixedByStabilizer X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := isRatLeSqrt (ZMod (p ^ n)) (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := isRatLeSqrt (ZMod (p ^ n)) (h₂.1.evalEqZero i₂.2.1)
  have h₁₂ : IsUniformLocal (pairVariables E₁ E₂) := indepIff.2 ⟨h₁, h₂, i₁.mono submoduleInjectiveSubmodule submoduleInjective⟩
  have i₁₂ := (i₁.elimInProof i₂).1
  obtain ⟨g, inlInProof_2, dualNumberModel_2⟩ := locIdentity_5 h₁₂ i₁₂ fun z => Equiv.addRight (finrankBound p n z.1, ε z.2)
  have g₁ : moveVar g E₁ = fun ω => E₁ ω + finrankBound p n (X ω) := congrArg (Prod.fst ∘ ·) inlInProof_2
  have g₂ : moveVar g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) inlInProof_2
  obtain ⟨χ, range, fin, dg, isOpenMemTarget⟩ := aevalEqAlgebraMap E₁ E₂ h₁₂
  have existsMatrixFull := hs (pairVariables E₁ E₂) (fun i => polynomialInProof_2 T j E₁ E₂ (c i)) (fun i => (polynomialInProof_2 T j E₁ E₂ (c i)).truncate a)
    (polynomialInProof_2 T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(matrixConditionPolynomial hj h₁₂ _).1, (matrixConditionPolynomial hj h₁₂ _).2,
      (stepCondition_2 a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (matrixConditionPolynomial hj h₁₂ 0).1
    (matrixConditionPolynomial hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ isOpenMemTarget (c i)) (by simpa using isOpenMemTarget 0) fun i => by
      set v := yo (mvPolynomialPolynomial_2 X fun ω => f i (Z ω))
      have inner := distBound v y v (hiN η lam • T.G j fun ω => ε (Z ω))
      have dualNumber_2 := distBound ((polynomialInProof_2 T j E₁ E₂ (c i)).truncate a) (v ⊞₂ y) (polynomialInProof_2 T j E₁ E₂ (c i))
        (v ⊞₂ hiN η lam • T.G j fun ω => ε (Z ω))
      rw [dist_self] at inner
      rw [dist_comm (L2Filtration.truncate _ _)] at dualNumber_2
      linarith [distBound_51 g ((polynomialInProof_2 T j E₁ E₂ (c i)).truncate a ⊞₂ (v ⊞₂ y))
        (polynomialInProof_2 T j E₁ E₂ (c i) ⊞₂ (v ⊞₂ hiN η lam • T.G j fun ω => ε (Z ω))), clip E₁ E₂ (c i) h₁₂,
        distLeAdd_30 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ dualNumberModel_2 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := eqvEqY hX (submoduleMatrix_11 X u)
  refine hiHX (T.hLtInProof_2 j hj).eqv eqv (E := E₁) (X := X) (indepIff.2 ⟨h₁, hX, i₁.mono submoduleInjectiveSubmodule
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (distBound_181 hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) dualNumberModel_2) hu).trans existsMatrixFull

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
