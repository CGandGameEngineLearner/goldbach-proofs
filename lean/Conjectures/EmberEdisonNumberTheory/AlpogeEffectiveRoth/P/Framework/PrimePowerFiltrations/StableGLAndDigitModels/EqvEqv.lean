module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Chart

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0

section Prod
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
def singleIdentity_2 (x : (MixedSampleSpace → Γ) → W.M.F) (y : (MixedSampleSpace → Δ) → W.M.F) (e : MixedSampleSpace → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem indepGt_5 {e : MixedSampleSpace → Γ × Δ} (he : IsUniformLocal e) :
    IsUniformLocal (Prod.fst ∘ e) ∧ IsUniformLocal (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) := indepIff.1 he

variable [W.IsDense]
theorem matrixCondition_12 {x : (MixedSampleSpace → Γ) → W.M.F} {y : (MixedSampleSpace → Δ) → W.M.F} (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) {e : MixedSampleSpace → Γ}
    {e' : MixedSampleSpace → Δ} (he : IsUniformLocal (pairVariables e e')) : IsPolarToInvariants (x e ⊞₂ y e') :=
  let ⟨u, u', i⟩ := indepIff.1 he
  (polynomialIffMatrixCondition i (hx.isCentered e u) (hx.eqv.aevalEqU u) (hy.eqv.aevalEqU u')).2 (hy.isCentered e' u')
omit [W.IsDense] in
theorem submoduleMatrix_18 {x : (MixedSampleSpace → Γ) → W.M.F} {y : (MixedSampleSpace → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {e : MixedSampleSpace → Γ}
    {e' : MixedSampleSpace → Δ} (he : IsUniformLocal (pairVariables e e')) : IsFixedByStabilizer (pairVariables e e') (x e ⊞₂ y e') :=
  let ⟨u, u', _⟩ := indepIff.1 he
  (submoduleMatrixIsClosed _).1.box _ ((hx.aevalEqU u).mono (submoduleInjective e e')) _ ((hy.aevalEqU u').mono (submoduleInjective_2 e e'))

theorem singleIdentity_57 {x : (MixedSampleSpace → Γ) → W.M.F} {y : (MixedSampleSpace → Δ) → W.M.F} (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) : IsCenteredEquivariant (singleIdentity_2 x y) where
  eqv g e he := by
    rw [singleIdentity_2, isometrySmulLipschitzWithEq, hx.eqv g _ (indepGt_5 he).1, hy.eqv g _ (indepGt_5 he).2.1]; rfl
  isCentered e he := matrixCondition_12 hx hy he
omit [W.IsDense] in
theorem eqvSmulGt {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (c : ℝ≥0) : IsCenteredEquivariant fun e => c • x e where
  eqv g e he := by rw [smul_comm, hx.eqv g e he]
  isCentered e he := (hx.isCentered e he).smul c

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem singleIdentity_21 {x x' : (MixedSampleSpace → Γ) → W.M.F} {y y' : (MixedSampleSpace → Δ) → W.M.F} (hx : IsCenteredEquivariant x) (hx' : IsCenteredEquivariant x') (hy : Eqv y)
    (hy' : Eqv y') (h : Le x x') (h' : Le y y') : Le (singleIdentity_2 x y) (singleIdentity_2 x' y') := by
  have elimBoxEq : ∀ e e', IsUniformLocal (pairVariables e e') → singleIdentity_2 x y e ⊞₂ singleIdentity_2 x' y' e' =
      (x (Prod.fst ∘ e) ⊞₂ x' (Prod.fst ∘ e')) ⊞₂ (y (Prod.snd ∘ e) ⊞₂ y' (Prod.snd ∘ e')) ∧
      IsUniformLocal (pairVariables (Prod.fst ∘ e) (Prod.fst ∘ e')) ∧ IsUniformLocal (pairVariables (Prod.snd ∘ e) (Prod.snd ∘ e')) := fun e e' he => by
    obtain ⟨u, u', i⟩ := indepGt_5 (he.comp (uniqueApplySymmApply (Equiv.prodProdProdComm Γ Δ Γ Δ)))
    change IsUniformLocal (pairVariables (Prod.fst ∘ e) (Prod.fst ∘ e')) at u
    change IsUniformLocal (pairVariables (Prod.snd ∘ e) (Prod.snd ∘ e')) at u'
    exact ⟨(distIdentity_2 i (hx.isCentered _ (indepGt_5 u).1) (hx'.isCentered _ (indepGt_5 u).2.1) (matrixCondition_12 hx hx' u)
      ((hx.eqv.aevalEqU (indepGt_5 u).1).mono (dependsOnGt _ _)) ((hx'.eqv.aevalEqU (indepGt_5 u).2.1).mono (dependsOnGt _ _))
      ((hy.aevalEqU (indepGt_5 u').1).mono (dependsOnGt _ _))
      ((hy'.aevalEqU (indepGt_5 u').2.1).mono (dependsOnGt _ _))).2.2, u, u'⟩
  intro e e' he
  obtain ⟨u, u', i⟩ := indepIff.1 he
  have sh := Indep.mvPolynomialDvdAeval u i fun z => Equiv.addRight z
  obtain ⟨e₂, u₁, lamSubmodule⟩ := elimBoxEq e e' he
  rw [e₂, (elimBoxEq (fun ω => e ω + e' ω) e' (indepIff.2 ⟨sh.1, u', sh.2⟩)).1, ← h _ _ u₁, ← h' _ _ lamSubmodule]
  rfl

theorem SubmoduleSumNegDisjointData.singleIdentity_2 {θ : ℝ≥0} {M P : (MixedSampleSpace → Γ) → W.M.F} {M' P' : (MixedSampleSpace → Δ) → W.M.F} (h : SubmoduleSumNegDisjointData θ M P)
    (h' : SubmoduleSumNegDisjointData θ M' P') : SubmoduleSumNegDisjointData θ (singleIdentity_2 M M') (singleIdentity_2 P P') := by
  have top : ∀ e : MixedSampleSpace → Γ × Δ, IsUniformLocal e → LevelLift.singleIdentity_2 (fun e => θ • entropyFiltration W e) (fun e => θ • entropyFiltration W e) e = θ • entropyFiltration W e :=
    fun e he => by rw [LevelLift.singleIdentity_2, ← boxIdentity, ← (entropyFiltration_pair_and_orthogonal_of_indep (indepGt_5 he).2.2).1]; rfl
  refine ⟨singleIdentity_57 h.powBoundInProof_57 h'.powBoundInProof_57, singleIdentity_57 h.instProperSpaceMatrix h'.instProperSpaceMatrix, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · obtain ⟨u, u', i⟩ := indepGt_5 he
    rw [← top e he, LevelLift.singleIdentity_2, LevelLift.singleIdentity_2, LevelLift.singleIdentity_2, ← h.sum _ u, ← h'.sum _ u']
    exact (distIdentity_2 i (h.instProperSpaceMatrix.isCentered _ u) (h.powBoundInProof_57.isCentered _ u) (h.sum _ u ▸ (matrixCondition u.1).smul θ) (h.instProperSpaceMatrix.eqv.aevalEqU u)
      (h.powBoundInProof_57.eqv.aevalEqU u) (h'.instProperSpaceMatrix.eqv.aevalEqU u') (h'.powBoundInProof_57.eqv.aevalEqU u')).2.2
  · beta_reduce
    rw [← top e' (indepGt_5 he).2.1]
    exact singleIdentity_21 h.powBoundInProof_57 (eqvSmulGt submoduleInProof_64 θ) h'.powBoundInProof_57.eqv (eqvSmulGt submoduleInProof_64 θ).eqv h.le h'.le e e' he
  · rw [LevelLift.singleIdentity_2, LevelLift.singleIdentity_2, ← h.neg _ (indepGt_5 he).1, ← h'.neg _ (indepGt_5 he).2.1]; rfl
end Prod

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}
def zMod_30 (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (bijectiveGtZMod n)
def natDegreeNeEval_2 (c c' : ZMod p) (L L' : MixedSampleSpace → ZMod (p ^ n)) : MixedSampleSpace → ZMod (p ^ n) := fun ω =>
  (zMod_30 p n).symm (c • zMod_30 p n (L ω) + c' • zMod_30 p n (L' ω))

theorem zModIdentity_33 (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) : digitAt p i ((zMod_30 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((zMod_30 p n).apply_symm_apply v) ⟨i, hi⟩
theorem zModIdentity_14 (c c' : ZMod p) (L L' : MixedSampleSpace → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    digitAt p i ∘ natDegreeNeEval_2 c c' L L' = fun ω => c * digitAt p i (L ω) + c' * digitAt p i (L' ω) :=
  funext fun _ => zModIdentity_33 _ hi
theorem zModInjectiveIffBijective {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) :
    IsUniformLocal (pairVariables (natDegreeNeEval_2 c c' L L') L') :=
  equivOfBijective h (f := fun x => ((zMod_30 p n).symm (c • zMod_30 p n x.1 + c' • zMod_30 p n x.2), x.2))
    (Finite.injective_iff_bijective.1 fun x y e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      replace e₂ : x.2 = y.2 := e₂
      have e₃ := (zMod_30 p n).symm.injective e₁
      rw [e₂, add_left_inj] at e₃
      exact Prod.ext ((zMod_30 p n).injective (smul_right_injective _ hc e₃)) e₂)
theorem submoduleHA {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : MixedSampleSpace → Γ} {e' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables e e')) :
    IsUniformLocal (pairVariables e' e) := equivOfBijective h Prod.swap_bijective
theorem zMod_17 {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) {i : ℕ} (hi : i < n) :
    IsUniformLocal (pairVariables (digitAt p i ∘ L) (digitAt p i ∘ L')) :=
  let ⟨u, u', ind⟩ := indepIff.1 h
  indepIff.2 ⟨u.comp (zModZMod hi), u'.comp (zModZMod hi), ind.mono (dependsOnGt _ _) (dependsOnGt _ _)⟩
theorem finTwoArrowEquivFinCasesGt_2 {Γ : Type} [Fintype Γ] {e e' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables e e')) :
    IsUniformLocal fun ω (α : Fin 2) => ![e, e'] α ω := by
  convert h.comp (uniqueApplySymmApply (finTwoArrowEquiv Γ).symm) using 2 with ω
  funext α
  fin_cases α <;> rfl

variable [W.IsDense] (D : PrimeDigitModel W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0} {L L' : MixedSampleSpace → ZMod (p ^ n)}
theorem indicatorIdentityIdentity_9 {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e e')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : D.weightedFiltration γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.weightedFiltration γ' e' = D.weightedFiltration γ e ⊞₂ D.weightedFiltration γ' e' := by
  obtain ⟨u, u', i⟩ := indepIff.1 he
  have sh := Indep.mvPolynomialDvdAeval u i fun _ => Equiv.mulLeft₀ c hc
  have := (D.le hγ hγ' h).valuationLeSize (D.eqv γ hγ) (D.eqv γ' hγ') c'.val (indepIff.2 ⟨sh.1, u', sh.2⟩)
  simpa [D.mvPolynomialIdentity hγ u hc] using this

theorem spanIdentity_92 (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i)) (h : IsUniformLocal (pairVariables L L')) :
    digitFiltration D n γ L ⊞₂ digitFiltration D n γ' L' =
      boxSum (Finset.range n) fun i => D.weightedFiltration (γ i) (digitAt p i ∘ L) ⊞₂ D.weightedFiltration (γ' i) (digitAt p i ∘ L') := by
  have u := h.comp (uniqueApplySymmApply (((zMod_30 p n).prodCongr (zMod_30 p n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm))
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (σ := Fin n ⊕ Fin n)
    (E := Sum.elim (fun i => digitAt p i ∘ L) fun i => digitAt p i ∘ L') (by
      convert u using 2 with ω
      funext α
      cases α <;> rfl)
  exact spanIdentity_5 flat (fun i hi => mem _ (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i))
    fun i hi => mem _ (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)

theorem spanIdentityMemRangeEq_2 (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : IsUniformLocal (pairVariables L L')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : digitFiltration D n γ (natDegreeNeEval_2 c c' L L') ⊞₂ digitFiltration D n γ' L' = digitFiltration D n γ L ⊞₂ digitFiltration D n γ' L' := by
  rw [spanIdentity_92 D hγ hγ' h, spanIdentity_92 D hγ hγ' (zModInjectiveIffBijective hc c' h)]
  refine spanIdentity fun i hi => ?_
  rw [zModIdentity_14 c c' L L' (Finset.mem_range.1 hi)]
  exact indicatorIdentityIdentity_9 D (hγ i) (hγ' i) (hle i) (zMod_17 h (Finset.mem_range.1 hi)) hc c'

theorem spanIdentityMemRangeEq (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : IsUniformLocal L) : digitFiltration D n γ L = digitFiltration D n γ' L := by
  refine spanIdentity fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (zModZMod (Finset.mem_range.1 hi))) ?_
  filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae D.m from D.isFiniteMeasureEqReal.2.1] with μ hμ using h i (Finset.mem_range.1 hi) μ hμ

theorem indicatorIdentityIdentity_2 {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : IsUniformLocal L) :
    digitFiltration D n (fun i => if i = m then a else 0) L = D.weightedFiltration a (digitAt p m ∘ L) := by
  rw [digitFiltration, spanIdentity_9 (Finset.mem_range.2 hm) fun i hi hNeInProof => by
    rw [ite_eq_right hNeInProof, D.aevalIff (hL.comp (zModZMod (Finset.mem_range.1 hi)))], ite_eq_left rfl]

theorem valueEqZero_78 (hL : IsUniformLocal L) : digitFiltration D n 0 L = 0 :=
  spanEqZero_4 fun _ hi => D.aevalIff (hL.comp (zModZMod (Finset.mem_range.1 hi)))

theorem constGt_2 (θ : ℝ≥0) (hL : IsUniformLocal L) : digitFiltration D n (fun _ _ => θ) L = θ • entropyFiltration W L := by
  have one : ∀ _ : ℕ, IsBoundedWeight p 1 := fun _ => IsBoundedWeight.const 1
  rw [← spanRangeIdentity_2 (D := D) hL, ← (spanRangeIdentity one one θ hL).2.1]
  congr 1
  funext i μ
  simp

theorem addEqMatrix (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i)) (hδ : ∀ i, IsBoundedWeight p (δ i))
    (hLe_2 : ∀ i, IsBoundedWeight p (δ' i)) (h : IsUniformLocal (pairVariables L L')) :
    digitFiltration D n (γ + δ) L ⊞₂ digitFiltration D n (γ' + δ') L' =
      (digitFiltration D n γ L ⊞₂ digitFiltration D n γ' L') ⊞₂ (digitFiltration D n δ L ⊞₂ digitFiltration D n δ' L') ∧
    conePairing (digitFiltration D n γ L ⊞₂ digitFiltration D n γ' L') (digitFiltration D n δ L ⊞₂ digitFiltration D n δ' L') =
      conePairing (digitFiltration D n γ L) (digitFiltration D n δ L) + conePairing (digitFiltration D n γ' L') (digitFiltration D n δ' L') := by
  obtain ⟨u, u', i⟩ := indepIff.1 h
  have e := (spanRangeIdentity (D := D) hγ hδ 1 u).1
  have := distIdentity_2 i ((spanRange_5 hγ).isCentered L u) ((spanRange_5 hδ).isCentered L u)
    (e ▸ (spanRange_5 (γ := γ + δ) fun i => (hγ i).add (hδ i)).isCentered L u) ((spanRange_5 (D := D) hγ).eqv.aevalEqU u)
    ((spanRange_5 (D := D) hδ).eqv.aevalEqU u) ((spanRange_5 (D := D) hγ').eqv.aevalEqU u') ((spanRange_5 (D := D) hLe_2).eqv.aevalEqU u')
  exact ⟨by rw [this.2.2, e, (spanRangeIdentity hγ' hLe_2 1 u').1], this.2.1⟩

def zMod_16 (D : PrimeDigitModel W) (γ : ℕ → ℝ → ℝ≥0) (e : MixedSampleSpace → Fin n → ZMod p) : W.M.F := digitFiltration D n γ ((zMod_30 p n).symm ∘ e)

theorem zMod_77 (hγ : ∀ i, IsBoundedWeight p (γ i)) : IsCenteredEquivariant (zMod_16 (n := n) D γ) :=
  ⟨(spanRange_5 hγ).eqv.comp (uniqueApplySymmApply _), fun _ he => (spanRange_5 hγ).isCentered _ (he.comp (uniqueApplySymmApply _))⟩

theorem zMod_64 (hγ : ∀ i, IsBoundedWeight p (γ i)) (θ : ℝ≥0) :
    SubmoduleSumNegDisjointData θ (zMod_16 (n := n) D (γ ⊓ fun _ _ => θ)) (zMod_16 D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, IsBoundedWeight p ((γ ⊓ fun _ _ => θ) i) := fun i => (hγ i).min measurable_const
  have hP : ∀ i, IsBoundedWeight p (((fun _ _ => θ) - γ : ℕ → ℝ → ℝ≥0) i) := fun i => (IsBoundedWeight.const θ).intermediateFieldGt (hγ i).1
  have top : ∀ e : MixedSampleSpace → Fin n → ZMod p, IsUniformLocal e → digitFiltration D n (fun _ _ => θ) ((zMod_30 p n).symm ∘ e) = θ • entropyFiltration W e :=
    fun e he => by
      rw [constGt_2 D θ (he.comp (uniqueApplySymmApply _)),
        leAntisymmSetoidBoundEq (dependsOnGt e _) fun _ _ h => (zMod_30 p n).symm.injective h]
  refine ⟨zMod_77 D hM, zMod_77 D hP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · rw [zMod_16, zMod_16, ← (spanRangeIdentity hP hM 1 (he.comp (uniqueApplySymmApply _))).1, ← top e he]
    congr 1
    funext i μ
    simp [min_comm (γ i μ), tsub_add_min]
  · have := spanIdentityMemRangeEq_2 D (L := (zMod_30 p n).symm ∘ e) (L' := (zMod_30 p n).symm ∘ e') hM (fun _ => IsBoundedWeight.const θ)
      (fun _ _ _ => inf_le_right)
      (he.comp (uniqueApplySymmApply ((zMod_30 p n).symm.prodCongr (zMod_30 p n).symm))) one_ne_zero 1
    rwa [top e' (indepGt_5 he).2.1, show natDegreeNeEval_2 1 1 ((zMod_30 p n).symm ∘ e) ((zMod_30 p n).symm ∘ e') =
      (zMod_30 p n).symm ∘ fun ω => e ω + e' ω from funext fun ω => by simp [natDegreeNeEval_2]] at this
  · refine spanIdentity fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← D.mvPolynomialIdentity (hM i) ((he.comp (uniqueApplySymmApply (zMod_30 p n).symm)).comp (zModZMod hi))
      (neg_ne_zero.2 one_ne_zero)]
    congr 1
    funext ω
    simp [zModIdentity_33 _ hi]

end ArithmeticProofFramework.ResidueGeometry.LevelLift
