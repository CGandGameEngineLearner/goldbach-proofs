module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SubmoduleMatrixCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

abbrev submoduleZMod_9 (p j a b : ℕ) : MixedSampleSpace → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := pairVariables (submoduleZMod_6 p j a) (submoduleZMod_6 p j b)
def submoduleZMod_60 (p j a b : ℕ) [Fact p.Prime] : MixedSampleSpace → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (zMod_30 p (j + 1)) (zMod_30 p (j + 1)) ∘ submoduleZMod_9 p j a b
def submoduleZMod_24 (W : ResidueGaussianGeometry p) (j m m' : ℕ) : W.M.F :=
  generalPosition_2 W (flatInProof p j 0 1 ∪ flatInProof p j m m') (submoduleZMod_9 p j 0 1) (submoduleZMod_9 p j m m')
def submoduleZModMatrix_2 (W : ResidueGaussianGeometry p) (j m m' : ℕ) : W.M.F :=
  generalPosition_2 W (flatInProof p j 0 1 ∪ flatInProof p j m m') (submoduleZMod_60 p j 0 1) (submoduleZMod_60 p j m m')
def submoduleZModMatrix (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • submoduleZMod_24 W j (2 * i + 2) (2 * i + 3)
def matrixSubmoduleZMod_2 (W : ResidueGaussianGeometry p) (j : ℕ) : W.M.F := truncEntropySum W (j + 1) (submoduleZMod_6 p j 0) ⊞₂ truncEntropySum W (j + 1) (submoduleZMod_6 p j 1)

theorem generalPositionSubmoduleZMod_3 {a b : ℕ} (h : a ≠ b) : GeneralPositionImpl (flatInProof p j a b) (submoduleZMod_60 p j a b) :=
  (generalPositionSubmoduleZMod h).bijectiveGtSmoothCurve ((zMod_30 p (j + 1)).prodCongr (zMod_30 p (j + 1))).bijective
theorem singleIdentityEqSubmoduleZMod (D : PrimeDigitModel W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) : singleIdentity_2 (zMod_16 D γ) (zMod_16 D γ') (submoduleZMod_60 p j a b) =
    digitFiltration D (j + 1) γ (submoduleZMod_6 p j a) ⊞₂ digitFiltration D (j + 1) γ' (submoduleZMod_6 p j b) := by
  rw [singleIdentity_2, zMod_16, zMod_16]
  congr 2 <;> exact funext fun ω => (zMod_30 p (j + 1)).symm_apply_apply _
omit [Fact p.Prime] in
theorem rangeImageInclusion {a b d : ℕ} (ha : a < d) (hb : b < d) : flatInProof p j a b ⊆ coordIndices (p ^ (j + 1)) evenEmbedding d :=
  Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
theorem addGt_2 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables e e')) :
    IsUniformLocal (pairVariables (fun ω => e ω + e' ω) e') :=
  let ⟨u, u', i⟩ := indepIff.1 h
  have sh := Indep.mvPolynomialDvdAeval u i fun z => Equiv.addRight z
  indepIff.2 ⟨sh.1, u', sh.2⟩

variable [W.IsDense] {d : ℕ} {Ξ hyInProof_2 : W.M.F}
theorem SubmoduleMatrixCondition_3.submoduleZMod_91 (R : SubmoduleMatrixCondition_3 W j d Ξ hyInProof_2) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (entropyFiltration W (natDegreeNeEval_2 1 1 (submoduleZMod_6 p j a) (submoduleZMod_6 p j b))) := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  have u := (indepIff.1 (zModInjectiveIffBijective one_ne_zero 1 (generalPositionSubmoduleZMod (p := p) (j := j) hab).valuationIdentity_2)).1
  rw [← spanRangeIdentity_2 (D := D) u]
  refine R.zMod_3 D _ (fun _ => IsBoundedWeight.const 1) _ u fun i hi ω ω' e => ?_
  rw [zModIdentity_14 _ _ _ _ hi]
  exact congrArg₂ (fun x y => 1 * x + 1 * y) (congrFun e ⟨a, ha⟩) (congrFun e ⟨b, hb⟩)

omit [W.IsDense] in
theorem SubmoduleMatrixCondition_3.submoduleZMod_35 (R : SubmoduleMatrixCondition_3 W j d Ξ hyInProof_2) (D : PrimeDigitModel W) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) {a : ℕ}
    (ha : a < d) : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (digitFiltration D (j + 1) γ (submoduleZMod_6 p j a)) :=
  R.zMod_3 D γ hγ _ (generalPositionSubmoduleZMod_2 a).valuationIdentity_2 fun _ _ _ _ e => congrFun e ⟨a, ha⟩

theorem SubmoduleMatrixCondition_3.submoduleZModGt_11 (R : SubmoduleMatrixCondition_3 W j d Ξ hyInProof_2) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    IsAsymptotic Ξ (entropyFiltration W fun ω => submoduleZMod_6 p j a ω + submoduleZMod_6 p j b ω) (entropyFiltration W (natDegreeNeEval_2 1 1 (submoduleZMod_6 p j a) (submoduleZMod_6 p j b))) := by
  have g := generalPositionSubmoduleZMod (p := p) (j := j) hab
  have on : ∀ {Z : MixedSampleSpace → ZMod (p ^ (j + 1))}, IsDeterminedBy Z (submoduleZMod_9 p j a b) → RenamingDisjointCondition (flatInProof p j a b) (entropyFiltration W Z) := fun f =>
    g.renamingZIdentity ((submoduleMatrix_3 (g.valuationIdentity_2.1.rootSharpMordellConjecture f)).mono f)
  exact (R.two a ha b hb hab _ _ (on (dependsOnGt (submoduleZMod_9 p j a b) fun x => x.1 + x.2))
    (on (dependsOnGt (submoduleZMod_9 p j a b) fun x => (zMod_30 p _).symm (1 • zMod_30 p _ x.1 + 1 • zMod_30 p _ x.2)))).trans
    (matrixGtAdd_2 hp g.valuationIdentity_2)

theorem SubmoduleMatrixCondition_3.submoduleZMod_89 (R : SubmoduleMatrixCondition_3 W j d Ξ hyInProof_2) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m') (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) u) (hb : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) b) (cardFactorial : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 b)
    (isOpenMemTarget : IsAsymptotic (matrixSubmoduleZMod_2 W j) u b) (θ : ℝ≥0) :
    IsAsymptotic Ξ (u ⊞₂ θ • submoduleZMod_24 W j m m') (b ⊞₂ θ • submoduleZModMatrix_2 W j m m') ∧ L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (b ⊞₂ θ • submoduleZModMatrix_2 W j m m') := by
  have g₀ := generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one
  have g₁ := generalPositionSubmoduleZMod (p := p) (j := j) hm.2.2
  have disjointSpan : Disjoint (flatInProof p j 0 1) (flatInProof p j m m') := disjointInProof_3 (by omega)
  have g := g₀.evalEqZero g₁ disjointSpan
  have cone := evalIffSmul R.topInProof
  let A : MixedSampleSpace → _ := fun ω => submoduleZMod_9 p j 0 1 ω + submoduleZMod_9 p j m m' ω
  let A' : MixedSampleSpace → _ := fun ω => submoduleZMod_60 p j 0 1 ω + submoduleZMod_60 p j m m' ω
  obtain ⟨powMemMem, -, iA⟩ := indepIff.1 (addGt_2 (submoduleHA g.valuationIdentity_2))
  obtain ⟨hNegNeZeroIdentity, -, hIndepIdentity_7⟩ := indepIff.1 (addGt_2 (submoduleHA ((generalPositionSubmoduleZMod_3 zero_ne_one).evalEqZero (generalPositionSubmoduleZMod_3 hm.2.2) disjointSpan).valuationIdentity_2))
  simp only [add_comm (submoduleZMod_9 p j m m' _)] at powMemMem iA
  simp only [add_comm (submoduleZMod_60 p j m m' _)] at hNegNeZeroIdentity hIndepIdentity_7
  replace hIndepIdentity_7 : Indep A' (submoduleZMod_9 p j 0 1) := hIndepIdentity_7.mono (fun _ _ e => e) fun _ _ e =>
    ((zMod_30 p (j + 1)).prodCongr (zMod_30 p (j + 1))).injective e
  have eA := entropyFiltration_pair_and_orthogonal_of_indep (W := W) (indepGt_5 powMemMem).2.2
  have hComapEqHB : IsUniformLocal (pairVariables (natDegreeNeEval_2 1 1 (submoduleZMod_6 p j 0) (submoduleZMod_6 p j m)) (natDegreeNeEval_2 1 1 (submoduleZMod_6 p j 1) (submoduleZMod_6 p j m'))) := by
    convert hNegNeZeroIdentity.comp (uniqueApplySymmApply ((zMod_30 p (j + 1)).symm.prodCongr (zMod_30 p (j + 1)).symm)) using 1
    funext ω
    simp [natDegreeNeEval_2, submoduleZMod_60]
  have eB := entropyFiltration_pair_and_orthogonal_of_indep (W := W) (indepIff.1 hComapEqHB).2.2
  have factorialBoundTransEq : entropyFiltration W A' = entropyFiltration W (natDegreeNeEval_2 1 1 (submoduleZMod_6 p j 0) (submoduleZMod_6 p j m)) ⊞₂ entropyFiltration W (natDegreeNeEval_2 1 1 (submoduleZMod_6 p j 1) (submoduleZMod_6 p j m')) := by
    rw [← eB.1]
    refine leAntisymmSetoidBoundEq (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simpa [A', natDegreeNeEval_2, submoduleZMod_60] using e
  have k₀ := R.submoduleZMod_91 (a := 0) (by omega) hd.1 (by omega)
  have k₁ := R.submoduleZMod_91 (a := 1) (by omega) hd.2 (by omega)
  have powEqMul : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (θ • entropyFiltration W A') := cone.smul θ _ (factorialBoundTransEq ▸ cone.box _ k₀ _ k₁)
  have hTransformedPairCondition : IsAsymptotic Ξ (entropyFiltration W A) (entropyFiltration W A') := by
    rw [factorialBoundTransEq, show entropyFiltration W A = _ from eA.1]
    exact (matrixInProof_107 R.topInProof k₀ k₁ (R.submoduleZModGt_11 hp (by omega) hd.1 (by omega)) (R.submoduleZModGt_11 hp (by omega) hd.2 (by omega))).2
      (eB.2.trans eA.2.symm).le
  have nu : IsAsymptotic Ξ u b := by
    rw [IsAsymptotic, R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ (g₀.renamingZIdentity hu) (g₀.renamingZIdentity hb)]
    exact isOpenMemTarget
  have n₁ : IsAsymptotic Ξ (u ⊞₂ θ • entropyFiltration W A) (b ⊞₂ θ • entropyFiltration W A') := (matrixInProof_107 R.topInProof cardFactorial powEqMul nu (subfieldGe hTransformedPairCondition θ)).2 (by
    rw [matrixIdentity_2, matrixIdentity_2, matrixIdentity, matrixIdentity u, matrixEqZero_3 iA (matrixCondition powMemMem.1) (submoduleMatrix_3 powMemMem.1) hu,
      matrixEqZero_3 hIndepIdentity_7 (matrixCondition hNegNeZeroIdentity.1) (submoduleMatrix_3 hNegNeZeroIdentity.1) hb])
  set B := FamElimInrDepNilData.cardLeMul (flatInProof p j 0 1 ∪ flatInProof p j m m')
  have specInProof : IsDeterminedBy A (pairVariables (submoduleZMod_9 p j 0 1) (submoduleZMod_9 p j m m')) := dependsOnGt (pairVariables _ _) fun x => x.1 + x.2
  have hFixIdentity : IsDeterminedBy A' (pairVariables (submoduleZMod_9 p j 0 1) (submoduleZMod_9 p j m m')) :=
    dependsOnGt (pairVariables _ _) fun x => Prod.map (zMod_30 p _) (zMod_30 p _) x.1 + Prod.map (zMod_30 p _) (zMod_30 p _) x.2
  have ou : B.subringInProof_3 u := subringInProof_29 g.is (hu.mono (submoduleInjective _ _))
  have rangeLeStar : B.subringInProof_3 b := subringInProof_29 g.is (hb.mono (submoduleInjective _ _))
  have smulVecMul : B.subringInProof_3 (entropyFiltration W A) := subringInProof_29 g.is ((submoduleMatrix_3 powMemMem.1).mono specInProof)
  have hSubringEqMono : B.subringInProof_3 (entropyFiltration W A') := subringInProof_29 g.is ((submoduleMatrix_3 hNegNeZeroIdentity.1).mono hFixIdentity)
  have topEquivFin : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (B.existsCharZeroIsAlgClosed W) := by
    rw [oneSmulDisjointEq]
    exact R.neg _ (Finset.union_subset (rangeImageInclusion (by omega) (by omega)) (rangeImageInclusion hd.1 hd.2))
  have kt : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (B.top W) := by
    obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
    have instFintypeInProof : ∀ a < d, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (entropyFiltration W (submoduleZMod_6 p j a)) := fun a ha =>
      spanRangeIdentity_2 (D := D) (generalPositionSubmoduleZMod_2 (p := p) (j := j) a).valuationIdentity_2 ▸ R.submoduleZMod_35 D (fun _ => IsBoundedWeight.const 1) ha
    rw [g.is.top, (entropyFiltration_pair_and_orthogonal_of_indep (g₀.pEqZero g₁ disjointSpan)).1, (entropyFiltration_pair_and_orthogonal_of_indep (indepIff.1 g₀.valuationIdentity_2).2.2).1,
      (entropyFiltration_pair_and_orthogonal_of_indep (indepIff.1 g₁.valuationIdentity_2).2.2).1]
    exact cone.box _ (cone.box _ (instFintypeInProof 0 (by omega)) _ (instFintypeInProof 1 (by omega))) _ (cone.box _ (instFintypeInProof m hd.1) _ (instFintypeInProof m' hd.2))
  have k₂ := cone.box _ cardFactorial _ powEqMul
  rw [submoduleZMod_24, submoduleZModMatrix_2, generalPosition_2, generalPosition_2, ← oneSmulDisjointEq, boxIdentityElimEq ou smulVecMul, boxIdentityElimEq rangeLeStar hSubringEqMono]
  refine ⟨(matrixInProof_107 R.topInProof k₂ (cone.smul θ _ topEquivFin) n₁ (leAntisymmTransEq _ _)).2 ?_, cone.box _ k₂ _ (cone.smul θ _ topEquivFin)⟩
  have h₁ := matrixBound_28 (x := u ⊞₂ θ • entropyFiltration W A) R.topInProof k₂ kt
  have h₂ : _ + _ = _ := topInProof_4 ((subringIsClosed B).1.box _ ou _ ((subringIsClosed B).1.smul θ _ smulVecMul))
  have h₃ : _ + _ = _ := topInProof_4 ((subringIsClosed B).1.box _ rangeLeStar _ ((subringIsClosed B).1.smul θ _ hSubringEqMono))
  rw [n₁, zero_mul, add_zero] at h₁
  rw [matrixIdentity_2, matrixIdentity_2]
  exact mul_le_mul_of_nonneg_left (by linarith) θ.2

omit [W.IsDense] in
theorem boxZeroNeOne {u : W.M.F} (hu : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    RenamingDisjointCondition (flatInProof p j 0 1 ∪ flatInProof p j (2 * i + 2) (2 * i + 3)) (submoduleZModMatrix j θ u i) :=
  (isClosedInProof _).1.box _ (((generalPositionSubmoduleZMod zero_ne_one).renamingZIdentity hu).mono Finset.subset_union_left) _
    ((isClosedInProof _).1.smul θ _
      (isClosedBox (generalPositionSubmoduleZMod zero_ne_one) (generalPositionSubmoduleZMod (by omega)) (disjointInProof_3 (by omega))))

theorem logHeightLeFinrank_3 (D : PrimeDigitModel W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i))
    (θ : ℝ≥0) {u ξ : W.M.F} (hu : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) u)
    (isOpenMemTarget : IsAsymptotic (matrixSubmoduleZMod_2 W j) u (digitFiltration D (j + 1) γ (submoduleZMod_6 p j 0) ⊞₂ digitFiltration D (j + 1) γ' (submoduleZMod_6 p j 1)))
    (hξ : ξ = digitFiltration D (j + 1) (γ - fun _ _ => θ) (submoduleZMod_6 p j 0) ⊞₂ digitFiltration D (j + 1) (γ' - fun _ _ => θ) (submoduleZMod_6 p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧ radius (grpOver (fun i => submoduleZModMatrix j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ radius ξ ^ 2 + C / (N + 1) ∧
      ∀ x, RenamingDisjointCondition (flatInProof p j 0 1) x →
        asymptoticDist (matrixSubmoduleZMod_2 W j) x ξ ≤ dist x (grpOver (fun i => submoduleZModMatrix j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have g₀ := generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, -⟩ := indepIff.1 g₀.valuationIdentity_2
  have data := (zMod_64 (n := j + 1) D hγ θ).singleIdentity_2 (zMod_64 (n := j + 1) D hγ' θ)
  have pos : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (γ i)) → ∀ i, IsBoundedWeight p ((γ - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun hγ i => (hγ i).intermediateFieldGt measurable_const
  have low : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (γ i)) → ∀ i, IsBoundedWeight p ((γ ⊓ fun _ _ => θ) i) :=
    fun hγ i => (hγ i).min measurable_const
  have split : ∀ γ : ℕ → ℝ → ℝ≥0, (γ - fun _ _ => θ) + (γ ⊓ fun _ _ => θ) = γ := fun γ => by
    funext i μ
    exact tsub_add_min
  have hSubmoduleMatrixEqPos : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) ξ := hξ ▸ submoduleMatrix_18 (spanRange_5 (pos hγ)).eqv (spanRange_5 (pos hγ')).eqv g₀.valuationIdentity_2
  have evalIdentity := (addEqMatrix D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.valuationIdentity_2).1
  rw [split, split, ← hξ, ← singleIdentityEqSubmoduleZMod D (γ ⊓ _)] at evalIdentity
  have hip : θ * conePairing ξ (entropyFiltration W (submoduleZMod_60 p j 0 1)) ≤
      conePairing ξ (singleIdentity_2 (zMod_16 D (γ ⊓ fun _ _ => θ)) (zMod_16 D (γ' ⊓ fun _ _ => θ)) (submoduleZMod_60 p j 0 1)) := by
    have one : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (γ i)) → ∀ {L : MixedSampleSpace → ZMod (p ^ (j + 1))}, IsUniformLocal L →
        conePairing (digitFiltration D _ (γ - fun _ _ => θ) L) (digitFiltration D _ (fun _ _ => θ) L) =
          conePairing (digitFiltration D _ (γ - fun _ _ => θ) L) (digitFiltration D _ (γ ⊓ fun _ _ => θ) L) := fun {γ} hγ L hL => by
      rw [(spanRangeIdentity (pos hγ) (fun _ => IsBoundedWeight.const θ) 1 hL).2.2, (spanRangeIdentity (pos hγ) (low hγ) 1 hL).2.2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun μ => ?_)
      rcases le_total (γ i μ) θ with h | h <;> simp [h, tsub_eq_zero_of_le]
    rw [← matrixIdentity_2, leAntisymmSetoidBoundEq (Z := submoduleZMod_60 p j 0 1) (Z' := submoduleZMod_9 p j 0 1) (dependsOnGt _ _) fun _ _ e =>
        ((zMod_30 p (j + 1)).prodCongr (zMod_30 p (j + 1))).injective e,
      (entropyFiltration_pair_and_orthogonal_of_indep (indepIff.1 g₀.valuationIdentity_2).2.2).1, boxIdentity, ← constGt_2 D θ u₀, ← constGt_2 D θ u₁, singleIdentityEqSubmoduleZMod, hξ,
      (addEqMatrix D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.valuationIdentity_2).2,
      (addEqMatrix D (pos hγ) (pos hγ') (fun _ => IsBoundedWeight.const θ) (fun _ => IsBoundedWeight.const θ) g₀.valuationIdentity_2).2,
      one hγ u₀, one hγ' u₁]
  refine ⟨radius (singleIdentity_2 (zMod_16 D ((fun _ _ => θ) - γ)) (zMod_16 D ((fun _ _ => θ) - γ')) (submoduleZMod_60 p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, hyInProof_2, R⟩ := existsSubmoduleZModSubgroupZMod W j (2 * (m + N) + 4)
  obtain ⟨b₁, b₂⟩ := data.grpOver (generalPositionSubmoduleZMod_3 zero_ne_one) (J := fun i => flatInProof p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (fun i => generalPositionSubmoduleZMod_3 (by omega)) (fun i => disjointInProof_3 (by omega)) (fun i i' h => disjointInProof_3 (by omega))
    (hSubmoduleMatrixEqPos.mono fun _ _ e => ((zMod_30 p (j + 1)).prodCongr (zMod_30 p (j + 1))).injective e) hip N
  rw [← evalIdentity] at b₁ b₂
  have cone := evalIffSmul R.topInProof
  have step := fun i => R.submoduleZMod_89 hp (m := 2 * (m + min i N) + 2) (m' := 2 * (m + min i N) + 3) (by omega)
    (by omega) hu (submoduleMatrix_18 (spanRange_5 hγ).eqv (spanRange_5 hγ').eqv g₀.valuationIdentity_2)
    (cone.box _ (R.submoduleZMod_35 D hγ (by omega)) _ (R.submoduleZMod_35 D hγ' (by omega))) isOpenMemTarget θ
  have d3 := grpOverBound_2 R.topInProof (fun i => (step i).2) (fun i => (step i).1) N
  rw [unfoldFderivEqEq (v := fun i => submoduleZModMatrix j θ u (m + i)) fun i hi => by rw [min_eq_left hi, submoduleZModMatrix],
    unfoldFderivEqEq (u := fun i => _ ⊞₂ θ • submoduleZModMatrix_2 W j _ _) fun i hi => by rw [min_eq_left hi]] at d3
  refine ⟨_, distMeasureNonneg _ _ _, d3.trans b₁, fun x hx => ?_⟩
  rw [matrixSubmoduleZMod_2, ← R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ hx (g₀.renamingZIdentity hSubmoduleMatrixEqPos), add_assoc]
  exact (distMeasureBound _ _ _ _).trans (add_le_add (distMeasureLeDist _ _ _) ((distMeasureBound _ _ _ _).trans
    (add_le_add le_rfl ((distMeasureLeDist _ _ _).trans (Real.le_sqrt_of_sq_le b₂)))))

end ArithmeticProofFramework.ResidueGeometry.LevelLift
