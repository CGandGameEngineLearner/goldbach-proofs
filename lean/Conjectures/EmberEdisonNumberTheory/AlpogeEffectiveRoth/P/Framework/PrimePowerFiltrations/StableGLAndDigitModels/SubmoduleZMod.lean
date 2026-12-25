module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanUnivGtAdd
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

section MvPolynomialPolynomialConstBallData
variable (D : PrimeDigitModel W) {e e' : MixedSampleSpace → ZMod p} {γ γ' : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem linearIndependentUniqueIffLinear (ι : ℕ ↪ ℕ) {d : FpSpace p} (hd : d ≠ 0) : IsUniformLocal (linearForm p ι d) :=
  (iffCardSubmoduleIndep.1 (signIdentityEquivFinGt ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()

private theorem succCondition_6 (ι : ℕ ↪ ℕ) {u : W.M.F} (hu : IsRenamingInvariant u) : (D.B ι).SuccCondition u := by
  refine (D.B ι).succCondition_4 (fun d hd => ?_) fun φ hφ => ?_
  · have valuationIdentity_2 := linearIndependentUniqueIffLinear ι hd
    rw [D.link ι 1 d (IsBoundedWeight.const 1) hd, D.one _ valuationIdentity_2, matrixIdentity,
      (matrixCondition valuationIdentity_2.1).matrixEqZero_10 ((submoduleMatrix_3 valuationIdentity_2.1).monoSubsetUnionLeft valuationIdentity_2.1) hu]
  · obtain ⟨i, hi⟩ := eventually_atTop.1 hφ.2
    have dep : DependsOn (kerFormValues ι i φ) (coordIndices p ι i : Set MixedAlphabetIndex) := fun _ _ e =>
      funext fun d => dependsOnRangeImage ι d.2.1 e
    let B := FamElimInrDepNilData.cardLeMul (coordIndices p ι i)
    have on : B.subringInProof_3 (entropyFiltration W (kerFormValues ι i φ)) := (submoduleMatrix_3 ⟨_, dep⟩).on (dependsOnIffElimInr.1 dep)
    have neg : B.existsCharZeroIsAlgClosed W = negCoordinateFiltration W (coordIndices p ι i) := one_smul _ _
    have topInProof_2 := (matrixCondition_5 B.topInProof ⟨B.topInProof_2.1, B.subringTop.1.monoSubsetUnionLeft⟩ ⟨B.topInProof_2.2, B.subringTop.2.monoSubsetUnionLeft⟩ (matrixCondition ⟨_, dep⟩)
      (FamElimInrDepNilData.topInProof_3 on) 1).2
    rw [one_smul] at topInProof_2
    rw [D.H_one ι φ i hi hφ.1, ← neg, matrixIdentity, topInProof_2.matrixEqZero_10 ((subringIsClosed B).1.box _ on _ B.subringTop.2).monoSubsetUnionLeft hu]

omit [W.IsDense] in
private theorem linearIndependentZMod_14 :
    LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : FpSpace p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simpa using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)

private theorem iciBound (he : IsUniformLocal (pairVariables e e')) : ∃ (g : mixedRenamingGroup) (B : WeightedProjectiveModel p W.M), B.m = D.m ∧
    (∀ u, IsRenamingInvariant u → B.SuccCondition u) ∧ ∀ γ, IsBoundedWeight p γ → ∀ C s, fibZMod p C (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s =
      g • fibZMod p C (fun v => B.F γ (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) s := by
  let ι := Function.Embedding.refl ℕ
  have hc : IsUniformLocal (pairVariables (coordVar p 0) (coordVar p 1)) := coordGt_2.1 (by
    convert coordGt (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2)) using 3 with ω α
    fin_cases α <;> rfl)
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : moveVar g (coordVar p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : moveVar g (coordVar p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, D.B ι, D.m_B ι, fun u => succCondition_6 D ι, fun γ hγ C s => ?_⟩
  rw [actSubmoduleGt]
  refine memMapInvFunEq (fun v _ => ?_) s
  have line : linearForm p ι (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = onePointZMod (coordVar p 0) (coordVar p 1) v := by
    cases v with
    | infty => exact finsuppEqCoord ι 1
    | coe s => simp only [onePointZMod_9, onePointZMod, formEqSym, mulEqMvPolynomial, finsuppEqCoord, ZMod.natCast_zmod_val]; rfl
  have ne : onePointZMod_9 p (Finsupp.single 0 1 : FpSpace p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [onePointZMod_9]
    | coe s => exact fun h => by simpa [onePointZMod_9] using DFunLike.congr_fun h 0
  rw [D.link ι γ _ hγ ne, line, D.eqv γ hγ g _ (indepIff.1 (zModInfty hc v).1).1]
  cases v <;> rfl

variable (he : IsUniformLocal (pairVariables e e')) (hγ : IsBoundedWeight p γ) (C : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
include he hγ
theorem indicatorIdentityEqIntegral : radius (fibZMod p C (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s) ^ 2 =
    ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, B, hm, -, h⟩ := iciBound D he
  rw [h γ hγ, ← matrixEqPow, matrixIdentity_11, matrixEqPow, (powEqIntegral_2 C).choose_spec.2.2 _ B _ _ linearIndependentZMod_14 γ hγ, hm]
theorem indicatorIdentityIdentity_5 (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    fibZMod p C (fun v => D.weightedFiltration (γ + γ') (onePointZMod e e' v)) s =
      fibZMod p C (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s ⊞₂ fibZMod p C (fun v => D.weightedFiltration γ' (onePointZMod e e' v)) s := by
  obtain ⟨g, B, -, -, h⟩ := iciBound D he
  rw [h γ hγ, h γ' hγ', h _ (hγ.add hγ'), B.addIdentity_82 linearIndependentZMod_14 hγ hγ' h0, isometrySmulLipschitzWithEq]
theorem matrixConditionGtIndicatorIdentity : IsPolarToInvariants (fibZMod p C (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s) := by
  classical
  obtain ⟨g, B, -, comapBoundZeroLeOneLe, h⟩ := iciBound D he
  rw [h γ hγ]
  refine IsPolarToInvariants.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [emptyEqZero_2, matrixEqZero_2]
  have := (B.indicatorIdentityIdentity linearIndependentZMod_14 hγ C (fun v => if v = a then u else 0) (fun v _ => by
    split_ifs
    exacts [comapBoundZeroLeOneLe u hu, B.succCondition.cone.zero]) s).2
  rw [invFunMemMapEq ha fun v _ hvImpl => ite_eq_right hvImpl, ite_eq_left rfl] at this
  exact this.le
omit [W.IsDense] in
theorem submoduleMatrixIndicatorIdentity (v : OnePoint (ZMod p)) : IsFixedByStabilizer (pairVariables e e') (D.weightedFiltration γ (onePointZMod e e' v)) :=
  ((D.eqv γ hγ).aevalEqU (indepIff.1 (zModInfty he v).1).1).mono fun ω ω' h =>
    congrArg Prod.fst ((zModInfty he v).2.1 ω ω' h)
omit [W.IsDense] in
theorem submoduleMatrixGtIndicatorIdentity_2 : IsFixedByStabilizer (pairVariables e e') (fibZMod p C (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s) :=
  (submoduleMatrix_36 _).fib C _ s fun v _ => submoduleMatrixIndicatorIdentity D he hγ v
theorem indicatorIdentityIdentity_7 : D.weightedFiltration γ (onePointZMod e e' s) ⊞₂ D.weightedFiltration γ (onePointZMod_2 e e' s) = D.weightedFiltration γ e ⊞₂ D.weightedFiltration γ e' := by
  cases s with
  | infty => exact boxMidIdentityEq _ _
  | coe s =>
    simpa only [onePointZMod, onePointZMod_2, nsmul_eq_mul] using
      Le.valuationLeSize (D.eqv γ hγ) (D.eqv γ hγ) (D.le hγ hγ fun _ _ => le_rfl) s.val he
end MvPolynomialPolynomialConstBallData

section Frames
variable {n : ℕ}
omit [W.IsDense] in
theorem SubmoduleZModFlatFlatData.onePointZModMem {D : PrimeDigitModel W} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : SubmoduleZModFlatFlatData D ![E₁, E₂] 𝒦)
    {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) : ResidueGeometry.digitFiltration D n γ E₁ ∈ 𝒦 ∧ ResidueGeometry.digitFiltration D n γ E₂ ∈ 𝒦 :=
  ⟨h.spanRange_2 hγ 0, h.spanRange_2 hγ 1⟩
def onePointZMod_19 (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]
def submoduleZMod_52 (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : MixedSampleSpace → ZMod (p ^ n) :=
  submoduleZMod_33 (onePointZMod_19 _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem isUnitInProof_41 (R : Type) [CommRing R] (s : OnePoint (ZMod p)) : IsUnit (onePointZMod_19 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [onePointZMod_19]
omit [Fact p.Prime] in
theorem framesEq {R : Type} [CommRing R] (E₁ E₂ : MixedSampleSpace → R) (s : OnePoint (ZMod p)) :
    natDegreeNeEval (onePointZMod_19 R s 0) ![E₁, E₂] = onePointZMod E₁ E₂ s ∧ natDegreeNeEval (onePointZMod_19 R s 1) ![E₁, E₂] = onePointZMod_2 E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [natDegreeNeEval, onePointZMod_19, onePointZMod, onePointZMod_2]

variable (E₁ E₂ : MixedSampleSpace → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))
private theorem submoduleZModEqZMod_6 (i : ℕ) (α : Fin 2) :
    submoduleZMod_14 i (onePointZMod_19 _ s α) ![E₁, E₂] = natDegreeNeEval (onePointZMod_19 _ s α) ![digitAt p i ∘ E₁, digitAt p i ∘ E₂] := by
  funext ω
  cases s <;> fin_cases α <;> simp [-ZMod.castHom_apply, submoduleZMod_14, natDegreeNeEval, onePointZMod_19, zModIdentity_12]
theorem zModIdentity_35 {i : ℕ} (hi : i < n + 1) :
    digitAt p i ∘ submoduleZMod_52 E₁ E₂ s = onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) s := by
  rw [submoduleZMod_52, zModEqSubmoduleZMod _ _ hi, submoduleZModEqZMod_6, (framesEq _ _ s).1]
omit [Fact p.Prime] in
theorem zModIdentity_49 (i : ℕ) : digitAt p i ∘ onePointZMod_2 E₁ E₂ s = onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) s := by
  cases s <;> rfl
private theorem submoduleZModIdentity_32 :
    (fun α => submoduleZMod_33 (onePointZMod_19 _ s α) ![E₁, E₂]) = ![submoduleZMod_52 E₁ E₂ s, onePointZMod_2 E₁ E₂ s] := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, funext fun ω => (bijectiveGtZMod _).1 (funext fun i => ?_)⟩)
  have := zModEqSubmoduleZMod (onePointZMod_19 _ s 1) ![E₁, E₂] i.2
  rw [submoduleZModEqZMod_6, (framesEq _ _ s).2, ← zModIdentity_49] at this
  exact congrFun this ω
theorem submoduleZMod_51 : PolynomialIdentityCondition_2 ![E₁, E₂] ![submoduleZMod_52 E₁ E₂ s, onePointZMod_2 E₁ E₂ s] :=
  submoduleZModIdentity_32 E₁ E₂ s ▸ submoduleZModGt_4 _ (isUnitInProof_41 _ s)

variable {E₁ E₂} {D : PrimeDigitModel W} (hE : IsUniformLocal (pairVariables E₁ E₂))
include hE
theorem submoduleZMod_50 : IsUniformLocal (pairVariables (submoduleZMod_52 E₁ E₂ s) (onePointZMod_2 E₁ E₂ s)) :=
  coordGt_2.1 ((submoduleZMod_51 E₁ E₂ s).valuationIdentity_2 (coordGt_2.2 hE))
theorem zMod_31 {i : ℕ} (hi : i < n + 1) : IsUniformLocal (pairVariables (digitAt p i ∘ E₁) (digitAt p i ∘ E₂)) := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  exact indepIff.2 ⟨h₁.comp (zModZMod hi), h₂.comp (zModZMod hi),
    ind.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem transcendentalEqAdjoin (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i))
    {x y : W.M.F} (hx : IsFixedByStabilizer (onePointZMod E₁ E₂ s) x) (hy : IsFixedByStabilizer (onePointZMod_2 E₁ E₂ s) y)
    (casesZero : IsAsymptotic (truncEntropySum W _ (onePointZMod E₁ E₂ s)) x (digitFiltration D _ γ (onePointZMod E₁ E₂ s)))
    (ny : IsAsymptotic (truncEntropySum W _ (onePointZMod_2 E₁ E₂ s)) y (digitFiltration D _ γ' (onePointZMod_2 E₁ E₂ s))) :
    IsAsymptotic (spanUniv_4 W _ ![E₁, E₂]) (x ⊞₂ y) (digitFiltration D _ γ (submoduleZMod_52 E₁ E₂ s) ⊞₂ digitFiltration D _ γ' (onePointZMod_2 E₁ E₂ s)) := by
  obtain ⟨l₀, l₁⟩ := framesEq E₁ E₂ s
  have := spanUnivGtAdd (D := D) (coordGt_2.2 hE) (isUnitInProof_41 _ s) (γ := ![γ, γ']) (x := ![x, y])
    (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (Fin.forall_fin_two.2 ⟨l₀ ▸ hx, l₁ ▸ hy⟩)
    (Fin.forall_fin_two.2 ⟨l₀ ▸ casesZero, l₁ ▸ ny⟩) hp
  rwa [spanIdentity_23, spanIdentity_23, congrFun (submoduleZModIdentity_32 E₁ E₂ s) 1] at this
theorem submoduleZModIdentity_3 {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, IsBoundedWeight p (δ i)) :
    digitFiltration D _ δ (submoduleZMod_52 E₁ E₂ s) ⊞₂ digitFiltration D _ δ (onePointZMod_2 E₁ E₂ s) = digitFiltration D _ δ E₁ ⊞₂ digitFiltration D _ δ E₂ := by
  have split : ∀ {L₁ L₂ : MixedSampleSpace → ZMod (p ^ (n + 1))}, IsUniformLocal (pairVariables L₁ L₂) → digitFiltration D _ δ L₁ ⊞₂ digitFiltration D _ δ L₂ =
      boxSum (Finset.range (n + 1)) fun i => D.weightedFiltration (δ i) (digitAt p i ∘ L₁) ⊞₂ D.weightedFiltration (δ i) (digitAt p i ∘ L₂) := fun hL => by
    obtain ⟨𝒦, h⟩ := existsFlatIndicatorIdentity D (coordGt_2.2 hL)
    exact (h.flat.spanIdentity_5 (fun i hi => h.indicatorIdentity (hδ i) 0 i (Finset.mem_range.1 hi))
      fun i hi => h.indicatorIdentity (hδ i) 1 i (Finset.mem_range.1 hi)).symm
  rw [split hE, split (submoduleZMod_50 s hE)]
  refine spanIdentity fun i hi => ?_
  rw [zModIdentity_35 _ _ _ (Finset.mem_range.1 hi), zModIdentity_49,
    indicatorIdentityIdentity_7 D (zMod_31 hE (Finset.mem_range.1 hi)) (hδ i)]
end Frames

end ArithmeticProofFramework.ResidueGeometry
