module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.SimpleFuncGeTendsto
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Isomorphic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsFiniteMeasureIntegrableMapMeasure
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section IsUniformLocal
variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → Γ}

theorem IsUniformLocal.ackMembership (hE : IsUniformLocal fun ω α => E α ω) (α : σ) : IsUniformLocal (E α) := (iffCardSubmoduleIndep.1 hE).1 α

theorem IsUniformLocal.reindexImpl [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : IsUniformLocal fun ω α => E α ω) {i : τ → σ}
    (hi : Function.Injective i) : IsUniformLocal fun ω t => E (i t) ω :=
  hE.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun t => Pi.evalAddMonoidHom (fun _ => Γ) (i t)) (hi.surjective_comp_right))

theorem IsUniformLocal.indepGt_4 (hE : IsUniformLocal fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  have split : IsUniformLocal (pairVariables (E a) fun ω (j : {j // j ≠ a}) => E j ω) := hE.comp (uniqueApplySymmApply (Equiv.funSplitAt a Γ))
  (indepIff.1 split).2.2.mono (fun _ _ e => e) fun _ _ e => funext fun t => congrFun e ⟨i t, hi t⟩

theorem zModGt_7 (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → MixedSampleSpace → ZMod p, IsUniformLocal fun ω α => E α ω :=
  ⟨_, coordGt (Fact.out : p.Prime).two_le ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem IsUniformLocal.algebraicNumbersEqConj {E' : σ → MixedSampleSpace → Γ} (hE : IsUniformLocal fun ω α => E α ω) (hEImpl : IsUniformLocal fun ω α => E' α ω) :
    ∃ g : mixedRenamingGroup, ∀ α, ResidueGeometry.moveVar g (E α) = E' α :=
  (conj' hE.1 hEImpl.1 fun c => (hE.2 c).trans (hEImpl.2 c).symm).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α
end IsUniformLocal

theorem repGtSpan {L : Type} [CompleteRankLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : L2Filtration.Flat L ν}
    {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → L2Filtration L} (h : ∀ α, Φ.Rep (X α) (x α)) :
    Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (boxSum s x) := by
  simp only [← Finset.sum_map_toList, boxSum]
  induction s.toList with
  | nil => exact Φ.aevalIff
  | cons a l ih => exact Φ.add (h a) ih

section repInProof_9
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ S : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)

theorem spanIdentity_16 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ hφ (boxSum s x) = boxSum s fun α => FiniteMassSubmoduleSystem.mapFiltration φ hφ (x α) := by
  simp only [boxSum]
  induction s.toList with
  | nil => exact FiniteMassSubmoduleSystem.coneEqZero φ hφ
  | cons a l ih => exact (FiniteMassSubmoduleSystem.coneIdentity φ hφ _ _).trans (congrArg _ ih)

theorem coneIdentity_3 (x : M.F) : (FiniteMassSubmoduleSystem.mapFiltration φ hφ x).rankMeasure = x.rankMeasure := L2Filtration.stepIdentityEq _ _ _ x

theorem measureUnivEq (x y : M.F) (a : ℝ) : L2Filtration.univIci (FiniteMassSubmoduleSystem.mapFiltration φ hφ x) (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) a = L2Filtration.univIci x y a :=
  congrArg (fun m : Measure (ℝ × ℝ) => ∫ q in Set.univ ×ˢ Set.Ici a, q.1 ^ 2 ∂m)
    (L2Filtration.matrixMatrixIdentityEq_2 _ _ _ (fun A B => φ.appIdentity A B) x y)

theorem topComapBoundGt {J : Type} {x x' : J → M.F} (h : L2Filtration.TopComapBoundConstData x x') :
    L2Filtration.TopComapBoundConstData (fun j => FiniteMassSubmoduleSystem.mapFiltration φ hφ (x j)) fun j => FiniteMassSubmoduleSystem.mapFiltration φ hφ (x' j) :=
  ⟨fun j => (FiniteMassSubmoduleSystem.coneIff φ hφ).2 (h.topInProof j), fun i j =>
    ⟨FiniteMassSubmoduleSystem.coneInProof_4 φ hφ (h.topInProof i) (h.comapBound i j).1, FiniteMassSubmoduleSystem.coneInProof_4 φ hφ (h.topInProof i) (h.comapBound i j).2⟩⟩
end repInProof_9

section Model
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type}

theorem actEq (g : mixedRenamingGroup) (x y : W.M.F) (a : ℝ) : L2Filtration.univIci (g • x) (g • y) a = L2Filtration.univIci x y a :=
  measureUnivEq (W.act.hom g) (W.rank_act g Unit) x y a

theorem IsFixedByStabilizer.submoduleMatrixStep {Z : MixedSampleSpace → Γ} {y z : W.M.F} (hy : IsFixedByStabilizer Z y) (hz : IsFixedByStabilizer Z z) (a b : ℝ) :
    IsFixedByStabilizer Z (L2Filtration.ofLatticeElement (y.step a ⊓ z.step b) : W.M.F) ∧ IsFixedByStabilizer Z (L2Filtration.ofLatticeElement (y.step a ⊔ z.step b) : W.M.F) := by
  have ind : ∀ (g : mixedRenamingGroup) (S : W.M.Sub Unit), g • (L2Filtration.ofLatticeElement S : W.M.F) = L2Filtration.ofLatticeElement ((W.act.hom g).app Unit S) :=
    fun g S => L2Filtration.stepIdentityApplyIteEq _ (W.rank_act g Unit) ((W.act.hom g).app Unit).map_top' S
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [ind, SubmoduleSystem.Hom.appIdentity, ← W.stepEqAct, ← W.stepEqAct, ← W.arithmeticActionLeftMulMatrix, ← W.arithmeticActionLeftMulMatrix, hy g hg, hz g hg]
  · rw [ind, SubmoduleSystem.Hom.appIdentity_3, ← W.stepEqAct, ← W.stepEqAct, ← W.arithmeticActionLeftMulMatrix, ← W.arithmeticActionLeftMulMatrix, hy g hg, hz g hg]

theorem stepIdentity_24 [W.IsDense] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : Indep E Z) {y : W.M.F} (hy : IsFixedByStabilizer Z y) (a b : ℝ) :
    val ((entropyFiltration W E).step a ⊓ y.step b) = val ((entropyFiltration W E).step a) * val (y.step b) := by
  obtain ⟨B, hB, hB'⟩ := h.rangeIdentity
  have on : SamplePartition.IsSupportedOn (Setoid.ker (moveVar B.g⁻¹ E)) B.I := fun ω ω' e =>
    hB (x := B.g.1 ω) (y := B.g.1 ω') (by
      change coordinatePartition B.I (B.g.1.symm (B.g.1 ω)) (B.g.1.symm (B.g.1 ω'))
      simpa only [Equiv.symm_apply_apply] using e)
  have := adjoinEqTop (U := (B.g⁻¹ • entropyFiltration W E).step a)
    ⟨_, a, setoidKer (h.1.locInProof _), PartitionPath.zeroLeOneMove on, by rw [locIdentity _ h.1]; rfl⟩ (hy.existsMvPolynomialAeval hB' b)
  rw [SubmoduleSystem.Sub.nIdentity, W.arithmeticActionLeftMulMatrix, W.arithmeticActionLeftMulMatrix, W.stepEqAct, W.stepEqAct, ← SubmoduleSystem.Hom.appIdentity, W.rank_act, W.rank_act,
    W.rank_act] at this
  rw [inf_comm, mul_comm]
  exact this
end Model

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)
namespace PrimeDigitModel
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p} {e : MixedSampleSpace → ZMod p} {γ γ' : ℝ → ℝ≥0}

theorem isFiniteMeasureInProof : IsFiniteMeasure D.m := D.isFiniteMeasureEqReal.1
theorem icoEqZero : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.isFiniteMeasureEqReal.2.1

theorem indicatorIdentityIdentity_8 (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (he : IsUniformLocal e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) :
    D.weightedFiltration γ e = D.weightedFiltration γ' e :=
  D.congr hγ hγ' he (Filter.mem_of_superset (mem_ae_iff.2 D.icoEqZero) h)

theorem indicatorIdentityIdentity_3 (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.weightedFiltration (γ ∘ aevalIdentity_12 p √q) e = D.weightedFiltration γ e := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (pow_pos pos n).le]
  rw [root]
  exact D.indicatorIdentityIdentity_8 (hγ.aevalIdentity_12 (pow_pos pos n)) hγ he fun μ hμ => congrArg γ (aevalIdentityIdentity_21 n hμ)

theorem distEqSubmodule (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (he : IsUniformLocal e) :
    dist (D.weightedFiltration γ e) (D.weightedFiltration γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.isFiniteMeasureInProof
  have h := hγ.memLpInProof_2 D.icoEqZero
  have h' := hγ'.memLpInProof_2 D.icoEqZero
  have i₀ : Integrable (fun μ => (γ μ * γ μ : ℝ)) D.m := h.integrable_mul h
  have i₀' : Integrable (fun μ => (γ' μ * γ' μ : ℝ)) D.m := h'.integrable_mul h'
  have i₁ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) D.m := i₀.add i₀'
  have i₂ : Integrable (fun μ => 2 * (γ μ * γ' μ : ℝ)) D.m := (h.integrable_mul h').const_mul 2
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, D.lowIdentity hγ hγ he, D.lowIdentity hγ' hγ' he, D.lowIdentity hγ hγ' he,
    ← integral_add i₀ i₀', ← integral_const_mul, ← integral_sub i₁ i₂]
  congr 1
  ext μ
  ring

def boundedDegreeMembership (γ : σ → ℝ → ℝ≥0) (E : σ → MixedSampleSpace → ZMod p) : W.M.F := boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)

omit [W.IsDense] in
theorem submoduleMatrixGtIndicatorIdentity (hγ : IsBoundedWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (α : σ) :
    IsFixedByStabilizer (fun ω α => E α ω) (D.weightedFiltration γ (E α)) :=
  ((D.eqv γ hγ).aevalEqU (hE.ackMembership α)).mono fun _ _ h => congrFun h α

omit [W.IsDense] in
theorem submoduleMatrixGt_3 {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedWeight p (γ α)) (hE : IsUniformLocal fun ω α => E α ω) :
    IsFixedByStabilizer (fun ω α => E α ω) (D.boundedDegreeMembership γ E) := (submoduleMatrixIsClosed _).1.spanInProof fun α _ => D.submoduleMatrixGtIndicatorIdentity (hγ α) hE α

omit [W.IsDense] in
theorem locIdentity_13 (g : mixedRenamingGroup) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedWeight p (γ α)) (hE : IsUniformLocal fun ω α => E α ω) :
    g • D.boundedDegreeMembership γ E = D.boundedDegreeMembership γ fun α => moveVar g (E α) := by
  simp only [boundedDegreeMembership, spanIdentity_2, fun α => D.eqv _ (hγ α) g _ (hE.ackMembership α)]

theorem matrixEqZero_20 (hγ : IsBoundedWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ} (hi : ∀ t, i t ≠ a)
    {y : W.M.F} (hy : IsFixedByStabilizer (fun ω t => E (i t) ω) y) : conePairing (D.weightedFiltration γ (E a)) y = 0 :=
  matrixEqZero_3 (hE.indepGt_4 hi) ((D.eqvRefl hγ).isCentered _ (hE.ackMembership a)) ((D.eqv γ hγ).aevalEqU (hE.ackMembership a)) hy

theorem isFiniteMeasureGtIndicatorIdentity (hE : IsUniformLocal fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ) (γ : J → ℝ → ℝ≥0)
    (hγ : ∀ j, IsBoundedWeight p (γ j)) : ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : L2Filtration.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.weightedFiltration (γ j) (E (a j))) := by
  obtain ⟨E', hEImpl⟩ := zModGt_7 p (Σ _ : σ, Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, hx⟩ := D.existsSubalgebraAlgebraicIndependent (fun _ => 1) (fun _ => one_pos) hE hEImpl
  have all := topComapBoundGt φ hφ comm
  have sub : L2Filtration.TopComapBoundConstData (fun j => FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (a j, ⟨γ j, hγ j⟩)))
      fun j => FiniteMassSubmoduleSystem.mapFiltration φ hφ (x' (a j, ⟨γ j, hγ j⟩)) := ⟨fun _ => all.topInProof _, fun _ _ => all.comapBound _ _⟩
  obtain ⟨ν, fin, Φ, rep⟩ := sub.isFiniteMeasureGtIndicatorIdentity
  exact ⟨ν, fin, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ rep j⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : L2Filtration.Flat (W.M.Sub Unit) ν}

theorem integralEqZero (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) {y z : W.M.F}
    (xEqZero : IsFixedByStabilizer Z y) (subringInProof_8 : IsFixedByStabilizer Z z) (matrixIndicatorIdentity : conePairing (D.weightedFiltration γ e) y = 0) (aevalMembership : conePairing (D.weightedFiltration γ e) z = 0) {f g h : Ω → ℝ}
    (submatrixInProof : Φ.Rep f (D.weightedFiltration γ e)) (ry : Φ.Rep g y) (algebraMapEqSingle : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have pos : ∀ u : W.M.F, IsFixedByStabilizer Z u → 0 ≤ conePairing u (D.weightedFiltration γ e) := fun u hu =>
    (matrixNonneg (D.eqvRefl hγ) (D.le hγ hγ fun _ _ => le_rfl) he (hu.impMono hZImpl)).trans_eq (matrixIdentity _ _)
  have steps : ∀ u : W.M.F, IsFixedByStabilizer Z u → conePairing (D.weightedFiltration γ e) u = 0 → ∀ a, conePairing (L2Filtration.ofLatticeElement (u.step a)) (D.weightedFiltration γ e) = 0 :=
    fun u hu h0 => L2Filtration.matrixEqZero_44 ((D.eqvRefl hγ).isCentered e he).eNNRealLeBall
      (fun a => by simpa using pos _ (hu.submoduleMatrixStep hu a a).1) ((matrixIdentity _ _).trans h0)
  exact L2Filtration.Flat.integralEqZero submatrixInProof ry algebraMapEqSingle (fun a b => pos _ (xEqZero.submoduleMatrixStep subringInProof_8 a b).1)
    (fun a b => pos _ (xEqZero.submoduleMatrixStep subringInProof_8 a b).2) (steps y xEqZero matrixIndicatorIdentity) (steps z subringInProof_8 aevalMembership) hF int

theorem indicatorIdentityIdentity_4 (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) {y z : W.M.F}
    (xEqZero : IsFixedByStabilizer Z y) (subringInProof_8 : IsFixedByStabilizer Z z) (matrixIndicatorIdentity : conePairing (D.weightedFiltration γ e) y = 0) (aevalMembership : conePairing (D.weightedFiltration γ e) z = 0) {f g h : Ω → ℝ}
    (submatrixInProof : Φ.Rep f (D.weightedFiltration γ e)) (ry : Φ.Rep g y) (algebraMapEqSingle : Φ.Rep h z) (a : ℝ) :
    L2Filtration.univIci (D.weightedFiltration γ e ⊞₂ y) z a = L2Filtration.univIci (D.weightedFiltration γ e) z a + L2Filtration.univIci y z a := by
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.measurableGtENNReal algebraMapEqSingle measurableSet_Ici
  have cut : ∀ ω, f ω * (Set.univ ×ˢ Set.Ici a).indicator Prod.fst (g ω, h ω) =
      (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) ω := fun ω => by
    by_cases hω : a ≤ h ω <;> simp [hω]
  have := D.integralEqZero hγ he hZImpl xEqZero subringInProof_8 matrixIndicatorIdentity aevalMembership submatrixInProof ry algebraMapEqSingle
    (measurable_fst.indicator (MeasurableSet.univ.prod measurableSet_Ici (t := Set.Ici a)))
    (by simp only [cut]; exact ((Φ.memLp submatrixInProof).integrable_mul (Φ.memLp ry)).indicator hA)
  simp only [cut] at this
  exact L2Filtration.Flat.indicatorIdentityIdentity_4 submatrixInProof ry algebraMapEqSingle a ((integral_indicator hA).symm.trans this)

theorem integrableGtIndicatorIdentity (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.weightedFiltration γ e).rankMeasure := by
  obtain ⟨ϱ, hLamBound_3⟩ := hγ.computableGtFactorial
  have hc : IsBoundedWeight p ((fun _ => ϱ) - γ) := (IsBoundedWeight.const ϱ).intermediateFieldGt hγ.1
  have one : IsBoundedWeight p 1 := IsBoundedWeight.const 1
  have total : D.weightedFiltration γ e ⊞₂ D.weightedFiltration ((fun _ => ϱ) - γ) e = ϱ • entropyFiltration W e := by
    rw [← D.add hγ hc he, ← D.one e he, ← D.smul one he]
    exact D.indicatorIdentityIdentity_8 (hγ.add hc) (one.smul ϱ) he fun μ hμ => by simp [add_tsub_cancel_of_le (hLamBound_3 μ hμ)]
  have arithmeticOrder : ∀ x : W.M.F, IsProbabilityMeasure x.rankMeasure := fun x =>
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((L2Filtration.rankMeasure_univ x).trans W.mass)⟩
  have := arithmeticOrder (D.weightedFiltration γ e)
  have := arithmeticOrder (ϱ • entropyFiltration W e)
  have fix := (D.eqv γ hγ).aevalEqU he
  refine integrableGtPow_2 (μ' := (ϱ • entropyFiltration W e).rankMeasure) ((L2Filtration.memLpInProof _).integrable one_le_two)
    (fun s => ?_) ?_ (fun c => total ▸ L2Filtration.maxBound_4 (fun a => ?_) c) n
  · rw [L2Filtration.mulIdentity_105, rankMeasure_entropyFiltration_eq_gaussian he.1, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, ← mul_assoc] using ProbabilityTheory.integrable_exp_mul_gaussianReal (s * ϱ)
  · exact ((D.eqvRefl hγ).isCentered e he).eNNRealLeBall.trans ((matrixCondition he.1).smul ϱ).eNNRealLeBall.symm
  · rw [matrixIdentity]
    simpa using matrixNonneg (D.eqvRefl hc) (D.le hc hc fun _ _ => le_rfl) he ((fix.submoduleMatrixStep fix a a).1.impMono he.1)

omit [IsFiniteMeasure ν] in
theorem submatrixFlat (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) {f : Ω → ℝ} (submatrixInProof : Φ.Rep f (D.weightedFiltration γ e)) : MeasureMeasurableIntIsFiniteData ν f :=
  ⟨Φ.measurableGtENNReal submatrixInProof, fun n => (L2Filtration.Flat.integrableIff submatrixInProof (by fun_prop)).1 (D.integrableGtIndicatorIdentity hγ he n)⟩
end PrimeDigitModel

end ArithmeticProofFramework.ResidueGeometry
