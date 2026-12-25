module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.SuccAddIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.LeCoeToNNRealMeasurableFst
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {G : Type} [Group G]
def valuationPrimes {I : Type} (𝒰 : Ultrafilter I) {N : I → FiniteMassSubmoduleSystem.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε
structure LieFinrankCondition {I : Type} (𝒰 : Ultrafilter I) (N : I → FiniteMassSubmoduleSystem.{0} K) (Ω : FiniteMassSubmoduleSystem.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  idealInclusionIdentity_2 : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  idealInclusionIdentity : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  idealInclusionIdentity_4 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S, cls κ (fun i => (S i).map t) = (cls ι S).map t
  idealInclusionIdentity_6 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).comap t) = (cls κ S).comap t
  idealInclusionEqTop : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  idealInclusionIdentity_3 : ∀ ι [Fintype ι] S, FiniteMassSubmoduleSystem.rank (cls ι S) = ultralimit 𝒰 fun i => FiniteMassSubmoduleSystem.rank (S i)
  lim : (∀ i, (N i).F) → Ω.F
  stepEqIio : ∀ x, valuationPrimes 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → FiniteMassSubmoduleSystem.{0} K} {M Ω Ω' : FiniteMassSubmoduleSystem.{0} K}
private theorem valuationPrimesGt_2 {x : ∀ i, (N i).F} (t : ℝ≥0) (hx : valuationPrimes 𝒰 x) : valuationPrimes 𝒰 fun i => t • x i := by
  obtain rfl | ht := eq_or_ne t 0
  · exact AemeasurableMeasurableFstTheory.FilterDistCondition.lowLeRfl (.of_forall fun i => by rw [RadialMetricAction.zero_smul']; exact L2Filtration.antiInProof)
  · intro ε hε
    have pos : (0 : ℝ) < t := by positivity
    obtain ⟨A, hA⟩ := hx (ε / t) (by positivity)
    refine ⟨t * A, hA.mono fun i hi => ?_⟩
    rwa [L2Filtration.mulIdentity_66 ht, RadialMetricAction.distIdentity, ← le_div_iff₀' pos]
private theorem appEqRel {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊥, fun i hi => dite_eq_left hi⟩
theorem existsSubGtCls (𝒰 : Ultrafilter I) (N : I → FiniteMassSubmoduleSystem.{0} K) (h : ∀ i, (N i).mass = 1) :
    ∃ Ω, Nonempty (LieFinrankCondition 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := FiniteMassSubmoduleSystem.subGt 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.idealInclusion
    surj _ _ := V.surjectiveComap
    idealInclusionIdentity_2 _ _ := V.idealInclusionIdentity_2
    idealInclusionIdentity _ _ := V.idealInclusionIdentity
    idealInclusionIdentity_4 := V.idealInclusionIdentity_4
    idealInclusionIdentity_6 := V.idealInclusionIdentity_6
    idealInclusionEqTop _ _ := V.idealInclusionEqTop
    idealInclusionIdentity_3 _ _ := V.idealInclusionIdentity_3
    lim := V.mvPolynomialIffHyperfilter
    stepEqIio _ hx := (V.subInProof_35 Unit).stepEqIio hx }⟩⟩
namespace LieFinrankCondition
variable (U : LieFinrankCondition 𝒰 N Ω) (h : ∀ i, (N i).mass = 1)
theorem clsEqBot (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ :=
  CompleteRankLattice.aEqBot (by simp only [FiniteMassSubmoduleSystem.subCardEq, U.idealInclusionIdentity_3, FiniteMassSubmoduleSystem.rank_bot, tendstoGtEqC, le_refl])
private theorem appEqCls_2 : ∃ φ : (SubmoduleSystem.productSubmodules fun i => (N i).toSubmoduleSystem).Hom Ω.toSubmoduleSystem,
    ∀ ι [Fintype ι] S, φ.app ι (SubmoduleSystem.productSubmodulesSub S) = U.cls ι S := by
  choose π hπ using fun i => SubmoduleSystem.appIdentity_19 (N := fun i => (N i).toSubmoduleSystem) i
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι fun i => (π i).app ι A, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (funext fun i => hπ i ι S)⟩
  · exact (congrArg _ (funext fun i => (π i).appIdentity_3 A B)).trans (U.idealInclusionIdentity ι _ _)
  · exact (congrArg _ (funext fun i => (π i).appIdentity A B)).trans (U.idealInclusionIdentity_2 ι _ _)
  · exact (congrArg _ (funext fun i => (π i).appEqTop)).trans (U.idealInclusionEqTop ι)
  · exact (congrArg _ (funext fun i => (π i).appEqBot)).trans (U.clsEqBot ι)
  · exact (congrArg _ (funext fun i => (π i).app_map t A)).trans (U.idealInclusionIdentity_4 t _)
  · exact (congrArg _ (funext fun i => (π i).app_comap t A)).trans (U.idealInclusionIdentity_6 t _)
include h in
theorem limIdentity_8 : ∃ V : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 N Ω, (∀ ι [Fintype ι] S, V.idealInclusion S = U.cls ι S) ∧
    ∀ x, valuationPrimes 𝒰 x → V.mvPolynomialIffHyperfilter x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.appEqCls_2
  let V : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 N Ω :=
    { hom := φ
      surj ι _ A := let ⟨S, hS⟩ := U.surj ι A; ⟨SubmoduleSystem.productSubmodulesSub S, (hφ ι S).trans hS⟩
      hSubGt ι _ S A hA := by
        rw [show A = SubmoduleSystem.productSubmodulesSub S from SubmoduleSystem.Sub.ext fun x => (hA x).trans SubmoduleSystem.iffSubmoduleMemIInf_2.symm, hφ, U.idealInclusionIdentity_3]
      bdd := ⟨1, .of_forall fun i => (h i).le⟩ }
  refine ⟨V, hφ, fun x hx => L2Filtration.ext (funext fun t => ?_)⟩
  rw [U.stepEqIio x hx, (V.subInProof_35 Unit).stepEqIio hx]
  exact biInf_congr fun s _ => hφ Unit _
include U h
theorem eNNRealLeMetric : Ω.mass = 1 := by
  obtain ⟨V, -⟩ := U.limIdentity_8 h
  exact tendsto_nhds_unique V.tendstoGtLam_4 (tendsto_const_nhds.congr fun i => (h i).symm)
theorem tendstoGtLim {x y} (hx : valuationPrimes 𝒰 x) (hy : valuationPrimes 𝒰 y) :
    Tendsto (fun i => conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.limIdentity_8 h
  rw [← lim x hx, ← lim y hy]
  exact (V.subInProof_35 Unit).tendstoGtLim hx hy
theorem tendstoGtDist {x y} (hx : valuationPrimes 𝒰 x) (hy : valuationPrimes 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.limIdentity_8 h
  rw [← lim x hx, ← lim y hy]
  exact (V.subInProof_35 Unit).tendstoGtDist hx hy
theorem tendstoGtLim_2 {x} (hx : valuationPrimes 𝒰 x) : Tendsto (fun i => (x i).firstMoment) 𝒰 (𝓝 (U.lim x).firstMoment) := by
  obtain ⟨V, -, lim⟩ := U.limIdentity_8 h
  rw [← lim x hx]
  exact (V.subInProof_35 Unit).tendstoGtLim_2 hx
theorem limIdentity {x y} (hx : valuationPrimes 𝒰 x) (hy : valuationPrimes 𝒰 y) : U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, lim⟩ := U.limIdentity_8 h
  obtain ⟨valuationPrimesMulVecLin, e⟩ := (V.subInProof_35 Unit).limIdentity hx hy
  rwa [← lim x hx, ← lim y hy, ← lim _ valuationPrimesMulVecLin]
theorem limIdentity_2 (t : ℝ≥0) {x} (hx : valuationPrimes 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, lim⟩ := U.limIdentity_8 h
  obtain ⟨valuationPrimesMulVecLin, e⟩ := (V.subInProof_35 Unit).limIdentity_2 hx (tendsto_const_nhds (x := t))
  rwa [← lim x hx, ← lim _ valuationPrimesMulVecLin]
theorem limIdentity_7 (A : ℝ≥0) {x} (hx : valuationPrimes 𝒰 x) : U.lim (fun i => (x i).truncate A) = (U.lim x).truncate A := by
  obtain ⟨V, -, lim⟩ := U.limIdentity_8 h
  rw [← lim x hx, ← lim _ (AemeasurableMeasurableFstTheory.FilterDistCondition.lowLeRfl (.of_forall fun i => L2Filtration.lowIteEqLeft (x i) A))]
  exact (V.subInProof_35 Unit).limIdentity_7 hx A
private theorem valuationPrimesEqLim_4 {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, valuationPrimes 𝒰 (x n)) (n : ℕ) :
    valuationPrimes 𝒰 (fun i => distLimUnder (fun k => x k i) n) ∧
      U.lim (fun i => distLimUnder (fun k => x k i) n) = distLimUnder (fun k => U.lim (x k)) n := by
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    simp only [distLimUnder, toNNRealIdentity_2 _ _ ht]
    refine ⟨AemeasurableMeasurableFstTheory.FilterDistCondition.box (valuationPrimesGt_2 _ ih.1) (valuationPrimesGt_2 _ (hx _)), ?_⟩
    rw [U.limIdentity h (valuationPrimesGt_2 _ ih.1) (valuationPrimesGt_2 _ (hx _)), U.limIdentity_2 h _ ih.1, U.limIdentity_2 h _ (hx _), ih.2]
theorem valuationPrimesEqLim {x : ℕ → ∀ i, (N i).F} (hx : valuationPrimes 𝒰 (x 0)) (he : ∀ i, IsometryEquivCondition fun n => x n i)
    (hl : ∀ n i, (x n i).rankMeasure = (x 0 i).rankMeasure) (heImpl : IsometryEquivCondition fun n => U.lim (x n)) :
    valuationPrimes 𝒰 (fun i => trdegEqCardinal fun n => x n i) ∧ U.lim (fun i => trdegEqCardinal fun n => x n i) = trdegEqCardinal fun n => U.lim (x n) := by
  have mean := U.valuationPrimesEqLim_4 h fun n => L2Filtration.FilterDistCondition.valuationToNNRealCoe hx (.of_forall (hl n))
  obtain ⟨V, -, -⟩ := U.limIdentity_8 h
  obtain ⟨B, hB⟩ := (((V.subInProof_35 Unit).tendstoGtLam hx).pow 2).isBoundedUnder_le
  have hkjInProof : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I),
      dist (distLimUnder (fun k => x k i) n) (trdegEqCardinal fun k => x k i) ≤ √(B / (n + 1)) := fun n => by
    filter_upwards [eventually_map.1 hB] with i hi
    refine Real.le_sqrt_of_sq_le (((he i).distBound_148 n).trans ?_)
    gcongr
    linarith [(he i).distEqPow_5 0, sq_nonneg (radius (trdegEqCardinal fun k => x k i))]
  have small : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have valuationPrimesMulVecLin : valuationPrimes 𝒰 fun i => trdegEqCardinal fun n => x n i := L2Filtration.FilterDistCondition.rootFilter fun ε hε => by
    obtain ⟨n, hn⟩ := (small.eventually (eventually_le_nhds hε)).exists
    exact ⟨_, (mean n).1, (hkjInProof n).mono fun i hi => (dist_comm _ _).trans_le (hi.trans hn)⟩
  refine ⟨valuationPrimesMulVecLin, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) heImpl.tendstoGtAtTop_5⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small
  rw [← (mean n).2]
  exact le_of_tendsto (U.tendstoGtDist h (mean n).1 valuationPrimesMulVecLin) (hkjInProof n)
theorem subEqApp (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i) (b : ∀ i, Action (Γ i) (N i)) :
    ∃ a : Action G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, cls, -⟩ := U.limIdentity_8 h
  simp only [← cls]
  obtain ⟨B, hB⟩ := V.subEqApp (G := fun i => Γ i) fun i => ⟨(b i).toAction, (b i).rank_hom_app⟩
  have germ : ∀ {σ τ : ∀ i, Γ i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := V.surjectiveComap S
    rw [hB, hB]
    exact V.clsIdentity (e.mono fun i hi => by rw [hi])
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g i (hg : g ∈ Γ i), π g i = ⟨g, hg⟩ := fun g i hg => dite_eq_left hg
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.logLeNatAbs (π g)⟩,
    fun g ι _ S T e => ?_⟩
  · exact (germ (.of_forall fun i => hπ 1 i (one_mem _)) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hΓ g, hΓ g'] with i h₁ h₂
    rw [Pi.mul_apply, hπ g i h₁, hπ g' i h₂, hπ _ i (mul_mem h₁ h₂)]
    rfl
  · refine (V.clsIdentity ?_).trans (hB (π g) ι S).symm
    filter_upwards [e] with i ⟨hg, hi⟩
    rw [hi, hπ g i hg]
theorem clsIdentity_2 (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, FiniteMassSubmoduleSystem.LaxHom M (N i)) :
    ∃ D : FiniteMassSubmoduleSystem.LaxHom M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).app ι S) → D.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).mapFiltration x) →
        valuationPrimes 𝒰 y ∧ D.mapFiltration x = U.lim y := by
  obtain ⟨V, cls, -⟩ := U.limIdentity_8 h
  have le : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i ≤ T i) → V.idealInclusion S ≤ V.idealInclusion T := fun e =>
    inf_eq_left.1 ((V.idealInclusionIdentity_2 _ _).symm.trans (V.clsIdentity (mem_of_superset hs fun i hi => inf_eq_left.2 (e i hi))))
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.idealInclusion S = V.idealInclusion T := fun e =>
    V.clsIdentity (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => appEqRel s fun i hi => (d i hi).app ι A
  let D : FiniteMassSubmoduleSystem.LaxHom M Ω :=
    { app ι _ := ⟨fun A => V.idealInclusion (F ι A), fun A B hAB => le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact ((d i hi).app ι).mono hAB⟩
      rank_app ι _ A := (V.idealInclusionIdentity_3 _).trans ((tendstoGtIdentity (mem_of_superset hs fun i hi => by
        rw [Set.mem_ofPred_eq, hF _ _ i hi, (d i hi).rank_app])).trans (tendstoGtEqC _))
      app_top ι _ := (eq fun i hi => (hF _ _ i hi).trans ((d i hi).app_top ι)).trans V.idealInclusionEqTop
      map_le t A := (V.idealInclusionIdentity_4 t _).ge.trans (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).map_le t A)
      le_comap t B := (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).le_comap t B).trans (V.idealInclusionIdentity_6 t _).le
      app_directSum A B := (eq fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi, hF _ _ i hi, (d i hi).app_directSum]).trans (V.idealInclusionIdentity_12 _ _) }
  have grImpl : ∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (d i hi).app ι S) →
      D.app ι S = U.cls ι T := fun ι _ S T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)
  refine ⟨D, grImpl, fun x y e => ?_⟩
  have valuationPrimesMulVecLin : valuationPrimes 𝒰 y := L2Filtration.FilterDistCondition.boxLimIdentity (μ := x.rankMeasure) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, matrixAntisymmEq_2])
  refine ⟨valuationPrimesMulVecLin, L2Filtration.ext (funext fun t => ?_)⟩
  rw [U.stepEqIio y valuationPrimesMulVecLin, (D.mapFiltration x).left]
  exact biInf_congr fun r _ => grImpl Unit (x.step r) _ fun i hi => by rw [e i hi]; rfl
theorem toRingHomEqAlgebraMap (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toSubmoduleSystem.Hom (N i).toSubmoduleSystem)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := N i) ((φ i hi).app ι S) = FiniteMassSubmoduleSystem.rank S) :
    ∃ Φ : M.toSubmoduleSystem.Hom Ω.toSubmoduleSystem, ∀ ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := Ω) (Φ.app ι S) = FiniteMassSubmoduleSystem.rank S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) → Φ.app ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.limIdentity_8 h
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.idealInclusion S = V.idealInclusion T := fun e =>
    V.clsIdentity (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => appEqRel (N := N) s fun i hi => (φ i hi).app ι A
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => V.idealInclusion (F ι A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => ⟨?_, fun T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)⟩⟩
  · exact (eq fun i hi => by simp only [Pi.sup_apply, hF _ _ i hi, SubmoduleSystem.Hom.appIdentity_3]).trans (V.idealInclusionIdentity _ _)
  · exact (eq fun i hi => by simp only [Pi.inf_apply, hF _ _ i hi, SubmoduleSystem.Hom.appIdentity]).trans (V.idealInclusionIdentity_2 _ _)
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).appEqTop).trans V.idealInclusionEqTop
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).appEqBot).trans V.clsEqBot
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).app_map]).trans (V.idealInclusionIdentity_4 t _)
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).app_comap]).trans (V.idealInclusionIdentity_6 t _)
  · exact (V.idealInclusionIdentity_3 _).trans ((tendstoGtIdentity (mem_of_superset hs fun i hi => by
      rw [Set.mem_ofPred_eq, hF _ _ i hi, hφ])).trans (tendstoGtEqC _))
private theorem limIdentity_10 (U' : LieFinrankCondition 𝒰 N' Ω') (d : ∀ i, FiniteMassSubmoduleSystem.LaxHom (N i) (N' i)) (D : FiniteMassSubmoduleSystem.LaxHom Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.app ι (U.cls ι S) = U'.cls ι fun i => (d i).app ι (S i)) {x} (hx : valuationPrimes 𝒰 x) :
    D.mapFiltration (U.lim x) = U'.lim fun i => (d i).mapFiltration (x i) := by
  obtain ⟨V, cls, lim⟩ := U.limIdentity_8 h
  obtain ⟨V', cls', lim'⟩ := U'.limIdentity_8 fun i => (subAppEq_2 (d i)).trans (h i)
  rw [← lim x hx, ← lim' _ (L2Filtration.FilterDistCondition.valuationToNNRealCoe hx (.of_forall fun i => matrixAntisymmEq_2 (d i) (x i)))]
  exact V.limIdentity_10 V' d (fun ι _ S => by rw [cls, cls', hD]) hx
theorem limIdentity_11 (U' : LieFinrankCondition 𝒰 N' Ω') (d : ∀ i, FiniteMassSubmoduleSystem.LaxHom (N i) (N' i)) :
    ∃ D : FiniteMassSubmoduleSystem.LaxHom Ω Ω', (∀ ι [Fintype ι] S, D.app ι (U.cls ι S) = U'.cls ι fun i => (d i).app ι (S i)) ∧
      ∀ x, valuationPrimes 𝒰 x → D.mapFiltration (U.lim x) = U'.lim fun i => (d i).mapFiltration (x i) := by
  obtain ⟨V, cls, -⟩ := U.limIdentity_8 h
  obtain ⟨V', cls', -⟩ := U'.limIdentity_8 fun i => (subAppEq_2 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.clsIdentity_2 V' d
  simp only [cls, cls'] at hD
  exact ⟨D, hD, fun x hx => U.limIdentity_10 h U' d D hD hx⟩
end LieFinrankCondition
theorem valuationPrimes.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).mass = 1) (hx : valuationPrimes 𝒰 x) (hy : valuationPrimes 𝒰 y) :
    valuationPrimes 𝒰 fun i => x i ⊞₂ y i := AemeasurableMeasurableFstTheory.FilterDistCondition.box hx hy
theorem valuationPrimes.const (x : M.F) : valuationPrimes 𝒰 (N := fun _ => M) fun _ => x :=
  L2Filtration.FilterDistCondition.boxLimIdentity (.of_forall fun _ => rfl)
theorem valuationPrimes.valuationToNNRealCoe {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : valuationPrimes 𝒰 x) (h : ∀ i, (y i).rankMeasure = (x i).rankMeasure) :
    valuationPrimes 𝒰 y := L2Filtration.FilterDistCondition.valuationToNNRealCoe hx (.of_forall h)

structure UltrafilterExtSrcClsData (𝒰 : Ultrafilter I) (S T : MetricSpaceCountablePolynomialDep K G) extends Ext S T where
  U : LieFinrankCondition 𝒰 (fun _ => S.src.M) T.src.M
  U' : LieFinrankCondition 𝒰 (fun _ => S.tgt.M) T.tgt.M
  hAppEqCls : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  hAppEqCls_2 : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A, (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A, (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  grImpl : ∀ ι [Fintype ι] A, T.d.app ι (U.cls ι A) = U'.cls ι fun n => S.d.app ι (A n)
private theorem limIdentity_12 {O : FamIsClosedIInterData K G} {b : Action G Ω} (U : LieFinrankCondition 𝒰 (fun _ => O.M) Ω) (i : SubAppZModLeComapData O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) : i.linearMapIff x = U.lim fun _ => x := by
  refine L2Filtration.ext (funext fun t => ?_)
  rw [U.stepEqIio _ (valuationPrimes.const x), (i.linearMapIff x).left]
  exact biInf_congr fun r _ => hi Unit _
private theorem appEqCls (𝒰 : Ultrafilter I) (O : FamIsClosedIInterData K G) :
    ∃ (P : FamIsClosedIInterData K G) (U : LieFinrankCondition 𝒰 (fun _ => O.M) P.M) (i : SubAppZModLeComapData O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one : ∀ _ : I, O.M.mass = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := existsSubGtCls 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := U.subEqApp one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act : ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := U.toRingHomEqAlgebraMap one Set.univ univ_mem (fun _ _ => SubmoduleSystem.Hom.idImpl _) fun _ _ _ _ _ => rfl
  have diag : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, U.eNNRealLeMetric one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩
theorem existsDiagAct (𝒰 : Ultrafilter I) (S : MetricSpaceCountablePolynomialDep K G) : ∃ T, Nonempty (UltrafilterExtSrcClsData 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := appEqCls 𝒰 S.src
  obtain ⟨P', U', i', mulEqDiagonal_5, act'⟩ := appEqCls 𝒰 S.tgt
  obtain ⟨D, grImpl, linearMapIff⟩ := U.limIdentity_11 (fun _ => S.src.one) U' fun _ => S.d.toLaxHom
  have zMod_5 : ∀ g ι [Fintype ι] A, D.app ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.app ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', grImpl, S.d.zMod_5]
  refine ⟨⟨P, P', ⟨D, zMod_5⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, mulEqDiagonal_5, act, act', grImpl⟩⟩⟩
  rw [limIdentity_12 U i diag, limIdentity_12 U' i' mulEqDiagonal_5]
  exact linearMapIff _ (valuationPrimes.const x)
namespace UltrafilterExtSrcClsData
variable {S T : MetricSpaceCountablePolynomialDep K G} (E : UltrafilterExtSrcClsData 𝒰 S T)
theorem limIdentity_6 (x) : E.i.linearMapIff x = E.U.lim fun _ => x := limIdentity_12 E.U E.i E.hAppEqCls x
theorem limIdentity_4 (x) : E.i'.linearMapIff x = E.U'.lim fun _ => x := limIdentity_12 E.U' E.i' E.hAppEqCls_2 x
theorem srcEqLim (g) {x} (hx : valuationPrimes 𝒰 x) : T.src.a.smul g (E.U.lim x) = E.U.lim fun n => S.src.a.smul g (x n) := by
  obtain ⟨V, cls, lim⟩ := E.U.limIdentity_8 fun _ => S.src.one
  rw [← lim x hx, ← lim (fun n => S.src.a.smul g (x n)) (hx.valuationToNNRealCoe fun n => FiniteMassSubmoduleSystem.coneIdentity_3 _ _ (x n))]
  exact V.srcEqLim (b := ⟨T.src.a.toAction, T.src.a.rank_hom_app⟩) (fun _ => S.src.a.rank_hom_app g)
    (fun A => by rw [cls, cls]; exact E.act g Unit A) hx
theorem limIdentity_5 {x} (hx : valuationPrimes 𝒰 x) : T.d.linearMapIff (E.U.lim x) = E.U'.lim fun n => S.d.linearMapIff (x n) :=
  E.U.limIdentity_10 (fun _ => S.src.one) E.U' (fun _ => S.d.toLaxHom) T.d.toLaxHom E.grImpl hx
end UltrafilterExtSrcClsData

end ArithmeticProofFramework.ResidueGeometry
