module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Isomorphic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.AemeasurableMeasurableFstTheory
universe u
open RadialMetricAction L2Filtration

section One
variable {L : Type*} [CompleteRankLattice L]

theorem integralEqMeasure (x : L2Filtration L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.rankMeasure = ∫ p, f p.1 ∂jointRankMeasure x x := by
  rw [← map_fst_jointRankMeasure x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem monotoneId : PrimesPminLogPminData id := ⟨monotone_id, 1, fun a => by simp⟩

theorem mulGt_9 (t : ℝ≥0) : PrimesPminLogPminData fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem maxGt_4 (A : ℝ≥0) : PrimesPminLogPminData fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

theorem distEqMeasure_2 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x y : L2Filtration L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂jointRankMeasure x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← monotoneIdEqX monotoneId y]
  rw [dist_sq_eq_integral_sq_sub, measureIdentity_10, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem distLeMul_22 (x : L2Filtration L) (c d : ℝ) : dist (x.shift c) (x.shift d) ≤ |c - d| * √(totalRank L) :=
  distLeMul_4 (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem powEqMatrix_4 (x y : L2Filtration L) : radius (x ⊞₂ y) ^ 2 = conePairing (x ⊞₂ y) x + conePairing (x ⊞₂ y) y := by
  have h₁ := distIdentity_4 x y
  have h₂ := distIdentity_4 y x
  rw [boxMidIdentityEq y x] at h₂
  rw [conePairing, conePairing, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  {U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N} {x y : ∀ i, L2Filtration (L i)} {z w : L2Filtration N}

namespace StepIciData

theorem tendstoGtIntegral_3 (hx : StepIciData U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).rankMeasure) 𝒰 (𝓝 (∫ a, f a ∂z.rankMeasure)) := by
  have hC0Impl : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [integralEqMeasure _ hf]
  exact hx.tendstoGtIntegral hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hC0Impl)

theorem tendstoGtLim (hx : StepIciData U x z) (hy : StepIciData U y w) : Tendsto (fun i => conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing z w)) := by
  simp only [lowIdentity]
  refine hx.tendstoGtIntegral hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem tendstoGtLam (hx : StepIciData U x z) : Tendsto (fun i => radius (x i)) 𝒰 (𝓝 (radius z)) := by
  simpa only [matrixEqPow, Real.sqrt_sq (valueNonneg _)] using (hx.tendstoGtLim hx).sqrt

theorem tendstoGtDist (hx : StepIciData U x z) (hy : StepIciData U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [matrixEqPow, ← integrableOnEqIoi, Real.sqrt_sq dist_nonneg] using
    (((hx.tendstoGtLim hx).add (hy.tendstoGtLim hy)).sub ((hx.tendstoGtLim hy).const_mul 2)).sqrt

theorem tendstoGtLim_2 (hx : StepIciData U x z) : Tendsto (fun i => (x i).firstMoment) 𝒰 (𝓝 z.firstMoment) :=
  hx.tendstoGtIntegral_3 continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

theorem congr (hx : StepIciData U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : StepIciData U y z :=
  ⟨hx.lamGt.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.clsIdentity (h.mono fun i hi => by rw [hi])⟩

theorem zXCondition_6 (hx : FilterDistCondition 𝒰 x) (h : ∀ a, clsStep U x a = z.step a) : StepIciData U x z :=
  ⟨hx, fun a => by simp only [iioClsStep, h, ← z.left]⟩

theorem evalBoundInProof_4 (hx : StepIciData U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : StepIciData U y z := by
  obtain ⟨w, hy⟩ := existsIntMeasurable U (x := y) <| FilterDistCondition.rootFilter fun ε hε =>
    ⟨x, hx.lamGt, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.tendstoGtDist hy) h)]

theorem adjoinEqTop (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) (S : ∀ i, L i) : StepIciData U (fun i => ofLatticeElement (S i)) (ofLatticeElement (U.cls S)) := by
  refine zXCondition_6 (FilterDistCondition.lowLeRfl (R := 1) (.of_forall fun i => ⟨fun a ha => stepEqTop _ (by linarith),
    fun a ha => stepEqBot_3 _ ha⟩)) fun a => ?_
  simp only [clsStep, stepEqBot_2]
  split_ifs
  exacts [U.idealInclusionEqTop, rfl, U.clsEqBot]

theorem const (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) (c : ℝ) : StepIciData U (fun _ => const c) (const c) := by
  refine zXCondition_6 (FilterDistCondition.lowLeRfl (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => constEqTop_2 (ha.trans (neg_abs_le c)),
      fun a ha => constEqBot_3 ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [clsStep, constEqBot]
  split_ifs
  exacts [U.idealInclusionEqTop, U.clsEqBot]

theorem box (hx : StepIciData U x z) (hy : StepIciData U y w) : StepIciData U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, hvImpl⟩ := existsIntMeasurable U (hx.lamGt.box hy.lamGt)
  have norm : radius v ^ 2 = radius (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (hvImpl.tendstoGtLam.pow 2) ?_
    simp only [powEqMatrix]
    exact ((hx.tendstoGtLam.pow 2).add (hy.tendstoGtLam.pow 2)).add ((hx.tendstoGtLim hy).const_mul 2)
  have prod : radius v ^ 2 = conePairing v z + conePairing v w := by
    refine tendsto_nhds_unique (hvImpl.tendstoGtLam.pow 2) ?_
    simp only [powEqMatrix_4]
    exact (hvImpl.tendstoGtLim hx).add (hvImpl.tendstoGtLim hy)
  rwa [← wIdentity ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 norm.le) (norm.symm.trans prod).le]

theorem comp (hx : StepIciData U x z) {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (hc : Continuous φ) :
    StepIciData U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, hvImpl⟩ := existsIntMeasurable U (hx.lamGt.comp h)
  obtain ⟨C, hC⟩ := h.rankLePow
  have lim := hx.tendstoGtIntegral hvImpl (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← distEqMeasure_2 h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem inlConditionLeDist (hx : StepIciData U x z) (A : ℝ≥0) : StepIciData U (fun i => (x i).truncate A) (z.truncate A) := by
  simpa only [stepIdentityLeMaxLeftEq A (maxGt_4 A)] using hx.comp (maxGt_4 A) (by fun_prop)

theorem smul (hx : StepIciData U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    StepIciData U (fun i => t i • x i) (τ • z) := by
  have fixed : StepIciData U (fun i => τ • x i) (τ • z) := by
    simpa only [maxMinEq τ (mulGt_9 τ)] using hx.comp (mulGt_9 τ) (by fun_prop)
  refine fixed.evalBoundInProof_4 ?_
  simpa only [RadialMetricAction.dist_smul_smul_eq_abs_sub, sub_self, abs_zero, zero_mul, radius] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.tendstoGtLam

theorem natAbsInProof (hx : StepIciData U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    StepIciData U (fun i => (x i).shift (c i)) (z.shift γ) := by
  have fixed : StepIciData U (fun i => (x i).shift γ) (z.shift γ) := by
    simpa only [constEqNatAbs] using hx.box (const U γ)
  refine fixed.evalBoundInProof_4 (squeeze_zero (fun _ => dist_nonneg) (fun i => distLeMul_22 _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendstoGtLam_4.sqrt

theorem isometryOfDistEq {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {N' : Type u} [CompleteRankLattice N'] (U' : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hvImpl : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : StepIciData U x z) : StepIciData U' (fun i => mapRankPreserving (f i) (hvImpl i) (ht i) (x i)) (mapRankPreserving F hV hT z) := by
  refine ⟨hx.lamGt.valuationToNNRealCoe (.of_forall fun i => stepIdentityEq _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => clsStep U x b :=
    Antitone.directed_ge fun _ _ h => antitoneClsStep U x h
  rw [stepIdentity_2, hx.step, iioClsStep, iioClsStep, iInf_subtype', iInf_subtype',
    CompleteRankLattice.directedSemilatticeSupEq F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem keyMvPolynomial {L₀ : Type*} [CompleteRankLattice L₀] (f : ∀ i, L₀ →o L i) (hvImpl : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : L2Filtration L₀) :
    StepIciData U (fun i => L2Filtration.mapRankPreserving (f i) (hvImpl i) (ht i) z) (L2Filtration.mapRankPreserving F hV hT z) :=
  zXCondition_6 (FilterDistCondition.boxLimIdentity (.of_forall fun _ => stepIdentityEq _ _ _ _)) fun _ => (hF _).symm

end StepIciData
end ArithmeticProofFramework.AemeasurableMeasurableFstTheory
