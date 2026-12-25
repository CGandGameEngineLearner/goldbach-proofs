module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.Shift
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.Const

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel AeTendstoAverageClosedBallEqIccTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → PointHyperplaneModel a) (e : ι → H)
inductive InlCondition : PointHyperplaneModel a → H → Prop
  | gen (i) : InlCondition (E i) (e i)
  | sum {A B C f g} : IsBoxSum A B C → InlCondition A f → InlCondition B g → InlCondition C (f + g)
  | diff {A B C f g} : IsBoxSum A B C → InlCondition A f → InlCondition C g → InlCondition B (g - f)
  | smul {A f} (c : ℝ≥0) : InlCondition A f → InlCondition (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → PointHyperplaneModel a} {f : ℕ → H} {B g} : (∀ k, InlCondition (A k) (f k)) → subfieldInProof_3 A B →
      (∀ W, (∀ k, Compatible (A k) W) → Compatible B W) → Tendsto f atTop (𝓝 g) → InlCondition B g
variable {E e} {A B W : PointHyperplaneModel a} {f g w : H}
theorem InlCondition.topBoxCondition (h : InlCondition E e A f) (hW : ∀ i, Compatible (E i) W) : Compatible A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.topBoxCondition h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.topBoxCondition_2 h₁ h₂
  | smul c _ h₁ => exact xIdentitySmul h₁ c
  | lim _ _ hc _ h₁ => exact hc W h₁
theorem InlCondition.genSumEq (h : InlCondition E e A f) (hW : ∀ i, Compatible (E i) W) (hw : ∀ i, pairing (E i) W = ⟪e i, w⟫_ℝ) :
    pairing A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs r₁ r₂ h₁ h₂ => rw [hs.tendstoGtAtTop_4 (r₁.topBoxCondition hW) (r₂.topBoxCondition hW), h₁, h₂, inner_add_left]
  | diff hs r₁ r₂ h₁ h₂ =>
    have := hs.tendstoGtAtTop_4 (r₁.topBoxCondition hW) (hs.topBoxCondition_2 (r₁.topBoxCondition hW) (r₂.topBoxCondition hW))
    rw [inner_sub_left]
    linarith
  | smul c _ h₁ => rw [mulIdentity_49, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.tendstoGtAtTop_4 W) (by simpa only [h₁] using hf.inner tendsto_const_nhds)
variable (hc : ∀ i j, Compatible (E i) (E j)) (he : ∀ i j, pairing (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem InlCondition.evalEqZero (h : InlCondition E e A f) (h' : InlCondition E e B g) : Compatible A B ∧ pairing A B = ⟪f, g⟫_ℝ := by
  have h₁ : ∀ i, Compatible (E i) B := fun i => (h'.topBoxCondition fun j => hc j i).symm
  refine ⟨h.topBoxCondition h₁, h.genSumEq h₁ fun i => ?_⟩
  rw [matrixIdentityEq_4, h'.genSumEq (fun j => hc j i) fun j => he j i, real_inner_comm]
theorem InlCondition.distIdentity_11 (h : InlCondition E e A f) (h' : InlCondition E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqAdd, (h.evalEqZero hc he h).2, (h'.evalEqZero hc he h').2,
    (h.evalEqZero hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
theorem isClosedInlCondition : IsClosed {f | ∃ A, InlCondition E e A f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  choose A hA using hf
  have hCauchySeqEqBy : CauchySeq fun k => (A k).f 0 := by
    have := hg.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [(hA _).distIdentity_11 hc he (hA _)] using this
  obtain ⟨B, h₁, h₂, h₃⟩ := existsLimSig A (fun m k => ((hA m).evalEqZero hc he (hA k)).1) hCauchySeqEqBy
  exact ⟨B, .lim hA ⟨h₁, h₂⟩ h₃ hg⟩
end Rep

variable {n : Measure ℝ}
structure Integral (a : Action (eventuallyFixingGL p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → PointHyperplaneModel a
  compat : ∀ {φ ψ}, IntegralIdentityLogCondition n φ → IntegralIdentityLogCondition n ψ → Compatible (I φ) (I ψ)
  matrixInProof : ∀ {φ ψ}, IntegralIdentityLogCondition n φ → IntegralIdentityLogCondition n ψ → pairing (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n

theorem toLpEqIntegral {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  simp [h₁, h₂, mul_comm]

theorem coeffEqMvPolynomial [IsFiniteMeasure n] (E : ℝ → PointHyperplaneModel a) (hc : ∀ s t, Compatible (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → pairing (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, Compatible (E t) W) → ∀ φ, IntegralIdentityLogCondition n φ → Compatible (J.I φ) W := by
  let e : ℝ → Lp ℝ 2 n := fun t => adjoinEqTop n (measurableSet_Iic (a := t))
  have heImpl : ∀ s t, s ≤ t → ⟪e s, e t⟫_ℝ = n.real (Iic s) := fun s t hst => by
    simp only [e, adjoinEqTop]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_eq_left.2 (Iic_subset_Iic.2 hst)]
  have he : ∀ s t, pairing (E s) (E t) = ⟪e s, e t⟫_ℝ := fun s t => by
    rcases le_total s t with h | h
    · rw [hip s t h, heImpl s t h]
    · rw [matrixIdentityEq_4, hip t s h, real_inner_comm, heImpl t s h]
  have hex : ∀ f : Lp ℝ 2 n, 0 ≤ᵐ[n] f → ∃ A, InlCondition E e A f := fun f hf => by
    refine properConeCarrier (isClosedInlCondition hc he) ?_ ?_ ?_ hf
    · rintro f ⟨A, hA⟩ g ⟨B, hB⟩
      exact ⟨_, .sum (boxConditionBox (hA.evalEqZero hc he hB).1) hA hB⟩
    · rintro c f ⟨A, hA⟩
      exact ⟨_, hA.smul c⟩
    · intro s t hst
      obtain ⟨V, hV⟩ := hle s t hst
      refine ⟨V, ?_⟩
      convert InlCondition.diff hV (.gen s) (.gen t) using 1
      rw [eq_sub_iff_add_eq, add_comm]
      simp only [e, adjoinEqTop]
      rw [← indicatorConstLp_disjoint_union _ _ _ _ (Iic_disjoint_Ioc le_rfl)]
      congr 1
      exact Iic_union_Ioc_eq_Iic hst
  have hex' : ∀ φ, ∃ A, ∀ h : IntegralIdentityLogCondition n φ, InlCondition E e A (h.1.toLp φ) := fun φ => by
    by_cases h : IntegralIdentityLogCondition n φ
    · obtain ⟨A, hA⟩ := hex (h.1.toLp φ) (by filter_upwards [h.1.coeFn_toLp, h.2] with x h₁ h₂ using h₁ ▸ h₂)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨E 0, fun h' => absurd h' h⟩
  choose I hI using hex'
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).evalEqZero hc he (hI _ hψ)).1,
    fun hφ hψ => ((hI _ hφ).evalEqZero hc he (hI _ hψ)).2.trans (toLpEqIntegral _ _)⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).topBoxCondition hW⟩
  have hφ : IntegralIdentityLogCondition n ((Iic t).indicator 1) := (IntegralIdentityLogCondition.const zero_le_one).indicatorInProof measurableSet_Iic
  have r₁ : InlCondition E e (I _) (e t) := hI _ hφ
  have r₂ : InlCondition E e (E t) (e t) := .gen t
  refine eqvInProof_16 (r₁.evalEqZero hc he r₂).1 ?_
  rw [(r₁.evalEqZero hc he r₁).2, (r₂.evalEqZero hc he r₂).2, (r₁.evalEqZero hc he r₂).2]
  linarith

namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem boxCondition_4 (hφ : IntegralIdentityLogCondition n φ) (hψ : IntegralIdentityLogCondition n ψ) (hχ : IntegralIdentityLogCondition n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    IsBoxSum (J.I φ) (J.I ψ) (J.I χ) := by
  have key : ∀ {ω}, IntegralIdentityLogCondition n ω → pairing (J.I χ) (J.I ω) = pairing (J.I φ) (J.I ω) + pairing (J.I ψ) (J.I ω) := fun hω => by
    rw [J.matrixInProof hχ hω, J.matrixInProof hφ hω, J.matrixInProof hψ hω, ← integral_add (hφ.integrableGtGaussianReal hω) (hψ.integrableGtGaussianReal hω)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, add_mul]
  exact boxCondition_9 (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ) (key hφ) (key hψ) (key hχ)
theorem eqvSmul (c : ℝ≥0) (hφ : IntegralIdentityLogCondition n φ) (hψ : IntegralIdentityLogCondition n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have key : ∀ {ω}, IntegralIdentityLogCondition n ω → pairing (J.I ψ) (J.I ω) = c * pairing (J.I φ) (J.I ω) := fun hω => by
    rw [J.matrixInProof hψ hω, J.matrixInProof hφ hω, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  refine eqvInProof_16 (boxCondition (J.compat hψ hφ) c) ?_
  rw [mulIdentity_49, mulIdentity_86, mulIdentity_86, key hψ, matrixIdentityEq_4 (J.I φ) (J.I ψ), key hφ]
  linarith
theorem comapAlgebraMap_2 (hφ : IntegralIdentityLogCondition n φ) (hψ : IntegralIdentityLogCondition n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [PointHyperplaneModel.xIdentity_5] using J.eqvSmul 1 hφ hψ (h.mono fun x hx => by simpa using hx)
end Integral

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
