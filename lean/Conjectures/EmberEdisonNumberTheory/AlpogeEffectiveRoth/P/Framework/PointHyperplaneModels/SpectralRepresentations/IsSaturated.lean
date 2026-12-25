module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.FibHW

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {G P Q R Y : PointHyperplaneModel a}

theorem xStrictBound {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h₀ : 0 ≤ r := by exact_mod_cast x.2.trans h₁.le
  lift r to ℚ≥0 using h₀
  exact ⟨r, by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def SatCondition (P R : PointHyperplaneModel a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : PointHyperplaneModel a) (c : ℝ≥0), Le G (c • R) → Compatible P G → θ * pairing P G ≤ σ * pairing R G

theorem SatCondition.mono {θ σ θ' σ' : ℝ≥0} (h : SatCondition P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') : SatCondition P R θ' σ' :=
  fun G c hG hP => calc
    (θ' : ℝ) * pairing P G ≤ θ * pairing P G := mul_le_mul_of_nonneg_right hθ hP.valueNonneg_57
    _ ≤ σ * pairing R G := h G c hG hP
    _ ≤ σ' * pairing R G := mul_le_mul_of_nonneg_right hσ (mulIdentityPowEqZeroIff hG).symm.valueNonneg_57

def IsSaturatedImpl (P R : PointHyperplaneModel a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : PointHyperplaneModel a, IsBoxSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ ExpSymCondition Y Q ∧ Compatible P Q ∧ Compatible R Q

variable [IsAlgClosed K] (hM : M.mass = 1)
include hM

theorem smulMulIdentity (hR : R.IsStarExtremal) (hP : P.IsStarExtremal) (h : Compatible P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : SatCondition P R θ σ := fun G c hG hPG => by
  have isOfFinAddOrderInProof_5 := (mulIdentityPowEqZeroIff hG).symm
  have hr := isOfFinAddOrderInProof_5.valueNonneg_57
  have hLocEqPos := mulLeSubmonoid hM hR hP h hG
  have htriImpl := submonoidBound_2 (h.smul (θ * 2) 2) (R.topConstSmul.smul 2 (θ * ((p : ℝ≥0) + 1)))
    (h.smul (θ * 2) (θ * ((p : ℝ≥0) + 1))) G
  rw [submonoidEqMul_2 isOfFinAddOrderInProof_5, ← PointHyperplaneModel.mulIdentity_29, ← PointHyperplaneModel.mulIdentity_29, submonoidIdentity_4, PointHyperplaneModel.mulIdentity_29, mul_comm θ 2,
    ← PointHyperplaneModel.mulIdentity_29, submonoidIdentity_4, submonoidIdentity (θ • P), submonoidEqSub hle (xIdentitySmul hPG _) isOfFinAddOrderInProof_5,
    mulIdentity_49] at htriImpl
  push_cast at htriImpl
  have habs : |(2 : ℝ) - θ * (p + 1)| ≤ 2 * σ - 2 + θ * (p - 1) := by
    have h₁' : (θ : ℝ) ≤ σ := h₁
    have h₂' : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h₃ := mul_le_mul_of_nonneg_right habs hr
  have h₄ := mul_le_mul_of_nonneg_left hLocEqPos θ.2
  change (θ : ℝ) * _ ≤ (θ : ℝ) * _ at h₄
  linarith

theorem mulBoundInProof_227 {ε θ σ t : ℝ≥0} (h : Compatible P R) (hle : Le (θ • P) R) (hd : SatCondition P R θ σ)
    (hY : IsBoxSum ((ε * θ) • P) (t • R) Y) (hQ : ExpSymCondition Y Q) (hPQ : Compatible P Q) (extInProof_16 : Compatible R Q) :
    θ * (pairing Q P - pairing Y P) ≤ σ * (pairing Q R - pairing Y R) := by
  have hYBound : Compatible Y P := hY.topBoxCondition (xIdentitySmul P.topConstSmul _) (xIdentitySmul h.symm _)
  have hIndepIdentity : Compatible Y R := hY.topBoxCondition (xIdentitySmul h _) (xIdentitySmul R.topConstSmul _)
  obtain ⟨⟨G, hG⟩, hMulIdentity_19⟩ := hQ.le hM
  have errInProof_16 : Compatible G P := hG.topBoxCondition_2 hYBound hPQ.symm
  have emptyInProof_10 : Compatible G R := hG.topBoxCondition_2 hIndepIdentity extInProof_16.symm
  have h₁ : Le Y ((ε + t) • R) := eNNRealBound hY (boxCondition_3 R ε t) (by simpa only [PointHyperplaneModel.mulIdentity_29] using hle.smul ε)
  have h₂ : Le G ((p : ℝ≥0) • Y) := (hCInProof_2 hG.symm).trans hMulIdentity_19 (boxCondition hG.1.symm _)
  have h₃ : Le G (((p : ℝ≥0) * (ε + t)) • R) :=
    h₂.trans (by simpa only [PointHyperplaneModel.mulIdentity_29] using h₁.smul p) (boxCondition emptyInProof_10 _)
  have h₄ := hd G _ h₃ errInProof_16.symm
  rw [hG.tendstoGtAtTop_4 hYBound errInProof_16, hG.tendstoGtAtTop_4 hIndepIdentity emptyInProof_10, matrixIdentityEq_4 G, matrixIdentityEq_4 G]
  simpa only [add_sub_cancel_left] using h₄

theorem submonoidLePow {ε θ σ t : ℝ≥0} (hR : R.IsStarExtremal) (h : Compatible P R) (hle : Le (θ • P) R) (hd : SatCondition P R θ σ)
    (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : IsBoxSum ((ε * θ) • P) (t • R) Y) (hQ : ExpSymCondition Y Q) (hPQ : Compatible P Q)
    (extInProof_16 : Compatible R Q) : 2 * (p - 1) * submonoidInProof_7 (θ • P) (σ • R) R ≤ (p - 1) * (σ * pairing R R - θ * pairing P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * pairing R R - 2 * σ * θ * pairing P R + θ ^ 2 * pairing P P)) := by
  have hYBound : Compatible Y P := hY.topBoxCondition (xIdentitySmul P.topConstSmul _) (xIdentitySmul h.symm _)
  have hIndepIdentity : Compatible Y R := hY.topBoxCondition (xIdentitySmul h _) (xIdentitySmul R.topConstSmul _)
  have ht' : (t : ℝ) = 1 - ε * σ := by
    have : (ε : ℝ) * σ + t = 1 := by exact_mod_cast ht
    linarith
  have e : ∀ Z, Compatible P Z → Compatible R Z → pairing Y Z = ε * θ * pairing P Z + (1 - ε * σ) * pairing R Z := fun Z hP hR => by
    rw [hY.tendstoGtAtTop_4 (xIdentitySmul hP _) (xIdentitySmul hR _), mulIdentity_49, mulIdentity_49, ht', NNReal.coe_mul]
  have hN : submonoidInProof_7 Y R R = ε * submonoidInProof_7 (θ • P) (σ • R) R := by
    have hsum := boxCondition_3 R (ε * σ) t
    rw [ht, PointHyperplaneModel.xIdentity_5] at hsum
    rw [submonoidIdentity_3 hY hsum (h.smul _ _), ← PointHyperplaneModel.mulIdentity_29, ← PointHyperplaneModel.mulIdentity_29, submonoidIdentity_4]
  have h₁ := mulBoundInProof_227 hM h hle hd hY hQ hPQ extInProof_16
  have h₂ := powLeSubmonoid hR hIndepIdentity
  have h₃ : R.S ^ 2 ≤ completionIdentity R Q ^ 2 := pow_le_pow_left₀ (valueNonneg _) (completionIdentityBound hM R hQ.placeInProof) 2
  rw [hQ.eq, completionIdentityEqPow hQ.compat, mul_pow, distIdentity_57 hIndepIdentity, hN, ← tendstoGtAtTop_9] at h₂
  rw [completionIdentityEqPow extInProof_16, ← tendstoGtAtTop_9] at h₃
  rw [e Y hYBound.symm hIndepIdentity.symm, matrixIdentityEq_4 P Y, matrixIdentityEq_4 R Y, e Q hPQ extInProof_16] at h₂
  rw [matrixIdentityEq_4 Q, matrixIdentityEq_4 Q] at h₁
  rw [e P P.topConstSmul h.symm, e R h R.topConstSmul, matrixIdentityEq_4 R P] at h₁ h₂
  have hk : (0 : ℝ) < (p + 1) * ε := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h₄ := mul_le_mul_of_nonneg_left h₁ hk.le
  linarith

theorem linarSmulGe {θ σ : ℚ≥0} (hR : R.IsStarExtremal) (h : Compatible P R) (sat : IsSaturatedImpl P R) (hle : Le ((θ : ℝ≥0) • P) R)
    (hd : SatCondition P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  refine linar hle (h.smul _ _) (xIdentitySmul R.topConstSmul _) ?_
  have hp : (0 : ℝ) < p - 1 := by linarith [pBound (p := p)]
  rw [submonoidIdentity, mulIdentity_49, mulIdentity_49, le_div_iff₀ two_pos]
  refine le_of_mul_le_mul_left ?_ hp
  set D : ℝ := (2 + (p + 1) / 2) * (((σ : ℝ≥0) : ℝ) ^ 2 * pairing R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * pairing P R +
    ((θ : ℝ≥0) : ℝ) ^ 2 * pairing P P) with hD
  have hlim : Tendsto (fun n : ℕ => (p - 1) * ((σ : ℝ≥0) * pairing R R - (θ : ℝ≥0) * pairing P R) + 1 / ((n : ℝ) + 1) * D)
      atTop (𝓝 ((p - 1) * ((σ : ℝ≥0) * pairing R R - (θ : ℝ≥0) * pairing P R))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const D).const_add _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈σ⌉₊] with n hn
  have hε : 1 / ((n : ℚ≥0) + 1) * σ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.1 hn).trans le_self_add
  obtain ⟨Y, Q, hY, hQ, hPQ, extInProof_16⟩ := sat (1 / ((n : ℚ≥0) + 1) * θ) (1 - 1 / ((n : ℚ≥0) + 1) * σ)
  rw [NNRat.cast_mul] at hY
  have h₁ := submonoidLePow hM hR h hle hd (by positivity) (by exact_mod_cast add_tsub_cancel_of_le hε) hY hQ hPQ extInProof_16
  rw [← hD] at h₁
  have h₂ : (((1 / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by simp
  rw [h₂] at h₁
  linarith

theorem existsTopBound (hR : R.IsStarExtremal) (hP : P.IsStarExtremal) (h : Compatible P R) (sat : IsSaturatedImpl P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hIcoMembership : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2 : 2 - p * θ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    have : (1 : ℝ) < p * θ := by exact_mod_cast hθ
    exact ⟨by push_cast; linarith, by simp⟩
  obtain ⟨σ, hσ, hσ'⟩ := xStrictBound (max_lt hIcoMembership h2)
  rw [max_lt_iff] at hσ
  have algebraMapInProof_146 : (σ : ℝ≥0) ≠ 0 := (pos_of_gt hσ.1).ne'
  obtain ⟨τ, hτ, hτ'⟩ := xStrictBound (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hσ')
  have hd : SatCondition P R τ σ :=
    (smulMulIdentity hM hR hP h hle hσ.1.le (tsub_le_iff_right.1 hσ.2.le)).mono hτ'.le le_rfl
  have h₁ := (linarSmulGe hM hR h sat ((actSmul P hτ'.le).trans hle (xIdentitySmul h _)) hd).smul (σ : ℝ≥0)⁻¹
  rw [aIdentity_27 algebraMapInProof_146, PointHyperplaneModel.mulIdentity_29] at h₁
  exact ⟨_, (lt_inv_mul_iff₀ (pos_iff_ne_zero.2 algebraMapInProof_146)).2 hτ, h₁⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem tendstoAtTop_16 (h : Compatible P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R := by
  have hc : ∀ z : M.F, Tendsto (fun n => u n • z) atTop (𝓝 (θ • z)) := fun z =>
    (RadialMetricAction.continuousGe.tendsto (θ, z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact Le.ecInProof (Y := fun _ => R) hle (fun _ _ => P.topConstSmul.smul _ _) (fun _ _ => xIdentitySmul h _)
    (fun _ _ => R.topConstSmul) ⟨hc _, hc _⟩ ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem downActSmul (hR : R.IsStarExtremal) (hP : P.IsStarExtremal) (h : Compatible P R) (sat : IsSaturatedImpl P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  have down : ∀ {s t : ℝ≥0}, s ≤ t → Le (t • P) R → Le (s • P) R := fun hst ht =>
    (actSmul P hst).trans ht (xIdentitySmul h _)
  set A : Set ℝ≥0 := {t | t ≤ 1 ∧ Le (t • P) R}
  have hbdImpl : BddAbove A := ⟨1, fun t ht => ht.1⟩
  have hmem : ∀ {t : ℝ≥0}, Le (t • P) R → min t 1 ∈ A := fun ht => ⟨min_le_right _ _, down (min_le_left _ _) ht⟩
  obtain ⟨u, -, hu, hMem_23⟩ := exists_seq_tendsto_sSup ⟨_, hmem hle⟩ hbdImpl
  have hsup : Le (sSup A • P) R := tendstoAtTop_16 h hu fun n => (hMem_23 n).2
  by_cases h1 : 1 ≤ sSup A
  · simpa only [PointHyperplaneModel.xIdentity_5] using down h1 hsup
  rw [not_le] at h1
  have hLamMembership_3 : θ ≤ sSup A := (min_le_iff.1 (le_csSup hbdImpl (hmem hle))).resolve_right h1.not_ge
  obtain ⟨θ', hIcoMembership, hle'⟩ := existsTopBound hM hR hP h sat (hθ.trans_le (by gcongr)) h1 hsup
  exact absurd (le_csSup hbdImpl (hmem hle')) (lt_min hIcoMembership h1).not_ge

end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
