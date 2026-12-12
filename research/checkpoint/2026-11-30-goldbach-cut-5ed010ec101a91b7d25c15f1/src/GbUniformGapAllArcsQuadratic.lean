import GbFrozenActualOaiMomentEndpoint

namespace GoldbachUniformGapAllArcsQuadratic

open Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin PacketCorrectionPartition DeepThreeQuarters
open GoldbachInteriorAudit GoldbachInteriorAudit.FrozenArcs
open scoped Classical Interval Topology

def allPrimitiveNearNonvanishing (n : ℕ) : Prop :=
  ∀ (r : ℕ) [NeZero r], r ≤ PacketCanonicalDiscrepancy.cutoff n →
    ∀ (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ z : ℂ, near n (PacketCanonicalDiscrepancy.cutoff n) r z → regularizedL χ z ≠ 0

private theorem near_arcPart_zero {n q : ℕ} (hq₀ : 0 < q) (hq : q ≤ PacketCanonicalDiscrepancy.cutoff n)
    (hFree : allPrimitiveNearNonvanishing n) (a : ℕ) (β : ℝ) :
    arcPart n q a (near n (PacketCanonicalDiscrepancy.cutoff n)) β = 0 := by
  let _ : NeZero q := ⟨hq₀.ne'⟩
  rw [arcPart, dite_eq_right hq₀.ne', correctionOn_eq_primitive_profiles,
    PacketNearModeExpansion.sum_prefixBlocks_toFinset]
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro χ _
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hCap := (Nat.le_of_dvd hq₀ χ.conductor_dvd_level).trans hq
  have hPrim := χ.primitiveCharacter_isPrimitive
  have hEmpty : blockZerosOn χ.primitiveCharacter p (near n (PacketCanonicalDiscrepancy.cutoff n)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_, _, hZero, hNear⟩ :=
      (mem_blockZerosOn χ.primitiveCharacter p (near n (PacketCanonicalDiscrepancy.cutoff n)) z).mp hz
    rw [(DirichletCharacter.isPrimitive_def χ.primitiveCharacter).mp hPrim] at hNear
    exact hFree χ.conductor hCap χ.primitiveCharacter hPrim z hNear hZero
  simp only [primitiveBlockTermOn, blockTermOn, hEmpty, sum_empty, mul_zero]

private theorem realGap_tendsto_zero :
    Tendsto realGap atTop (𝓝 (0 : ℝ)) := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLog).const_mul (3000 : ℝ)
  simp only [mul_zero] at h
  convert h using 1
  ext n
  simp only [Function.comp_def, id_eq, realGap, mul_div_assoc]

theorem eventually_allPrimitiveNearNonvanishing_of_uniformGap
    (hGap : uniformPrimitiveNonprincipalGap) :
    ∀ᶠ n : ℕ in atTop, allPrimitiveNearNonvanishing n := by
  classical
  obtain ⟨δ, hδ, hFree⟩ := hGap
  filter_upwards [(tendsto_order.1 realGap_tendsto_zero).2 _ hδ,
    PacketSmallOddPrincipalQuadratic.eventually_principal_or_quadratic_no_near_zero 0]
    with n hSmall hPrincipal
  intro r _ hr χ hPrim z hz
  by_cases hχ : χ = 1
  · have hr₁ : r = 1 := by
      have hLevel := (DirichletCharacter.isPrimitive_def χ).mp hPrim
      rw [hχ, DirichletCharacter.conductor_one] at hLevel
      exact hLevel.symm
    have hOdd : PacketPrincipal.poleOddPart r ≤ PacketPrincipal.poleLog n ^ (0 : ℕ) := by
      rw [hr₁, pow_zero]
      norm_num [PacketPrincipal.poleOddPart]
    exact hPrincipal r hr hOdd χ hPrim (Or.inl hχ) z hz
  · by_cases hRe : z.re ≤ 1
    · have hNear : 1 - δ < z.re := by linarith only [hz.2, hSmall]
      simpa only [regularizedL, hχ, ite_false] using hFree r χ hPrim hχ z hNear hRe
    · exact regularizedL_ne_zero_right χ (lt_of_not_ge hRe)

theorem nearModel_eq_fullPole {n q : ℕ} (hFree : allPrimitiveNearNonvanishing n)
    (hq : q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n)) (a : ℕ) (t : ℝ) :
    nearModel n q a t = PacketNarrowContour.fullPole n q (t - (a : ℝ) / q) := by
  dsimp only [nearModel]
  rw [near_arcPart_zero (zero_lt_one.trans_le (mem_Icc.mp hq).1) (mem_Icc.mp hq).2 hFree, sub_zero]

noncomputable def poleSquare (n : ℕ) (q a : ℕ) (t : ℝ) : ℂ :=
  (weightedSum n primeWeight t - PacketNarrowContour.fullPole n q (t - (a : ℝ) / q)) ^ 2 *
    W7.phase (-(n : ℝ) * t)

set_option maxHeartbeats 1200000 in
theorem norm_poleSquare_integral_le_corrected {n : ℕ}
    (hFree : allPrimitiveNearNonvanishing n)
    (mask : ℕ → ℕ → Set ℝ) (hmask : ∀ q a, MeasurableSet (mask q a)) :
    ‖∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (mask q a).indicator (poleSquare n q a) t‖ ≤ correctedWaveEnergy n mask := by
  let Q := Icc 1 (PacketCanonicalDiscrepancy.cutoff n)
  let A (q : ℕ) := (range (q + 1)).filter (fun a => a.Coprime q)
  let S := weightedSum n primeWeight
  let B (q a : ℕ) (t : ℝ) := S t - PacketNarrowContour.fullPole n q (t - (a : ℝ) / q)
  let F (t : ℝ) := ∑ q ∈ Q, ∑ a ∈ A q, (mask q a).indicator (poleSquare n q a) t
  let G (t : ℝ) := ∑ q ∈ Q, ∑ a ∈ A q, (mask q a).indicator (fun t => ‖B q a t‖ ^ 2) t
  have hW (w : ℕ → ℝ) : Continuous (weightedSum n w) := by
    unfold weightedSum
    exact continuous_finsetSum _ (fun _ _ => by fun_prop)
  have hB (q a : ℕ) : Continuous (B q a) := by
    unfold B S PacketNarrowContour.fullPole
    exact (hW _).sub (((hW _).const_mul _).comp (by fun_prop))
  have hPhase : Continuous (fun t : ℝ => W7.phase (-(n : ℝ) * t)) := by
    unfold W7.phase
    fun_prop
  have hArc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ℕ → ℕ → ℝ → E) (hf : ∀ q a, Continuous (f q a)) :
      IntervalIntegrable (fun t => ∑ q ∈ Q, ∑ a ∈ A q, (mask q a).indicator (f q a) t)
        volume (0 : ℝ) 1 := by
    simp_rw [← sum_fn]
    refine IntervalIntegrable.sum _ (fun q _ => IntervalIntegrable.sum _ (fun a _ => ?_))
    have h := (hf q a).intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨h.1.indicator (hmask q a), h.2.indicator (hmask q a)⟩
  have hF : IntervalIntegrable F volume 0 1 :=
    hArc (E := ℂ) (poleSquare n) (fun q a => ((hB q a).pow 2).mul hPhase)
  have hG : IntervalIntegrable G volume 0 1 :=
    hArc (E := ℝ) (fun q a t => ‖B q a t‖ ^ 2) (fun q a => (hB q a).norm.pow 2)
  have hPoint (t : ℝ) : ‖F t‖ ≤ G t := by
    calc
      _ ≤ ∑ q ∈ Q, ∑ a ∈ A q, ‖(mask q a).indicator (poleSquare n q a) t‖ :=
        (norm_sum_le _ _).trans (sum_le_sum (fun q _ => norm_sum_le _ _))
      _ = _ := by
        apply sum_congr rfl
        intro q _
        apply sum_congr rfl
        intro a _
        by_cases h : t ∈ mask q a
        · simp only [Set.indicator_of_mem h, poleSquare, B, S, norm_mul, norm_pow, W7.phase,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        · simp only [Set.indicator_of_notMem h, norm_zero]
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖F t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, G t :=
      intervalIntegral.integral_mono_on zero_le_one hF.norm hG (fun t _ => hPoint t)
    _ = _ := by
      unfold correctedWaveEnergy
      apply congrArg (fun f : ℝ → ℝ => ∫ t in (0 : ℝ)..1, f t)
      funext t
      dsimp only [G]
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro a _
      have h := funext (nearModel_eq_fullPole hFree hq a)
      unfold B S
      rw [h]

theorem eventually_poleSquare_integral_le {e : ℝ} (he : 0 < e)
    (hGap : uniformPrimitiveNonprincipalGap)
    (mask : ℕ → ℕ → ℕ → Set ℝ) (hmask : ∀ n q a, MeasurableSet (mask n q a))
    (hRadius : ∀ n q, q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n) → ∀ a t, t ∈ mask n q a →
      |t - (a : ℝ) / q| ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) / ((q : ℝ) * n)) :
    ∀ᶠ n : ℕ in atTop, ‖∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (mask n q a).indicator (poleSquare n q a) t‖ ≤ e * (n : ℝ) := by
  filter_upwards [eventually_allPrimitiveNearNonvanishing_of_uniformGap hGap,
    corrected_wave_eventually_small mask hmask hRadius e he] with n hFree hCorrected
  refine (norm_poleSquare_integral_le_corrected hFree _ (hmask n)).trans (hCorrected.trans ?_)
  exact div_le_self (by positivity) (one_le_pow₀ (by linarith [Real.log_natCast_nonneg n]))

#print axioms eventually_allPrimitiveNearNonvanishing_of_uniformGap
#print axioms nearModel_eq_fullPole
#print axioms norm_poleSquare_integral_le_corrected
#print axioms eventually_poleSquare_integral_le

end GoldbachUniformGapAllArcsQuadratic
