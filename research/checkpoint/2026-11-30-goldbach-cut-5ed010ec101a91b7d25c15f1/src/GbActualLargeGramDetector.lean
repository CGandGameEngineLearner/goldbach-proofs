import GbActualLargeGcdRegroup
import SexticDirectDetectorActual

namespace GoldbachActualLargeGramDetector

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CompletedGauss (columnWeight)
open OAI.CanonicalQuadraticSieve (Admissible Supported fixedBadPrimes supported_mul_iff)
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open GoldbachSexticDirectDetector GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly
open GoldbachActualLargeGcdRegroup
open scoped Classical BigOperators

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def actualDivisorPairs (cols groups : Finset Id) : Finset (Id × Id) :=
  (groups.sigma (fun G => divisorPool (residualCols cols G))).map
    (Equiv.sigmaEquivProd Id Id).toEmbedding

theorem mem_actualDivisorPairs {cols groups : Finset Id} {p : Id × Id} :
    p ∈ actualDivisorPairs cols groups ↔ p.1 ∈ groups ∧ p.2 ∈ divisorPool (residualCols cols p.1) := by
  rcases p with ⟨G,Q⟩
  constructor
  · intro hp
    obtain ⟨⟨G',Q'⟩, hp', heq⟩ := Finset.mem_map.mp hp
    change (G',Q') = (G,Q) at heq
    cases heq
    exact Finset.mem_sigma.mp hp'
  · intro hp
    exact Finset.mem_map.mpr ⟨⟨G,Q⟩, Finset.mem_sigma.mpr hp, rfl⟩

theorem sum_actualDivisorPairs (cols groups : Finset Id) (u : Id × Id → ℝ) :
    (∑ G ∈ groups, ∑ Q ∈ divisorPool (residualCols cols G), u (G,Q)) =
      ∑ p ∈ actualDivisorPairs cols groups, u p := by
  rw [actualDivisorPairs, Finset.sum_map, Finset.sum_sigma]
  rfl

theorem product_in_source_of_actualDivisorPair {cols groups : Finset Id}
    (hgroups : groups ⊆ gcdIndices cols) (hcols : ∀ I ∈ cols, Supported I)
    {p : Id × Id} (hp : p ∈ actualDivisorPairs cols groups) :
    (p.1 * p.2 : Id) ≠ 0 ∧ ∃ B : Id, p.1 * p.2 * B ∈ cols := by
  obtain ⟨hG, hQ⟩ := mem_actualDivisorPairs.mp hp
  have hG0 := (gcdIndices_supported cols hcols _ (hgroups hG)).1
  obtain ⟨A, hA, hQ'd⟩ := Finset.mem_biUnion.mp hQ
  have hGA := (mem_residualCols cols p.1 A hG0).mp hA
  have hA0 := ((supported_mul_iff _ _).mp (hcols _ hGA)).2.1
  obtain ⟨B, hB⟩ := (mem_idealDivisors hA0).mp hQ'd
  have hpB : p.1 * p.2 * B ∈ cols := by rwa [mul_assoc, ← hB]
  have h := (hcols _ hpB).1
  exact ⟨ne_zero_of_dvd_ne_zero h (dvd_mul_right _ _), B, hpB⟩

theorem product_norm_cap_of_actualDivisorPair {cols groups : Finset Id}
    (hgroups : groups ⊆ gcdIndices cols) (hcols : ∀ I ∈ cols, Supported I)
    (L : ℝ) (hcap : ∀ I ∈ cols, N[I] ≤ L)
    {p : Id × Id} (hp : p ∈ actualDivisorPairs cols groups) :
    (p.1 * p.2 : Id) ≠ 0 ∧ N[p.1] ≤ N[p.1 * p.2] ∧ N[p.1 * p.2] ≤ L := by
  obtain ⟨hH0, B, hB⟩ := product_in_source_of_actualDivisorPair hgroups hcols hp
  refine ⟨hH0, ?_, ?_⟩
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (fun hz => hH0 (Ideal.absNorm_eq_zero_iff.mp hz)))
      (Ideal.absNorm_dvd_absNorm_of_le Ideal.mul_le_left)
  · exact (Nat.cast_le.mpr (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (fun hz => (hcols _ hB).1 (Ideal.absNorm_eq_zero_iff.mp hz)))
      (Ideal.absNorm_dvd_absNorm_of_le Ideal.mul_le_left))).trans (hcap _ hB)

/-- Direct detector on an actual residual row. The original coefficient
remains at H*B and the cap decreases to bX/N(H). -/
theorem residual_detector_bound {C : ℝ} (hC : 0 ≤ C)
    {ε : ℝ} (hOp : HasDetectorLatticeBound (directDetectorEnvelope ε) C)
    (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (Ψ : O →* ℂ)
    (hΨ : ∀ z, ‖Ψ z‖ ≤ 1) (m f : O) (W : ℝ → ℂ) (b X K M Cw : ℝ)
    (hBX : 1 ≤ b * X) (hK : 1 ≤ K) (hCw : 0 ≤ Cw) (hWM : ∀ t, ‖W t‖ ≤ M)
    (w : O → ℝ) (hw : ∀ z ∈ disk K, w z ≤ Cw)
    (H : Id) (hH0 : H ≠ 0) (hHcap : N[H] ≤ b * X) :
    let cols := outsideColumns S D b X
    let coef := outsideCoefficient S Ψ m f W X
    ∑ z ∈ disk K, w z * ‖∑ B ∈ residualCols cols H, coef (H * B) * idealRowHom z B‖ ^ 2 ≤
      Cw * (128 * C) * (b * X / N[H]) * M ^ 2 * directDetectorEnvelope ε K (b * X / N[H]) := by
  let cols := outsideColumns S D b X
  let coef := outsideCoefficient S Ψ m f W X
  let T := residualCols cols H
  let L := b * X / N[H]
  have hHpos : 0 < N[H] := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hH0 (Ideal.absNorm_eq_zero_iff.mp h))
  have hL : 1 ≤ L := (one_le_div hHpos).mpr hHcap
  have hAd (I : Id) (hI : I ∈ cols) : Admissible I :=
    OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
  have hsupp (B : Id) (hB : B ∈ T) : Supported B ∧ Squarefree B := by
    have h := hAd _ ((mem_residualCols cols H B hH0).mp hB)
    exact ⟨((supported_mul_iff H B).mp ⟨h.1,h.2.2⟩).2,h.2.1.of_mul_right⟩
  have hCap (B : Id) (hB : B ∈ T) : N[B] ≤ L :=
    residualCols_norm_le cols (b*X) H B hH0 hB (fun I hI => by
      simpa only [outsideColumnCap, max_eq_right hBX] using (Finset.mem_filter.mp hI).2)
  have hCoef (B : Id) (hB : B ∈ T) : ‖coef (H * B)‖ ≤ M := by
    have h := hAd _ ((mem_residualCols cols H B hH0).mp hB)
    unfold coef outsideCoefficient columnWeight
    rw [norm_mul, norm_mul, norm_squarefreeGaussCoefficient_of_admissible h, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rowTwist_norm Ψ hΨ _ _ _ _)).trans (hWM _)
  have hCount := OAI.DescentFiberCost.finite_ideal_count_real T L hL
    (fun B hB => (hsupp B hB).1.1) hCap
  have hMass : (∑ B ∈ T, ‖coef (H * B)‖ ^ 2) ≤ 128 * L * M ^ 2 := by
    calc
      _ ≤ ∑ _B ∈ T, M ^ 2 := Finset.sum_le_sum
        (fun B hB => pow_le_pow_left₀ (norm_nonneg _) (hCoef B hB) 2)
      _ = (T.card : ℝ) * M ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCount (sq_nonneg _)
  have hEnv := directDetectorEnvelope_nonneg (ε := ε) (zero_le_one.trans hK) (zero_le_one.trans hL)
  have hEst := hOp K L hK hL T hsupp hCap (fun B => coef (H * B))
  change (∑ z ∈ disk K, w z * ‖∑ B ∈ T, coef (H * B) * idealRowHom z B‖ ^ 2) ≤ _
  calc
    _ ≤ Cw * ∑ z ∈ disk K, ‖∑ B ∈ T, idealRowHom z B * coef (H * B)‖ ^ 2 := by
      rw [Finset.mul_sum]
      simp_rw [mul_comm (coef _)]
      exact Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_right (hw z hz) (sq_nonneg _))
    _ ≤ Cw * (C * directDetectorEnvelope ε K L * (128 * L * M ^ 2)) :=
      mul_le_mul_of_nonneg_left (hEst.trans
        (mul_le_mul_of_nonneg_left hMass (mul_nonneg hC hEnv))) hCw
    _ = _ := by ring

/-- The actual large-common-ideal component, at the original normalization.
The unit-pair correction contributes only the diagonal-sized term. -/
theorem normalized_actual_gcd_tail_detector {C : ℝ} (hC : 0 ≤ C)
    {ε : ℝ} (hOp : HasDetectorLatticeBound (directDetectorEnvelope ε) C)
    (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (Ψ : O →* ℂ)
    (hΨ : ∀ z, ‖Ψ z‖ ≤ 1) (m f : O) (W : ℝ → ℂ) (b X K M Cw : ℝ)
    (hX : 0 < X) (hBX : 1 ≤ b * X) (hK : 1 ≤ K) (hCw : 0 ≤ Cw)
    (hM : 0 ≤ M) (hWM : ∀ t, ‖W t‖ ≤ M)
    (w : O → ℝ) (hw : ∀ z ∈ disk K, 0 ≤ w z ∧ w z ≤ Cw)
    (groups : Finset Id) (hgroups : groups ⊆ gcdIndices (outsideColumns S D b X)) :
    let cols := outsideColumns S D b X
    let coef := outsideCoefficient S Ψ m f W X
    (∑ G ∈ groups, ‖∑ p ∈ residualPairs cols G,
      pairContribution (disk K) w coef (G * p.1, G * p.2)‖) / X ≤
      Cw * b * M ^ 2 * (128 * C * ∑ p ∈ actualDivisorPairs cols groups,
        N[p.1 * p.2]⁻¹ * directDetectorEnvelope ε K (b * X / N[p.1 * p.2])) +
      16384 * Cw * b * K * M ^ 2 := by
  let cols := outsideColumns S D b X
  let coef := outsideCoefficient S Ψ m f W X
  let rows := disk K
  let u (p : Id × Id) := N[p.1 * p.2]⁻¹ *
    directDetectorEnvelope ε K (b * X / N[p.1 * p.2])
  let s := ∑ p ∈ actualDivisorPairs cols groups, u p
  let a : ℝ := Cw * b * M ^ 2 * (128 * C)
  let e : ℝ := 16384 * Cw * b * K * M ^ 2
  have hcols (I : Id) (hI : I ∈ cols) : Supported I := by
    have h := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
    exact ⟨h.1, h.2.2⟩
  have hcap (I : Id) (hI : I ∈ cols) : N[I] ≤ b * X := by
    simpa only [outsideColumnCap, max_eq_right hBX] using (Finset.mem_filter.mp hI).2
  have hr (G : Id) (hG : G ∈ groups) (Q : Id) (hQ : Q ∈ divisorPool (residualCols cols G)) :
      (∑ z ∈ rows, w z * ‖∑ B ∈ residualCols cols (G * Q), coef ((G * Q) * B) * idealRowHom z B‖ ^ 2) ≤
        X * a * u (G,Q) := by
    have hP := product_norm_cap_of_actualDivisorPair hgroups hcols (b*X) hcap
      ((mem_actualDivisorPairs (p := (G,Q))).mpr ⟨hG,hQ⟩)
    refine (residual_detector_bound hC hOp S D hbad Ψ hΨ m f W b X K M Cw hBX hK hCw hWM
      w (fun z hz => (hw z hz).2) (G * Q) hP.1 hP.2.2).trans_eq ?_
    simp only [a, u, div_eq_mul_inv]
    ring
  have hCard : ((rows.card : ℕ) : ℝ) ≤ 128 * K :=
    OAI.SixthPowerAverage.averagingRows_card K hK
  have hRowMass : (∑ z ∈ rows, w z) ≤ 128 * K * Cw := by
    calc
      _ ≤ ∑ _z ∈ rows, Cw := Finset.sum_le_sum (fun z hz => (hw z hz).2)
      _ = (rows.card : ℝ) * Cw := by simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard hCw
  have hUnit : (∑ G ∈ groups, ∑ z ∈ rows, w z * (if G ∈ cols then ‖coef G‖ ^ 2 else 0)) ≤ X * e := by
    have hCoeffMass : (∑ G ∈ groups, if G ∈ cols then ‖coef G‖ ^ 2 else 0) ≤ 128 * (b * X) * M ^ 2 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun G hG => (Finset.mem_filter.mp hG).2) (fun _ _ _ => sq_nonneg _)).trans
        (by simpa only [outsideColumnCap, max_eq_right hBX] using
          outsideCoefficient_mass_le S D hbad Ψ hΨ m f W b X M hM hWM)
    calc
      _ = (∑ z ∈ rows, w z) * ∑ G ∈ groups, if G ∈ cols then ‖coef G‖ ^ 2 else 0 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (128 * K * Cw) * (128 * (b * X) * M ^ 2) := mul_le_mul hRowMass hCoeffMass
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
      _ = _ := by unfold e; ring
  have hAssoc : Cw * b * M ^ 2 * (128 * C * s) + e = a * s + e := by unfold a; ring
  change (∑ G ∈ groups, ‖∑ p ∈ residualPairs cols G,
    pairContribution rows w coef (G * p.1, G * p.2)‖) / X ≤ Cw * b * M ^ 2 * (128 * C * s) + e
  rw [hAssoc]
  apply (div_le_iff₀ hX).mpr
  calc
    _ ≤ ∑ G ∈ groups, ((∑ Q ∈ divisorPool (residualCols cols G),
        ∑ z ∈ rows, w z * ‖∑ B ∈ residualCols cols (G * Q), coef ((G * Q) * B) * idealRowHom z B‖ ^ 2) +
          (∑ z ∈ rows, w z * (if G ∈ cols then ‖coef G‖ ^ 2 else 0))) := by
      apply Finset.sum_le_sum
      intro G hG
      exact residual_group_kernel_norm_le cols coef rows w G
        (gcdIndices_supported cols hcols G (hgroups hG)).1 hcols (fun z hz => (hw z hz).1)
    _ ≤ (∑ G ∈ groups, ∑ Q ∈ divisorPool (residualCols cols G), X * a * u (G,Q)) + X * e := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (Finset.sum_le_sum fun G hG => Finset.sum_le_sum fun Q hQ => hr G hG Q hQ) hUnit
    _ = X * a * s + X * e := by
      simp only [← Finset.mul_sum, sum_actualDivisorPairs, s]
    _ = _ := by ring

theorem actual_gcd_tail_detector_exists (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ HasDetectorLatticeBound (directDetectorEnvelope ε) C :=
  sharpened_detector_of_uniform GoldbachSexticActualBootstrap.actual_uniform_transposed_endpoint ε hε

end

end GoldbachActualLargeGramDetector

#print axioms GoldbachActualLargeGramDetector.residual_detector_bound
#print axioms GoldbachActualLargeGramDetector.normalized_actual_gcd_tail_detector
