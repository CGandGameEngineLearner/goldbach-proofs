module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
open IsCompleteCAT0

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem latticeIffDen : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem boxMidIdentityEq (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, midIdentity_2]

theorem matrixBound (z x y : X) : conePairing z x + conePairing z y ≤ conePairing z (x ⊞₂ y) := by
  have h := matrixInProof_147 z x y _ latticeIffDen
  rw [box, matrixIdentity_2, mid, NNReal.coe_ofNat]
  linarith

theorem powEqMatrix (x y : X) : radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 + 2 * conePairing x y := by
  rw [box, valuationIdentity_3, mul_pow, mid, powEqMatrix_5 x y latticeIffDen, NNReal.coe_ofNat]; ring

theorem distBound (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := dist_geodesicPoint_le x y x' y' latticeIffDen
  rw [box, box, dist_smul_eq_mul, mid, mid, NNReal.coe_ofNat]
  linarith

theorem matrixIdentity_31 (x y : X) : conePairing x (x ⊞₂ y) = radius x ^ 2 + conePairing x y := by
  have h := integrableOnEqIoi x (geodesicPoint x y (1 / 2))
  rw [distIdentity_13 x y latticeIffDen, mul_pow, integrableOnEqIoi x y, powEqMatrix_5 x y latticeIffDen] at h
  rw [box, matrixIdentity_2, mid, NNReal.coe_ofNat]
  linarith

theorem distIdentity_4 (x y : X) : dist x (x ⊞₂ y) = radius y := by
  rw [← pow_left_inj₀ dist_nonneg (valueNonneg y) two_ne_zero, integrableOnEqIoi, matrixIdentity_31, powEqMatrix]; ring

theorem matrixLeDist_3 (x x' y y' : X) : conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := by
  have h := distBound_4 x x' y y'
  simp only [integrableOnEqIoi] at h
  linarith

theorem continuousGt : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (distBound _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem wIdentity {w x y : X} (h : radius w ≤ radius (x ⊞₂ y)) (h' : radius (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (valueNonneg w) h 2
  have h₂ := matrixBound w x y
  exact xEqY (by linarith)

theorem wIdentity_19 {w x y : X} (h : radius w ^ 2 ≤ radius (x ⊞₂ y) ^ 2) (h' : radius (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) :
    w = x ⊞₂ y := wIdentity (le_of_sq_le_sq h (valueNonneg _)) h'

theorem boxIdentity (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← isometrySmulClosureEq a x y latticeIffDen, ← mul_smul, ← mul_smul, mul_comm]

theorem addIdentity_5 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, pIdentityLeOfEqEq x (c := (a + b) / 2) latticeIffDen (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem boxEqTop (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using addIdentity_5 1 0 x

theorem toNNRealIdentity_2 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    geodesicPoint x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : radius ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * radius x ^ 2 + t ^ 2 * radius y ^ 2 + 2 * t * (1 - t) * conePairing x y := by
    rw [powEqMatrix, valuationIdentity_3, valuationIdentity_3, matrixIdentity_9, h₁, h₂]; ring
  refine wIdentity_19 (by rw [hn, powEqMatrix_5 x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (matrixInProof_147 x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (matrixInProof_147 y x y t ht) ht.1
  rw [matrixEqPow] at hx hy
  rw [matrixIdentity y x] at hy
  rw [hn, matrixIdentity_2, matrixIdentity_2, h₁, h₂, matrixIdentity (geodesicPoint x y t) x, matrixIdentity (geodesicPoint x y t) y]
  linarith

theorem matrixIdentity_306 (V x : X) (s : ℝ≥0) : conePairing V (x ⊞₂ s • V) = conePairing V x + s * radius V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', boxEqTop]
  have h := matrixIdentity_31 (s • V) x
  rw [boxMidIdentityEq, matrixIdentity_4, matrixIdentity_4, valuationIdentity_3] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

theorem addIdentity_100 (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : radius (x ⊞₂ (s + r) • V) ^ 2 = radius x ^ 2 + (s + r) ^ 2 * radius V ^ 2 + 2 * (s + r) * conePairing V x := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity x, NNReal.coe_add]; ring
  refine wIdentity_19 (le_of_eq ?_) ?_
  · rw [hn, powEqMatrix, powEqMatrix, valuationIdentity_3, valuationIdentity_3, matrixIdentity_2, matrixIdentity_2, matrixIdentity _ V, matrixIdentity _ V,
      matrixIdentity_306]
    ring
  · have hx := matrixBound x (x ⊞₂ s • V) (r • V)
    rw [matrixIdentity_31, matrixIdentity_2, matrixIdentity_2, matrixIdentity x V] at hx
    rw [hn, matrixIdentity_2, matrixIdentity (_ ⊞₂ _) x, matrixIdentity (_ ⊞₂ _) V, matrixIdentity_306, matrixIdentity_306, NNReal.coe_add]
    linarith

theorem antitoneGeDist (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [addIdentity_100, dist_self, add_zero] using distBound (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem rangeLeMatrix (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, conePairing z (x i) ≤ conePairing z (succBoxMem x n) := by
  induction n with
  | zero => simp [succBoxMem, matrixEqZero]
  | succ n ih =>
    rw [Finset.sum_range_succ, succBoxMem]
    exact (add_le_add_left ih _).trans (matrixBound _ _ _)

theorem addIdentity_52 (x : ℕ → X) (n : ℕ) : distLimUnder x n = ((n : ℝ≥0) + 1)⁻¹ • succBoxMem x (n + 1) := by
  induction n with
  | zero => simp [distLimUnder, succBoxMem, boxMidIdentityEq (0 : X), boxEqTop]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [distLimUnder, toNNRealIdentity_2 _ _ ht, ih, ← mul_smul, h₁, h₂, ← boxIdentity, succBoxMem.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

theorem boxMatrixIdentityEq (h : SmulBoxMatrixInfixlData K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : radius (x ⊞₂ y ⊞₂ z) ^ 2 = radius (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [powEqMatrix, powEqMatrix, powEqMatrix, powEqMatrix, matrixIdentity _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      matrixIdentity z x, matrixIdentity z y]
    ring
  refine wIdentity_19 hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, matrixEqPow]

end Flat

end ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
