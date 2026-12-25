module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.FlatHG

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace SubNonnegConvexOnTheory
variable {P : Type}

theorem addBoundEq (F : TensorValuation P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  have h1 := F.addBound_12 x y w
  have h2 := F.addBound_12 y x w
  rw [F.orCommEq y x] at h2
  linarith

theorem convexIccEq (F : TensorValuation P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.orCommEq w x, F.orCommEq w y, addBoundEq F h]

theorem valueEqZero_1254 (F : TensorValuation P) {x y : P} (h : F.d x y ^ 2 ≤ 0) : F.d x y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

theorem bBound_3 (F : TensorValuation P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) : F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.valueNonneg_14 x y) hb two_ne_zero).1 h

theorem addBound_157 (F : TensorValuation P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have hcnImpl := F.distBound_5 hr h₁ h₂ z
  have t1 := F.addBound_12 x v z
  have t2 := F.addBound_12 v x z
  rw [F.orCommEq v x] at t2
  have hsq : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.1 h0)
  refine bBound_3 F (add_nonneg (mul_nonneg h0 (F.valueNonneg_14 ..)) (mul_nonneg hr.1 (F.valueNonneg_14 ..))) ?_
  nlinarith

variable (G : IccMaxData P)

theorem mulIdentity_108 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d p (G.aMemIntermediateField p q r) = r * G.d p q :=
  (G.hIccEqMul p q r hr).1

theorem mulIdentity_118 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d (G.aMemIntermediateField p q r) q = (1 - r) * G.d p q :=
  (G.hIccEqMul p q r hr).2

theorem leftMemIccZeroLeOneEq (p q : P) : G.d (G.aMemIntermediateField p q 0) p = 0 := by
  rw [G.orCommEq, mulIdentity_108 G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem powBoundInProof_171 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.aMemIntermediateField p q r) z ^ 2 ≤ (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.distBound_5 hr (mulIdentity_108 G p q hr) (mulIdentity_118 G p q hr) z

theorem valueEqZero_238 {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.aMemIntermediateField p q r) = 0 := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have hcnImpl := powBoundInProof_171 G p q hr c
  rw [G.orCommEq q c] at hcnImpl
  have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.valueNonneg_14 ..) h₁ 2) h0
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.valueNonneg_14 ..) h₂ 2) hr.1
  rw [G.orCommEq]
  exact valueEqZero_1254 _ (by nlinarith)

theorem mulIdentity_52 (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) (G.aMemIntermediateField p q s) = |r - s| * G.d p q := by
  have hD := G.valueNonneg_14 p q
  refine le_antisymm (bBound_3 _ (mul_nonneg (abs_nonneg _) hD) ?_) ?_
  · have hcnImpl := powBoundInProof_171 G p q hr (G.aMemIntermediateField p q s)
    rw [mulIdentity_108 G p q hs, G.orCommEq q, mulIdentity_118 G p q hs] at hcnImpl
    rw [mul_pow, sq_abs]
    linarith
  · have t1 := G.addBound_12 p (G.aMemIntermediateField p q r) (G.aMemIntermediateField p q s)
    have t2 := G.addBound_12 p (G.aMemIntermediateField p q s) (G.aMemIntermediateField p q r)
    rw [mulIdentity_108 G p q hs, mulIdentity_108 G p q hr] at t1 t2
    rw [G.orCommEq (G.aMemIntermediateField p q s)] at t2
    rw [← abs_of_nonneg hD, ← abs_mul, abs_le]
    constructor <;> linarith

theorem mulBoundInProof_82 (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) (G.aMemIntermediateField p q' r) ≤ r * G.d q q' := by
  have h1 := powBoundInProof_171 G p q hr (G.aMemIntermediateField p q' r)
  have h2 := mul_le_mul_of_nonneg_left (powBoundInProof_171 G p q' hr q) hr.1
  rw [mulIdentity_108 G p q' hr, G.orCommEq q] at h1
  rw [G.orCommEq q' q] at h2
  exact bBound_3 _ (mul_nonneg hr.1 (G.valueNonneg_14 ..)) (by linarith)

theorem mulBoundInProof_208 (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) (G.aMemIntermediateField p' q r) ≤ (1 - r) * G.d p p' := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h1 := powBoundInProof_171 G p q hr (G.aMemIntermediateField p' q r)
  have h2 := mul_le_mul_of_nonneg_left (powBoundInProof_171 G p' q hr p) h0
  rw [G.orCommEq q, mulIdentity_118 G p' q hr, G.orCommEq p] at h1
  rw [G.orCommEq p' p, G.orCommEq q p] at h2
  exact bBound_3 _ (mul_nonneg h0 (G.valueNonneg_14 ..)) (by linarith)

theorem addBound_94 (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) (G.aMemIntermediateField p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  have t := G.addBound_12 (G.aMemIntermediateField p q r) (G.aMemIntermediateField p q' r) (G.aMemIntermediateField p' q' r)
  linarith [mulBoundInProof_82 G p q q' hr, mulBoundInProof_208 G p p' q' hr]

theorem convexOnGt_2 (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.aMemIntermediateField a b s) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hsum => ?_⟩
  have hm : α • s + β • t ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hs ht hα hβ hsum
  obtain rfl : α = 1 - β := by linarith
  simp only [smul_eq_mul] at hm ⊢
  rw [G.orCommEq q, G.orCommEq q, G.orCommEq q]
  refine addBound_157 _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [mulIdentity_52 G a b hs hm, mulIdentity_52 G a b hs ht, show s - ((1 - β) * s + β * t) = β * (s - t) by ring,
      abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [mulIdentity_52 G a b hm ht, mulIdentity_52 G a b hs ht,
      show (1 - β) * s + β * t - t = (1 - β) * (s - t) by ring, abs_mul, abs_of_nonneg hα, mul_assoc]

theorem differentiableAtGt (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.aMemIntermediateField a b s)) r := by
  have hsub : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hlip : LipschitzOnWith ⟨G.d a b, G.valueNonneg_14 a b⟩ (fun s => G.d q (G.aMemIntermediateField a b s)) (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have t1 := G.addBound_12 q (G.aMemIntermediateField a b s) (G.aMemIntermediateField a b t)
    have t2 := G.addBound_12 q (G.aMemIntermediateField a b t) (G.aMemIntermediateField a b s)
    rw [G.orCommEq (G.aMemIntermediateField a b t)] at t2
    rw [mulIdentity_52 G a b (hsub hs) (hsub ht), mul_comm] at t1 t2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    exact ⟨(by linarith : -(G.d a b * |s - t|) ≤ _), (by linarith : _ ≤ G.d a b * |s - t|)⟩
  have hpos : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0 := by simpa using h
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (MeasureTheory.ae_restrict_of_ae hlip.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, (hd hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)⟩

end SubNonnegConvexOnTheory

end ArithmeticProofFramework
