module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.DifferentiableAtGt

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace SubNonnegConvexOnTheory
variable {P : Type}

theorem distEqPow_7 (p q : EuclideanPlane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem distIdentity_144 (p q z : EuclideanPlane) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [distEqPow_7, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem distEqSub_3 (s t : ℝ) : dist (!₂[s, 0] : EuclideanPlane) !₂[t, 0] = |s - t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [distEqPow_7]

theorem distIdentity_105 (p q : EuclideanPlane) {r : ℝ} (hr : 0 ≤ r) : dist p ((1 - r) • p + r • q) = r * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, distIdentity_144, dist_self, dist_comm q p]
  ring

theorem distIdentity_104 (p q : EuclideanPlane) {r : ℝ} (hr : r ≤ 1) : dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [distIdentity_144, dist_self]
  ring

def DistCondition_5 (F : TensorValuation P) (γ : ℝ → P) (x : P) (X : EuclideanPlane) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem distCondition (F : TensorValuation P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : EuclideanPlane}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ) (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    DistCondition_5 F γ x X := fun t => by
  refine (pow_left_inj₀ (F.valueNonneg_14 ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have hfarImpl : |t - (2 * s - t)| = 2 * |t - s| := by
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, abs_mul, abs_two]
  have hcnImpl := F.distBound_5 (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, hfarImpl]; ring)
    (by rw [hγ, hγ, hfarImpl, show s - (2 * s - t) = t - s by ring]; ring) x
  have ihInProof_2 := hle (2 * s - t)
  rw [F.orCommEq (γ s), F.orCommEq (γ t), F.orCommEq (γ _) x, hs, hγ, sq_abs] at hcnImpl
  simp only [distEqPow_7, Matrix.cons_val_zero, Matrix.cons_val_one] at hcnImpl ihInProof_2 ⊢
  linarith

variable (G : IccMaxData P) {γ : ℝ → P}

theorem DistCondition_5.aMemIntermediateField (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hq : DistCondition_5 G.toTensorValuation γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    DistCondition_5 G.toTensorValuation γ (G.aMemIntermediateField (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine distCondition _ hγ (fun t => ?_) s ?_
  · have := powBoundInProof_171 G (γ s) q hl (γ t)
    rwa [hγ, hq, G.orCommEq (γ s) q, hq, ← distEqSub_3, dist_comm Q !₂[s, 0], ← distIdentity_144] at this
  · rw [G.orCommEq, mulIdentity_108 G _ _ hl, G.orCommEq, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      distIdentity_105 _ _ hl.1]

theorem DistCondition_5.distIdentity_146 {F : TensorValuation P} {x y : P} {X Y : EuclideanPlane} (hx : DistCondition_5 F γ x X) (hy : DistCondition_5 F γ y Y) (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz : F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [addBoundEq F hz, F.orCommEq, hy, ← hX, dist_comm]

theorem DistCondition_5.filterLeDist (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : EuclideanPlane} (hx : DistCondition_5 G.toTensorValuation γ x X)
    (hy : DistCondition_5 G.toTensorValuation γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.distIdentity_146 hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.orCommEq]; exact (hy.distIdentity_146 hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hPowIdentity_9 : (1 - σ) • X + σ • !₂[u, 0] = (1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : EuclideanPlane) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1 : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2 : 1 - σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := powBoundInProof_171 G x (γ u) hσ1 (G.aMemIntermediateField y (γ 0) (1 - σ))
  have c1 := mul_le_mul_of_nonneg_left (powBoundInProof_171 G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (powBoundInProof_171 G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.orCommEq x (G.aMemIntermediateField ..), G.orCommEq (γ u), hx] at c0
  rw [G.orCommEq (γ 0), hx, hy, G.orCommEq y x] at c1
  rw [hy, hy, hγ, ← distEqSub_3] at c2
  have e0 := distIdentity_144 X !₂[u, 0] ((1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : EuclideanPlane)) σ
  rw [hPowIdentity_9, dist_self, dist_comm X, dist_comm !₂[u, 0], distIdentity_144, distIdentity_144, dist_comm Y X, dist_comm _ X] at e0
  have hdefImpl : 0 ≤ (1 - σ) * σ * (G.d x y ^ 2 - dist X Y ^ 2) := by
    have := sq_nonneg (G.d (G.aMemIntermediateField x (γ u) σ) (G.aMemIntermediateField y (γ 0) (1 - σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right hdefImpl (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.valueNonneg_14 ..) two_ne_zero).1 hsq

theorem distIdentity_116 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 ≤ Q 1)
    (hq : DistCondition_5 G.toTensorValuation γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField (γ s) q l) (G.aMemIntermediateField (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) ((1 - m) • !₂[t, 0] + m • Q) := by
  have h1 := hq.aMemIntermediateField G hγ s hl
  have h2 := hq.aMemIntermediateField G hγ t hm
  refine le_antisymm (bBound_3 _ dist_nonneg ?_)
    (h1.filterLeDist G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have hcnImpl := powBoundInProof_171 G (γ s) q hl (G.aMemIntermediateField (γ t) q m)
  rw [G.orCommEq (γ s), h2, G.orCommEq q, mulIdentity_118 G _ _ hm, G.orCommEq (γ t), G.orCommEq (γ s), hq, hq] at hcnImpl
  rw [distIdentity_144, dist_comm Q, distIdentity_104 _ _ hm.2, dist_comm !₂[t, 0], dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact hcnImpl

theorem existsDifferentiableOnExp (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 < Q 1)
    (hq : DistCondition_5 G.toTensorValuation γ q Q) : ∃ f : EuclideanPlane → P,
      (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1}, G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.aMemIntermediateField (γ s) q l := by
  refine ⟨fun w => G.aMemIntermediateField (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_, fun s l hl => ?_⟩
  · have key : ∀ w : EuclideanPlane, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - w 1 / Q 1) • !₂[(w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1), 0] + (w 1 / Q 1) • Q = w := fun w hw => by
      have h1 : w 1 / Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [distIdentity_116 G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) 1 / Q 1 = l := by simp [hQ.ne']
    have h2 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) 0 - l * Q 0 = (1 - l) * s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']

theorem sumLeDist_2 {ι : Type} [Fintype ι] (F : TensorValuation P) (f : EuclideanPlane → P) (H : Set EuclideanPlane) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → EuclideanPlane) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hl1Impl : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤ ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j with hw
  have hconv : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun u hu v hvImpl α β hα hβ hsum => ?_⟩
    have hm := hH hu hvImpl hα hβ hsum
    obtain rfl : α = 1 - β := by linarith
    have hAddBound_15 : β ≤ 1 := by linarith
    have hcnImpl := F.distBound_5 (x := f u) (v := f v) (c := f ((1 - β) • u + β • v)) ⟨hβ, hAddBound_15⟩
      (by rw [hf _ hu _ hm, hf _ hu _ hvImpl, distIdentity_105 _ _ hβ])
      (by rw [hf _ hm _ hvImpl, hf _ hu _ hvImpl, distIdentity_104 _ _ hAddBound_15]) p
    rw [hf _ hu _ hvImpl] at hcnImpl
    simp only [smul_eq_mul, distIdentity_144]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) hl1Impl fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.orCommEq p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj

end SubNonnegConvexOnTheory

end ArithmeticProofFramework
