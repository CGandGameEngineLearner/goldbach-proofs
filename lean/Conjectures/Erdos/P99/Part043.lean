import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part039
import Conjectures.Erdos.P99.Part040
import Conjectures.Erdos.P99.Part041

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Sound.Cover
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
namespace Tree_
theorem inside_real {B : Box} (h : B.Inside) : ang B.a₀ < ang B.a₁ ∧ ang B.u₀ < ang B.u₁ ∧ ang B.v₀ < ang B.v₁ ∧
    3 * ang B.a₁ + ang B.u₁ + ang B.v₁ ≤ π / 2 ∧ ang B.a₀ + ang B.u₁ < π / 3 ∧ ang B.a₀ + ang B.v₁ < π / 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k4 := ang_mono h4
  have k5 := ang_lt h5
  have k6 := ang_lt h6
  rw [ang_mul, ang_full] at k4 k5 k6
  rw [ang_add] at k5 k6
  rw [ang_add, ang_add, ang_mul] at k4
  push_cast at k4 k5 k6
  exact ⟨ang_lt h1, ang_lt h2, ang_lt h3, by linarith, by linarith, by linarith⟩
theorem box_claim {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C)
    (hA : LineALemma ws C) {B : Box} (hin : B.Inside) {x y z : ℝ}
    {p₀ p₁ n₀₀ n₀₁ n₁₀ n₁₁ m₀₀₀ m₀₁₀ m₀₀₁ m₀₁₁ m₁₀₀ m₁₁₀ m₁₀₁ m₁₁₁ : ℝ}
    (e : Ends 0 p₀ p₁ (B.lossA C)) (f0 : Ends p₀ n₀₀ n₀₁ (B.lossV C)) (f1 : Ends p₁ n₁₀ n₁₁ (B.lossV C))
    (g00 : Ends n₀₀ m₀₀₀ m₀₁₀ (B.lossU C)) (g01 : Ends n₀₁ m₀₀₁ m₀₁₁ (B.lossU C))
    (g10 : Ends n₁₀ m₁₀₀ m₁₁₀ (B.lossU C)) (g11 : Ends n₁₁ m₁₀₁ m₁₁₁ (B.lossU C))
    (c000 : NClaim (tablePhi ws) B.a₀ B.u₀ B.v₀ m₀₀₀) (c010 : NClaim (tablePhi ws) B.a₀ B.u₁ B.v₀ m₀₁₀)
    (c001 : NClaim (tablePhi ws) B.a₀ B.u₀ B.v₁ m₀₀₁) (c011 : NClaim (tablePhi ws) B.a₀ B.u₁ B.v₁ m₀₁₁)
    (c100 : NClaim (tablePhi ws) B.a₁ B.u₀ B.v₀ m₁₀₀) (c110 : NClaim (tablePhi ws) B.a₁ B.u₁ B.v₀ m₁₁₀)
    (c101 : NClaim (tablePhi ws) B.a₁ B.u₀ B.v₁ m₁₀₁) (c111 : NClaim (tablePhi ws) B.a₁ B.u₁ B.v₁ m₁₁₁)
    (hx0 : ang B.a₀ ≤ x) (hx1 : x ≤ ang B.a₁) (hy0 : ang B.u₀ ≤ y) (hy1 : y ≤ ang B.u₁) (hz0 : ang B.v₀ ≤ z) (hz1 : z ≤ ang B.v₁) :
    RClaim (tablePhi ws) x y z 0 := by
  have hpi := Real.pi_pos
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := inside_real hin
  have a0 := ang_nonneg B.a₀
  have u0 := ang_nonneg B.u₀
  have v0 := ang_nonneg B.v₀
  have hLU : ∀ M : ℝ, M ≤ B.faceB C → (ang B.u₁ - ang B.u₀) ^ 2 / 8 * M ≤ B.lossU C := by
    intro M hM
    rw [Box.lossU, ang_sub hin.2.1.le]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hLV : ∀ M : ℝ, M ≤ B.faceB C → (ang B.v₁ - ang B.v₀) ^ 2 / 8 * M ≤ B.lossV C := by
    intro M hM
    rw [Box.lossV, ang_sub hin.2.2.1.le]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have m0 : boundB C (circR (π / 6 + ang B.a₀)) ≤ B.faceB C := le_max_left _ _
  have m1 : boundB C (circR (π / 6 + ang B.a₁)) ≤ B.faceB C := le_max_right _ _
  have r0 : RClaim (tablePhi ws) (ang B.a₀) y z p₀ :=
    face hC hB a0 u0 w2 v0 w3 (by linarith) (hLU _ m0) (hLV _ m0) g00 g01 f0 c000 c010 c001 c011 hy0 hy1 hz0 hz1
  have r1 : RClaim (tablePhi ws) (ang B.a₁) y z p₁ :=
    face hC hB (by linarith) u0 w2 v0 w3 (by linarith) (hLU _ m1) (hLV _ m1) g10 g11 f1 c100 c110 c101 c111 hy0 hy1 hz0 hz1
  have h := hA (π / 6 + ang B.a₀) (π / 6 + ang B.a₁) y z (ang B.u₁) (ang B.v₁) (ang B.u₀ + ang B.v₀) (ang B.u₁ + ang B.v₁) p₀ p₁
    (by linarith) (by linarith) (by linarith) hy1 (by linarith) hz1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) r0 r1 (π / 6 + x) (by linarith) (by linarith)
  refine E99Hoop.PairCert.Claim.mono h ?_
  refine e.le (by linarith) (by linarith) (by linarith) (boundA_nonneg hC hF (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) (le_of_eq ?_)
  rw [Box.lossA, ang_sub hin.1.le, show π / 6 + ang B.a₁ - (π / 6 + ang B.a₀) = ang B.a₁ - ang B.a₀ by ring]
structure Mem (B : Box) (x y z : ℝ) : Prop where
  x1 : x ≤ ang B.a₁
  y1 : y ≤ ang B.u₁
  z1 : z ≤ ang B.v₁
  x0 : B.a₀ = 0 ∨ ang B.a₀ < x
  y0 : B.u₀ = 0 ∨ ang B.u₀ < y
  z0 : B.v₀ = 0 ∨ ang B.v₀ < z
theorem lower {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : n = 0 ∨ ang n < x) : ang n ≤ x := by
  rcases h with rfl | h
  · rwa [ang_zero]
  · exact h.le
theorem out_false {B : Box} {x y z : ℝ} (h : B.Outside) (hm : Mem B x y z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyz : y ≤ z)
    (hzb : z ≤ π / 2 - 3 * x - y - z) : False := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := hm.y0.resolve_left h1.ne'
    linarith [ang_mono h2, hm.z1]
  · have h3 := hm.z0.resolve_left h1.ne'
    have h4 := ang_mono h2
    rw [ang_add, ang_add, ang_mul, ang_mul, ang_mul, ang_full] at h4
    push_cast at h4
    linarith [lower hx hm.x0, lower hy hm.y0]
theorem leaf_claim {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C)
    (hA : LineALemma ws C) {B : Box} {w : ℕ} (h : Tree.leaf.OK (NClaim (tablePhi ws)) C w B) {x y z : ℝ} (hm : Mem B x y z) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : RClaim (tablePhi ws) x y z 0 := by
  obtain ⟨hin, hc⟩ := h
  have c : ∀ a u v : ℕ, (a = B.a₀ ∨ a = B.a₁) → (u = B.u₀ ∨ u = B.u₁) → (v = B.v₀ ∨ v = B.v₁) →
      NClaim (tablePhi ws) a u v (B.lossA C + B.lossU C + B.lossV C) := fun a u v ha hu hv =>
    hc a (by simpa using ha) u (by simpa using hu) v (by simpa using hv)
  have e1 : Ends 0 (B.lossA C) (B.lossA C) (B.lossA C) := Or.inl ⟨by linarith, by linarith⟩
  have e2 : Ends (B.lossA C) (B.lossA C + B.lossV C) (B.lossA C + B.lossV C) (B.lossV C) := Or.inl ⟨le_rfl, le_rfl⟩
  have e3 : Ends (B.lossA C + B.lossV C) (B.lossA C + B.lossU C + B.lossV C) (B.lossA C + B.lossU C + B.lossV C) (B.lossU C) :=
    Or.inl ⟨by linarith, by linarith⟩
  exact box_claim hC hF hB hA hin e1 e2 e2 e3 e3 e3 e3 (c _ _ _ (.inl rfl) (.inl rfl) (.inl rfl)) (c _ _ _ (.inl rfl) (.inr rfl) (.inl rfl))
    (c _ _ _ (.inl rfl) (.inl rfl) (.inr rfl)) (c _ _ _ (.inl rfl) (.inr rfl) (.inr rfl)) (c _ _ _ (.inr rfl) (.inl rfl) (.inl rfl))
    (c _ _ _ (.inr rfl) (.inr rfl) (.inl rfl)) (c _ _ _ (.inr rfl) (.inl rfl) (.inr rfl)) (c _ _ _ (.inr rfl) (.inr rfl) (.inr rfl))
    (lower hx hm.x0) hm.x1 (lower hy hm.y0) hm.y1 (lower hz hm.z0) hm.z1
theorem zero_claim {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C)
    (hA : LineALemma ws C) {B : Box} {w : ℕ} (h : Tree.zero.OK (NClaim (tablePhi ws)) C w B) {x y z : ℝ} (hm : Mem B x y z) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : RClaim (tablePhi ws) x y z 0 := by
  obtain ⟨hin, ha, hu, hv, c100, c010, c001, c110, c101, c011, c111⟩ := h
  have c000 : NClaim (tablePhi ws) 0 0 0 0 := by
    have h := claim_rhomb ws
    rw [NClaim, ang_zero]
    simpa only [add_zero] using h
  have d000 : NClaim (tablePhi ws) B.a₀ B.u₀ B.v₀ 0 := by rw [ha, hu, hv]; exact c000
  have d010 : NClaim (tablePhi ws) B.a₀ B.u₁ B.v₀ (4 * B.lossU C) := by rw [ha, hv]; exact c010
  have d001 : NClaim (tablePhi ws) B.a₀ B.u₀ B.v₁ (4 * B.lossV C) := by rw [ha, hu]; exact c001
  have d011 : NClaim (tablePhi ws) B.a₀ B.u₁ B.v₁ (4 * (B.lossU C + B.lossV C)) := by rw [ha]; exact c011
  have d100 : NClaim (tablePhi ws) B.a₁ B.u₀ B.v₀ (4 * B.lossA C) := by rw [hu, hv]; exact c100
  have d110 : NClaim (tablePhi ws) B.a₁ B.u₁ B.v₀ (4 * (B.lossA C + B.lossU C)) := by rw [hv]; exact c110
  have d101 : NClaim (tablePhi ws) B.a₁ B.u₀ B.v₁ (4 * (B.lossA C + B.lossV C)) := by rw [hu]; exact c101
  have hx0 := lower hx hm.x0
  have hy0 := lower hy hm.y0
  have hz0 := lower hz hm.z0
  refine box_claim hC hF hB hA hin (p₀ := 0) (p₁ := 4 * B.lossA C) (n₀₀ := 0) (n₀₁ := 4 * B.lossV C) (n₁₀ := 4 * B.lossA C)
    (n₁₁ := 4 * (B.lossA C + B.lossV C)) (m₀₀₀ := 0) (m₀₁₀ := 4 * B.lossU C) (m₀₀₁ := 4 * B.lossV C) (m₀₁₁ := 4 * (B.lossU C + B.lossV C))
    (m₁₀₀ := 4 * B.lossA C) (m₁₁₀ := 4 * (B.lossA C + B.lossU C)) (m₁₀₁ := 4 * (B.lossA C + B.lossV C))
    (m₁₁₁ := 4 * (B.lossA C + B.lossU C + B.lossV C)) (.inr ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩)
    (.inr ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩) d000 d010 d001 d011 d100 d110 d101 c111 hx0 hm.x1 hy0 hm.y1 hz0 hm.z1
  all_goals linarith
theorem tip_claim {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hs : ClaimSymm (tablePhi ws)) (hB : LineBLemma ws C)
    (hT : TipLineLemma ws C) {w : ℕ} (h : TipOK (NClaim (tablePhi ws)) C w) {x y z : ℝ} (hx : 0 ≤ x) (hxw : π / 6 - ang w ≤ x) (hy : 0 ≤ y)
    (hyz : y ≤ z) (hzb : z ≤ π / 2 - 3 * x - y - z) : RClaim (tablePhi ws) x y z 0 := by
  have hpi := Real.pi_pos
  obtain ⟨hw, hw8, c0, c1, c2⟩ := h
  have hd := ang_pos hw
  have hle : w ≤ 2 ^ 20 := hw8.trans (by norm_num)
  have hd8 : 3 * ang w ≤ 1 / 1000 := by
    have h1 := ang_mono hw8
    have h2 : ang (2 ^ 8) = π / 6 / 4096 := by
      rw [ang]
      norm_num
      ring
    rw [h2] at h1
    linarith [Real.pi_lt_four]
  have hlev : ang (2 ^ 20 - w) = π / 6 - ang w := by rw [ang_sub hle, ang_full]
  rcases eq_or_lt_of_le (show 0 ≤ π / 2 - 3 * x by linarith) with h0 | h0
  ·
    have ex : x = π / 6 := by linarith
    have ey : y = 0 := by linarith
    have ez : z = 0 := by linarith
    subst ex ey ez
    have h1 := claim_unit ws
    rw [RClaim, show π / 6 + π / 6 = π / 3 by ring, add_zero]
    exact h1
  set d := ang w with hdd
  have hxl : 0 ≤ π / 6 - d := by linarith [Real.pi_gt_three]
  have L : ∀ p q : ℝ, 0 ≤ p → p ≤ d → 0 ≤ q → q ≤ 2 * d →
      RClaim (tablePhi ws) (π / 6 - d) p q ((3 * d) ^ 2 * (boundTip C / 2)) := by
    intro p q hp0 hp1 hq0 hq1
    set M := boundB C (circR (π / 6 + (π / 6 - d))) with hM
    set m := (3 * d) ^ 2 * (boundTip C / 2) with hm
    have need : tipNeed C w = m + d ^ 2 / 8 * M + d ^ 2 / 8 * M := by
      rw [tipNeed, hlev, ← hdd, ← hM, hm]
      ring
    have k00 : RClaim (tablePhi ws) (π / 6 - d) 0 0 (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := by
      rw [← need, ← hlev, ← ang_zero]
      exact c0
    have k01 : RClaim (tablePhi ws) (π / 6 - d) 0 d (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := by
      rw [← need, ← hlev, ← ang_zero]
      exact c1
    have k11 : RClaim (tablePhi ws) (π / 6 - d) d d (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := by
      rw [← need, ← hlev]
      exact c2
    have k10 : RClaim (tablePhi ws) (π / 6 - d) d 0 (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := hs _ _ _ _ k01
    have k02 : RClaim (tablePhi ws) (π / 6 - d) 0 (2 * d) (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := by
      have h1 := E99Hoop.PairCert.Claim.rot k10
      rwa [show π - (π / 6 + (π / 6 - d) + d) - (π / 6 + (π / 6 - d) + 0) = π / 6 + (π / 6 - d) + 2 * d by ring] at h1
    have k12 : RClaim (tablePhi ws) (π / 6 - d) d (2 * d) (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := by
      have h1 := E99Hoop.PairCert.Claim.rot k01
      rwa [show π - (π / 6 + (π / 6 - d) + 0) - (π / 6 + (π / 6 - d) + d) = π / 6 + (π / 6 - d) + 2 * d by ring] at h1
    have e1 : Ends m (m + d ^ 2 / 8 * M) (m + d ^ 2 / 8 * M) (d ^ 2 / 8 * M) := .inl ⟨le_rfl, le_rfl⟩
    have e2 : Ends (m + d ^ 2 / 8 * M) (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) (d ^ 2 / 8 * M) :=
      .inl ⟨le_rfl, le_rfl⟩
    have l1 : (d - 0) ^ 2 / 8 * M ≤ d ^ 2 / 8 * M := by rw [sub_zero]
    have l2 : (2 * d - d) ^ 2 / 8 * M ≤ d ^ 2 / 8 * M := by rw [show 2 * d - d = d by ring]
    rcases le_total q d with hqd | hqd
    · exact face hC hB hxl le_rfl hd le_rfl hd (by linarith) l1 l1 e2 e2 e1 k00 k10 k01 k11 hp0 hp1 hq0 hqd
    · exact face hC hB hxl le_rfl hd hd.le (by linarith : d < 2 * d) (by linarith) l1 l2 e2 e2 e1 k01 k11 k02 k12 hp0 hp1 hqd hq1
  set σ := π / 2 - 3 * x with hσ
  have hσ0 : σ ≠ 0 := h0.ne'
  have t1 : σ * (y / σ) = y := by field_simp
  have t2 : σ * (z / σ) = z := by field_simp
  have b0 : 0 ≤ y / σ := by positivity
  have b1 : y / σ ≤ z / σ := by gcongr
  have b2 : z / σ ≤ 1 - y / σ - z / σ := by
    have h1 : z / σ ≤ (σ - y - z) / σ := by gcongr
    rwa [sub_div, sub_div, div_self hσ0] at h1
  have key := L (3 * d * (y / σ)) (3 * d * (z / σ)) (by positivity) (by nlinarith) (mul_nonneg (by linarith) (b0.trans b1)) (by nlinarith)
  have h2 := hT (3 * d) (y / σ) (z / σ) ((3 * d) ^ 2 * (boundTip C / 2)) (by linarith) hd8 b0 b1 b2
    (by
      rw [show π / 3 - 3 * d / 3 = π / 6 + (π / 6 - d) by ring]
      exact key) σ h0.le (by linarith)
  rw [t1, t2, show π / 3 - σ / 3 = π / 6 + x by rw [hσ]; ring] at h2
  refine E99Hoop.PairCert.Claim.mono h2 ?_
  have h3 : σ / (3 * d) * ((3 * d) ^ 2 * (boundTip C / 2)) = σ * (3 * d) * boundTip C / 2 := by
    field_simp
  rw [h3]
  nlinarith [mul_nonneg (boundTip_nonneg hC) (sq_nonneg σ)]
theorem tree_claim {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) (hs : ClaimSymm (tablePhi ws))
    (hB : LineBLemma ws C) (hA : LineALemma ws C) (hT : TipLineLemma ws C) {w : ℕ} (htip : TipOK (NClaim (tablePhi ws)) C w) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyz : y ≤ z) (hzb : z ≤ π / 2 - 3 * x - y - z) :
    ∀ (T : Tree) (B : Box), T.OK (NClaim (tablePhi ws)) C w B → Mem B x y z → RClaim (tablePhi ws) x y z 0 := by
  intro T
  induction T with
  | out => exact fun B h hm => (out_false h hm hx hy hyz hzb).elim
  | tip =>
    intro B h hm
    have h1 := ang_mono (show 2 ^ 20 ≤ B.a₀ + w from h)
    rw [ang_add, ang_full] at h1
    exact tip_claim hC hs hB hT htip hx (by linarith [lower hx hm.x0]) hy hyz hzb
  | leaf => exact fun B h hm => leaf_claim hC hF hB hA h hm hx hy (hy.trans hyz)
  | zero => exact fun B h hm => zero_claim hC hF hB hA h hm hx hy (hy.trans hyz)
  | cutA c l r hl hr =>
    intro B h hm
    rcases le_or_gt x (ang c) with h1 | h1
    · exact hl _ h.1 ⟨h1, hm.y1, hm.z1, hm.x0, hm.y0, hm.z0⟩
    · exact hr _ h.2 ⟨hm.x1, hm.y1, hm.z1, .inr h1, hm.y0, hm.z0⟩
  | cutU c l r hl hr =>
    intro B h hm
    rcases le_or_gt y (ang c) with h1 | h1
    · exact hl _ h.1 ⟨hm.x1, h1, hm.z1, hm.x0, hm.y0, hm.z0⟩
    · exact hr _ h.2 ⟨hm.x1, hm.y1, hm.z1, hm.x0, .inr h1, hm.z0⟩
  | cutV c l r hl hr =>
    intro B h hm
    rcases le_or_gt z (ang c) with h1 | h1
    · exact hl _ h.1 ⟨hm.x1, hm.y1, h1, hm.x0, hm.y0, hm.z0⟩
    · exact hr _ h.2 ⟨hm.x1, hm.y1, hm.z1, hm.x0, hm.y0, .inr h1⟩
theorem ok_mono {cl cl' : ℕ → ℕ → ℕ → ℝ → Prop} {C : StepConst} {w : ℕ}
    (hg : ∀ (a b₁ b₂ : ℕ) (m : ℝ), 3 * a + b₁ + b₂ ≤ 3 * 2 ^ 20 → cl a b₁ b₂ m → cl' a b₁ b₂ m) :
    ∀ (T : Tree) (B : Box), T.OK cl C w B → T.OK cl' C w B := by
  intro T
  induction T with
  | out => exact fun B h => h
  | tip => exact fun B h => h
  | leaf =>
    rintro B ⟨hin, h⟩
    refine ⟨hin, fun a ha u hu v hv => hg _ _ _ _ ?_ (h a ha u hu v hv)⟩
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hu hv
    omega
  | zero =>
    rintro B ⟨hin, ha, hu, hv, c1, c2, c3, c4, c5, c6, c7⟩
    refine ⟨hin, ha, hu, hv, hg _ _ _ _ ?_ c1, hg _ _ _ _ ?_ c2, hg _ _ _ _ ?_ c3, hg _ _ _ _ ?_ c4, hg _ _ _ _ ?_ c5, hg _ _ _ _ ?_ c6,
      hg _ _ _ _ ?_ c7⟩
    all_goals
      obtain ⟨h1, h2, h3, h4, -, -⟩ := hin
      omega
  | cutA c l r hl hr => exact fun B h => ⟨hl _ h.1, hr _ h.2⟩
  | cutU c l r hl hr => exact fun B h => ⟨hl _ h.1, hr _ h.2⟩
  | cutV c l r hl hr => exact fun B h => ⟨hl _ h.1, hr _ h.2⟩
end Tree_
open Tree_ in
theorem sortedCert_of_lemmas {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) (hs : ClaimSymm (tablePhi ws))
    (hg : ∀ (a b₁ b₂ : ℕ) (m : ℝ), 3 * a + b₁ + b₂ ≤ 3 * 2 ^ 20 → GridMargin ws C a b₁ b₂ m → NClaim (tablePhi ws) a b₁ b₂ m)
    (hB : LineBLemma ws C) (hA : LineALemma ws C) (hT : TipLineLemma ws C) (hc : Certificate ws C) : SortedCert (tablePhi ws) := by
  obtain ⟨w, T, ⟨hw, hw8, c0, c1, c2⟩, hOK⟩ := hc
  have hw20 : w ≤ 2 ^ 20 := hw8.trans (by norm_num)
  have htip : TipOK (NClaim (tablePhi ws)) C w :=
    ⟨hw, hw8, hg _ _ _ _ (by omega) c0, hg _ _ _ _ (by omega) c1, hg _ _ _ _ (by omega) c2⟩
  intro x y ω α A₁ A₂ A₃ _ _ _ _ _ _ hsh h12 h23
  obtain ⟨h0, h1, h2, h3, hsum⟩ := hsh
  have e3 : A₃ = π - A₁ - A₂ := by linarith
  subst e3
  have hroot : Mem root (α - π / 6) (A₁ - α) (A₂ - α) := by
    have r1 : ang (3 * 2 ^ 19) = π / 4 := by
      rw [ang]
      norm_num
      ring
    refine ⟨?_, ?_, ?_, .inl rfl, .inl rfl, .inl rfl⟩
    · change α - π / 6 ≤ ang (2 ^ 20)
      rw [ang_full]
      linarith
    · change A₁ - α ≤ ang (3 * 2 ^ 19)
      rw [r1]
      linarith
    · change A₂ - α ≤ ang (3 * 2 ^ 19)
      rw [r1]
      linarith
  have h := tree_claim hC hF hs hB hA hT htip (by linarith) (by linarith) (by linarith) (by linarith) T root (ok_mono hg T root hOK) hroot
  rw [RClaim, show π / 6 + (α - π / 6) = α by ring, show α + (A₁ - α) = A₁ by ring, show α + (A₂ - α) = A₂ by ring] at h
  have h4 := h (x • e 0 + y • e (π / 3)) ω
  rwa [sub_zero, excess] at h4
end
end E99Hoop.Sound
end

section -- E99Hoop.Sound.LineB
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
namespace LineBH
def K (C : StepConst) (R : ℝ) : ℝ := if R < 1 then max 0 (C.l0 / √(1 - R ^ 2) - (2 * C.s0 - 4 * C.a11)) else 0
theorem boundB_eq (C : StepConst) (R : ℝ) :
    boundB C R = 2 * (4 * C.s0 + K C R) + 8 * C.a02 * R ^ 2 + 8 * C.a01 * R := by
  rw [boundB, K]
  split_ifs <;> ring
theorem cost_le {s0 l0 a11 u q b : ℝ} (hl : 0 ≤ l0) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hb : b ≤ q * (1 / u)) :
    s0 * (2 * (1 + (1 - q))) + 4 * a11 * q + l0 * b ≤ 4 * s0 + max 0 (l0 / u - (2 * s0 - 4 * a11)) := by
  have h1 := mul_le_mul_of_nonneg_left hb hl
  have h4 := mul_le_mul_of_nonneg_left (le_max_right 0 (l0 / u - (2 * s0 - 4 * a11))) hq0
  have h5 := mul_le_mul_of_nonneg_right hq1 (le_max_left 0 (l0 / u - (2 * s0 - 4 * a11)))
  have h6 : l0 * (q * (1 / u)) = q * (l0 / u) := by ring
  rw [h6] at h1
  linarith
theorem bPath {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {R : ℝ} (h0 : 0 < R) (h1 : R ≤ 1) (a σ : ℝ) (hσ : σ ^ 2 = 1) :
    ∃ B B1 B2 : ℝ → ℝ, Path2 Set.univ B B1 B2 ∧
      (∀ s : ℝ, 0 < a + σ * s → a + σ * s < π → |B s| < π / 2 ∧ Real.cos (B s) = R * Real.sin (a + σ * s)) ∧
      ∀ s : ℝ, C.s0 * (2 * (1 + B1 s ^ 2)) + 4 * C.a11 * |1 - B1 s ^ 2| + C.l0 * |B2 s| ≤ 4 * C.s0 + K C R := by
  obtain ⟨-, hl, -⟩ := Tree_.s0_nonneg hC
  rcases h1.lt_or_eq with h | h
  · have hc := ((Path2.lin (I := Set.univ) a σ).sin).const_smul R
    have hsq : ∀ s : ℝ, (R * Real.sin (a + σ * s)) ^ 2 ≤ R ^ 2 := fun s => by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg R) (Real.sin_sq_le_one _)
    have hR : 0 < 1 - R ^ 2 := by nlinarith
    have hlt : ∀ s ∈ (Set.univ : Set ℝ), |R • Real.sin (a + σ * s)| < 1 := fun s _ => by
      rw [smul_eq_mul, ← sq_lt_one_iff_abs_lt_one]
      linarith [hsq s]
    refine ⟨_, _, _, arccos_path hc hlt, fun s p0 p1 => ?_, fun s => ?_⟩
    · have hp : 0 < R * Real.sin (a + σ * s) := mul_pos h0 (Real.sin_pos_of_pos_of_lt_pi p0 p1)
      have h2 := abs_lt.1 (hlt s trivial)
      simp only [smul_eq_mul] at h2 ⊢
      refine ⟨?_, Real.cos_arccos h2.1.le h2.2.le⟩
      rw [abs_of_nonneg (Real.arccos_nonneg _)]
      exact Real.arccos_lt_pi_div_two.2 hp
    · have h2 := hsq s
      have h3 := Real.sin_sq_add_cos_sq (a + σ * s)
      have h4 : |R * Real.sin (a + σ * s)| ≤ 1 := by
        have := hlt s trivial
        rw [smul_eq_mul] at this
        exact this.le
      simp only [smul_eq_mul, zero_mul, zero_sub]
      generalize Real.sin (a + σ * s) = S at *
      generalize Real.cos (a + σ * s) = c at *
      have hv : 0 < 1 - (R * S) ^ 2 := by linarith
      have hr : 0 < √(1 - (R * S) ^ 2) := Real.sqrt_pos.2 hv
      have hu : 0 < √(1 - R ^ 2) := Real.sqrt_pos.2 hR
      have hur : √(1 - R ^ 2) ≤ √(1 - (R * S) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have e1 : (R * (σ * c)) ^ 2 / (1 - (R * S) ^ 2) = 1 - (1 - R ^ 2) / (1 - (R * S) ^ 2) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hv.ne']
        linear_combination (R ^ 2 * c ^ 2) * hσ + R ^ 2 * h3
      have q0 : 0 ≤ (1 - R ^ 2) / (1 - (R * S) ^ 2) := by positivity
      have q1 : (1 - R ^ 2) / (1 - (R * S) ^ 2) ≤ 1 := by
        rw [div_le_one hv]
        linarith
      have e2 : (-(R * (σ * c) / √(1 - (R * S) ^ 2))) ^ 2 = 1 - (1 - R ^ 2) / (1 - (R * S) ^ 2) := by
        rw [neg_sq, div_pow, Real.sq_sqrt hv.le, e1]
      rw [e2, e1, K, if_pos h]
      generalize (1 - R ^ 2) / (1 - (R * S) ^ 2) = q at *
      have e3 : -((R * -(σ ^ 2 * S) + R * S * (1 - q)) / √(1 - (R * S) ^ 2)) = q * (R * S / √(1 - (R * S) ^ 2)) := by
        rw [hσ]
        ring
      rw [e3, sub_sub_cancel, abs_of_nonneg q0]
      refine cost_le hl q0 q1 ?_
      rw [abs_mul, abs_of_nonneg q0, abs_div, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one h4 hu hur) q0
  · subst h
    refine ⟨_, _, _, Path2.lin (a - π / 2) σ, fun s p0 p1 => ⟨?_, ?_⟩, fun s => ?_⟩
    · rw [abs_lt]
      constructor <;> linarith
    · rw [show a - π / 2 + σ * s = a + σ * s - π / 2 by ring, Real.cos_sub_pi_div_two, one_mul]
    · simp only [hσ, K, lt_irrefl, if_false, sub_self, abs_zero, mul_zero, add_zero]
      linarith
theorem half_sum (R θ A : ℝ) : (R * Real.cos A) • e (θ + A) = (R / 2) • (e θ + e (θ + 2 * A)) := by
  have key : ∀ φ : ℝ, (R * Real.cos A) • e φ = (R / 2) • (e (φ - A) + e (φ + A)) := by
    intro φ
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.sin_add]
      ring
  have h := key (θ + A)
  rwa [show θ + A - A = θ by ring, show θ + A + A = θ + 2 * A by ring] at h
theorem excess_eq (α A₂ s : ℝ) : excess α s A₂ =
    (circR α ^ 2 * Real.sin A₂) • Real.cos (A₂ - π + 2 * s) + (circR α ^ 2 * Real.sin A₂ * Real.cos A₂ - √3 / 4) := by
  have h1 : Real.sin (π - s - A₂) = Real.sin (s + A₂) := by rw [show π - s - A₂ = π - (s + A₂) by ring, Real.sin_pi_sub]
  have h2 : Real.cos (A₂ - π + 2 * s) = -(Real.cos s * Real.cos (s + A₂) - Real.sin s * Real.sin (s + A₂)) := by
    rw [show A₂ - π + 2 * s = s + (s + A₂) - π by ring, Real.cos_sub_pi, Real.cos_add s (s + A₂)]
  have h3 : Real.cos A₂ = Real.cos (s + A₂) * Real.cos s + Real.sin (s + A₂) * Real.sin s := by
    rw [← Real.cos_sub, add_sub_cancel_left]
  rw [excess, h1, h2, smul_eq_mul]
  linear_combination (-(circR α ^ 2 * Real.sin A₂)) * h3
def ctr (R ω A₂ x : ℝ) (O : R2d) (s : ℝ) : R2d :=
  O + (R / 2) • e (ω + 2 * (π - x - A₂)) + (-(R / 2)) • e (ω + 2 * (π - A₂) + -2 * s)
theorem ctr_self (R ω A₂ x : ℝ) (O : R2d) : ctr R ω A₂ x O x = O := by
  rw [ctr, show ω + 2 * (π - A₂) + -2 * x = ω + 2 * (π - x - A₂) by ring]
  module
theorem line_path {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {α A₂ p q : ℝ} (hα : π / 6 ≤ α) (hp : α ≤ p) (hpq : p < q)
    (hA : α ≤ A₂) (hq : q + A₂ + α ≤ π) (O : R2d) (ω x : ℝ) :
    ∃ S S1 S2 : ℝ → ℝ, Path2 Set.univ S S1 S2 ∧
      (∀ s : ℝ, p ≤ s → s ≤ q → S s = circSum (tablePhi ws) (ctr (circR α) ω A₂ x O s) ω α s (π - s - A₂) - excess α s A₂) ∧
      ∀ s ∈ Set.Ioo p q, -boundB C (circR α) ≤ S2 s := by
  have hpi := Real.pi_pos
  have shape : ∀ s : ℝ, p ≤ s → s ≤ q → AngleShape α s A₂ (π - s - A₂) := fun s h0 h1 =>
    ⟨hα, by linarith, hA, by linarith, by ring⟩
  obtain ⟨hα3, -, hR0, hR1, -⟩ := (shape p le_rfl hpq.le).basic
  obtain ⟨-, ⟨d0, d1⟩, -⟩ := (shape p le_rfl hpq.le).side
  obtain ⟨-, -, vb2, cb2⟩ := arccos_side d0 d1
  generalize hRR : circR α = R at *
  obtain ⟨b3, b31, b32, pb3, vb3, kb3⟩ := bPath hC hR0 hR1 (π - A₂) (-1) (by norm_num)
  obtain ⟨b1, b11, b12, pb1, vb1, kb1⟩ := bPath hC hR0 hR1 0 1 (by norm_num)
  have hO := ((Path2.const (I := Set.univ) (O + (R / 2) • e (ω + 2 * (π - x - A₂)))).add
    (((Path2.lin (I := Set.univ) (ω + 2 * (π - A₂)) (-2)).e).const_smul (-(R / 2)))).add
    (Path2.const ((R * Real.cos A₂) • e (ω + 2 * (π - A₂) + A₂)))
  obtain ⟨F1, F2, hF, -, bF⟩ := sideVal_path hC
    (Path2.const (I := Set.univ) (O + (R / 2) • e (ω + 2 * (π - x - A₂)) + (R / 2) • e ω)) (Path2.lin (ω + π - A₂ + π / 2) (-1)) pb3
  obtain ⟨G1, G2, hG, -, bG⟩ := sideVal_path hC
    (Path2.const (I := Set.univ) (O + (R / 2) • e (ω + 2 * (π - x - A₂)) + (R / 2) • e (ω + 2 * (π - A₂))))
    (Path2.lin (ω + 2 * (π - A₂) + π / 2) (-1)) pb1
  obtain ⟨H1, H2, hH, bH, -⟩ := sideVal_path hC hO
    (Path2.const (I := Set.univ) (ω + 2 * (π - A₂) + A₂ + π / 2)) (Path2.const (Real.arccos (R * Real.sin A₂)))
  have hX := (((Path2.lin (I := Set.univ) (A₂ - π) 2).cos).const_smul (R ^ 2 * Real.sin A₂)).add
    (Path2.const (R ^ 2 * Real.sin A₂ * Real.cos A₂ - √3 / 4))
  refine ⟨_, _, _, ((hF.add hG).add hH).sub hX, fun s h0 h1 => ?_, fun s hs => ?_⟩
  · have w3 := vb3 s (by linarith) (by linarith)
    have w1 := vb1 s (by linarith) (by linarith)
    rw [show π - A₂ + -1 * s = π - s - A₂ by ring, ← hRR] at w3
    rw [show 0 + 1 * s = s by ring, ← hRR] at w1
    rw [← hRR] at vb2 cb2
    rw [excess_eq, circSum_sides ws _ ω α (by ring : s + A₂ + (π - s - A₂) = π) w1.1 vb2 w3.1 w1.2 cb2 w3.2, hRR,
      half_sum R ω (π - s - A₂), half_sum R (ω + 2 * (π - s - A₂)) s, show ω + 2 * (π - s - A₂) + 2 * s = ω + 2 * (π - A₂) by ring,
      show ω + 2 * (π - s - A₂) = ω + 2 * (π - A₂) + -2 * s by ring,
      show ω + (π - s - A₂) + π / 2 = ω + π - A₂ + π / 2 + -1 * s by ring,
      show ω + 2 * (π - A₂) + -2 * s + s + π / 2 = ω + 2 * (π - A₂) + π / 2 + -1 * s by ring]
    have k3 : ctr R ω A₂ x O s + (R / 2) • (e ω + e (ω + 2 * (π - A₂) + -2 * s)) =
        O + (R / 2) • e (ω + 2 * (π - x - A₂)) + (R / 2) • e ω := by
      rw [ctr]
      module
    have k1 : ctr R ω A₂ x O s + (R / 2) • (e (ω + 2 * (π - A₂) + -2 * s) + e (ω + 2 * (π - A₂))) =
        O + (R / 2) • e (ω + 2 * (π - x - A₂)) + (R / 2) • e (ω + 2 * (π - A₂)) := by
      rw [ctr]
      module
    rw [k3, k1]
    rfl
  · have f := bF s rfl
    have g := bG s rfl
    have h := bH s
    have f' := kb3 s
    have g' := kb1 s
    have n1 : ‖(0 : R2d) + -(R / 2) • (-2 : ℝ) • J (e (ω + 2 * (π - A₂) + -2 * s)) + 0‖ = R := by
      rw [zero_add, add_zero, smul_smul, norm_Je_mul, show -(R / 2) * -2 = R by ring, abs_of_pos hR0]
    have n2 : ‖(0 : R2d) + -(R / 2) • ((0 : ℝ) • J (e (ω + 2 * (π - A₂) + -2 * s)) - (-2 : ℝ) ^ 2 • e (ω + 2 * (π - A₂) + -2 * s)) + 0‖ =
        2 * R := by
      rw [zero_add, add_zero, zero_smul, zero_sub, smul_neg, norm_neg, smul_smul, norm_e_mul, show -(R / 2) * (-2) ^ 2 = -(2 * R) by ring,
        abs_neg, abs_of_pos (by linarith)]
    simp only [n1, n2] at h
    simp only [neg_one_sq, norm_zero, mul_zero, add_zero] at f g
    have h' : |H2 s| ≤ 8 * C.a02 * R ^ 2 + 8 * C.a01 * R := h.trans (le_of_eq (by simp; ring))
    have f1 := (abs_le.1 (f.trans f')).1
    have g1 := (abs_le.1 (g.trans g')).1
    have h1 := (abs_le.1 h').1
    have hsin : 0 ≤ Real.sin A₂ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hcos : Real.cos (A₂ - π + 2 * s) ≥ 0 :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hex : 0 ≤ R ^ 2 * Real.sin A₂ * Real.cos (A₂ - π + 2 * s) := by positivity
    rw [boundB_eq]
    simp only [smul_eq_mul]
    linarith
end LineBH
open LineBH
theorem lineBLemma {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) : LineBLemma ws C := by
  intro α A₂ p q m₀ m₁ hα hp hpq hA hq c0 c1 x hx0 hx1 O ω
  obtain ⟨S, S1, S2, hS, val, low⟩ := line_path hC hα hp hpq hA hq O ω x
  have main := Path2.le_interp hpq (fun s _ => (hS.d1 s trivial).continuousAt.continuousWithinAt) (hS.mono (Set.subset_univ _)) low x hx0 hx1
  have hw : 0 < q - p := by linarith
  have e0 : S p ≤ -m₀ := by
    rw [val p le_rfl hpq.le]
    linarith [c0 (ctr (circR α) ω A₂ x O p) ω]
  have e1 : S q ≤ -m₁ := by
    rw [val q hpq.le le_rfl]
    linarith [c1 (ctr (circR α) ω A₂ x O q) ω]
  have ex := val x hx0 hx1
  rw [ctr_self] at ex
  have h2 : ((q - x) * S p + (x - p) * S q) / (q - p) ≤ -(((q - x) * m₀ + (x - p) * m₁) / (q - p)) := by
    rw [← neg_div]
    refine div_le_div_of_nonneg_right ?_ hw.le
    have a0 := mul_le_mul_of_nonneg_left e0 (by linarith : 0 ≤ q - x)
    have a1 := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ x - p)
    linarith
  linarith
end
end E99Hoop.Sound
end

section -- E99Hoop.Sound.Long
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
namespace LongH
theorem uniq {I : Set ℝ} (hI : IsOpen I) {f f1 f2 g1 g2 : ℝ → ℝ} (hf : Path2 I f f1 f2) (hg : Path2 I f g1 g2) : ∀ s ∈ I, f2 s = g2 s := by
  intro s hs
  have h1 : g1 =ᶠ[nhds s] f1 := by
    filter_upwards [hI.mem_nhds hs] with x hx using (hg.d1 x hx).unique (hf.d1 x hx)
  exact ((hf.d2 s hs).congr_of_eventuallyEq h1).unique (hg.d2 s hs)
theorem side_chain {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (m : R2d) (t : ℝ) :
    ∃ G1 G2 G3 G4 : ℝ → ℝ, TurnH.Chain4 (fun B : ℝ => sideVal ws m t B) G1 G2 G3 G4 ∧ ∀ s : ℝ, |G4 s| ≤ C.g4 := by
  have a1 : |(1 : ℝ)| = 1 := abs_one
  have a2 : |(-1 : ℝ)| = 1 := by simp
  have hr : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨P1, P2, P3, P4, hP, bP⟩ := TurnH.stepU_chain hF m t (t + π) a1 a2 hr
  obtain ⟨Q1, Q2, Q3, Q4, hQ, bQ⟩ := TurnH.stepU_chain hF m t t a1 a2 hr
  obtain ⟨R1, R2, R3, R4, hR, bR⟩ := TurnH.stepU_chain hF m t (t + π) a2 a1 hr
  obtain ⟨S1, S2, S3, S4, hS, bS⟩ := TurnH.stepU_chain hF m t t a2 a1 hr
  have h := ((hP.add hQ).add hR).add hS
  have hfun : (fun B : ℝ => sideVal ws m t B) = fun x : ℝ => (1 / 2 : ℝ) *
      (stepU ws (t + 1 * x) (m + (1 / 2 : ℝ) • e (t + π + -1 * x)) + stepU ws (t + 1 * x) (m + (1 / 2 : ℝ) • e (t + -1 * x)) +
        stepU ws (t + -1 * x) (m + (1 / 2 : ℝ) • e (t + π + 1 * x)) + stepU ws (t + -1 * x) (m + (1 / 2 : ℝ) • e (t + 1 * x))) := by
    funext x
    have e1 : e (t + π + -1 * x) = -e (t - x) := by rw [show t + π + -1 * x = t - x + π by ring, e_add_pi]
    have e2 : e (t + π + 1 * x) = -e (t + x) := by rw [show t + π + 1 * x = t + x + π by ring, e_add_pi]
    rw [e1, e2, show t + 1 * x = t + x by ring, show t + -1 * x = t - x by ring, smul_neg, smul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, sideVal]
    ring
  rw [hfun]
  refine ⟨_, _, _, _, ⟨fun s => (h.d1 s).const_mul (1 / 2), fun s => (h.d2 s).const_mul (1 / 2), fun s => (h.d3 s).const_mul (1 / 2),
    fun s => (h.d4 s).const_mul (1 / 2)⟩, fun s => ?_⟩
  have b1 := abs_le.1 (bP s)
  have b2 := abs_le.1 (bQ s)
  have b3 := abs_le.1 (bR s)
  have b4 := abs_le.1 (bS s)
  rw [StepConst.g4, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
theorem side_second {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (m : R2d) (t : ℝ) {G1 G2 : ℝ → ℝ}
    (hG : Path2 Set.univ (fun B : ℝ => sideVal ws m t B) G1 G2) : ∀ s : ℝ, |G2 s| ≤ C.g2 := by
  have hid : Path2 Set.univ (fun s : ℝ => s) (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (0 : ℝ)) :=
    ⟨fun s _ => hasDerivAt_id s, fun s _ => hasDerivAt_const s 1⟩
  obtain ⟨F1, F2, hF, -, hb⟩ := sideVal_path hC (Path2.const (I := Set.univ) m) (Path2.const (I := Set.univ) t) hid
  intro s
  rw [uniq isOpen_univ hG hF s (Set.mem_univ s)]
  refine (hb s rfl).trans (le_of_eq ?_)
  rw [StepConst.g2]
  norm_num
  ring
theorem deriv_even {f f' : ℝ → ℝ} (h : ∀ s : ℝ, HasDerivAt f (f' s) s) (he : ∀ s : ℝ, f (-s) = f s) : ∀ s : ℝ, f' (-s) = -f' s := by
  intro s
  have h1 := (h (-s)).scomp s (hasDerivAt_neg s)
  have h2 : HasDerivAt f ((-1 : ℝ) • f' (-s)) s := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (he x).symm)
  have h3 := h2.unique (h s)
  rw [smul_eq_mul] at h3
  linarith
theorem deriv_odd {f f' : ℝ → ℝ} (h : ∀ s : ℝ, HasDerivAt f (f' s) s) (he : ∀ s : ℝ, f (-s) = -f s) : ∀ s : ℝ, f' (-s) = f' s := by
  intro s
  have h1 := ((h (-s)).scomp s (hasDerivAt_neg s)).neg
  have h2 : HasDerivAt f (-((-1 : ℝ) • f' (-s))) s := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [Pi.neg_apply, Function.comp_apply, he x, neg_neg])
  have h3 := h2.unique (h s)
  rw [smul_eq_mul] at h3
  linarith
theorem lin_bound {f f' : ℝ → ℝ} (h : ∀ s : ℝ, HasDerivAt f (f' s) s) (h0 : f 0 = 0) {K : ℝ} (hK : ∀ s : ℝ, |f' s| ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    |f x| ≤ K * x := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := K) (s := Set.univ) (x := 0) (y := x)
    (fun s _ => (h s).hasDerivWithinAt) (fun s _ => hK s) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  rwa [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at h1
theorem numer_le {G1 G2 G3 : ℝ → ℝ} (h1 : ∀ s : ℝ, HasDerivAt G1 (G2 s) s) (h2 : ∀ s : ℝ, HasDerivAt G2 (G3 s) s) (h0 : G1 0 = 0) {K L : ℝ}
    (b1 : ∀ x : ℝ, 0 ≤ x → |G1 x| ≤ K * x) (b3 : ∀ x : ℝ, 0 ≤ x → |G3 x| ≤ L * x) {B : ℝ} (hB : 0 ≤ B) :
    |G2 B * Real.sin B - G1 B * Real.cos B| ≤ (L + K) * B ^ 3 / 3 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ => G2 x * Real.sin x - G1 x * Real.cos x) ((G3 s + G1 s) * Real.sin s) s := by
    intro s
    refine (((h2 s).mul (Real.hasDerivAt_sin s)).sub ((h1 s).mul (Real.hasDerivAt_cos s))).congr_deriv ?_
    ring
  have hB' : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (L + K) * x ^ 3 / 3) ((L + K) * s ^ 2) s := by
    intro s
    refine (((hasDerivAt_pow 3 s).const_mul (L + K)).div_const 3).congr_deriv ?_
    norm_num
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun x : ℝ => G2 x * Real.sin x - G1 x * Real.cos x)
    (f' := fun s : ℝ => (G3 s + G1 s) * Real.sin s) (a := 0) (b := B) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (B := fun x : ℝ => (L + K) * x ^ 3 / 3) (B' := fun s : ℝ => (L + K) * s ^ 2) (by simp [h0]) hB'
    (fun s hs => by
      have hs0 : 0 ≤ s := hs.1
      have i1 : |G3 s + G1 s| ≤ (L + K) * s := (abs_add_le _ _).trans (by linarith [b1 s hs0, b3 s hs0])
      have i2 : |Real.sin s| ≤ s := by
        have := Real.abs_sin_le_abs (x := s)
        rwa [abs_of_nonneg hs0] at this
      rw [Real.norm_eq_abs, abs_mul]
      calc |G3 s + G1 s| * |Real.sin s| ≤ (L + K) * s * s := mul_le_mul i1 i2 (abs_nonneg _) ((abs_nonneg _).trans i1)
        _ = _ := by ring)
  exact key (Set.right_mem_Icc.2 hB)
theorem sin_ge {B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 0.35) : 0.977 * B ≤ Real.sin B := by
  have h := (abs_le.1 (Real.sin_bound (x := B) (by rw [abs_of_nonneg h0]; linarith))).1
  rw [abs_of_nonneg h0] at h
  have h2 : B ^ 2 ≤ 0.35 ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : B ^ 3 ≤ 0.35 ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h4 : 0 ≤ B * (0.023 - B ^ 2 / 6 - B ^ 3 * (5 / 96)) := mul_nonneg h0 (by norm_num at h2 h3 ⊢; linarith)
  nlinarith [h4]
theorem near_arith {S B K A N G c1 c2 P Q : ℝ} (hS : 0 < S) (hB : 0 ≤ B) (hBS : 0.977 * B ≤ S) (hK : 0 ≤ K) (hA : 0 ≤ A) (hN : |N| ≤ K * B ^ 3 / 3)
    (hG : |G| ≤ A * B) (h1 : |c1| ≤ P) (h2 : |c2| ≤ Q) : |c1 ^ 2 * (N / S ^ 3) - c2 * (G / S)| ≤ 0.36 * K * P ^ 2 + 1.03 * A * Q := by
  have hB1 : B ≤ 1.024 * S := by linarith
  have hB3 : B ^ 3 ≤ (1.024 * S) ^ 3 := pow_le_pow_left₀ hB hB1 3
  have hS3 : 0 < S ^ 3 := by positivity
  have n1 : |N / S ^ 3| ≤ 0.36 * K := by
    rw [abs_div, abs_of_pos hS3, div_le_iff₀ hS3]
    have i1 : K * B ^ 3 ≤ K * (1.024 * S) ^ 3 := mul_le_mul_of_nonneg_left hB3 hK
    have i2 : 0 ≤ K * S ^ 3 := by positivity
    have i3 : K * (1.024 * S) ^ 3 = 1.073741824 * (K * S ^ 3) := by ring
    linarith
  have n2 : |G / S| ≤ 1.03 * A := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have i1 : A * B ≤ A * (1.024 * S) := mul_le_mul_of_nonneg_left hB1 hA
    have i2 : 0 ≤ A * S := by positivity
    linarith
  have hP : 0 ≤ P := (abs_nonneg _).trans h1
  have hQ : 0 ≤ Q := (abs_nonneg _).trans h2
  have h1' : c1 ^ 2 ≤ P ^ 2 := by
    rw [← sq_abs c1]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have t1 : |c1 ^ 2 * (N / S ^ 3)| ≤ P ^ 2 * (0.36 * K) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg c1)]
    exact mul_le_mul h1' n1 (abs_nonneg _) (sq_nonneg P)
  have t2 : |c2 * (G / S)| ≤ Q * (1.03 * A) := by
    rw [abs_mul]
    exact mul_le_mul h2 n2 (abs_nonneg _) hQ
  refine (abs_sub _ _).trans ?_
  linarith
theorem direct_mono {A L c c₀ c1 c2 P Q : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (h0 : 0 ≤ c) (hc : c ≤ c₀) (hc₀ : c₀ < 1) (h1 : |c1| ≤ P) (h2 : |c2| ≤ Q) :
    A * (-(c1 / √(1 - c ^ 2))) ^ 2 + L * |-((c2 + c * (c1 ^ 2 / (1 - c ^ 2))) / √(1 - c ^ 2))| ≤
      A * P ^ 2 / (1 - c₀ ^ 2) + L * ((Q + c₀ * P ^ 2 / (1 - c₀ ^ 2)) / √(1 - c₀ ^ 2)) := by
  have hc0 : 0 ≤ c₀ := h0.trans hc
  have hsq : c ^ 2 ≤ c₀ ^ 2 := pow_le_pow_left₀ h0 hc 2
  have hD₀ : 0 < 1 - c₀ ^ 2 := by nlinarith
  have hD : 1 - c₀ ^ 2 ≤ 1 - c ^ 2 := by linarith
  have hD1 : 0 < 1 - c ^ 2 := hD₀.trans_le hD
  have hr₀ : 0 < √(1 - c₀ ^ 2) := Real.sqrt_pos.2 hD₀
  have hr : √(1 - c₀ ^ 2) ≤ √(1 - c ^ 2) := Real.sqrt_le_sqrt hD
  have hr1 : 0 < √(1 - c ^ 2) := hr₀.trans_le hr
  have hQ : 0 ≤ Q := (abs_nonneg _).trans h2
  have h1' : c1 ^ 2 ≤ P ^ 2 := by
    rw [← sq_abs c1]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have q0 : 0 ≤ c1 ^ 2 / (1 - c ^ 2) := div_nonneg (sq_nonneg _) hD1.le
  have q1 : c1 ^ 2 / (1 - c ^ 2) ≤ P ^ 2 / (1 - c₀ ^ 2) := div_le_div₀ (sq_nonneg _) h1' hD₀ hD
  have q2 : c * (c1 ^ 2 / (1 - c ^ 2)) ≤ c₀ * P ^ 2 / (1 - c₀ ^ 2) := by
    rw [mul_div_assoc]
    exact mul_le_mul hc q1 q0 hc0
  have e1 : (-(c1 / √(1 - c ^ 2))) ^ 2 = c1 ^ 2 / (1 - c ^ 2) := by rw [neg_sq, div_pow, Real.sq_sqrt hD1.le]
  have q3 : |c2 + c * (c1 ^ 2 / (1 - c ^ 2))| ≤ Q + c₀ * P ^ 2 / (1 - c₀ ^ 2) := by
    refine (abs_add_le _ _).trans (add_le_add h2 ?_)
    rwa [abs_of_nonneg (mul_nonneg h0 q0)]
  rw [e1, abs_neg, abs_div, abs_of_pos hr1, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left q1 hA)
    (mul_le_mul_of_nonneg_left (div_le_div₀ ((abs_nonneg _).trans q3) q3 hr₀ hr) hL)
theorem far_arith {A L D4 S c P Q : ℝ} (hL : 0 ≤ L) (hLA : 3 * L ≤ A) (hA4 : 100 * A ≤ D4) (hS : 0.34 ≤ S) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hQ : 0 ≤ Q) :
    A * P ^ 2 / S ^ 2 + L * ((Q + c * P ^ 2 / S ^ 2) / S) ≤ 0.36 * (D4 + A) * P ^ 2 + 1.03 * A * Q := by
  have hS0 : 0 < S := by linarith
  have hA : 0 ≤ A := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / S := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r1 : r ≤ 2.95 := by
    rw [hr, div_le_iff₀ hS0]
    linarith
  have r2 : r ^ 2 ≤ 2.95 ^ 2 := pow_le_pow_left₀ r0 r1 2
  have r3 : r ^ 3 ≤ 2.95 ^ 3 := pow_le_pow_left₀ r0 r1 3
  have e1 : A * P ^ 2 / S ^ 2 + L * ((Q + c * P ^ 2 / S ^ 2) / S) = A * P ^ 2 * r ^ 2 + L * Q * r + L * P ^ 2 * (c * r ^ 3) := by
    rw [hr]
    field_simp
    ring
  rw [e1]
  have p1 : 0 ≤ A * P ^ 2 := by positivity
  have p2 : 0 ≤ L * Q := by positivity
  have p3 : 0 ≤ L * P ^ 2 := by positivity
  have t1 := mul_le_mul_of_nonneg_left r2 p1
  have t2 := mul_le_mul_of_nonneg_left r1 p2
  have t3 : L * P ^ 2 * (c * r ^ 3) ≤ L * P ^ 2 * 2.95 ^ 3 := by
    refine mul_le_mul_of_nonneg_left ?_ p3
    calc c * r ^ 3 ≤ 1 * r ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by rwa [one_mul]
  have u1 : 3 * (L * P ^ 2) ≤ A * P ^ 2 := by nlinarith [sq_nonneg P]
  have u2 : 100 * (A * P ^ 2) ≤ D4 * P ^ 2 := by nlinarith [sq_nonneg P]
  have u3 : 3 * (L * Q) ≤ A * Q := by nlinarith
  have e2 : 0.36 * (D4 + A) * P ^ 2 + 1.03 * A * Q = 0.36 * (D4 * P ^ 2) + 0.36 * (A * P ^ 2) + 1.03 * (A * Q) := by ring
  rw [e2]
  norm_num at t1 t2 t3 ⊢
  linarith
end LongH
open LongH in
theorem long_side {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (hG : Good C) (m : R2d) (t : ℝ)
    {I : Set ℝ} (hI : IsOpen I) {c c1 c2 : ℝ → ℝ} (hc : Path2 I c c1 c2) (h0 : ∀ s ∈ I, 1 / 2 ≤ c s) (h1 : ∀ s ∈ I, c s < 1) :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => sideVal ws m t (Real.arccos (c s))) F1 F2 ∧
      ∀ s ∈ I, ∀ c₀ P Q : ℝ, c s ≤ c₀ → |c1 s| ≤ P → |c2 s| ≤ Q → |F2 s| ≤ longCost C c₀ P Q := by
  have hB := arccos_path hc fun s hs => abs_lt.2 ⟨by linarith [h0 s hs], h1 s hs⟩
  obtain ⟨F1, F2, hF, -, hb⟩ := sideVal_path hC (Path2.const (I := I) m) (Path2.const (I := I) t) hB
  refine ⟨F1, F2, hF, fun s hs c₀ P Q hc₀ hP hQ => ?_⟩
  have hs0 := h0 s hs
  have hs1 := h1 s hs
  have hc0 : 0 ≤ c s := by linarith
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans hQ
  obtain ⟨n20, n10, n11, n02, n01⟩ := StepBounds.nonneg hC
  have hl : 0 ≤ C.l0 := by rw [StepConst.l0]; positivity
  have hg2 : 0 ≤ C.g2 := by linarith [hG.1]
  have hg4 : 0 ≤ C.g4 := by linarith [hG.2]
  have hdir : |F2 s| ≤ C.g2 * (-(c1 s / √(1 - c s ^ 2))) ^ 2 + C.l0 * |-((c2 s + c s * (c1 s ^ 2 / (1 - c s ^ 2))) / √(1 - c s ^ 2))| := by
    refine (hb s rfl).trans (le_of_eq ?_)
    rw [show (0 : ℝ) ^ 2 - (-(c1 s / √(1 - c s ^ 2))) ^ 2 = -(-(c1 s / √(1 - c s ^ 2))) ^ 2 by ring, abs_neg, abs_of_nonneg (sq_nonneg _),
      norm_zero, StepConst.g2]
    ring
  have hnear : |F2 s| ≤ 0.36 * (C.g4 + C.g2) * P ^ 2 + 1.03 * C.g2 * Q := by
    have hD : 0 < 1 - c s ^ 2 := by nlinarith
    have hS : 0 < √(1 - c s ^ 2) := Real.sqrt_pos.2 hD
    have hS2 : √(1 - c s ^ 2) ^ 2 = 1 - c s ^ 2 := Real.sq_sqrt hD.le
    have hsin : Real.sin (Real.arccos (c s)) = √(1 - c s ^ 2) := Real.sin_arccos _
    have hcos : Real.cos (Real.arccos (c s)) = c s := Real.cos_arccos (by linarith) hs1.le
    obtain ⟨hB0, hB1, -, -⟩ := arccos_side hs0 hs1.le
    rcases le_or_gt (Real.arccos (c s)) 0.35 with hle | hgt
    · obtain ⟨G1, G2, G3, G4, hch, b4⟩ := side_chain (StepBounds.four_self hC hws) m t
      have b2 := side_second hC m t ⟨fun s _ => hch.d1 s, fun s _ => hch.d2 s⟩
      have o1 := deriv_even hch.d1 fun x => sideVal_neg ws m t x
      have o2 := deriv_odd hch.d2 o1
      have o3 := deriv_even hch.d3 o2
      have z1 : G1 0 = 0 := by
        have := o1 0
        rw [neg_zero] at this
        linarith
      have z3 : G3 0 = 0 := by
        have := o3 0
        rw [neg_zero] at this
        linarith
      have l1 : ∀ x : ℝ, 0 ≤ x → |G1 x| ≤ C.g2 * x := fun x hx => lin_bound hch.d2 z1 b2 hx
      have l3 : ∀ x : ℝ, 0 ≤ x → |G3 x| ≤ C.g4 * x := fun x hx => lin_bound hch.d4 z3 b4 hx
      have hN := numer_le hch.d2 hch.d3 z1 l1 l3 hB0
      have hval := uniq hI hF (Path2.comp hch.d1 hch.d2 hB) s hs
      have hsg := sin_ge hB0 hle
      have hG1 := l1 _ hB0
      rw [hsin, hcos] at hN
      rw [hsin] at hsg
      have := near_arith hS hB0 hsg (by linarith : 0 ≤ C.g4 + C.g2) hg2 hN hG1 hP hQ
      refine le_trans (le_of_eq ?_) this
      rw [hval]
      congr 1
      simp only [smul_eq_mul]
      generalize √(1 - c s ^ 2) = S at hS hS2 ⊢
      rw [← hS2]
      field_simp
      ring
    · have hsg : 0.34 ≤ √(1 - c s ^ 2) := by
        have i1 := sin_ge (B := 0.35) (by norm_num) le_rfl
        have i2 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hgt.le
        rw [hsin] at i2
        norm_num at i1 i2 ⊢
        linarith
      have i3 := direct_mono hg2 hl hc0 le_rfl hs1 hP hQ
      have i4 := far_arith (P := P) hl hG.1 hG.2 hsg hc0 hs1.le hQ0
      rw [hS2] at i4
      exact hdir.trans (i3.trans i4)
  simp only [longCost]
  split_ifs with hlt
  · exact le_min hnear (hdir.trans (direct_mono hg2 hl hc0 hc₀ hlt hP hQ))
  · exact hnear
end
end E99Hoop.Sound
end

section -- E99Hoop.Sound.Turn
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
namespace TurnH
theorem rolle {f f' : ℝ → ℝ} (h : ∀ s : ℝ, HasDerivAt f (f' s) s) {a b : ℝ} (hab : a < b) (ha : f a = 0) (hb : f b = 0) :
    ∃ c : ℝ, a < c ∧ c < b ∧ f' c = 0 := by
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab (fun x _ => (h x).continuousAt.continuousWithinAt) (ha.trans hb.symm) fun x _ => h x
  exact ⟨c, hc.1, hc.2, h0⟩
theorem Chain4.exists_zero {F F1 F2 F3 F4 : ℝ → ℝ} (h : Chain4 F F1 F2 F3 F4) {a b c d f : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdf : d < f) (ha : F a = 0) (hb : F b = 0) (hc : F c = 0) (hd : F d = 0) (hf : F f = 0) : ∃ x : ℝ, F4 x = 0 := by
  obtain ⟨p1, -, u1, z1⟩ := rolle h.d1 hab ha hb
  obtain ⟨p2, l2, u2, z2⟩ := rolle h.d1 hbc hb hc
  obtain ⟨p3, l3, u3, z3⟩ := rolle h.d1 hcd hc hd
  obtain ⟨p4, l4, -, z4⟩ := rolle h.d1 hdf hd hf
  obtain ⟨q1, -, v1, y1⟩ := rolle h.d2 (u1.trans l2) z1 z2
  obtain ⟨q2, m2, v2, y2⟩ := rolle h.d2 (u2.trans l3) z2 z3
  obtain ⟨q3, m3, -, y3⟩ := rolle h.d2 (u3.trans l4) z3 z4
  obtain ⟨r1, -, w1, x1⟩ := rolle h.d3 (v1.trans m2) y1 y2
  obtain ⟨r2, n2, -, x2⟩ := rolle h.d3 (v2.trans m3) y2 y3
  obtain ⟨x, -, -, hx⟩ := rolle h.d4 (w1.trans n2) x1 x2
  exact ⟨x, hx⟩
theorem chain4_poly (c₀ c₁ c₂ c₃ c₄ : ℝ) : Chain4 (fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4)
    (fun x : ℝ => c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 + 4 * c₄ * x ^ 3) (fun x : ℝ => 2 * c₂ + 6 * c₃ * x + 12 * c₄ * x ^ 2)
    (fun x : ℝ => 6 * c₃ + 24 * c₄ * x) (fun _ : ℝ => 24 * c₄) := by
  have p1 : ∀ (c s : ℝ), HasDerivAt (fun x : ℝ => c * x) c s := fun c s => by simpa using (hasDerivAt_id s).const_mul c
  have p2 : ∀ (c s : ℝ), HasDerivAt (fun x : ℝ => c * x ^ 2) (c * (2 * s)) s := fun c s => by
    simpa using (hasDerivAt_pow 2 s).const_mul c
  have p3 : ∀ (c s : ℝ), HasDerivAt (fun x : ℝ => c * x ^ 3) (c * (3 * s ^ 2)) s := fun c s => by
    simpa using (hasDerivAt_pow 3 s).const_mul c
  have p4 : ∀ (c s : ℝ), HasDerivAt (fun x : ℝ => c * x ^ 4) (c * (4 * s ^ 3)) s := fun c s => by
    simpa using (hasDerivAt_pow 4 s).const_mul c
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine ((((p1 c₁ s).const_add c₀).add (p2 c₂ s)).add (p3 c₃ s) |>.add (p4 c₄ s)).congr_deriv ?_
    ring
  · refine ((((p1 (2 * c₂) s).const_add c₁).add (p2 (3 * c₃) s)).add (p3 (4 * c₄) s)).congr_deriv ?_
    ring
  · refine (((p1 (6 * c₃) s).const_add (2 * c₂)).add (p2 (12 * c₄) s)).congr_deriv ?_
    ring
  · exact (p1 (24 * c₄) s).const_add (6 * c₃)
def cub (m a b d u : ℝ) : ℝ :=
  a + (-m / 3 - a / 2 + b - d / 6) * u + (m / 2 - a + b / 2) * u ^ 2 + (d / 6 - b / 2 + a / 2 - m / 6) * u ^ 3
theorem cubic_error {g G1 G2 G3 G4 : ℝ → ℝ} (h : Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, |G4 s| ≤ M) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    g u ≤ cub (g (-1)) (g 0) (g 1) (g 2) u + 3 / 128 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases h0.eq_or_lt with rfl | h0
  · rw [cub]
    linarith
  rcases h1.eq_or_lt with rfl | h1
  · rw [cub]
    linarith
  have hw : 0 < (u + 1) * u * (1 - u) * (2 - u) :=
    mul_pos (mul_pos (mul_pos (by linarith) h0) (by linarith)) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, g u - cub (g (-1)) (g 0) (g 1) (g 2) u = K * ((u + 1) * u * (1 - u) * (2 - u)) :=
    ⟨(g u - cub (g (-1)) (g 0) (g 1) (g 2) u) / ((u + 1) * u * (1 - u) * (2 - u)), (div_mul_cancel₀ _ hw.ne').symm⟩
  generalize hm : g (-1) = m at *
  generalize ha : g 0 = a at *
  generalize hb : g 1 = b at *
  generalize hd : g 2 = d at *
  have hc := h.add (chain4_poly (-a) (-(-m / 3 - a / 2 + b - d / 6) - 2 * K) (-(m / 2 - a + b / 2) + K) (-(d / 6 - b / 2 + a / 2 - m / 6) + 2 * K) (-K))
  obtain ⟨x, hx⟩ := hc.exists_zero (a := -1) (b := 0) (c := u) (d := 1) (f := 2) (by norm_num) h0 h1 (by norm_num)
    (by rw [hm]; ring) (by rw [ha]; ring) (by rw [cub] at hK; linear_combination hK) (by rw [hb]; ring) (by rw [hd]; ring)
  have h3 : K ≤ M / 24 := by
    have h4 := (le_abs_self _).trans (hM x)
    linarith
  have h5 : (u + 1) * u * (1 - u) * (2 - u) ≤ 9 / 16 := by
    have h6 : (u + 1) * u * (1 - u) * (2 - u) = 9 / 16 - (u - 1 / 2) ^ 2 * (5 / 2 - (u - 1 / 2) ^ 2) := by ring
    have h7 : (u - 1 / 2) ^ 2 ≤ 1 := by nlinarith
    rw [h6]
    nlinarith [mul_nonneg (sq_nonneg (u - 1 / 2)) (by linarith : (0 : ℝ) ≤ 5 / 2 - (u - 1 / 2) ^ 2)]
  have h8 : K * ((u + 1) * u * (1 - u) * (2 - u)) ≤ M / 24 * (9 / 16) :=
    (mul_le_mul_of_nonneg_right h3 hw.le).trans (mul_le_mul_of_nonneg_left h5 (by linarith))
  linarith
theorem bernstein_le {a₀ a₁ a₂ a₃ c t : ℝ} (h0 : a₀ ≤ c) (h1 : a₁ ≤ c) (h2 : a₂ ≤ c) (h3 : a₃ ≤ c) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) ^ 3 * a₀ + 3 * ((1 - t) ^ 2 * t) * a₁ + 3 * ((1 - t) * t ^ 2) * a₂ + t ^ 3 * a₃ ≤ c := by
  have s0 : 0 ≤ 1 - t := by linarith
  have e0 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (1 - t) ^ 3)
  have e1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * ((1 - t) ^ 2 * t))
  have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * ((1 - t) * t ^ 2))
  have e3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ t ^ 3)
  have e4 : (1 - t) ^ 3 * c + 3 * ((1 - t) ^ 2 * t) * c + 3 * ((1 - t) * t ^ 2) * c + t ^ 3 * c = c := by ring
  linarith
theorem cubic_le {m a b d c u : ℝ} (ha : a ≤ c) (hb : b ≤ c) (t1 : -2 * m + 33 * a + 6 * b - d ≤ 36 * c) (t2 : -5 * m + 54 * a + 27 * b - 4 * d ≤ 72 * c)
    (t3 : -m + 9 * a + 9 * b - d ≤ 16 * c) (t4 : -4 * m + 27 * a + 54 * b - 5 * d ≤ 72 * c) (t5 : -m + 6 * a + 33 * b - 2 * d ≤ 36 * c)
    (h0 : 0 ≤ u) (h1 : u ≤ 1) : cub m a b d u ≤ c := by
  have k3 : (-m + 9 * a + 9 * b - d) / 16 ≤ c := by linarith
  rcases le_total u (1 / 2) with h | h
  · have k := bernstein_le (t := 2 * u) ha (by linarith : (-2 * m + 33 * a + 6 * b - d) / 36 ≤ c)
      (by linarith : (-5 * m + 54 * a + 27 * b - 4 * d) / 72 ≤ c) k3 (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) k
    rw [cub]
    ring
  · have k := bernstein_le (t := 2 * u - 1) k3 (by linarith : (-4 * m + 27 * a + 54 * b - 5 * d) / 72 ≤ c)
      (by linarith : (-m + 6 * a + 33 * b - 2 * d) / 36 ≤ c) hb (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) k
    rw [cub]
    ring
theorem Chain4.comp_lin {F F1 F2 F3 F4 : ℝ → ℝ} (h : Chain4 F F1 F2 F3 F4) (c₀ c₁ : ℝ) :
    Chain4 (fun s : ℝ => F (c₀ + c₁ * s)) (fun s : ℝ => c₁ * F1 (c₀ + c₁ * s)) (fun s : ℝ => c₁ ^ 2 * F2 (c₀ + c₁ * s))
      (fun s : ℝ => c₁ ^ 3 * F3 (c₀ + c₁ * s)) (fun s : ℝ => c₁ ^ 4 * F4 (c₀ + c₁ * s)) := by
  have key : ∀ {f f' : ℝ → ℝ}, (∀ s : ℝ, HasDerivAt f (f' s) s) → ∀ s : ℝ, HasDerivAt (fun x : ℝ => f (c₀ + c₁ * x)) (c₁ * f' (c₀ + c₁ * s)) s :=
    fun hf s => (hf (c₀ + c₁ * s)).scomp s (hasDerivAt_lin c₀ c₁ s)
  refine ⟨key h.d1, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact ((key h.d2 s).const_mul c₁).congr_deriv (by ring)
  · exact ((key h.d3 s).const_mul (c₁ ^ 2)).congr_deriv (by ring)
  · exact ((key h.d4 s).const_mul (c₁ ^ 3)).congr_deriv (by ring)
theorem le_of_cubicLE {f F1 F2 F3 F4 : ℝ → ℝ} (h : Chain4 f F1 F2 F3 F4) {M : ℝ} (hM : ∀ s : ℝ, |F4 s| ≤ M) (ω₀ c : ℝ) {η : ℝ} (hη : 0 < η)
    (hc : CubicLE (fun j : ℤ => f (ω₀ + η * (j : ℝ))) c) (ω : ℝ) : f ω ≤ c + 3 / 128 * η ^ 4 * M := by
  set j : ℤ := ⌊(ω - ω₀) / η⌋ with hj
  set u : ℝ := (ω - ω₀) / η - (j : ℝ) with hu
  have h0 : 0 ≤ u := by rw [hu]; linarith [Int.floor_le ((ω - ω₀) / η)]
  have h1 : u ≤ 1 := by rw [hu]; linarith [Int.lt_floor_add_one ((ω - ω₀) / η)]
  have hω : ω₀ + η * (j : ℝ) + η * u = ω := by
    rw [hu]
    field_simp
    ring
  have hg := h.comp_lin (ω₀ + η * (j : ℝ)) η
  have k := cubic_error hg (M := η ^ 4 * M) (fun s => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < η ^ 4)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)) h0 h1
  simp only [hω] at k
  have em : ω₀ + η * (j : ℝ) + η * (-1) = ω₀ + η * ((j - 1 : ℤ) : ℝ) := by push_cast; ring
  have ea : ω₀ + η * (j : ℝ) + η * 0 = ω₀ + η * (j : ℝ) := by ring
  have eb : ω₀ + η * (j : ℝ) + η * 1 = ω₀ + η * ((j + 1 : ℤ) : ℝ) := by push_cast; ring
  have ed : ω₀ + η * (j : ℝ) + η * 2 = ω₀ + η * ((j + 2 : ℤ) : ℝ) := by push_cast; ring
  rw [em, ea, eb, ed] at k
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hc j
  have k6 := cubic_le k0 (hc (j + 1)).1 k1 k2 k3 k4 k5 h0 h1
  linarith
theorem Chain4.const_mul {F F1 F2 F3 F4 : ℝ → ℝ} (h : Chain4 F F1 F2 F3 F4) (c : ℝ) : Chain4 (fun s : ℝ => c * F s) (fun s : ℝ => c * F1 s)
    (fun s : ℝ => c * F2 s) (fun s : ℝ => c * F3 s) (fun s : ℝ => c * F4 s) :=
  ⟨fun s => (h.d1 s).const_mul c, fun s => (h.d2 s).const_mul c, fun s => (h.d3 s).const_mul c, fun s => (h.d4 s).const_mul c⟩
theorem Chain4.congr {F F1 F2 F3 F4 H : ℝ → ℝ} (h : Chain4 F F1 F2 F3 F4) (e : ∀ s : ℝ, H s = F s) : Chain4 H F1 F2 F3 F4 := by
  rw [show H = F from funext e]
  exact h
theorem exists_polar (v : R2d) : ∃ φ : ℝ, v = ‖v‖ • e φ := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, by simp⟩
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    obtain ⟨φ, -, hφ⟩ := exists_e_eq (v := ‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    exact ⟨φ, by rw [← hφ, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
theorem step_rigid {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (O : R2d) (t₀ x θ y κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (θ - κ) ≤ ρ ^ 2) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => stepU ws (s + t₀) (O + (x • e (s + θ) + y • e (s + κ)))) F1 F2 F3 F4 ∧
      ∀ s : ℝ, |F4 s| ≤ C.d4 ρ := by
  obtain ⟨φ, hφ⟩ := exists_polar (x • e θ + y • e κ)
  have hr : ‖x • e θ + y • e κ‖ ≤ ρ := by
    refine le_of_sq_le_sq ?_ hρ
    refine le_trans (le_of_eq ?_) h
    rw [norm_add_sq_real, norm_e_mul, norm_e_mul, sq_abs, sq_abs, inner_smul_left, inner_smul_right, inner_e_e]
    simp only [conj_trivial]
    ring
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := stepU_chain hF O t₀ φ (σ := 1) (τ := 1) (by simp) (by simp) (norm_nonneg (x • e θ + y • e κ))
  refine ⟨F1, F2, F3, F4, hc.congr fun s => ?_, fun s => (hb s).trans (d4_mono hF (norm_nonneg _) hr)⟩
  have h1 : x • e (s + θ) + y • e (s + κ) = ‖x • e θ + y • e κ‖ • e (φ + 1 * s) := by
    rw [one_mul, ← rot_e s φ, ← rot_smul, ← hφ, rot_add, rot_smul, rot_smul, rot_e, rot_e, add_comm θ, add_comm κ]
  rw [h1, one_mul, add_comm s]
def rho (R : ℝ) : ℝ := √(R ^ 2 + √3 / 2 * √(R ^ 2 - 1 / 4))
theorem radii {R x B : ℝ} (hR0 : 0 < R) (hR : R ≤ 1) (hB : 0 ≤ Real.sin B) (hc : 1 / 2 ≤ Real.cos B) (hx : x ^ 2 + Real.cos B ^ 2 = R ^ 2) :
    x ^ 2 + 1 / 4 - |x| * Real.sin B ≤ (1 / 2) ^ 2 ∧ x ^ 2 + 1 / 4 + |x| * Real.sin B ≤ rho R ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq B
  have h2 : 1 / 4 ≤ Real.cos B ^ 2 := by nlinarith
  have hx0 := abs_nonneg x
  have hxx := sq_abs x
  have hR2 : R ^ 2 ≤ 1 := by nlinarith
  constructor
  · have h3 : |x| ≤ Real.sin B := abs_le_of_sq_le_sq (by linarith) hB
    nlinarith
  · have h4 : |x| ≤ √(R ^ 2 - 1 / 4) := Real.le_sqrt_of_sq_le (by linarith)
    have h5 : Real.sin B ≤ √3 / 2 := by
      have h6 : Real.sin B ≤ √(3 / 4) := Real.le_sqrt_of_sq_le (by linarith)
      rwa [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h6
    have h7 := mul_le_mul h4 h5 hB (Real.sqrt_nonneg _)
    rw [rho, Real.sq_sqrt (by positivity)]
    linarith
theorem side_turn {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (O : R2d) (θ : ℝ) {R x B : ℝ} (hR0 : 0 < R) (hR : R ≤ 1)
    (hB : 0 ≤ Real.sin B) (hc : 1 / 2 ≤ Real.cos B) (hx : x ^ 2 + Real.cos B ^ 2 = R ^ 2) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => sideVal ws (O + x • e (s + θ)) (s + θ + π / 2) B) F1 F2 F3 F4 ∧
      ∀ s : ℝ, |F4 s| ≤ C.d4 (1 / 2) + C.d4 (rho R) := by
  obtain ⟨r1, r2⟩ := radii hR0 hR hB hc hx
  have hρ : 0 ≤ rho R := Real.sqrt_nonneg _
  have c1 : Real.cos (θ - (θ + π / 2 - B)) = Real.sin B := by
    rw [show θ - (θ + π / 2 - B) = -(π / 2 - B) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have c2 : Real.cos (θ - (θ + π / 2 + B)) = -Real.sin B := by
    rw [show θ - (θ + π / 2 + B) = -(B + π / 2) by ring, Real.cos_neg, Real.cos_add_pi_div_two]
  have key : ∀ P Q : ℝ, 0 ≤ P → 0 ≤ Q → x ^ 2 + 1 / 4 - x * Real.sin B ≤ P ^ 2 → x ^ 2 + 1 / 4 + x * Real.sin B ≤ Q ^ 2 →
      ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => sideVal ws (O + x • e (s + θ)) (s + θ + π / 2) B) F1 F2 F3 F4 ∧
        ∀ s : ℝ, |F4 s| ≤ C.d4 P + C.d4 Q := by
    intro P Q hP hQ kP kQ
    obtain ⟨a1, a2, a3, a4, ha, ba⟩ := step_rigid hF O (θ + π / 2 + B) x θ (-(1 / 2)) (θ + π / 2 - B) hP (by rw [c1]; linarith)
    obtain ⟨b1, b2, b3, b4, hb, bb⟩ := step_rigid hF O (θ + π / 2 + B) x θ (1 / 2) (θ + π / 2 - B) hQ (by rw [c1]; linarith)
    obtain ⟨p1, p2, p3, p4, hp, bp⟩ := step_rigid hF O (θ + π / 2 - B) x θ (-(1 / 2)) (θ + π / 2 + B) hQ (by rw [c2]; linarith)
    obtain ⟨q1, q2, q3, q4, hq, bq⟩ := step_rigid hF O (θ + π / 2 - B) x θ (1 / 2) (θ + π / 2 + B) hP (by rw [c2]; linarith)
    refine ⟨_, _, _, _, ((((ha.add hb).add hp).add hq).const_mul (1 / 2)).congr fun s => ?_, fun s => ?_⟩
    · have e1 : s + θ + π / 2 + B = s + (θ + π / 2 + B) := by ring
      have e2 : s + θ + π / 2 - B = s + (θ + π / 2 - B) := by ring
      have m1 : ∀ v w : R2d, O + (v + (-(1 / 2 : ℝ)) • w) = O + v - (1 / 2 : ℝ) • w := fun v w => by rw [neg_smul]; abel
      have m2 : ∀ v w : R2d, O + (v + (1 / 2 : ℝ) • w) = O + v + (1 / 2 : ℝ) • w := fun v w => by abel
      simp only [sideVal, e1, e2, m1, m2]
      ring
    · have w1 := ba s
      have w2 := bb s
      have w3 := bp s
      have w4 := bq s
      rw [abs_le] at w1 w2 w3 w4 ⊢
      constructor <;> linarith
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at r1 r2
    exact key _ _ (by norm_num) hρ r1 r2
  · rw [abs_of_nonpos h] at r1 r2
    obtain ⟨F1, F2, F3, F4, hF', hb⟩ := key _ _ hρ (by norm_num) (by linarith : x ^ 2 + 1 / 4 - x * Real.sin B ≤ rho R ^ 2)
      (by linarith : x ^ 2 + 1 / 4 + x * Real.sin B ≤ (1 / 2) ^ 2)
    exact ⟨F1, F2, F3, F4, hF', fun s => (hb s).trans (add_comm _ _).le⟩
theorem circSum_turn {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (O : R2d) {α A₁ A₂ A₃ : ℝ} (hs : AngleShape α A₁ A₂ A₃) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun ω : ℝ => circSum (tablePhi ws) O ω α A₁ A₃) F1 F2 F3 F4 ∧ ∀ s : ℝ, |F4 s| ≤ C.d4tot (circR α) := by
  obtain ⟨-, -, hR0, hR, -⟩ := hs.basic
  obtain ⟨s1, s2, s3⟩ := hs.side
  have side : ∀ A θ : ℝ, 1 / 2 ≤ circR α * Real.sin A ∧ circR α * Real.sin A ≤ 1 → ∃ F1 F2 F3 F4 : ℝ → ℝ,
      Chain4 (fun s : ℝ => sideVal ws (O + (circR α * Real.cos A) • e (s + θ)) (s + θ + π / 2) (Real.arccos (circR α * Real.sin A))) F1 F2 F3 F4 ∧
        ∀ s : ℝ, |F4 s| ≤ C.d4 (1 / 2) + C.d4 (rho (circR α)) := by
    intro A θ hA
    obtain ⟨h0, h1, -, hcos⟩ := arccos_side hA.1 hA.2
    refine side_turn hF O θ hR0 hR (Real.sin_nonneg_of_nonneg_of_le_pi h0 (Real.arccos_le_pi _)) (by rw [hcos]; exact hA.1) ?_
    rw [hcos]
    linear_combination circR α ^ 2 * Real.sin_sq_add_cos_sq A
  obtain ⟨-, -, b1, c1⟩ := arccos_side s1.1 s1.2
  obtain ⟨-, -, b2, c2⟩ := arccos_side s2.1 s2.2
  obtain ⟨-, -, b3, c3⟩ := arccos_side s3.1 s3.2
  obtain ⟨u1, u2, u3, u4, hu, bu⟩ := side A₃ A₃ s3
  obtain ⟨v1, v2, v3, v4, hv, bv⟩ := side A₁ (2 * A₃ + A₁) s1
  obtain ⟨w1, w2, w3, w4, hw, bw⟩ := side A₂ (2 * A₃ + 2 * A₁ + A₂) s2
  refine ⟨_, _, _, _, ((hu.add hv).add hw).congr fun ω => ?_, fun s => ?_⟩
  · rw [circSum_sides ws O ω α hs.2.2.2.2 b1 b2 b3 c1 c2 c3]
    simp only [← add_assoc]
  · have h1 := bu s
    have h2 := bv s
    have h3 := bw s
    rw [abs_le] at h1 h2 h3 ⊢
    rw [StepConst.d4tot]
    rw [rho] at h1 h2 h3
    constructor <;> linarith
end TurnH
theorem turnLemma {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) : TurnLemma ws C := by
  intro α A₁ A₂ ω₀ c O n hn hs hcub ω
  obtain ⟨F1, F2, F3, F4, hF, hb⟩ := TurnH.circSum_turn (StepBounds.four hC) O hs
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hη : 0 < 2 * π / (n : ℝ) := by have := Real.pi_pos; positivity
  have he : ∀ j : ℤ, ω₀ + 2 * π * (j : ℝ) / (n : ℝ) = ω₀ + 2 * π / (n : ℝ) * (j : ℝ) := fun j => by ring
  simp only [he] at hcub
  exact TurnH.le_of_cubicLE hF hb ω₀ c hη hcub ω
theorem nclaim_of_grid {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hP : PositionLemma ws) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) :
    ∀ (a b₁ b₂ : ℕ) (m : ℝ), 3 * a + b₁ + b₂ ≤ 3 * 2 ^ 20 → GridMargin ws C a b₁ b₂ m → NClaim (tablePhi ws) a b₁ b₂ m := by
  rintro a b₁ b₂ m hab ⟨n, c, hn, ⟨ω₀, hg⟩, hm⟩ O ω
  have hpi := Real.pi_pos
  have h0 : ∀ k : ℕ, 0 ≤ ang k := fun k => by rw [ang]; positivity
  have h1 : 3 * ang a + ang b₁ + ang b₂ ≤ π / 2 := by
    have h2 : (3 * (a : ℝ) + (b₁ : ℝ) + (b₂ : ℝ)) / 2 ^ 20 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hab
    have h3 : 3 * ang a + ang b₁ + ang b₂ = π / 6 * ((3 * (a : ℝ) + (b₁ : ℝ) + (b₂ : ℝ)) / 2 ^ 20) := by
      simp only [ang]
      ring
    rw [h3]
    nlinarith
  generalize hα : π / 6 + ang a = α at *
  generalize hA₁ : α + ang b₁ = A₁ at *
  generalize hA₂ : α + ang b₂ = A₂ at *
  have ha := h0 a
  have hb1 := h0 b₁
  have hb2 := h0 b₂
  have hs : AngleShape α A₁ A₂ (π - A₁ - A₂) := ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩
  refine (hP hws α A₁ A₂ ω (excess α A₁ A₂ - m) (fun x y hx hy => ?_) O).trans le_rfl
  have hcub : CubicLE (fun j : ℤ => circSum (tablePhi (ws.map changed)) (gridPt x y) (ω₀ + 2 * π * (j : ℝ) / (n : ℝ)) α A₁ (π - A₁ - A₂))
      (c + excess α A₁ A₂) := by
    intro j
    obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hg x y hx hy j
    simp only [gridVal] at k0 k1 k2 k3 k4 k5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have h4 := turnLemma hC α A₁ A₂ ω₀ _ (gridPt x y) n hn hs hcub ω
  linarith
end
end E99Hoop.Sound
end

section -- Erdos99Lean.DiscBudget
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem sublevelCore_dist_eq (A : Finset R2d) (x : R2d) (r : ℝ) :
    sublevelCore A (fun v => dist v x) r = coreDisc A x r := by
  ext v
  simp only [mem_sublevelCore, mem_coreDisc]
theorem touchedEdges_dist_subset (A : Finset R2d) (x : R2d) (a b : ℝ) :
    touchedEdges A (fun v => dist v x) a b ⊆ discEdges A x b := by
  intro e he
  unfold touchedEdges at he
  rw [Finset.mem_filter] at he
  obtain ⟨y, hy, hyb⟩ := he.2.1
  exact (mem_discEdges A x b e).2 ⟨he.1, y, hy, hyb⟩
theorem coarea_disc (A : Finset R2d) (x : R2d) (a b : ℝ) :
    ∫ r in a..b, ((edgesLeaving A (coreDisc A x r)).card : ℝ) ≤ ((discEdges A x b).card : ℝ) := by
  have h := coarea_sublevel A (fun v => dist v x) (lipschitz_dist_pt x) a b
  simp only [sublevelCore_dist_eq] at h
  have hsub : ((touchedEdges A (fun v => dist v x) a b).card : ℝ) ≤ ((discEdges A x b).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (touchedEdges_dist_subset A x a b)
  linarith
theorem disc_budget (A : Finset R2d) (x : R2d) (a b : ℝ) (hab : a ≤ b) (K : ℝ)
    (hK : ∀ r ∈ Set.Ioo a b, K ≤ 2 * ((edgesLeaving A (coreDisc A x r)).card : ℝ)) :
    (b - a) * K ≤ 2 * ((discEdges A x b).card : ℝ) := by
  have hcut : ∀ r ∈ Set.Ioo a b, K / 2 ≤ ((edgesLeaving A (coreDisc A x r)).card : ℝ) := by
    intro r hr
    have := hK r hr
    linarith
  have hg : IntervalIntegrable (fun r => ((edgesLeaving A (coreDisc A x r)).card : ℝ))
      MeasureTheory.volume a b := by
    have h := intervalIntegrable_card_edgesLeaving A (fun v => dist v x) a b
    simpa only [sublevelCore_dist_eq] using h
  have hint := intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const hg hcut
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have h2 := coarea_disc A x a b
  linarith
theorem IsPinned.disc_faces_sharp {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2)
    (hne : 𝓨.Nonempty) :
    ρ / 2 * (6 + ∑ Y ∈ 𝓨,
      ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4)) ≤
      2 * ((discEdges A x ρ).card : ℝ) := by
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  have hcore : ∀ Y ∈ 𝓨, ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y,
      ∀ z ∈ e, Erdos99.toC.symm z ∈ core A := fun Y _ e he z hz =>
    Erdos99.mem_cVerts.1 (hPl.mem_V e (bdryEdges_subset _ Y he) z hz)
  obtain ⟨Y0, hY0⟩ := hne
  have h4 := four_le_sideLen_of_bounded hsep htf (h𝓨 Y0 hY0).1 (h𝓨 Y0 hY0).2.1
  have h2 := sideLen_le_two_mul_card_bdryEdges hPl (h𝓨 Y0 hY0).1
  obtain ⟨e0, he0⟩ := Finset.card_pos.1 (by omega :
    0 < (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y0).card)
  have hK : ∀ r ∈ Set.Ioo (ρ / 2) ρ, (6 + ∑ Y ∈ 𝓨,
      ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4)) ≤
      2 * ((edgesLeaving A (coreDisc A x r)).card : ℝ) := by
    intro r hr
    have hSC : coreDisc A x r ⊆ core A := fun v hv => ((mem_coreDisc A x r v).1 hv).1
    have hST : ∀ p ∈ coreDisc A x r, p ∉ diamPoints A := by
      intro p hp hpT
      have h1 : dist p x < r := ((mem_coreDisc A x r p).1 hp).2
      have h2 := hT p hpT
      rw [dist_comm] at h2
      linarith [hr.2]
    have hin : ∀ Y ∈ 𝓨, ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y,
        ∀ z ∈ e, Erdos99.toC.symm z ∈ coreDisc A x r := by
      intro Y hY e he z hz
      exact (mem_coreDisc A x r _).2
        ⟨hcore Y hY e he z hz, by linarith [(h𝓨 Y hY).2.2 e he z hz, hr.1]⟩
    have hSne : (coreDisc A x r).Nonempty := ⟨_, hin Y0 hY0 e0 he0 e0.out.1 (Sym2.out_fst_mem e0)⟩
    have h := hA.cut_ineq_faces hsep htf (coreDisc A x r) hSne hSC hST 𝓨 (fun Y hY => (h𝓨 Y hY).1)
    have hR' : ((6 + ∑ F ∈ 𝓨, (sideLenIn A (coreDisc A x r) F : ℤ) - 4 * (𝓨.card : ℤ) : ℤ) : ℝ) ≤
        ((2 * ((edgesLeaving A (coreDisc A x r)).card : ℤ) : ℤ) : ℝ) := Int.cast_le.2 h
    push_cast at hR'
    have heq : ∑ Y ∈ 𝓨, (sideLenIn A (coreDisc A x r) Y : ℝ) =
        ∑ Y ∈ 𝓨, (sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) :=
      Finset.sum_congr rfl fun Y hY => by
        rw [sideLenIn_eq_sideLen_of_bdry hsep (h𝓨 Y hY).1 (hin Y hY)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hb := disc_budget A x (ρ / 2) ρ (by linarith) _ hK
  have e : ρ - ρ / 2 = ρ / 2 := by ring
  rw [e] at hb
  exact hb
theorem IsPinned.disc_faces {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 (4 * ((discEdges A x ρ).card : ℝ) / ρ - 6) := by
  rcases 𝓨.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    exact le_max_left _ _
  have h := hA.disc_faces_sharp hsep htf x ρ hρ hT 𝓨 h𝓨 hne
  refine le_max_of_le_right ?_
  rw [le_sub_iff_add_le, le_div_iff₀ hρ]
  linarith
theorem three_le_card_of_two_le_card_sym2 {α : Type*} (V : Finset α) (E : Finset (Sym2 α))
    (hd : ∀ e ∈ E, ¬ e.IsDiag) (hV : ∀ e ∈ E, ∀ z ∈ e, z ∈ V) (h : 2 ≤ E.card) : 3 ≤ V.card := by
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.1 h
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := fun h => hd _ he1 (Sym2.mk_isDiag_iff.2 h)
      have hcd : c ≠ d := fun h => hd _ he2 (Sym2.mk_isDiag_iff.2 h)
      have ha := hV _ he1 a (Sym2.mem_mk_left a b)
      have hb := hV _ he1 b (Sym2.mem_mk_right a b)
      have hc := hV _ he2 c (Sym2.mem_mk_left c d)
      have hd' := hV _ he2 d (Sym2.mem_mk_right c d)
      have key : ∃ y ∈ V, y ≠ a ∧ y ≠ b := by
        by_cases hca : c = a
        · subst hca
          exact ⟨d, hd', fun h => hcd h.symm, fun hdb => hne (by rw [hdb])⟩
        · by_cases hcb : c = b
          · subst hcb
            exact ⟨d, hd', fun hda => hne (by rw [hda, Sym2.eq_swap]), fun h => hcd h.symm⟩
          · exact ⟨c, hc, hca, hcb⟩
      obtain ⟨y, hy, hya, hyb⟩ := key
      have hsub : ({a, b, y} : Finset α) ⊆ V := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3 : ({a, b, y} : Finset α).card = 3 :=
        Finset.card_eq_three.2 ⟨a, b, y, hab, hya.symm, hyb.symm, rfl⟩
      have := Finset.card_le_card hsub
      omega
theorem card_discEdges_add_four_le {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (x : R2d) (ρ : ℝ) (h2 : 2 ≤ (discEdges A x ρ).card) :
    (discEdges A x ρ).card + 4 ≤ 2 * (coreDisc A x (ρ + 1)).card := by
  have hsubA : coreDisc A x (ρ + 1) ⊆ A := fun v hv => core_subset A ((mem_coreDisc A x _ v).1 hv).1
  have hends : ∀ e ∈ discEdges A x ρ, ∃ p q : R2d, e = s(p, q) ∧ p ∈ core (coreDisc A x (ρ + 1)) ∧
      q ∈ core (coreDisc A x (ρ + 1)) ∧ dist p q = 1 := by
    intro e he
    obtain ⟨heU, y, hy, hyx⟩ := (mem_discEdges A x ρ e).1 he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e heU
    have hqp : dist q p = 1 := by rw [dist_comm]; exact hpq
    have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, hqp⟩
    have key : dist p x < ρ + 1 ∧ dist q x < ρ + 1 := by
      rcases Sym2.mem_iff.1 hy with h | h
      · rw [h] at hyx
        exact ⟨by linarith, by linarith [dist_triangle q p x]⟩
      · rw [h] at hyx
        exact ⟨by linarith [dist_triangle p q x], by linarith⟩
    have hpW : p ∈ coreDisc A x (ρ + 1) := (mem_coreDisc A x _ p).2 ⟨hpC, key.1⟩
    have hqW : q ∈ coreDisc A x (ρ + 1) := (mem_coreDisc A x _ q).2 ⟨hqC, key.2⟩
    exact ⟨p, q, rfl, (mem_core _ p).2 ⟨hpW, q, hqW, hpq⟩, (mem_core _ q).2 ⟨hqW, p, hpW, hqp⟩, hpq⟩
  have h3 : 3 ≤ (core (coreDisc A x (ρ + 1))).card := by
    refine three_le_card_of_two_le_card_sym2 _ (discEdges A x ρ) ?_ ?_ h2
    · intro e he hdiag
      obtain ⟨p, q, rfl, -, -, hpq⟩ := hends e he
      have hpq' : p = q := Sym2.mk_isDiag_iff.1 hdiag
      rw [hpq', dist_self] at hpq
      exact zero_ne_one hpq
    · intro e he z hz
      obtain ⟨p, q, rfl, hp, hq, -⟩ := hends e he
      rcases Sym2.mem_iff.1 hz with h | h
      · rw [h]
        exact hp
      · rw [h]
        exact hq
  have hsep' : ∀ p ∈ coreDisc A x (ρ + 1), ∀ q ∈ coreDisc A x (ρ + 1), p ≠ q → 1 ≤ dist p q :=
    fun p hp q hq hpq => hsep p (hsubA hp) q (hsubA hq) hpq
  have htf' : TriangleFree (coreDisc A x (ρ + 1)) := by
    intro hX
    apply htf
    obtain ⟨p, hp, q, hq, r, hr, h⟩ := hX
    exact ⟨p, hsubA hp, q, hsubA hq, r, hsubA hr, h⟩
  have hedge := card_unitEdges_add_four_le _ hsep' htf' h3
  have hcore := card_core_le (coreDisc A x (ρ + 1))
  have hsubE : discEdges A x ρ ⊆ unitEdges (coreDisc A x (ρ + 1)) := by
    intro e he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := hends e he
    rw [mk_mem_unitEdges]
    exact ⟨core_subset _ hp, core_subset _ hq, hpq⟩
  have hdisc := Finset.card_le_card hsubE
  omega
theorem card_coreDisc_le {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (x : R2d) (r : ℝ) (hr : 0 ≤ r) :
    ((coreDisc A x r).card : ℝ) ≤ Real.pi / (2 * Real.sqrt 3) * (2 * r + 2) ^ 2 := by
  have hsub : coreDisc A x r ⊆ A := fun v hv => core_subset A ((mem_coreDisc A x r v).1 hv).1
  have h := E99.DensityBound.card_le_density_mul_sq (coreDisc A x r)
    (fun p hp q hq hpq => hsep p (hsub hp) q (hsub hq) hpq)
  have hd : Metric.diam ((coreDisc A x r : Finset R2d) : Set R2d) ≤ 2 * r := by
    apply Metric.diam_le_of_forall_dist_le (by linarith)
    intro p hp q hq
    have h1 := ((mem_coreDisc A x r p).1 (Finset.mem_coe.1 hp)).2
    have h2 := ((mem_coreDisc A x r q).1 (Finset.mem_coe.1 hq)).2
    have h3 := dist_triangle p x q
    rw [dist_comm x q] at h3
    linarith
  have hd0 : 0 ≤ Metric.diam ((coreDisc A x r : Finset R2d) : Set R2d) := Metric.diam_nonneg
  have hc : 0 ≤ Real.pi / (2 * Real.sqrt 3) := by positivity
  have hsq : (Metric.diam ((coreDisc A x r : Finset R2d) : Set R2d) + 2) ^ 2 ≤ (2 * r + 2) ^ 2 := by
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_left hsq hc)
theorem pi_div_two_sqrt_three_le : Real.pi / (2 * Real.sqrt 3) ≤ 907 / 1000 := by
  have hpi : Real.pi < 3927 / 1250 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  have hs : (433 / 250 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs0 : 0 < 2 * Real.sqrt 3 := by positivity
  rw [div_le_iff₀ hs0]
  linarith
theorem card_coreDisc_le_num {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (x : R2d) (r : ℝ) (hr : 0 ≤ r) :
    ((coreDisc A x r).card : ℝ) ≤ 907 / 250 * (r + 1) ^ 2 := by
  have h := card_coreDisc_le hsep x r hr
  have h0 : 0 ≤ (2 * r + 2) ^ 2 := sq_nonneg _
  have h1 : Real.pi / (2 * Real.sqrt 3) * (2 * r + 2) ^ 2 ≤ 907 / 1000 * (2 * r + 2) ^ 2 :=
    mul_le_mul_of_nonneg_right pi_div_two_sqrt_three_le h0
  nlinarith
theorem IsPinned.disc_faces_packing {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ρ * ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      3628 / 125 * (ρ + 2) ^ 2 - 6 * ρ - 16 := by
  rcases 𝓨.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty, mul_zero]
    nlinarith [sq_nonneg ρ]
  have h := hA.disc_faces_sharp hsep htf x ρ hρ hT 𝓨 h𝓨 hne
  rcases le_or_gt 2 (discEdges A x ρ).card with h2 | h2
  · have hE := card_discEdges_add_four_le hsep htf x ρ h2
    have hE' : ((discEdges A x ρ).card : ℝ) + 4 ≤ 2 * ((coreDisc A x (ρ + 1)).card : ℝ) := by
      exact_mod_cast hE
    have hN := card_coreDisc_le_num hsep x (ρ + 1) (by linarith)
    have e : (ρ + 1 + 1) ^ 2 = (ρ + 2) ^ 2 := by ring
    rw [e] at hN
    nlinarith
  · have h1 : (discEdges A x ρ).card ≤ 1 := by omega
    have hE : ((discEdges A x ρ).card : ℝ) ≤ 1 := by exact_mod_cast h1
    nlinarith [sq_nonneg ρ]
theorem IsPinned.disc_faces_le {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      30 * ρ + 111 + 101 / ρ := by
  have h := hA.disc_faces_packing hsep htf x ρ hρ hT 𝓨 h𝓨
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have e : 30 * ρ + 111 + 101 / ρ = (30 * ρ ^ 2 + 111 * ρ + 101) / ρ := by
    field_simp
  rw [e, le_div_iff₀ hρ]
  nlinarith [sq_nonneg ρ]
theorem IsPinned.disc_faces_le_32 {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 1 ≤ ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 211 := by
  have hρ0 : 0 < ρ := by linarith
  have h := hA.disc_faces_packing hsep htf x ρ hρ0 hT 𝓨 h𝓨
  have hgoal : (∑ Y ∈ 𝓨,
      ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4)) * ρ ≤
      (32 * ρ + 211) * ρ := by
    nlinarith
  exact le_of_mul_le_mul_right hgoal hρ0
theorem IsPinned.disc_faces_le_walls2 {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 7 ≤ ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 96 + 72 / ρ := by
  have hρ0 : 0 < ρ := by linarith
  have h := hA.disc_faces_packing hsep htf x ρ hρ0 hT 𝓨 h𝓨
  have hρne : ρ ≠ 0 := hρ0.ne'
  have e : 32 * ρ + 96 + 72 / ρ = (32 * ρ ^ 2 + 96 * ρ + 72) / ρ := by
    field_simp
  have hsq : 7 * ρ ≤ ρ ^ 2 := by nlinarith
  rw [e, le_div_iff₀ hρ0]
  nlinarith
theorem IsNormalForm.disc_faces {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 (4 * ((discEdges A x ρ).card : ℝ) / ρ - 6) :=
  hA.isPinned.disc_faces hsep htf x ρ hρ hT 𝓨 h𝓨
theorem IsNormalForm.disc_faces_le {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : R2d) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      30 * ρ + 111 + 101 / ρ :=
  hA.isPinned.disc_faces_le hsep htf x ρ hρ hT 𝓨 h𝓨
theorem IsMinimalOptimum.disc_faces {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) (x : R2d)
    (ρ : ℝ) (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 (4 * ((discEdges A x ρ).card : ℝ) / ρ - 6) :=
  h.isNormalForm.disc_faces h.isOptimal.sep h.triangleFree x ρ hρ hT 𝓨 h𝓨
theorem IsMinimalOptimum.disc_faces_le {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) (x : R2d)
    (ρ : ℝ) (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      30 * ρ + 111 + 101 / ρ :=
  h.isNormalForm.disc_faces_le h.isOptimal.sep h.triangleFree x ρ hρ hT 𝓨 h𝓨
theorem IsMinimalOptimum.disc_faces_le_walls2 {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (x : R2d) (ρ : ℝ) (hρ : 7 ≤ ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 96 + 72 / ρ :=
  h.isNormalForm.isPinned.disc_faces_le_walls2 h.isOptimal.sep h.triangleFree x ρ hρ hT 𝓨 h𝓨
end Erdos99Lean
end

section -- Erdos99Lean.OuterWalk
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem two_mul_dist_le_card_orbit {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d e : ℂ × ℂ} (hd : d ∈ darts V E)
    (he : Reach (faceSucc V E) d e) {y : ℂ} (hy : y ∈ segment ℝ d.1 d.2) :
    2 * dist y e.2 ≤ ((orbitIn (faceSucc V E) (darts V E) d).card : ℝ) := by
  obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hP) (faceSucc_injOn hP) hd
  have hper : d ∈ Function.periodicPts (faceSucc V E) := Function.mk_mem_periodicPts hm0 hm0d
  have hLpos : 0 < Function.minimalPeriod (faceSucc V E) d :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hLd : (faceSucc V E)^[Function.minimalPeriod (faceSucc V E) d] d = d :=
    Function.iterate_minimalPeriod
  have hD : ∀ k, (faceSucc V E)^[k] d ∈ darts V E := fun k => (faceSucc_mapsTo hP).iterate k hd
  have hfst : ∀ k, ((faceSucc V E)^[k + 1] d).1 = ((faceSucc V E)^[k] d).2 := by
    intro k
    rw [Function.iterate_succ_apply']
    exact faceSucc_fst V E _
  have hstep : ∀ k, dist ((faceSucc V E)^[k] d).2 ((faceSucc V E)^[k + 1] d).2 = 1 := by
    intro k
    rw [← hfst k]
    exact hunit _ _ ((mem_darts hP).1 (hD (k + 1)))
  have hfwd : ∀ k : ℕ, dist y ((faceSucc V E)^[k] d).2 ≤ dist y d.2 + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := dist_triangle y ((faceSucc V E)^[k] d).2 ((faceSucc V E)^[k + 1] d).2
      rw [hstep k] at this
      push_cast
      linarith
  have hbwd : ∀ i k : ℕ, k + i + 1 = Function.minimalPeriod (faceSucc V E) d →
      dist y ((faceSucc V E)^[k] d).2 ≤ dist y d.1 + i := by
    intro i
    induction i with
    | zero =>
      intro k hk
      have h2 : k + 1 = Function.minimalPeriod (faceSucc V E) d := by omega
      rw [← hfst k, h2, hLd]
      simp
    | succ i ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      have := dist_triangle y ((faceSucc V E)^[k + 1] d).2 ((faceSucc V E)^[k] d).2
      rw [dist_comm ((faceSucc V E)^[k + 1] d).2, hstep k] at this
      push_cast
      linarith
  obtain ⟨n, rfl⟩ := he
  have hmL : n % Function.minimalPeriod (faceSucc V E) d < Function.minimalPeriod (faceSucc V E) d :=
    Nat.mod_lt _ hLpos
  have hme : (faceSucc V E)^[n % Function.minimalPeriod (faceSucc V E) d] d = (faceSucc V E)^[n] d :=
    Function.iterate_mod_minimalPeriod_eq
  rw [← hme]
  have h1 := hfwd (n % Function.minimalPeriod (faceSucc V E) d)
  have h2 := hbwd (Function.minimalPeriod (faceSucc V E) d - 1 -
    n % Function.minimalPeriod (faceSucc V E) d) (n % Function.minimalPeriod (faceSucc V E) d)
    (by omega)
  have h3 : dist d.1 y + dist y d.2 = 1 := by
    rw [dist_add_dist_of_mem_segment hy]
    exact hunit _ _ ((mem_darts hP).1 hd)
  have hcard : Function.minimalPeriod (faceSucc V E) d ≤
      (orbitIn (faceSucc V E) (darts V E) d).card := by
    have := Finset.card_le_card_of_injOn (s := Finset.range (Function.minimalPeriod (faceSucc V E) d))
      (t := orbitIn (faceSucc V E) (darts V E) d) (fun k => (faceSucc V E)^[k] d)
      (by
        intro k _
        exact mem_orbitIn.2 ⟨hD k, k, rfl⟩)
      (by
        rw [Finset.coe_range]
        exact Function.iterate_injOn_Iio_minimalPeriod)
    rwa [Finset.card_range] at this
  have hcard' : (Function.minimalPeriod (faceSucc V E) d : ℝ) ≤
      ((orbitIn (faceSucc V E) (darts V E) d).card : ℝ) := by exact_mod_cast hcard
  have hLm : ((Function.minimalPeriod (faceSucc V E) d - 1 -
      n % Function.minimalPeriod (faceSucc V E) d : ℕ) : ℝ) +
      ((n % Function.minimalPeriod (faceSucc V E) d : ℕ) : ℝ) + 1 =
      (Function.minimalPeriod (faceSucc V E) d : ℝ) := by
    exact_mod_cast (show Function.minimalPeriod (faceSucc V E) d - 1 -
      n % Function.minimalPeriod (faceSucc V E) d + n % Function.minimalPeriod (faceSucc V E) d + 1 =
      Function.minimalPeriod (faceSucc V E) d by omega)
  rw [dist_comm d.1 y] at h3
  linarith
theorem two_mul_dist_le_card_orbit' {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d e : ℂ × ℂ} (hd : d ∈ darts V E)
    (he : Reach (faceSucc V E) d e) {y : ℂ} (hy : y ∈ segment ℝ d.1 d.2) {z : ℂ}
    (hz : z = e.1 ∨ z = e.2) :
    2 * dist y z ≤ ((orbitIn (faceSucc V E) (darts V E) d).card : ℝ) := by
  rcases hz with rfl | rfl
  · obtain ⟨n, rfl⟩ := he
    obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hP) (faceSucc_injOn hP) hd
    have hpred : (faceSucc V E)^[n + m0 - 1 + 1] d = (faceSucc V E)^[n] d := by
      rw [show n + m0 - 1 + 1 = n + m0 by omega, Function.iterate_add_apply, hm0d]
    have h1 : ((faceSucc V E)^[n] d).1 = ((faceSucc V E)^[n + m0 - 1] d).2 := by
      rw [← hpred, Function.iterate_succ_apply']
      rfl
    rw [h1]
    exact two_mul_dist_le_card_orbit hP hunit hd ⟨_, rfl⟩ hy
  · exact two_mul_dist_le_card_orbit hP hunit hd he hy
theorem dist_iterate_fwd {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d : ℂ × ℂ} (hd : d ∈ darts V E) (y : ℂ)
    (k : ℕ) : dist y ((faceSucc V E)^[k] d).2 ≤ dist y d.2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((faceSucc V E)^[k + 1] d).1 = ((faceSucc V E)^[k] d).2 := by
      rw [Function.iterate_succ_apply']
      exact faceSucc_fst V E _
    have h2 := hunit _ _ ((mem_darts hP).1 ((faceSucc_mapsTo hP).iterate (k + 1) hd))
    rw [h1] at h2
    have := dist_triangle y ((faceSucc V E)^[k] d).2 ((faceSucc V E)^[k + 1] d).2
    push_cast
    linarith
theorem dist_iterate_bwd {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d : ℂ × ℂ} (hd : d ∈ darts V E) (y : ℂ) :
    ∀ i k : ℕ, k + i + 1 = Function.minimalPeriod (faceSucc V E) d →
      dist y ((faceSucc V E)^[k] d).2 ≤ dist y d.1 + i := by
  have hLd : (faceSucc V E)^[Function.minimalPeriod (faceSucc V E) d] d = d :=
    Function.iterate_minimalPeriod
  have hfst : ∀ k, ((faceSucc V E)^[k + 1] d).1 = ((faceSucc V E)^[k] d).2 := by
    intro k
    rw [Function.iterate_succ_apply']
    exact faceSucc_fst V E _
  intro i
  induction i with
  | zero =>
    intro k hk
    have h2 : k + 1 = Function.minimalPeriod (faceSucc V E) d := by omega
    rw [← hfst k, h2, hLd]
    simp
  | succ i ih =>
    intro k hk
    have h1 := ih (k + 1) (by omega)
    have h2 := hunit _ _ ((mem_darts hP).1 ((faceSucc_mapsTo hP).iterate (k + 1) hd))
    rw [hfst k] at h2
    have := dist_triangle y ((faceSucc V E)^[k + 1] d).2 ((faceSucc V E)^[k] d).2
    rw [dist_comm ((faceSucc V E)^[k + 1] d).2] at this
    push_cast
    linarith
theorem card_orbitIn_eq_minimalPeriod {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {d : ℂ × ℂ} (hd : d ∈ darts V E) :
    (orbitIn (faceSucc V E) (darts V E) d).card = Function.minimalPeriod (faceSucc V E) d := by
  obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hP) (faceSucc_injOn hP) hd
  have hLpos : 0 < Function.minimalPeriod (faceSucc V E) d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Function.mk_mem_periodicPts hm0 hm0d)
  have hD : ∀ k, (faceSucc V E)^[k] d ∈ darts V E := fun k => (faceSucc_mapsTo hP).iterate k hd
  apply le_antisymm
  · have hsub : orbitIn (faceSucc V E) (darts V E) d ⊆
        (Finset.range (Function.minimalPeriod (faceSucc V E) d)).image
          (fun k => (faceSucc V E)^[k] d) := by
      intro e he
      obtain ⟨-, n, rfl⟩ := mem_orbitIn.1 he
      exact Finset.mem_image.2 ⟨n % Function.minimalPeriod (faceSucc V E) d,
        Finset.mem_range.2 (Nat.mod_lt _ hLpos), Function.iterate_mod_minimalPeriod_eq⟩
    calc (orbitIn (faceSucc V E) (darts V E) d).card
        ≤ ((Finset.range (Function.minimalPeriod (faceSucc V E) d)).image
          (fun k => (faceSucc V E)^[k] d)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (Function.minimalPeriod (faceSucc V E) d)).card := Finset.card_image_le
      _ = Function.minimalPeriod (faceSucc V E) d := Finset.card_range _
  · have := Finset.card_le_card_of_injOn (s := Finset.range (Function.minimalPeriod (faceSucc V E) d))
      (t := orbitIn (faceSucc V E) (darts V E) d) (fun k => (faceSucc V E)^[k] d)
      (by
        intro k _
        exact mem_orbitIn.2 ⟨hD k, k, rfl⟩)
      (by
        rw [Finset.coe_range]
        exact Function.iterate_injOn_Iio_minimalPeriod)
    rwa [Finset.card_range] at this
theorem exists_window {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d : ℂ × ℂ} (hd : d ∈ darts V E) {j : ℕ}
    (hj : 2 * j ≤ (orbitIn (faceSucc V E) (darts V E) d).card) :
    ∃ W ⊆ orbitIn (faceSucc V E) (darts V E) d, W.card = 2 * j ∧
      ∀ e ∈ W, dist d.1 e.1 ≤ j ∧ dist d.1 e.2 ≤ j := by
  rw [card_orbitIn_eq_minimalPeriod hP hd] at hj
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := faceSucc V E) (x := d)
  have hmem : ∀ n, (faceSucc V E)^[n] d ∈ orbitIn (faceSucc V E) (darts V E) d :=
    fun n => mem_orbitIn.2 ⟨(faceSucc_mapsTo hP).iterate n hd, n, rfl⟩
  have hd1 : dist d.1 d.2 = 1 := hunit _ _ ((mem_darts hP).1 hd)
  have hfst : ∀ k, ((faceSucc V E)^[k + 1] d).1 = ((faceSucc V E)^[k] d).2 := by
    intro k
    rw [Function.iterate_succ_apply']
    exact faceSucc_fst V E _
  have hI1 : Set.InjOn (fun i => (faceSucc V E)^[i + (Function.minimalPeriod (faceSucc V E) d - j)] d)
      (Finset.range j : Set ℕ) := by
    intro a ha b hb h
    have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    have := hinj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
    omega
  have hI2 : Set.InjOn (fun k => (faceSucc V E)^[k] d) (Finset.range j : Set ℕ) := by
    intro a ha b hb h
    have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    exact hinj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
  have hdisj : Disjoint
      ((Finset.range j).image
        (fun i => (faceSucc V E)^[i + (Function.minimalPeriod (faceSucc V E) d - j)] d))
      ((Finset.range j).image (fun k => (faceSucc V E)^[k] d)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 he2
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    have := hinj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) hab
    omega
  refine ⟨(Finset.range j).image
      (fun i => (faceSucc V E)^[i + (Function.minimalPeriod (faceSucc V E) d - j)] d) ∪
    (Finset.range j).image (fun k => (faceSucc V E)^[k] d), ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 he
      exact hmem _
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 he
      exact hmem _
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hI1,
      Finset.card_image_of_injOn hI2, Finset.card_range]
    ring
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
      have hi' := Finset.mem_range.1 hi
      have hb1 := dist_iterate_bwd hP hunit hd d.1 (j - 1 - i)
        (i + (Function.minimalPeriod (faceSucc V E) d - j)) (by omega)
      have hb2 := dist_iterate_bwd hP hunit hd d.1 (j - i)
        (i + (Function.minimalPeriod (faceSucc V E) d - j) - 1) (by omega)
      have hm : i + (Function.minimalPeriod (faceSucc V E) d - j) =
          i + (Function.minimalPeriod (faceSucc V E) d - j) - 1 + 1 := by omega
      have htail : ((faceSucc V E)^[i + (Function.minimalPeriod (faceSucc V E) d - j)] d).1 =
          ((faceSucc V E)^[i + (Function.minimalPeriod (faceSucc V E) d - j) - 1] d).2 := by
        rw [← hfst]
        rw [← hm]
      have c1 : ((j - 1 - i : ℕ) : ℝ) ≤ j := by exact_mod_cast (show j - 1 - i ≤ j by omega)
      have c2 : ((j - i : ℕ) : ℝ) ≤ j := by exact_mod_cast (show j - i ≤ j by omega)
      rw [dist_self] at hb1 hb2
      refine ⟨?_, by linarith⟩
      rw [htail]
      linarith
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
      have hk' := Finset.mem_range.1 hk
      have hf1 := dist_iterate_fwd hP hunit hd d.1 k
      have c1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
      refine ⟨?_, by linarith⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hm : k = k - 1 + 1 := by omega
        have htail : ((faceSucc V E)^[k] d).1 = ((faceSucc V E)^[k - 1] d).2 := by
          rw [← hfst]
          rw [← hm]
        have hf2 := dist_iterate_fwd hP hunit hd d.1 (k - 1)
        have c2 : ((k - 1 : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast (show k - 1 + 1 ≤ j by omega)
        rw [htail]
        linarith
theorem filter_darts_eq_pair {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {a b : ℂ} (he : s(a, b) ∈ E) :
    (darts V E).filter (fun d => s(d.1, d.2) = s(a, b)) = {(a, b), (b, a)} := by
  ext d
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (rfl | rfl)
    · exact ⟨(mem_darts hP).2 he, rfl⟩
    · exact ⟨(mem_darts hP).2 (swap_mem_edges he), Sym2.eq_swap⟩
theorem pair_ne_swap {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ}
    (he : s(a, b) ∈ E) : (a, b) ≠ (b, a) :=
  fun h => ne_of_mem_edges hP he (congrArg Prod.fst h)
theorem card_darts {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) :
    (darts V E).card = 2 * E.card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
    (g := fun d : ℂ × ℂ => s(d.1, d.2)) (t := E) (fun d hd => (mem_darts hP).1 hd),
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
  rw [filter_darts_eq_pair hP he, Finset.sum_pair (pair_ne_swap hP he)]
theorem card_darts_leftFace {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (f : Set ℂ) :
    ((darts V E).filter (fun d => leftFace V E d.1 d.2 = f)).card = sideLen V E f := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (g := fun d : ℂ × ℂ => s(d.1, d.2)) (t := E) (fun d hd => (mem_darts hP).1 hd)]
  unfold sideLen
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
  rw [filter_darts_eq_pair hP he, Finset.sum_pair (pair_ne_swap hP he), edgeSides_mk]
theorem orbitIn_eq_filter {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hc : numComps V E = 1) (hE : E.Nonempty) {d : ℂ × ℂ} (hd : d ∈ darts V E) :
    orbitIn (faceSucc V E) (darts V E) d =
      (darts V E).filter (fun e => leftFace V E e.1 e.2 = leftFace V E d.1 d.2) := by
  ext e
  rw [mem_orbitIn, Finset.mem_filter]
  constructor
  · rintro ⟨he, hr⟩
    exact ⟨he, leftFace_of_reach hP hd hr⟩
  · rintro ⟨he, hl⟩
    exact ⟨he, (numOrbits_eq_and_reach hP hc hE).2 d hd e he hl.symm⟩
theorem card_orbitIn_eq_sideLen {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hc : numComps V E = 1) (hE : E.Nonempty) {d : ℂ × ℂ} (hd : d ∈ darts V E) :
    (orbitIn (faceSucc V E) (darts V E) d).card = sideLen V E (leftFace V E d.1 d.2) := by
  rw [orbitIn_eq_filter hP hc hE hd, card_darts_leftFace hP]
theorem faceSucc_of_leaf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v w : ℂ}
    (hwv : s(w, v) ∈ E) (hleaf : ∀ x ∈ nbrs V E v, x = w) : faceSucc V E (w, v) = (v, w) := by
  have hwN : w ∈ nbrs V E v := mem_nbrs_of_mem hP (swap_mem_edges hwv)
  unfold faceSucc
  rw [rotCw_eq hP hwN (isCwSucc_of_subsingleton hwN hleaf)]
noncomputable def uDarts (S : Finset R2d) : Finset (ℂ × ℂ) :=
  darts (Erdos99.cVerts S) (Erdos99.cUnitEdges S)
noncomputable def uSucc (S : Finset R2d) : ℂ × ℂ → ℂ × ℂ :=
  faceSucc (Erdos99.cVerts S) (Erdos99.cUnitEdges S)
noncomputable def uLeft (S : Finset R2d) (d : ℂ × ℂ) : Set ℂ :=
  leftFace (Erdos99.cVerts S) (Erdos99.cUnitEdges S) d.1 d.2
noncomputable def walkOf (S : Finset R2d) (d : ℂ × ℂ) : Finset (ℂ × ℂ) :=
  orbitIn (uSucc S) (uDarts S) d
theorem mk_mem_cUnitEdges' (S : Finset R2d) (a b : ℂ) :
    s(a, b) ∈ Erdos99.cUnitEdges S ↔
      Erdos99.toC.symm a ∈ S ∧ Erdos99.toC.symm b ∈ S ∧ dist a b = 1 := by
  have h := mk_mem_cUnitEdges S (Erdos99.toC.symm a) (Erdos99.toC.symm b)
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at h
  rw [h, LinearIsometryEquiv.dist_map]
theorem cUnitEdges_dist (S : Finset R2d) (a b : ℂ) (h : s(a, b) ∈ Erdos99.cUnitEdges S) :
    dist a b = 1 :=
  ((mk_mem_cUnitEdges' S a b).1 h).2.2
theorem mem_cUnitEdges_comp {S : Finset R2d} {p : R2d} {a b : ℂ}
    (ha : Erdos99.toC.symm a ∈ unitComp S p) (h : s(a, b) ∈ Erdos99.cUnitEdges S) :
    s(a, b) ∈ Erdos99.cUnitEdges (unitComp S p) := by
  obtain ⟨-, hb, hab⟩ := (mk_mem_cUnitEdges' S a b).1 h
  refine (mk_mem_cUnitEdges' _ a b).2 ⟨ha, mem_unitComp_of_dist ha hb ?_, hab⟩
  rw [LinearIsometryEquiv.dist_map]
  exact hab
theorem nbrs_comp {S : Finset R2d} {p : R2d} {z : ℂ} (hz : Erdos99.toC.symm z ∈ unitComp S p) :
    nbrs (Erdos99.cVerts (unitComp S p)) (Erdos99.cUnitEdges (unitComp S p)) z =
      nbrs (Erdos99.cVerts S) (Erdos99.cUnitEdges S) z := by
  ext x
  rw [mem_nbrs, mem_nbrs]
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨cVerts_mono unitComp_subset hx, cUnitEdges_mono unitComp_subset he⟩
  · rintro ⟨-, he⟩
    have he' := mem_cUnitEdges_comp hz he
    exact ⟨Erdos99.mem_cVerts.2 ((mk_mem_cUnitEdges' _ z x).1 he').2.1, he'⟩
theorem uSucc_comp {S : Finset R2d} {p : R2d} {d : ℂ × ℂ} (hd : d ∈ uDarts (unitComp S p)) :
    uSucc (unitComp S p) d = uSucc S d := by
  have h2 : Erdos99.toC.symm d.2 ∈ unitComp S p := by
    unfold uDarts darts at hd
    exact Erdos99.mem_cVerts.1 (Finset.mem_product.1 (Finset.mem_filter.1 hd).1).2
  unfold uSucc faceSucc rotCw
  rw [nbrs_comp h2]
theorem iterate_uSucc_comp {S : Finset R2d} {p : R2d}
    (hPK : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (unitComp S p)) (Erdos99.cUnitEdges (unitComp S p)))
    {d : ℂ × ℂ} (hd : d ∈ uDarts (unitComp S p)) :
    ∀ n, (uSucc (unitComp S p))^[n] d = (uSucc S)^[n] d := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact uSucc_comp ((faceSucc_mapsTo hPK).iterate n hd)
theorem reach_comp {S : Finset R2d} {p : R2d} {w : ℂ}
    (h : Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges S) (Erdos99.toC p) w) :
    Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges (unitComp S p))
      (Erdos99.toC p) w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hpb hbc ih =>
    have hb : Erdos99.toC.symm b ∈ unitComp S p := by
      refine mem_unitComp.2 ⟨((mk_mem_cUnitEdges' S b c).1 hbc).1, ?_⟩
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hpb
    exact ih.tail (mem_cUnitEdges_comp hb hbc)
theorem numComps_unitComp {S : Finset R2d} {p : R2d} (hp : p ∈ S) :
    numComps (Erdos99.cVerts (unitComp S p)) (Erdos99.cUnitEdges (unitComp S p)) = 1 := by
  apply numComps_eq_one_of_connected
  have key : ∀ w ∈ Erdos99.cVerts (unitComp S p), Relation.ReflTransGen
      (fun x y => s(x, y) ∈ Erdos99.cUnitEdges (unitComp S p)) (Erdos99.toC p) w := by
    intro w hw
    have h1 := (mem_unitComp.1 (Erdos99.mem_cVerts.1 hw)).2
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    exact reach_comp h1
  refine ⟨⟨Erdos99.toC p, Erdos99.mem_cVerts.2 ?_⟩, fun u hu v hv => ?_⟩
  · rw [LinearIsometryEquiv.symm_apply_apply]
    exact self_mem_unitComp hp
  · exact (EstablishedExternalResults.reach_symm (key u hu)).trans (key v hv)
theorem unitComp_one_walk_per_face {S : Finset R2d} (hS : Erdos99.IsSeparated S) {p : R2d}
    (hp : p ∈ S) (hE : (Erdos99.cUnitEdges (unitComp S p)).Nonempty) :
    numOrbits (uSucc (unitComp S p)) (uDarts (unitComp S p)) = (unitFaces (unitComp S p)).ncard ∧
      ∀ d ∈ uDarts (unitComp S p), ∀ d' ∈ uDarts (unitComp S p),
        uLeft (unitComp S p) d = uLeft (unitComp S p) d' → Reach (uSucc (unitComp S p)) d d' :=
  numOrbits_eq_and_reach
    (Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hS unitComp_subset))
    (numComps_unitComp hp) hE
theorem IsPinned.exists_diamPoint_mem_unitComp {A : Finset R2d} (hA : IsPinned A) {p : R2d}
    (hp : p ∈ core A) : ∃ t ∈ unitComp (core A) p, t ∈ diamPoints A := by
  by_contra hcon
  push Not at hcon
  have hc : Erdos99.toC.symm 1 ≠ 0 := by
    intro h
    have h1 := congrArg Erdos99.toC h
    rw [LinearIsometryEquiv.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  have h1 : ∀ q ∈ diamPoints A,
      (fun x => if x ∈ unitComp (core A) p then Erdos99.toC.symm 1 else 0) q = 0 := by
    intro q hq
    have hqK : q ∉ unitComp (core A) p := fun hqK => hcon q hqK hq
    simp only [hqK, if_false]
  have h2 : ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
      0 ≤ inner ℝ (a - b)
        ((fun x => if x ∈ unitComp (core A) p then Erdos99.toC.symm 1 else 0) a -
          (fun x => if x ∈ unitComp (core A) p then Erdos99.toC.symm 1 else 0) b) := by
    intro a ha b hb hab
    have haC : a ∈ core A := (mem_core A a).2 ⟨ha, b, hb, hab⟩
    have hbC : b ∈ core A := (mem_core A b).2 ⟨hb, a, ha, by rw [dist_comm]; exact hab⟩
    have hiff : a ∈ unitComp (core A) p ↔ b ∈ unitComp (core A) p :=
      ⟨fun haK => mem_unitComp_of_dist haK hbC hab,
        fun hbK => mem_unitComp_of_dist hbK haC (by rw [dist_comm]; exact hab)⟩
    have : (fun x => if x ∈ unitComp (core A) p then Erdos99.toC.symm 1 else 0) a =
        (fun x => if x ∈ unitComp (core A) p then Erdos99.toC.symm 1 else 0) b := by
      simp only [hiff]
    rw [this, sub_self, inner_zero_right]
  have h3 := hA _ h1 h2 p hp
  simp only [self_mem_unitComp hp, if_true] at h3
  exact hc h3
theorem IsNormalForm.exists_diamPoint_mem_unitComp {A : Finset R2d} (hA : IsNormalForm A)
    {p : R2d} (hp : p ∈ core A) : ∃ t ∈ unitComp (core A) p, t ∈ diamPoints A :=
  hA.isPinned.exists_diamPoint_mem_unitComp hp
theorem diamPoint_not_mem_boundedFace {A S : Finset R2d} (hS : Erdos99.IsSeparated S) (hSA : S ⊆ A)
    {F : Set ℂ} (hF : F ∈ unitFaces S) (hb : Bornology.IsBounded F) {t : R2d}
    (ht : t ∈ diamPoints A) : Erdos99.toC t ∉ F := by
  intro htF
  have hP := Erdos99.cUnitEdges_isPlaneGraph hS
  have hsub := Erdos99.boundedFace_subset_hull hP hF hb
  have hU : IsOpen (Erdos99.toC ⁻¹' F) :=
    (EstablishedExternalResults.isOpen_face hF).preimage Erdos99.toC.continuous
  have hUsub : Erdos99.toC ⁻¹' F ⊆ convexHull ℝ (A : Set R2d) := by
    intro x hx
    have h1 := (toC_mem_convexHull_iff S x).1 (hsub hx)
    exact convexHull_mono (Finset.coe_subset.2 hSA) h1
  exact diamPoint_not_mem_interior_convexHull A ht (interior_maximal hUsub hU htF)
theorem IsPinned.nesting {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {p q : R2d} (hp : p ∈ core A) {F : Set ℂ}
    (hF : F ∈ unitFaces (unitComp (core A) q)) (hb : Bornology.IsBounded F) :
    ¬ (EstablishedExternalResults.drawing (Erdos99.cVerts (unitComp (core A) p)) (Erdos99.cUnitEdges (unitComp (core A) p)) ⊆
      F) := by
  obtain ⟨t, htK, ht⟩ := hA.exists_diamPoint_mem_unitComp hp
  intro hsub
  have hqA : unitComp (core A) q ⊆ A := unitComp_subset.trans (core_subset A)
  apply diamPoint_not_mem_boundedFace (isSeparated_of_subset hsep hqA) hqA hF hb ht
  apply hsub
  unfold EstablishedExternalResults.drawing
  refine Set.mem_union_left _ (Finset.mem_coe.2 (Erdos99.mem_cVerts.2 ?_))
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact htK
theorem IsNormalForm.nesting {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {p q : R2d} (hp : p ∈ core A) {F : Set ℂ}
    (hF : F ∈ unitFaces (unitComp (core A) q)) (hb : Bornology.IsBounded F) :
    ¬ (EstablishedExternalResults.drawing (Erdos99.cVerts (unitComp (core A) p)) (Erdos99.cUnitEdges (unitComp (core A) p)) ⊆
      F) :=
  hA.isPinned.nesting hsep hp hF hb
def halfPlane (T c : ℂ) : Set ℂ := {y | 0 < ((y - T) * (starRingEnd ℂ) (T - c)).re}
theorem dist_lt_of_mem_halfPlane {T c y : ℂ} (hy : y ∈ halfPlane T c) : dist T c < dist y c := by
  have h1 := Complex.normSq_add (y - T) (T - c)
  rw [sub_add_sub_cancel, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at h1
  have hy' : 0 < ((y - T) * (starRingEnd ℂ) (T - c)).re := hy
  have h2 : ‖T - c‖ ^ 2 < ‖y - c‖ ^ 2 := by nlinarith [sq_nonneg ‖y - T‖]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (y - c), norm_nonneg (T - c)]
theorem convex_halfPlane (T c : ℂ) : Convex ℝ (halfPlane T c) := by
  intro x hx y hy a b ha hb hab
  have hx' : 0 < ((x - T) * (starRingEnd ℂ) (T - c)).re := hx
  have hy' : 0 < ((y - T) * (starRingEnd ℂ) (T - c)).re := hy
  show 0 < ((a • x + b • y - T) * (starRingEnd ℂ) (T - c)).re
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have h : (a • x + b • y - T) * (starRingEnd ℂ) (T - c) =
      (a : ℂ) * ((x - T) * (starRingEnd ℂ) (T - c)) +
        (b : ℂ) * ((y - T) * (starRingEnd ℂ) (T - c)) := by
    rw [Complex.real_smul, Complex.real_smul]
    linear_combination (T * (starRingEnd ℂ) (T - c)) * hab'
  rw [h, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith [mul_pos ha' hx', mul_nonneg hb hy'.le]
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy'
theorem mem_halfPlane_ray {T c : ℂ} (hTc : T ≠ c) {s : ℝ} (hs : 0 < s) :
    T + (s : ℂ) * (T - c) ∈ halfPlane T c := by
  show 0 < ((T + (s : ℂ) * (T - c) - T) * (starRingEnd ℂ) (T - c)).re
  rw [add_sub_cancel_left, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos hs (Complex.normSq_pos.2 (sub_ne_zero.2 hTc))
theorem not_isBounded_halfPlane {T c : ℂ} (hTc : T ≠ c) : ¬ Bornology.IsBounded (halfPlane T c) := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hw : 0 < ‖T - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hTc)
  have hspos : 0 < (|C| + ‖T‖ + 1) / ‖T - c‖ := div_pos (by positivity) hw
  have h1 := hC _ (mem_halfPlane_ray hTc hspos)
  have h2 : ‖(((|C| + ‖T‖ + 1) / ‖T - c‖ : ℝ) : ℂ) * (T - c)‖ = |C| + ‖T‖ + 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hspos.le, div_mul_cancel₀ _ hw.ne']
  have h3 := norm_sub_le (T + (((|C| + ‖T‖ + 1) / ‖T - c‖ : ℝ) : ℂ) * (T - c)) T
  rw [add_sub_cancel_left, h2] at h3
  have := le_abs_self C
  linarith
theorem exists_mem_halfPlane_near {T c : ℂ} (hTc : T ≠ c) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y ∈ halfPlane T c, dist y T = ρ := by
  have hn : 0 < ‖T - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hTc)
  refine ⟨T + ((ρ / ‖T - c‖ : ℝ) : ℂ) * (T - c), mem_halfPlane_ray hTc (div_pos hρ hn), ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_pos hρ hn).le, div_mul_cancel₀ _ hn.ne']
theorem drawing_subset_closedBall {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {c : ℂ} {R : ℝ} (hV : ∀ z ∈ V, dist z c ≤ R) : EstablishedExternalResults.drawing V E ⊆ Metric.closedBall c R := by
  intro z hz
  unfold EstablishedExternalResults.drawing at hz
  rw [Set.mem_union] at hz
  rcases hz with hz | hz
  · exact Metric.mem_closedBall.2 (hV z (Finset.mem_coe.1 hz))
  · rw [Set.mem_iUnion₂] at hz
    obtain ⟨e, he, hze⟩ := hz
    induction e using Sym2.ind with
    | _ a b =>
    rw [EstablishedExternalResults.edgeSeg_mk] at hze
    exact (convex_closedBall c R).segment_subset
      (Metric.mem_closedBall.2 (hV a (hP.mem_V _ he a (Sym2.mem_mk_left _ _))))
      (Metric.mem_closedBall.2 (hV b (hP.mem_V _ he b (Sym2.mem_mk_right _ _)))) hze
theorem halfPlane_subset_outerFace {S : Finset R2d} (hS : Erdos99.IsSeparated S) {T c : ℂ}
    (hTc : T ≠ c) (hV : ∀ x ∈ S, dist (Erdos99.toC x) c ≤ dist T c) :
    halfPlane T c ⊆ outerFace S := by
  have hP := Erdos99.cUnitEdges_isPlaneGraph hS
  have hV' : ∀ z ∈ Erdos99.cVerts S, dist z c ≤ dist T c := by
    intro z hz
    have h1 := hV _ (Erdos99.mem_cVerts.1 hz)
    rwa [LinearIsometryEquiv.apply_symm_apply] at h1
  have hdis : ∀ y ∈ halfPlane T c, y ∉ EstablishedExternalResults.drawing (Erdos99.cVerts S) (Erdos99.cUnitEdges S) :=
    fun y hy hyd => absurd (Metric.mem_closedBall.1 (drawing_subset_closedBall hP hV' hyd))
      (not_le.2 (dist_lt_of_mem_halfPlane hy))
  have hy0 := mem_halfPlane_ray hTc one_pos
  have hf : connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts S) (Erdos99.cUnitEdges S))ᶜ
      (T + ((1 : ℝ) : ℂ) * (T - c)) ∈ unitFaces S := by
    unfold unitFaces
    exact EstablishedExternalResults.mem_faces_iff.2 ⟨_, hdis _ hy0, rfl⟩
  have hHf : halfPlane T c ⊆ connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts S)
      (Erdos99.cUnitEdges S))ᶜ (T + ((1 : ℝ) : ℂ) * (T - c)) :=
    (convex_halfPlane T c).isPreconnected.subset_connectedComponentIn hy0 (fun y hy => hdis y hy)
  have hfb : ¬ Bornology.IsBounded (connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts S)
      (Erdos99.cUnitEdges S))ᶜ (T + ((1 : ℝ) : ℂ) * (T - c))) :=
    fun hb => not_isBounded_halfPlane hTc (hb.subset hHf)
  rw [← eq_outerFace S hS hf hfb]
  exact hHf
theorem exists_outerDart {A S : Finset R2d} (hS : Erdos99.IsSeparated S) (hSA : S ⊆ A) {t : R2d}
    (htS : t ∈ S) (ht : t ∈ diamPoints A) {u0 : R2d} (hu0 : u0 ∈ S) (htu0 : dist t u0 = 1) :
    ∃ u : ℂ, s(u, Erdos99.toC t) ∈ Erdos99.cUnitEdges S ∧
      uLeft S (u, Erdos99.toC t) = outerFace S := by
  have hP := Erdos99.cUnitEdges_isPlaneGraph hS
  obtain ⟨-, t', ht'A, htt'⟩ := (mem_diamPoints A t).1 ht
  have hdiam1 : 1 ≤ dist t t' := by
    have h1 := dist_le_diam A t u0 (hSA htS) (hSA hu0)
    rw [htu0, ← htt'] at h1
    exact h1
  have hTc : Erdos99.toC t ≠ Erdos99.toC t' := by
    intro h
    rw [Erdos99.toC.injective h, dist_self] at hdiam1
    linarith
  have hball : ∀ x ∈ S, dist (Erdos99.toC x) (Erdos99.toC t') ≤
      dist (Erdos99.toC t) (Erdos99.toC t') := by
    intro x hx
    rw [LinearIsometryEquiv.dist_map, LinearIsometryEquiv.dist_map, htt']
    exact dist_le_diam A x t' (hSA hx) ht'A
  have hH := halfPlane_subset_outerFace hS hTc hball
  have hTV : Erdos99.toC t ∈ Erdos99.cVerts S := by
    refine Erdos99.mem_cVerts.2 ?_
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact htS
  obtain ⟨r, hr, hrV, hloc⟩ := exists_local_radius hP hTV
  have hdeg : (nbrs (Erdos99.cVerts S) (Erdos99.cUnitEdges S) (Erdos99.toC t)).Nonempty :=
    ⟨Erdos99.toC u0, mem_nbrs_of_mem hP ((mk_mem_cUnitEdges S t u0).2 ⟨htS, hu0, htu0⟩)⟩
  obtain ⟨y, hyH, hyT⟩ := exists_mem_halfPlane_near hTc (half_pos hr)
  have hyball : y ∈ Metric.ball (Erdos99.toC t) r := by
    rw [Metric.mem_ball, hyT]
    linarith
  have hyne : y ≠ Erdos99.toC t := by
    intro h
    rw [h, dist_self] at hyT
    linarith
  have hyO := hH hyH
  have hyd := face_subset_compl' (outerFace_spec S hS).1 hyO
  obtain ⟨u, huN, hyu⟩ := exists_leftFace_of_near hP hTV hdeg hr hrV hloc hyball hyne hyd
  have huT : s(u, Erdos99.toC t) ∈ Erdos99.cUnitEdges S := swap_mem_edges (mem_nbrs.1 huN).2
  exact ⟨u, huT, face_eq_of_mem (leftFace_mem_faces hP huT) (outerFace_spec S hS).1 hyu hyO⟩
theorem uLeft_comp_of_outer {S : Finset R2d} (hS : Erdos99.IsSeparated S) {p : R2d} {d : ℂ × ℂ}
    (hd : d ∈ uDarts (unitComp S p)) (h : uLeft S d = outerFace S) :
    uLeft (unitComp S p) d = outerFace (unitComp S p) := by
  have hsK : Erdos99.IsSeparated (unitComp S p) := isSeparated_of_subset hS unitComp_subset
  have hPS := Erdos99.cUnitEdges_isPlaneGraph hS
  have hPK := Erdos99.cUnitEdges_isPlaneGraph hsK
  have hdK := (mem_darts hPK).1 hd
  have hsub := leftFace_subset hPS hPK (cVerts_mono unitComp_subset)
    (cUnitEdges_mono unitComp_subset) hdK
  have hsub' : outerFace S ⊆ uLeft (unitComp S p) d := by
    rw [← h]
    exact hsub
  exact eq_outerFace _ hsK (leftFace_mem_faces hPK hdK)
    (fun hb => (outerFace_spec S hS).2 (hb.subset hsub'))
theorem IsPinned.exists_outerWalk {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {p : R2d} (hp : p ∈ core A) :
    ∃ t ∈ unitComp (core A) p, t ∈ diamPoints A ∧
      ∃ d0 ∈ uDarts (unitComp (core A) p), d0.2 = Erdos99.toC t ∧
        uLeft (core A) d0 = outerFace (core A) ∧
        (∀ d ∈ uDarts (unitComp (core A) p),
          d ∈ walkOf (unitComp (core A) p) d0 ↔
            uLeft (unitComp (core A) p) d = outerFace (unitComp (core A) p)) ∧
        (∀ d ∈ uDarts (unitComp (core A) p),
          d ∈ walkOf (unitComp (core A) p) d0 ↔ uLeft (core A) d = outerFace (core A)) ∧
        (∀ d ∈ walkOf (unitComp (core A) p) d0, ∀ y ∈ segment ℝ d.1 d.2,
          2 * dist y (Erdos99.toC t) ≤ ((walkOf (unitComp (core A) p) d0).card : ℝ)) := by
  obtain ⟨t, htK, ht⟩ := hA.exists_diamPoint_mem_unitComp hp
  refine ⟨t, htK, ht, ?_⟩
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hKC : unitComp (core A) p ⊆ core A := unitComp_subset
  have hsK : Erdos99.IsSeparated (unitComp (core A) p) := isSeparated_of_subset hsep (hKC.trans hCA)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hPK := Erdos99.cUnitEdges_isPlaneGraph hsK
  have htC : t ∈ core A := hKC htK
  obtain ⟨-, u0, hu0A, htu0⟩ := (mem_core A t).1 htC
  have hu0C : u0 ∈ core A := (mem_core A u0).2 ⟨hu0A, t, hCA htC, by rw [dist_comm]; exact htu0⟩
  obtain ⟨u, huT, hLC⟩ := exists_outerDart hsC hCA htC ht hu0C htu0
  have htK' : Erdos99.toC.symm (Erdos99.toC t) ∈ unitComp (core A) p := by
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact htK
  have huTK : s(u, Erdos99.toC t) ∈ Erdos99.cUnitEdges (unitComp (core A) p) :=
    swap_mem_edges (mem_cUnitEdges_comp htK' (swap_mem_edges huT))
  have hd0 : (u, Erdos99.toC t) ∈ uDarts (unitComp (core A) p) := (mem_darts hPK).2 huTK
  have hd0C : (u, Erdos99.toC t) ∈ uDarts (core A) := (mem_darts hPC).2 huT
  have hLK := uLeft_comp_of_outer hsC hd0 hLC
  obtain ⟨-, hreach⟩ := numOrbits_eq_and_reach hPK (numComps_unitComp hp) ⟨_, huTK⟩
  have hiff : ∀ d ∈ uDarts (unitComp (core A) p),
      d ∈ walkOf (unitComp (core A) p) (u, Erdos99.toC t) ↔
        uLeft (unitComp (core A) p) d = outerFace (unitComp (core A) p) := by
    intro d hd
    constructor
    · intro hdW
      rw [← hLK]
      exact leftFace_of_reach hPK hd0 (mem_orbitIn.1 hdW).2
    · intro hdL
      exact mem_orbitIn.2 ⟨hd, hreach _ hd0 d hd (hLK.trans hdL.symm)⟩
  refine ⟨(u, Erdos99.toC t), hd0, rfl, hLC, hiff, ?_, ?_⟩
  · intro d hd
    constructor
    · intro hdW
      obtain ⟨n, rfl⟩ := (mem_orbitIn.1 hdW).2
      rw [iterate_uSucc_comp hPK hd0 n, ← hLC]
      exact leftFace_of_reach hPC hd0C ⟨n, rfl⟩
    · intro hdL
      exact (hiff d hd).2 (uLeft_comp_of_outer hsC hd hdL)
  · intro d hd y hy
    have hdW := mem_orbitIn.1 hd
    have heq : walkOf (unitComp (core A) p) d = walkOf (unitComp (core A) p) (u, Erdos99.toC t) :=
      orbitIn_eq_of_reach (faceSucc_mapsTo hPK) (faceSucc_injOn hPK) hd0 hdW.2
    have hback := reach_symm' (faceSucc_mapsTo hPK) (faceSucc_injOn hPK) hd0 hdW.2
    rw [← heq]
    exact two_mul_dist_le_card_orbit hPK (cUnitEdges_dist _) hdW.1 hback hy
theorem IsNormalForm.exists_outerWalk {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {p : R2d} (hp : p ∈ core A) :
    ∃ t ∈ unitComp (core A) p, t ∈ diamPoints A ∧
      ∃ d0 ∈ uDarts (unitComp (core A) p), d0.2 = Erdos99.toC t ∧
        uLeft (core A) d0 = outerFace (core A) ∧
        (∀ d ∈ uDarts (unitComp (core A) p),
          d ∈ walkOf (unitComp (core A) p) d0 ↔
            uLeft (unitComp (core A) p) d = outerFace (unitComp (core A) p)) ∧
        (∀ d ∈ uDarts (unitComp (core A) p),
          d ∈ walkOf (unitComp (core A) p) d0 ↔ uLeft (core A) d = outerFace (core A)) ∧
        (∀ d ∈ walkOf (unitComp (core A) p) d0, ∀ y ∈ segment ℝ d.1 d.2,
          2 * dist y (Erdos99.toC t) ≤ ((walkOf (unitComp (core A) p) d0).card : ℝ)) :=
  hA.isPinned.exists_outerWalk hsep hp
end Erdos99Lean
end
