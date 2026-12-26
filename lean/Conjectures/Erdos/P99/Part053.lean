import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part035
import Conjectures.Erdos.P99.Part038
import Conjectures.Erdos.P99.Part039
import Conjectures.Erdos.P99.Part040
import Conjectures.Erdos.P99.Part044
import Conjectures.Erdos.P99.Part046
import Conjectures.Erdos.P99.Part048
import Conjectures.Erdos.P99.Part049
import Conjectures.Erdos.P99.Part051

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

section -- Erdos99Lean.PocketDelta
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem det2_affine (u p y1 y2 : R2d) {a b : ℝ} (hab : a + b = 1) :
    Erdos99.det2 u (a • y1 + b • y2 - p) = a * Erdos99.det2 u (y1 - p) + b * Erdos99.det2 u (y2 - p) := by
  simp only [det2_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (u 0 * p 1 - u 1 * p 0) * hab
theorem halfplanes_eq_convexHull {v w z wm wp : R2d} {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hzv : z - v = t • (wm - v)) (hzw : z - w = s • (wp - w))
    (hm : 0 < Erdos99.det2 (w - v) (wm - v)) (hp : 0 < Erdos99.det2 (wp - w) (v - w)) :
    {y : R2d | 0 ≤ Erdos99.det2 (w - v) (y - v) ∧ Erdos99.det2 (wm - v) (y - v) ≤ 0 ∧
      0 ≤ Erdos99.det2 (wp - w) (y - w)} = convexHull ℝ ({v, w, z} : Set R2d) := by
  have hz0 : z 0 - v 0 = t * (wm 0 - v 0) := by
    have := congrArg (fun p : R2d => p 0) hzv
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hz1 : z 1 - v 1 = t * (wm 1 - v 1) := by
    have := congrArg (fun p : R2d => p 1) hzv
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hw0 : z 0 - w 0 = s * (wp 0 - w 0) := by
    have := congrArg (fun p : R2d => p 0) hzw
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hw1 : z 1 - w 1 = s * (wp 1 - w 1) := by
    have := congrArg (fun p : R2d => p 1) hzw
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  rw [det2_eq] at hm hp
  simp only [PiLp.sub_apply] at hm hp
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨d, hd⟩ : ∃ d, d = Erdos99.det2 (w - v) (z - v) := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = Erdos99.det2 (y - v) (z - v) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = Erdos99.det2 (w - v) (y - v) := ⟨_, rfl⟩
    rw [det2_eq] at h1 h2 h3
    simp only [PiLp.sub_apply] at h1 h2 h3
    have hdv : d = t * ((w 0 - v 0) * (wm 1 - v 1) - (w 1 - v 1) * (wm 0 - v 0)) := by
      rw [hd, det2_eq]
      simp only [PiLp.sub_apply]
      rw [hz0, hz1]
      ring
    have hdpos : 0 < d := by
      rw [hdv]
      exact mul_pos ht hm
    have hP0 : 0 ≤ P := by
      have e : P = t * (-((wm 0 - v 0) * (y 1 - v 1) - (wm 1 - v 1) * (y 0 - v 0))) := by
        rw [hP, det2_eq]
        simp only [PiLp.sub_apply]
        rw [hz0, hz1]
        ring
      rw [e]
      exact mul_nonneg ht.le (by linarith)
    have hQ0 : 0 ≤ Q := by
      rw [hQ, det2_eq]
      simp only [PiLp.sub_apply]
      exact h1
    have hR0 : 0 ≤ d - P - Q := by
      have e : d - P - Q = s * ((wp 0 - w 0) * (y 1 - w 1) - (wp 1 - w 1) * (y 0 - w 0)) := by
        have e1 : d - P - Q = (z 0 - w 0) * (y 1 - w 1) - (z 1 - w 1) * (y 0 - w 0) := by
          rw [hd, hP, hQ]
          simp only [det2_eq, PiLp.sub_apply]
          ring
        rw [e1, hw0, hw1]
        ring
      rw [e]
      exact mul_nonneg hs h3
    have hcr := det2_cramer (w - v) (z - v) (y - v)
    rw [← hd, ← hP, ← hQ] at hcr
    have hy : y - v = (P / d) • (w - v) + (Q / d) • (z - v) := by
      have k := congrArg (fun u : R2d => d⁻¹ • u) hcr
      simp only [smul_smul, inv_mul_cancel₀ hdpos.ne', one_smul, smul_add] at k
      rw [k, div_eq_inv_mul, div_eq_inv_mul]
    have hν : 0 ≤ 1 - P / d - Q / d := by
      have e : 1 - P / d - Q / d = (d - P - Q) / d := by
        rw [sub_div, sub_div, div_self hdpos.ne']
      rw [e]
      exact div_nonneg hR0 hdpos.le
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![1 - P / d - Q / d, P / d, Q / d] i = 1 := by
      rw [Fin.sum_univ_three]
      exact (by ring : 1 - P / d - Q / d + P / d + Q / d = 1)
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ![1 - P / d - Q / d, P / d, Q / d] i := by
      intro i _
      fin_cases i
      · exact hν
      · exact div_nonneg hP0 hdpos.le
      · exact div_nonneg hQ0 hdpos.le
    have hpts : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ![v, w, z] i ∈ convexHull ℝ ({v, w, z} : Set R2d) := by
      intro i _
      apply subset_convexHull
      fin_cases i <;> simp
    have key := (convex_convexHull ℝ ({v, w, z} : Set R2d)).sum_mem hw hsum hpts
    have e : (1 - P / d - Q / d) • v + (P / d) • w + (Q / d) • z = y := by
      have hy' : y = v + ((P / d) • (w - v) + (Q / d) • (z - v)) := by
        rw [← hy]
        abel
      rw [hy']
      module
    have e' : y = ∑ i ∈ (Finset.univ : Finset (Fin 3)),
        ![1 - P / d - Q / d, P / d, Q / d] i • ![v, w, z] i := by
      rw [Fin.sum_univ_three]
      exact e.symm
    rw [e']
    exact key
  · intro hy
    refine convexHull_min ?_ ?_ hy
    · intro p hpS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpS
      simp only [Set.mem_ofPred_eq, det2_eq, PiLp.sub_apply]
      rcases hpS with rfl | rfl | rfl
      · refine ⟨le_of_eq (by ring), le_of_eq (by ring), ?_⟩
        linarith
      · refine ⟨le_of_eq (by ring), ?_, le_of_eq (by ring)⟩
        linarith
      · refine ⟨?_, ?_, ?_⟩
        · rw [hz0, hz1]
          nlinarith [mul_pos ht hm]
        · rw [hz0, hz1]
          exact le_of_eq (by ring)
        · rw [hw0, hw1]
          exact le_of_eq (by ring)
    · intro y1 hy1 y2 hy2 a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hy1 hy2 ⊢
      obtain ⟨h11, h12, h13⟩ := hy1
      obtain ⟨h21, h22, h23⟩ := hy2
      refine ⟨?_, ?_, ?_⟩
      · rw [det2_affine _ _ _ _ hab]
        exact add_nonneg (mul_nonneg ha h11) (mul_nonneg hb h21)
      · rw [det2_affine _ _ _ _ hab]
        nlinarith [mul_nonneg ha (neg_nonneg.2 h12), mul_nonneg hb (neg_nonneg.2 h22)]
      · rw [det2_affine _ _ _ _ hab]
        exact add_nonneg (mul_nonneg ha h13) (mul_nonneg hb h23)
theorem IsLexMinimalOptimum.b3a_triangle {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {θm θp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hθp : IsLargestPartnerAngle A w v θp) {wm wp : R2d} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set R2d)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set R2d)) (hθwp : ∠ v w wp = θp) :
    ∃ z, z ∈ segment ℝ v wm ∧ z ∈ segment ℝ w wp ∧
      {y : R2d | 0 ≤ Erdos99.det2 (w - v) (y - v) ∧ Erdos99.det2 (wm - v) (y - v) ≤ 0 ∧
        0 ≤ Erdos99.det2 (wp - w) (y - w)} = convexHull ℝ ({v, w, z} : Set R2d) ∧
      ∠ w v z = θm ∧ ∠ v w z = θp ∧ ∠ v z w = Real.pi - θm - θp ∧
      ∀ y ∈ pocket A v w, Erdos99.toC.symm y ∈ convexHull ℝ ({v, w, z} : Set R2d) := by
  obtain ⟨-, -, -, hHm, hHp, hQ⟩ := h.b3a hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  obtain ⟨z, hz1, hz2, -, -, -, -⟩ := h.b3d hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  have hzm := det2_eq_zero_of_mem_segment hz1
  have hzp := det2_eq_zero_of_mem_segment hz2
  have hzv : z ≠ v := by
    intro e
    rw [e] at hzp
    linarith
  have hzw : z ≠ w := by
    intro e
    rw [e] at hzm
    linarith
  obtain ⟨a1, t, -, ht, hat, hza⟩ := id hz1
  obtain ⟨b1, s, -, hs', hbs, hzb⟩ := id hz2
  have hzv' : z - v = t • (wm - v) := by
    rw [← hza, show a1 = 1 - t by linarith]
    module
  have hzw' : z - w = s • (wp - w) := by
    rw [← hzb, show b1 = 1 - s by linarith]
    module
  have ht0 : 0 < t := by
    rcases ht.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      apply hzv
      rw [← sub_eq_zero, hzv', ← h0, zero_smul]
  have hs0 : 0 < s := by
    rcases hs'.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      apply hzw
      rw [← sub_eq_zero, hzw', ← h0, zero_smul]
  have hm : 0 < Erdos99.det2 (w - v) (wm - v) := by
    have e : Erdos99.det2 (w - v) (wm - v) = -Erdos99.det2 (wm - v) (w - v) := by
      simp only [det2_eq]
      ring
    rw [e]
    linarith
  have hT := halfplanes_eq_convexHull ht0 hs' hzv' hzw' hm hHp
  have hang : ∀ a b x : R2d, ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro a b x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  have hA1 : ∠ w v z = θm := by
    rw [hang, hzv', InnerProductGeometry.angle_smul_right_of_pos _ _ ht0, ← hang, hθwm]
  have hA2 : ∠ v w z = θp := by
    rw [hang, hzw', InnerProductGeometry.angle_smul_right_of_pos _ _ hs0, ← hang, hθwp]
  have hA3 : ∠ v z w = Real.pi - θm - θp := by
    have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi z hs.2.2.1
    rw [EuclideanGeometry.angle_comm z w v, hA1, hA2] at hsum
    linarith
  refine ⟨z, hz1, hz2, hT, hA1, hA2, hA3, ?_⟩
  intro y hy
  rw [← hT]
  exact hQ y hy
end Erdos99Lean
end

section -- E99Hoop.Slim.S02.PMain
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02
open E99Hoop.PairCert
noncomputable section
variable {Q : Par} {k : CP}
theorem F_pos' (h : GoodF Q k) : 0 < k.F := by have := h.h9; omega
theorem m_sX (h : GoodF Q k) : Q.sX + k.sm = k.sg + Q.se := by have := h.good.sX_add; have := h.h3; omega
theorem m_cut (h : GoodF Q k) {g1 g2 e1 e2 : ℤ} {G1 G2 E1 E2 : ℝ} (hg1 : |(g1 : ℝ) - 2 ^ k.sg * G1| ≤ 2 ^ k.sg / 2 ^ k.sm / 16)
    (hg2 : |(g2 : ℝ) - 2 ^ k.sg * G2| ≤ 2 ^ k.sg / 2 ^ k.sm / 16) (hG1 : |G1| ≤ 9 / 8 * 2 ^ Q.L / 16) (hG2 : |G2| ≤ 9 / 8 * 2 ^ Q.L / 16)
    (he1 : |(e1 : ℝ) - 2 ^ Q.se * E1| ≤ 1281) (he2 : |(e2 : ℝ) - 2 ^ Q.se * E2| ≤ 1281) (hE1 : |E1| ≤ 2) (hE2 : |E2| ≤ 2) :
    |(((g1 * e1 + g2 * e2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX : ℤ) : ℝ) - 2 ^ k.sm * (G1 * E1 + G2 * E2)| ≤ 1 := by
  have f := Tab.floor_err (g1 * e1 + g2 * e2) (k := Q.sX) (by have := h.good.sX_lo; omega)
  have eX : (2 : ℝ) ^ Q.sX * 2 ^ k.sm = 2 ^ k.sg * 2 ^ Q.se := by rw [← pow_add, ← pow_add, m_sX h]
  have sM : (2 : ℝ) ^ k.sm * 2 ^ Q.L * 4096 ≤ 2 ^ Q.se := by
    calc (2 : ℝ) ^ k.sm * 2 ^ Q.L * 4096 = 2 ^ (k.sm + Q.L + 12) := by rw [pow_add, pow_add]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h.h5
  have M1 : (2 : ℝ) ^ 20 ≤ 2 ^ k.sm := pow_le_pow_right₀ (by norm_num) h.sm_lo
  have L1 : (1 : ℝ) ≤ 2 ^ Q.L := one_le_pow₀ (by norm_num)
  have A0 : (0 : ℝ) < 2 ^ k.sg := by positivity
  have X0 : (0 : ℝ) < 2 ^ Q.sX := by positivity
  generalize (2 : ℝ) ^ k.sg = A at *
  generalize (2 : ℝ) ^ Q.se = S at *
  generalize (2 : ℝ) ^ k.sm = M at *
  generalize (2 : ℝ) ^ Q.L = Λ at *
  generalize (2 : ℝ) ^ Q.sX = X at *
  have M0 : 0 < M := by linarith [show (0 : ℝ) < 2 ^ 20 by positivity]
  have S1 : 4096 * 2 ^ 20 ≤ S := by nlinarith
  have key : ∀ {g e : ℤ} {G E : ℝ}, |(g : ℝ) - A * G| ≤ A / M / 16 → |G| ≤ 9 / 8 * Λ / 16 → |(e : ℝ) - S * E| ≤ 1281 → |E| ≤ 2 →
      |(g : ℝ) * e - A * S * (G * E)| ≤ 3 / 16 * X := by
    intro g e G E a b c d
    have e1 : |(e : ℝ)| ≤ 2 * S + 1281 := by
      have h1 := abs_add_le ((e : ℝ) - S * E) (S * E)
      rw [sub_add_cancel, abs_mul, abs_of_pos (by linarith : 0 < S)] at h1
      nlinarith
    have hX : X = A * S / M := by rw [eq_div_iff M0.ne', eX]
    rw [show (g : ℝ) * e - A * S * (G * E) = (g - A * G) * e + A * G * (e - S * E) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos A0]
    have h1 := mul_le_mul a e1 (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left b A0.le) c (abs_nonneg _) (by positivity)
    have h3 : 3 / 16 * X - (A / M / 16 * (2 * S + 1281) + A * (9 / 8 * Λ / 16) * 1281) = A / M * (S / 16 - 1281 / 16 - 9 / 128 * 1281 * (M * Λ)) := by
      rw [hX]; field_simp; ring
    have h4 : 0 ≤ A / M * (S / 16 - 1281 / 16 - 9 / 128 * 1281 * (M * Λ)) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  have k1 := key hg1 hG1 he1 hE1
  have k2 := key hg2 hG2 he2 hE2
  have h5 : |((g1 * e1 + g2 * e2 : ℤ) : ℝ) / X - M * (G1 * E1 + G2 * E2)| ≤ 3 / 8 := by
    rw [show ((g1 * e1 + g2 * e2 : ℤ) : ℝ) / X - M * (G1 * E1 + G2 * E2) = (((g1 : ℝ) * e1 - A * S * (G1 * E1)) + ((g2 : ℝ) * e2 - A * S * (G2 * E2))) / X by
      rw [← eX]; push_cast; field_simp; ring, abs_div, abs_of_pos X0, div_le_iff₀ X0]
    linarith [abs_add_le ((g1 : ℝ) * e1 - A * S * (G1 * E1)) ((g2 : ℝ) * e2 - A * S * (G2 * E2))]
  have h6 := abs_sub_le _ _ _ |>.trans (add_le_add f h5)
  linarith
theorem m_zero (h : GoodF Q k) {g1 g2 e1 e2 : ℤ} (hg1 : 2 * |g1| ≤ 3 * 2 ^ Q.sm) (hg2 : 2 * |g2| ≤ 3 * 2 ^ Q.sm) (he1 : |e1| ≤ 1281) (he2 : |e2| ≤ 1281) :
    (g1 * e1 + g2 * e2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX = 0 := by
  have hX := h.good.sX_add
  have h8 := h.h8
  have e : (2 : ℤ) ^ Q.sX = 2 * 2 ^ (Q.sX - 1) := pow_pred (by omega)
  have b : (3843 : ℤ) * 2 ^ Q.sm < 2 ^ (Q.sX - 1) := by
    calc (3843 : ℤ) * 2 ^ Q.sm < 2 ^ 13 * 2 ^ Q.sm := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ (13 + Q.sm) := by rw [pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have key : ∀ {g e : ℤ}, 2 * |g| ≤ 3 * 2 ^ Q.sm → |e| ≤ 1281 → 2 * |g * e| ≤ 3843 * 2 ^ Q.sm := fun {g e} a b => by
    rw [abs_mul]; nlinarith [abs_nonneg g, abs_nonneg e]
  have k1 := key hg1 he1
  have k2 := key hg2 he2
  have k3 := abs_le.1 (abs_add_le (g1 * e1) (g2 * e2) |>.trans (by linarith : _ ≤ (3843 : ℤ) * 2 ^ Q.sm))
  exact Int.ediv_eq_zero_of_lt (by linarith [k3.1]) (by rw [e]; linarith [k3.2])
theorem m_n (h : GoodF Q k) : Q.n / 6 * 6 = Q.n := Nat.div_mul_cancel h.six
theorem m_sin (h : GoodF Q k) {r j : ℕ} (hx : ¬Q.mm * (Q.n / 6) ∣ r + Q.mm * j) : Real.sin (3 * nodeB Q r j) ≠ 0 := by
  intro h0
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1 h0
  have e1 : Q.nn = 6 * (Q.mm * (Q.n / 6)) := by rw [h.good.nn_eq]; nth_rewrite 1 [← m_n h]; ring
  have p0 : (0 : ℝ) < Q.nn := by exact_mod_cast h.good.nn_pos
  have e2 : (Q.nn : ℝ) = 6 * ((Q.mm * (Q.n / 6) : ℕ) : ℝ) := by exact_mod_cast e1
  refine hx (Int.natCast_dvd_natCast.1 ⟨z, ?_⟩)
  have h3 : (z : ℝ) * Q.nn = 6 * ((r + Q.mm * j : ℕ) : ℝ) := by
    unfold nodeB at hz
    have := Real.pi_ne_zero
    field_simp at hz
    linarith
  rw [e2] at h3
  have h4 : ((r + Q.mm * j : ℕ) : ℝ) = ((Q.mm * (Q.n / 6) : ℕ) : ℝ) * z := by linarith
  exact Int.cast_injective (α := ℝ) (by rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]; exact h4)
theorem m_pole (h : GoodF Q k) (a : ℕ) : nodeB Q 0 (Q.n / 6 * a) = π / 3 * a := by
  have p0 : (0 : ℝ) < Q.nn := by exact_mod_cast h.good.nn_pos
  have e1 : 6 * (0 + Q.mm * (Q.n / 6 * a)) = Q.nn * a := by rw [h.good.nn_eq]; nth_rewrite 2 [← m_n h]; ring
  have e2 : 6 * ((0 + Q.mm * (Q.n / 6 * a) : ℕ) : ℝ) = Q.nn * a := by exact_mod_cast e1
  unfold nodeB
  rw [div_eq_iff p0.ne']
  linear_combination π / 3 * e2
theorem m_sparse {F h : ℕ} (hF : 0 < F) (hh : 0 < h) : IsPack F (h * 6) (rep (F * h) 6) (fun j => if j % h = 0 then 1 else 0) := by
  have h1 : IsPack F h 1 (fun j => if j = 0 then 1 else 0) := by simp [IsPack, hh]
  have h2 := IsPack.nest (rep_pack (w := h * F) (by positivity) 6) h1
  rw [mul_one, mul_comm h F] at h2
  exact h2.congr fun i _ => by simp
theorem m_row (h : GoodF Q k) (hsX : k.sm ≤ Q.sx) {r : ℕ} {w : IntWave} {x : ℤ} {l : List ℕ} {v u : ℕ → ℤ} (hj : IsPack k.F Q.n (join Q k l) (fun j => v j + Q.bX))
    (hp : r = 0 → IsPack k.F (Q.n / 6 * 6) (poleR k (Q.n / 6) w x) (fun j => if j % (Q.n / 6) = 0 then u (j / (Q.n / 6)) + 2 ^ k.sm else 0))
    (hv : ∀ j < Q.n, -2 ^ k.sm ≤ v j + if r = 0 ∧ j % (Q.n / 6) = 0 then u (j / (Q.n / 6)) else 0) :
    IsPack k.F Q.n (rowO Q k (Q.n / 6) r w x l) (fun j => (v j + if r = 0 ∧ j % (Q.n / 6) = 0 then u (j / (Q.n / 6)) else 0) + 2 ^ k.sm) := by
  have hF : 0 < k.F := by have := h.h9; omega
  have hh : 0 < Q.n / 6 := by have := m_n h; have := h.good.n_pos; omega
  have hb : 2 ^ k.sm ≤ Q.bX := Nat.pow_le_pow_right (by norm_num) (hsX.trans h.good.bx_sx)
  have c1 : IsPack k.F Q.n ((Q.bX - 2 ^ k.sm) * rep k.F (Q.n / 6 * 6)) (fun _ => (Q.bX : ℤ) - 2 ^ k.sm) := by
    rw [m_n h]
    exact (const_pack hF Q.n (Q.bX - 2 ^ k.sm)).congr fun _ _ => by push_cast [Nat.cast_sub hb]; ring
  cases r with
  | zero =>
    have s1 := (m_sparse hF hh).smul (2 ^ k.sm)
    have s2 := hp rfl
    rw [m_n h] at s1 s2
    refine IsPack.congr (x := rowO Q k (Q.n / 6) 0 w x l) ((hj.add s2).sub (c1.add s1) fun j hj' => ?_) fun j hj' => ?_
    · have := hv j hj'
      by_cases c : j % (Q.n / 6) = 0 <;> simp only [c, true_and, if_true, if_false] at this ⊢ <;> push_cast <;> linarith
    · by_cases c : j % (Q.n / 6) = 0 <;> simp only [c, true_and, if_true, if_false] <;> push_cast <;> ring
  | succ r =>
    refine IsPack.congr (x := rowO Q k (Q.n / 6) (r + 1) w x l) (hj.sub c1 fun j hj' => ?_) fun j hj' => ?_
    · have := hv j hj'
      simp only [Nat.succ_ne_zero, false_and, if_false] at this
      linarith
    · simp only [Nat.succ_ne_zero, false_and, if_false]
      ring
theorem m_wave (h : GoodF Q k) (hsm : k.sm ≤ 62) {r : ℕ} (hr : r < Q.mm) {w : IntWave} (hw : WOK w) (hG : ∀ β : ℝ, ‖gw (changed w.toCoef) β‖ ≤ 3 / 10) {es : List Pr} {e : ℕ → ℤ × ℤ}
    (hes : es.length = Q.nc ∧ ∀ z < Q.nc, IsPack (47 * Q.F) Q.c (es.getD z ⟨0, 0⟩).re (fun l => (e (Q.c * z + l)).1 + 2 ^ (Q.se + 1)) ∧
      IsPack (47 * Q.F) Q.c (es.getD z ⟨0, 0⟩).im (fun l => (e (Q.c * z + l)).2 + 2 ^ (Q.se + 1)))
    (he : ∀ j < Q.n, 16 * |(e j).1| ≤ 17 * 2 ^ Q.se ∧ 16 * |(e j).2| ≤ 17 * 2 ^ Q.se)
    (hd : ∀ j < Q.n, |((e j).1 : ℝ) - 2 ^ Q.se * Real.cos (phase 1 (nodeB Q r j) w.p.natAbs (wv w))| ≤ 1281 ∧
      |((e j).2 : ℝ) - 2 ^ Q.se * Real.sin (phase 1 (nodeB Q r j) w.p.natAbs (wv w))| ≤ 1281) :
    ∃ td : ℕ → ℤ × ℤ, (IsPack k.F Q.n (waveF Q k (Q.n / 6) r (baseQ Q k r) w es).re (fun j => (td j).1 + 2 ^ k.sm) ∧
        IsPack k.F Q.n (waveF Q k (Q.n / 6) r (baseQ Q k r) w es).im (fun j => (td j).2 + 2 ^ k.sm)) ∧
      ∀ j < Q.n, |((td j).1 : ℝ) - 2 ^ k.sm * (gw (changed w.toCoef) (nodeB Q r j)).re| ≤ 1 ∧ |((td j).2 : ℝ) - 2 ^ k.sm * (gw (changed w.toCoef) (nodeB Q r j)).im| ≤ 1 := by
  have hh : 0 < Q.n / 6 := by have := m_n h; have := h.good.n_pos; omega
  obtain ⟨g1, p1, q1⟩ := rowG_spec h hr hw (f := fI) hw.sI
  obtain ⟨g2, p2, q2⟩ := rowG_spec h hr hw (f := fN) hw.sN
  obtain ⟨j1, j2⟩ := join_spec h (G := ⟨rowG Q k (Q.n / 6) (baseQ Q k r) (coefs fI w) (mu k w), rowG Q k (Q.n / 6) (baseQ Q k r) (coefs fN w) (mu k w)⟩)
    (fun j hj => ⟨(q1 j hj).1, (q2 j hj).1⟩) p1 p2 hes he
  obtain ⟨u1, P1, U1⟩ := poleR_spec (h := Q.n / 6) hh (F_pos' h) hsm hw (x := w.c.1) fun a ha => by
    have h1 := (Complex.abs_re_le_norm _).trans (hG (π / 3 * a)); rw [(gw_pole hw ha).1] at h1; simp at h1; linarith
  obtain ⟨u2, P2, U2⟩ := poleR_spec (h := Q.n / 6) hh (F_pos' h) hsm hw (x := w.c.2) fun a ha => by
    have h1 := (Complex.abs_im_le_norm _).trans (hG (π / 3 * a)); rw [(gw_pole hw ha).1] at h1; simp at h1; linarith
  set v1 : ℕ → ℤ := fun j => (g1 j * ((e j).1 - 2 ^ Q.se) - g2 j * (e j).2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX with hv1
  set v2 : ℕ → ℤ := fun j => (g1 j * (e j).2 + g2 j * ((e j).1 - 2 ^ Q.se) + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX with hv2
  have all : ∀ j < Q.n, |((v1 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u1 (j / (Q.n / 6)) else 0 : ℤ) : ℝ) - 2 ^ k.sm * (gw (changed w.toCoef) (nodeB Q r j)).re| ≤ 1 ∧
      |((v2 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u2 (j / (Q.n / 6)) else 0 : ℤ) : ℝ) - 2 ^ k.sm * (gw (changed w.toCoef) (nodeB Q r j)).im| ≤ 1 := by
    intro j hj
    obtain ⟨d1, d2⟩ := hd j hj
    obtain ⟨m1, a1, b1⟩ := q1 j hj
    obtain ⟨m2, a2, b2⟩ := q2 j hj
    have e1 : ∀ φ : ℝ, |((e j).1 : ℝ) - 2 ^ Q.se * Real.cos φ| ≤ 1281 → |(((e j).1 - 2 ^ Q.se : ℤ) : ℝ) - 2 ^ Q.se * (Real.cos φ - 1)| ≤ 1281 := fun φ hφ => by
      refine le_of_eq_of_le (congrArg _ ?_) hφ; push_cast; ring
    by_cases c : r = 0 ∧ j % (Q.n / 6) = 0
    · obtain ⟨rfl, c0⟩ := c
      have hja : Q.n / 6 * (j / (Q.n / 6)) = j := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero c0)
      have ha : j / (Q.n / 6) < 6 := (Nat.div_lt_iff_lt_mul hh).2 (by have := m_n h; omega)
      rw [if_pos ⟨rfl, c0⟩, if_pos ⟨rfl, c0⟩]
      generalize j / (Q.n / 6) = a at *
      rw [← hja, m_pole h] at d1 d2 ⊢
      obtain ⟨V, one⟩ := gw_pole hw ha
      have o1 : Real.cos (phase 1 (π / 3 * a) w.p.natAbs (wv w)) = 1 := by rw [← Complex.exp_ofReal_mul_I_re, one, Complex.one_re]
      have o2 : Real.sin (phase 1 (π / 3 * a) w.p.natAbs (wv w)) = 0 := by rw [← Complex.exp_ofReal_mul_I_im, one, Complex.one_im]
      rw [hja] at d1 d2 ⊢
      rw [o1, mul_one] at d1
      rw [o2, mul_zero, sub_zero] at d2
      have d1' : |(e j).1 - 2 ^ Q.se| ≤ 1281 := by exact_mod_cast d1
      have d2' : |(e j).2| ≤ 1281 := by exact_mod_cast d2
      have z1 : v1 j = 0 := by
        have := m_zero h (g1 := g1 j) (g2 := -g2 j) m1 (by rwa [abs_neg]) d1' d2'
        rw [hv1]; simpa only [neg_mul, ← sub_eq_add_neg] using this
      have z2 : v2 j = 0 := m_zero h m1 m2 d2' d1'
      rw [z1, z2, zero_add, zero_add, V]
      simpa using And.intro (U1 a ha) (U2 a ha)
    · rw [if_neg c, if_neg c, add_zero, add_zero]
      have hs : Real.sin (3 * nodeB Q r j) ≠ 0 := m_sin h fun hdv => c <| by
        have h1 : r = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_left (Dvd.intro _ rfl)).1 (dvd_trans (Dvd.intro _ rfl) hdv)) hr
        subst h1
        rw [zero_add] at hdv
        exact ⟨rfl, Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left h.good.mm_pos hdv)⟩
      set φ : ℝ := phase 1 (nodeB Q r j) w.p.natAbs (wv w) with hφ
      have s1 : |Real.cos φ - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos φ, Real.cos_le_one φ]
      have s2 : |Real.sin φ| ≤ 2 := (Real.abs_sin_le_one φ).trans (by norm_num)
      rw [gw_wave hw hs, ← hφ]
      constructor
      · have := m_cut h (g1 := g1 j) (g2 := -g2 j) (G2 := -gpart fN w (nodeB Q r j)) a1
          (by rw [← abs_neg]; refine le_of_eq_of_le (congrArg _ ?_) a2; push_cast; ring) b1 (by rwa [abs_neg]) (e1 φ d1) d2 s1 s2
        refine le_of_eq_of_le (congrArg _ (congrArg₂ _ ?_ ?_)) this
        · rw [hv1]; simp only [neg_mul, ← sub_eq_add_neg]
        · congr 1
          simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
          ring
      · have := m_cut h (g1 := g1 j) (g2 := g2 j) a1 a2 b1 b2 d2 (e1 φ d1) s2 s1
        refine le_of_eq_of_le (congrArg _ (congrArg₂ _ rfl ?_)) this
        congr 1
        simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        ring
  have lo : ∀ (z : ℤ) (y : ℝ), |(z : ℝ) - 2 ^ k.sm * y| ≤ 1 → |y| ≤ 3 / 10 → -2 ^ k.sm ≤ z := by
    intro z y h1 h2
    have M1 : (2 : ℝ) ^ 20 ≤ 2 ^ k.sm := pow_le_pow_right₀ (by norm_num) h.sm_lo
    have h3 : (-2 ^ k.sm : ℝ) ≤ z := by nlinarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
    exact_mod_cast h3
  refine ⟨fun j => (v1 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u1 (j / (Q.n / 6)) else 0, v2 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u2 (j / (Q.n / 6)) else 0), ⟨?_, ?_⟩, all⟩
  · exact m_row h h.h11 j1 (fun _ => P1) fun j hj => lo _ _ (all j hj).1 ((Complex.abs_re_le_norm _).trans (hG _))
  · exact m_row h h.h11 j2 (fun _ => P2) fun j hj => lo _ _ (all j hj).2 ((Complex.abs_im_le_norm _).trans (hG _))
theorem m_ang (h : GoodF Q k) (r j : ℕ) : 2 * π * j / Q.n + ang (r * 2 ^ (20 - Q.L)) = nodeB Q r j := by
  have e1 : (2 : ℝ) ^ (20 - Q.L) * 2 ^ Q.L = 2 ^ 20 := by rw [← pow_add]; congr 1; have := h.L_hi; omega
  have e2 : (Q.nn : ℝ) = 12 * 2 ^ Q.L := by unfold Par.nn; push_cast; ring
  have e3 : (Q.nn : ℝ) = Q.mm * Q.n := by exact_mod_cast h.good.nn_eq
  have n0 : (0 : ℝ) < Q.n := by exact_mod_cast h.good.n_pos
  have m0 : (0 : ℝ) < Q.mm := by exact_mod_cast h.good.mm_pos
  have h1 : 2 * π * j / Q.n = 2 * π * (Q.mm * j) / Q.nn := by rw [e3]; field_simp
  have h2 : ang (r * 2 ^ (20 - Q.L)) = 2 * π * r / Q.nn := by unfold ang; rw [e2, ← e1]; push_cast; field_simp; ring
  rw [h1, h2, nodeB]
  push_cast
  ring
theorem m_circ (G : Glob) (gs : List (List IntWave)) : circF Q k G gs = mapL (classF Q k G gs (coR Q k) (siR Q k) Q.nn Q.mm (Q.n / 6)) (iota 0 Q.mm) := rfl
theorem circF_ok {T : List IntWave} (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK w) (hWs : WavesOK (groupsW T))
    (hS : ∀ β : ℝ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) (h : GoodF Q k) (hsm : k.sm ≤ 62) {G : Glob} {M : ℕ} (hG : PowOK Q G M)
    (hg : G.groups = wavesOf (groupsW T)) :
    ∃ td : Dig, ∀ r < Q.mm, ((circF Q k G (groupsI T)).getD r []).length = 5 ∧ ∀ p < 5, (((circF Q k G (groupsI T)).getD r []).getD p []).length = ((groupsI T).getD p []).length ∧
      ∀ i < ((groupsI T).getD p []).length, (IsPack k.F Q.n ((((circF Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).re (fun j => (td r p i j).1 + 2 ^ k.sm) ∧
          IsPack k.F Q.n ((((circF Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).im (fun j => (td r p i j).2 + 2 ^ k.sm)) ∧
        ∀ j < Q.n, |((td r p i j).1 : ℝ) - 2 ^ k.sm * (gw (changed (((groupsI T).getD p []).getD i CT.iw0).toCoef) (nodeB Q r j)).re| ≤ 1 ∧
          |((td r p i j).2 : ℝ) - 2 ^ k.sm * (gw (changed (((groupsI T).getD p []).getD i CT.iw0).toCoef) (nodeB Q r j)).im| ≤ 1 := by
  have hGB := CT.GB_of hS
  have gl : (groupsI T).length = 5 := by simp [groupsI]
  have wn : ∀ p, waveNum G.groups p = ((groupsI T).getD p []).length := fun p => by rw [hg, CT.waveNum_eq]
  have hn := h.good.n_pos
  have hq : ∀ g ∈ G.groups, ∀ w ∈ g, w.q < 5 := by
    rw [hg]
    intro g hg' w hw
    obtain ⟨g', h1, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨w', h2, rfl⟩ := List.mem_map.1 hw
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 h1
    exact Nat.lt_succ_of_le ((hWs.2 p (hWs.1 ▸ hp)).2 w' (by rw [List.getD_eq_getElem _ _ hp]; exact h2)).2
  have se : (1 : ℝ) + 2 ^ Q.se * (2560 / 2 ^ Q.su) ≤ 1281 := by
    have s1 : (2 : ℝ) ^ Q.se * 2 ≤ 2 ^ Q.su := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) h.good.se_hi
    have : (2 : ℝ) ^ Q.se * (2560 / 2 ^ Q.su) ≤ 1280 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    linarith
  have key : ∀ r < Q.mm, ((circF Q k G (groupsI T)).getD r []).length = 5 ∧ ∀ p < 5, (((circF Q k G (groupsI T)).getD r []).getD p []).length = ((groupsI T).getD p []).length ∧
      ∀ i < ((groupsI T).getD p []).length, ∃ td : ℕ → ℤ × ℤ, (IsPack k.F Q.n ((((circF Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).re (fun j => (td j).1 + 2 ^ k.sm) ∧
          IsPack k.F Q.n ((((circF Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).im (fun j => (td j).2 + 2 ^ k.sm)) ∧
        ∀ j < Q.n, |((td j).1 : ℝ) - 2 ^ k.sm * (gw (changed (((groupsI T).getD p []).getD i CT.iw0).toCoef) (nodeB Q r j)).re| ≤ 1 ∧
          |((td j).2 : ℝ) - 2 ^ k.sm * (gw (changed (((groupsI T).getD p []).getD i CT.iw0).toCoef) (nodeB Q r j)).im| ≤ 1 := by
    intro r hr
    have h1 : r * 2 ^ (20 - Q.L) * Q.n < 12582912 := by
      have e0 : 2 ^ (20 - Q.L) * 2 ^ Q.L = 2 ^ 20 := by rw [← pow_add]; congr 1; have := h.L_hi; omega
      calc r * 2 ^ (20 - Q.L) * Q.n = 2 ^ (20 - Q.L) * (r * Q.n) := by ring
        _ < 2 ^ (20 - Q.L) * (Q.mm * Q.n) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hr hn) (by positivity)
        _ = 12 * (2 ^ (20 - Q.L) * 2 ^ Q.L) := by rw [← h.good.nn_eq, Par.nn]; ring
        _ = 12582912 := by rw [e0]; norm_num
    have h6 : 6 ≤ Q.n := Nat.le_of_dvd hn h.six
    obtain ⟨ed, ⟨L5, E1⟩, E2, E3⟩ := eStage Q G M 1 (offF Q (r * 2 ^ (20 - Q.L))) h.good hG (by norm_num) le_rfl (offF_ok h.su_hi (by nlinarith))
      ((Nat.le_div_iff_mul_le hn).2 h1.le) (by rw [hg]; simp [wavesOf, groupsW, groupsI]) hq
    generalize hEt : eTable Q.con G.groups _ = Et at L5 E1
    have cr : (circF Q k G (groupsI T)).getD r [] = zipL (fun (g : List IntWave) (e : List (List Pr)) => zipL (waveF Q k (Q.n / 6) r (baseQ Q k r)) g e) (groupsI T) Et := by
      rw [m_circ, mapL_eq, getD_mapX _ _ _ 0 _ (by rw [len_iota]; exact hr), getD_iota _ _ _ hr, ← hEt]
      rfl
    refine ⟨by rw [cr, zipL_eq, List.length_zipWith, gl, L5]; rfl, fun p hp => ?_⟩
    obtain ⟨Lp, Ei⟩ := E1 p hp
    rw [wn] at Lp Ei
    have c2 : ((circF Q k G (groupsI T)).getD r []).getD p [] = zipL (waveF Q k (Q.n / 6) r (baseQ Q k r)) ((groupsI T).getD p []) (Et.getD p []) := by
      rw [cr, zipL_eq, getD_zip' _ _ _ p [] [] [] (by rw [gl]; exact hp) (by rw [L5]; exact hp)]
    refine ⟨by rw [c2, zipL_eq, List.length_zipWith, Lp, min_self], fun i hi => ?_⟩
    have hi' : i < waveNum G.groups p := by rw [wn]; exact hi
    have mw := CT.getD_mem ((groupsI T).getD p []) CT.iw0 hi
    have ww : (G.groups.getD p []).getD i ⟨0, true⟩ = wv (((groupsI T).getD p []).getD i CT.iw0) := by rw [hg, Round.wavesOf_at, CT.waveAt_eq T hi]; rfl
    have wp : (((groupsI T).getD p []).getD i CT.iw0).p = p := ((hWs.2 p hp).2 _ (by rw [groupsW_getD]; exact List.mem_map.2 ⟨_, mw, rfl⟩)).1
    rw [c2, zipL_eq, getD_zip' _ _ _ i CT.iw0 [] _ hi (by rw [Lp]; exact hi)]
    refine m_wave h hsm hr (hT p hp _ mw) (fun β => hGB β p i hp hi) (Ei i hi) (E2 p hp i hi') fun j hj => ?_
    have e3 := E3 p hp i hi' j hj
    rw [ww, show (offF Q (r * 2 ^ (20 - Q.L))).f = r * 2 ^ (20 - Q.L) from rfl, m_ang h] at e3
    rw [wp, Int.natAbs_natCast]
    exact ⟨e3.1.trans se, e3.2.trans se⟩
  choose! td htd using fun r hr p hp i hi => ((key r hr).2 p hp).2 i hi
  exact ⟨td, fun r hr => ⟨(key r hr).1, fun p hp => ⟨((key r hr).2 p hp).1, fun i hi => htd r hr p hp i hi⟩⟩⟩
theorem m_bd {Ws : List (List WaveCoef)} (hWs : WavesOK Ws) (hS : ∀ β : ℝ, (Ws.flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) {P : Par} (h20 : 20 ≤ P.sm) {td : Dig}
    (hd : CircOK P Ws td) : CircBd P (wavesOf Ws) td := by
  intro r hr j hj
  set β : ℝ := 2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn with hβ
  have M1 : (2 : ℝ) ^ 20 ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) h20
  have key : ∀ x y : ℝ, |x - 2 ^ P.sm * y| ≤ 1 → |x| ≤ 2 ^ P.sm * |y| + 1 := fun x y hxy => by
    have := abs_add_le (x - 2 ^ P.sm * y) (2 ^ P.sm * y)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P.sm)] at this
    linarith
  have h1 : ∀ p ∈ Finset.range 5, ∑ i ∈ Finset.range (Ws.getD p []).length, (|((td r p i j).1 : ℝ)| + |((td r p i j).2 : ℝ)|) ≤
      2 ^ P.sm * (3 / 2 * ∑ i ∈ Finset.range (Ws.getD p []).length, ‖gw (waveAt Ws p i) β‖) + 18 := by
    intro p hp
    have hp5 := Finset.mem_range.1 hp
    have h2 : ∀ i ∈ Finset.range (Ws.getD p []).length, |((td r p i j).1 : ℝ)| + |((td r p i j).2 : ℝ)| ≤ 2 ^ P.sm * (3 / 2 * ‖gw (waveAt Ws p i) β‖) + 2 := fun i hi => by
      obtain ⟨a, b⟩ := hd r hr p hp5 i (Finset.mem_range.1 hi) j hj
      have := mul_le_mul_of_nonneg_left (CT.re_im_le (gw (waveAt Ws p i) β)) (by positivity : (0 : ℝ) ≤ 2 ^ P.sm)
      linarith [key _ _ a, key _ _ b]
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have : ((Ws.getD p []).length : ℝ) ≤ 9 := by exact_mod_cast (hWs.2 p hp5).1
    linarith
  have h3 := Finset.sum_le_sum h1
  have h4 := sum_groups Ws (fun w : WaveCoef => ‖gw w β‖) ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩
  rw [hWs.1] at h4
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  have h5 := mul_le_mul_of_nonneg_left (h4.le.trans (hS β)) (by positivity : (0 : ℝ) ≤ 2 ^ P.sm * (3 / 2))
  simp only [Round.wavesOf_num]
  have h6 : (2 : ℝ) * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (Ws.getD p []).length, (|((td r p i j).1 : ℝ)| + |((td r p i j).2 : ℝ)|) ≤ 2 ^ P.sm := by
    rw [nsmul_eq_mul] at h3
    unfold waveAt at h3
    norm_num only at M1 h3
    linarith
  exact_mod_cast h6
theorem circF_sound {T : List IntWave} (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK w) (hWs : WavesOK (groupsW T))
    (hS : ∀ β : ℝ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) (h : GoodF Q k) (hsm : k.sm ≤ 62) {G : Glob} {M : ℕ} (hG : PowOK Q G M)
    (hg : G.groups = wavesOf (groupsW T)) {P : Par} (hP : P.F = k.F ∧ P.sm = k.sm ∧ P.c = Q.c ∧ P.nc = Q.nc ∧ P.L = Q.L) :
    ∃ td : Dig, CircHolds P (wavesOf (groupsW T)) (circF Q k G (groupsI T)) td ∧ CircBd P (wavesOf (groupsW T)) td ∧ CircOK P (groupsW T) td := by
  obtain ⟨td, H⟩ := circF_ok hT hWs hS h hsm hG hg
  obtain ⟨a1, a2, a3, a4, a5⟩ := hP
  have en : P.n = Q.n := by unfold Par.n; rw [a3, a4]
  have em : P.mm = Q.mm := by unfold Par.mm; rw [a3, a4, a5]
  have eN : P.nn = Q.nn := by unfold Par.nn; rw [a5]
  have ok : CircOK P (groupsW T) td := by
    intro r hr p hp i hi j hj
    rw [groupsW_getD, List.length_map] at hi
    rw [en] at hj
    rw [em] at hr
    rw [CT.waveAt_eq T hi, a2, em, eN]
    exact (((H r hr).2 p hp).2 i hi).2 j hj
  refine ⟨td, ⟨?_, fun r hr => ?_⟩, m_bd hWs hS (by rw [a2]; exact h.sm_lo) ok, ok⟩
  · rw [em, m_circ, mapL_eq, List.length_map, len_iota]
  · rw [em] at hr
    refine ⟨(H r hr).1, fun p hp => ?_⟩
    rw [CT.waveNum_eq, a1, a2, en]
    exact ⟨((H r hr).2 p hp).1, fun i hi => (((H r hr).2 p hp).2 i hi).1⟩
end
end E99Hoop.Slim.S02
end

section -- E99Hoop.Slim.S02.LMain
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Sound
theorem core_of (hI : IntStmt) (hE : EStmt) (hR : RealStmt) : CoreStmt := by
  intro Ws P G circ C D1 gs l L hT hL h
  have hS : levS P l L = true := (andB_iff.1 (show andB (levS P l L) _ = true from h)).1
  obtain ⟨ed, e1, e2⟩ := hE Ws P G circ gs l L hT hS
  obtain ⟨td, t1, t2, t3⟩ := hT.tab
  have g : G.groups = wavesOf Ws := hT.groups
  obtain ⟨-, hd⟩ := hI P G circ l L td ed hT.good (g ▸ hT.grp) hL.pack hL.trans hL.tab hL.θ_le t1 t2 e1 h
  intro e he d hd' x y hx hy t
  exact hR Ws P C D1 gs l L td ed hT.good hT.waves t3 (g ▸ t2) hT.gsum hT.gs_mem.1 hT.gs_mem.2 hT.EE_le hL hS (g ▸ e2) d (g ▸ hd e he d hd') x y hx hy t
theorem pan_of (hC : CoreStmt) (hL : LinkStmt) (hD : ∀ (st Dc : ℕ) (ps : List S04.Pan), (lvlOf st Dc ps).Dc = Dc) : PanStmt2 := by
  intro Ws P G circ C D1 gs l ps hT hR h p hp hn
  obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (lnkOK P.con.st ps (lvlOf P.con.st 324 ps)) (levOK P l G circ (lvlOf P.con.st 324 ps)) = true from h)
  have hR' : LevRoom Ws P C D1 gs l (lvlOf P.con.st 324 ps).Dc := (hD P.con.st 324 ps).symm ▸ hR
  exact hL Ws.flatten (2 * l.H) P.n P.con.st ps _ hT.good.n_pos ((Nat.mul_comm P.n P.st).trans hT.good.st_eq) h1 (hC Ws P G circ C D1 gs l _ hT hR' h2) p hp hn
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.S02.LNum
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Sound
noncomputable section
namespace Num
set_option maxRecDepth 100000 in
theorem ang_a (a : ℕ) : ang (1048576 + a) = π / 6 + ang a := by unfold ang; push_cast; ring
set_option maxRecDepth 100000 in
theorem ang_in {x : ℕ} (hx : x ≤ 6291456) : 0 ≤ ang x ∧ ang x ≤ π := by
  have h : (x : ℝ) ≤ 6291456 := by exact_mod_cast hx
  have h2 : (x : ℝ) / 2 ^ 20 ≤ 6 := by rw [div_le_iff₀ (by positivity)]; linarith
  unfold ang
  exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
set_option maxRecDepth 100000 in
theorem sa_err {a : ℕ} (ha : a ≤ 1048576) : |((csU (1048576 + a)).s : ℝ) * uu - Real.sin (π / 6 + ang a)| ≤ 512 * uu := by
  rw [← ang_a]
  exact (parts_of_norm (csU_err (by omega))).2
set_option maxRecDepth 100000 in
theorem sin_lo {a : ℕ} (ha : a ≤ 1048576) : 1 / 2 ≤ Real.sin (π / 6 + ang a) := by
  have h : (a : ℝ) ≤ 1048576 := by exact_mod_cast ha
  have h2 : (a : ℝ) / 2 ^ 20 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h0 : 0 ≤ (a : ℝ) / 2 ^ 20 := by positivity
  have hp := Real.pi_pos
  rw [← Real.sin_pi_div_six]
  unfold ang
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
set_option maxRecDepth 100000 in
theorem quo {S s σ y δ : ℝ} (hS : 1 / 2 ≤ S) (hS1 : S ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hs : |s - S| ≤ δ) (hσ : |σ - y| ≤ δ) (hδ : δ ≤ 1 / 100) :
    |σ / s ^ 2 - y / S ^ 2| ≤ 100 * δ := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans hs
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have q1 : 1 / 5 ≤ s ^ 2 := by nlinarith
  have q2 : 1 / 4 ≤ S ^ 2 := by nlinarith
  have q3 : S ^ 2 ≤ 1 := by nlinarith
  have q4 : 1 / 5 * (1 / 4) ≤ s ^ 2 * S ^ 2 := mul_le_mul q1 q2 (by norm_num) (by positivity)
  have q5 : 0 < s ^ 2 * S ^ 2 := by linarith
  rw [div_sub_div _ _ (by linarith : (0 : ℝ) < s ^ 2).ne' (by linarith : (0 : ℝ) < S ^ 2).ne', abs_div, abs_of_pos q5, div_le_iff₀ q5,
    show σ * S ^ 2 - s ^ 2 * y = (σ - y) * S ^ 2 + y * ((S - s) * (S + s)) by ring]
  have a1 : |(σ - y) * S ^ 2| ≤ δ * 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg S)]
    exact mul_le_mul hσ q3 (sq_nonneg S) δ0
  have a2 : |y * ((S - s) * (S + s))| ≤ 1 * (δ * 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hy, abs_sub_comm S s, abs_of_nonneg (by linarith : 0 ≤ S + s)]
    exact mul_le_mul hy1 (mul_le_mul hs (by linarith) (by linarith) δ0) (mul_nonneg (abs_nonneg _) (by linarith)) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_left q4 (by linarith : 0 ≤ 100 * δ)
  refine (abs_add_le _ _).trans ?_
  linarith
set_option maxRecDepth 100000 in
theorem kf {S : ℝ} {sa x : ℕ} (hS : 1 / 2 ≤ S) (hS1 : S ≤ 1) (hs : |(sa : ℝ) * uu - S| ≤ 512 * uu) (hx : x ≤ 6291456) :
    |((sinU x * 2 ^ 217 / (sa * sa) : ℕ) : ℝ) - 2 ^ 57 * (Real.sin (ang x) / S ^ 2)| ≤ 3 / 2 := by
  have hu := uu_pos
  have hu2 := uu_small
  obtain ⟨g0, g1⟩ := ang_in hx
  have h1 := quo hS hS1 (Real.sin_nonneg_of_nonneg_of_le_pi g0 g1) (Real.sin_le_one _) hs (sinU_err hx) (by linarith)
  have h2 : (2 : ℝ) ^ 57 * (100 * (512 * uu)) ≤ 1 / 2 := by unfold uu; norm_num
  have h3 := (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ 57)).trans h2
  have t0 : 0 < (sa : ℝ) * uu := by linarith [(abs_le.1 hs).1]
  have sa0 : (0 : ℝ) < sa := (mul_pos_iff_of_pos_right hu).1 t0
  have sa1 : 0 < sa := by exact_mod_cast sa0
  have e : ((sinU x * 2 ^ 217 : ℕ) : ℝ) / ((sa * sa : ℕ) : ℝ) = 2 ^ 57 * ((sinU x : ℝ) * uu / ((sa : ℝ) * uu) ^ 2) := by
    push_cast
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((sinU x : ℝ) * sa ^ 2 * uu * 2 ^ 57) * uu_mul
  have f1 : ((sinU x * 2 ^ 217 / (sa * sa) : ℕ) : ℝ) ≤ ((sinU x * 2 ^ 217 : ℕ) : ℝ) / ((sa * sa : ℕ) : ℝ) := Nat.cast_div_le
  have f2 : ((sinU x * 2 ^ 217 : ℕ) : ℝ) / ((sa * sa : ℕ) : ℝ) ≤ ((sinU x * 2 ^ 217 / (sa * sa) : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by push_cast; positivity)]
    exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (sinU x * 2 ^ 217 / (sa * sa))) (Nat.mul_pos sa1 sa1)).le
  rw [e] at f1 f2
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 57), ← abs_mul, mul_sub] at h3
  obtain ⟨b1, b2⟩ := abs_le.1 h3
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
def kapK (K sa A : Nat) : Nat :=
  (fun f : Nat → Nat => @Bool.rec (fun _ => Nat) (Nat.add K (f (Nat.sub (Nat.mul 2 A) 6291456))) (Nat.sub K (f (Nat.mul 2 A))) (Nat.ble (Nat.mul 2 A) 6291456))
    (fun x : Nat => Nat.div (Nat.mul (sinU x) (Nat.pow 2 217)) (Nat.mul sa sa))
set_option maxRecDepth 100000 in
theorem K_ok : |((1319331389866664842 : ℕ) : ℝ) - 2 ^ 60 * (1 + √3 / 12)| ≤ 1 := by
  have h1 : (1.7320508075688772935 : ℝ) ≤ √3 := by apply Real.le_sqrt_of_sq_le; norm_num
  have h2 : √3 ≤ (1.7320508075688772936 : ℝ) := by rw [Real.sqrt_le_left (by positivity)]; norm_num
  rw [abs_le]
  constructor <;> · push_cast; linarith
set_option maxRecDepth 100000 in
theorem kap_core {K sa A : ℕ} {S : ℝ} (hK : |(K : ℝ) - 2 ^ 60 * (1 + √3 / 12)| ≤ 1) (hS : 1 / 2 ≤ S) (hS1 : S ≤ 1) (hs : |(sa : ℝ) * uu - S| ≤ 512 * uu) (hA : A ≤ 6291456) :
    |(kapK K sa A : ℝ) - (2 ^ 60 * (1 + √3 / 12) - 2 ^ 57 * (Real.sin (2 * ang A) / S ^ 2))| ≤ 3 := by
  obtain ⟨k1, k2⟩ := abs_le.1 hK
  rcases le_or_gt (2 * A) 6291456 with h | h
  · have b : Nat.ble (Nat.mul 2 A) 6291456 = true := Nat.ble_eq_true_of_le h
    have k : kapK K sa A = K - sinU (2 * A) * 2 ^ 217 / (sa * sa) := by unfold kapK; rw [b]; rfl
    have f := kf hS hS1 hs h
    rw [show ang (2 * A) = 2 * ang A by unfold ang; push_cast; ring] at f
    obtain ⟨f1, f2⟩ := abs_le.1 f
    have m : Real.sin (2 * ang A) / S ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sin_le_one (2 * ang A)]
    have le : sinU (2 * A) * 2 ^ 217 / (sa * sa) ≤ K := by
      have : ((sinU (2 * A) * 2 ^ 217 / (sa * sa) : ℕ) : ℝ) ≤ K := by linarith [Real.sqrt_nonneg 3]
      exact_mod_cast this
    rw [k, Nat.cast_sub le, abs_le]
    constructor <;> linarith
  · have b : Nat.ble (Nat.mul 2 A) 6291456 = false := by
      rw [Bool.eq_false_iff]
      exact fun h' => absurd (Nat.le_of_ble_eq_true h') (not_le.2 h)
    have k : kapK K sa A = K + sinU (2 * A - 6291456) * 2 ^ 217 / (sa * sa) := by unfold kapK; rw [b]; rfl
    have f := kf hS hS1 hs (by omega : 2 * A - 6291456 ≤ 6291456)
    rw [show ang (2 * A - 6291456) = 2 * ang A - π by unfold ang; rw [Nat.cast_sub h.le]; push_cast; ring, Real.sin_sub_pi, neg_div, mul_neg] at f
    obtain ⟨f1, f2⟩ := abs_le.1 f
    rw [k, Nat.cast_add, abs_le]
    constructor <;> linarith
set_option maxRecDepth 100000 in
theorem kap_of {K : ℕ} (hK : |(K : ℝ) - 2 ^ 60 * (1 + √3 / 12)| ≤ 1) {a A : ℕ} (ha : a ≤ 1048576) (hA : A ≤ 6291456) :
    |(kapK K (csU (1048576 + a)).s A : ℝ) - 2 ^ 60 * (1 - shr (circR (π / 6 + ang a)) A)| ≤ 3 := by
  have e : 2 ^ 60 * (1 - shr (circR (π / 6 + ang a)) A) = 2 ^ 60 * (1 + √3 / 12) - 2 ^ 57 * (Real.sin (2 * ang A) / Real.sin (π / 6 + ang a) ^ 2) := by
    unfold shr circR; ring
  rw [e]
  exact kap_core hK (sin_lo ha) (Real.sin_le_one _) (sa_err ha) hA
set_option maxRecDepth 100000 in
theorem rd_err (tt v : ℕ) : |(rdT tt v : ℝ) - tt * (v * uu)| ≤ 1 / 2 := by
  have h := p_div (tt * v) (D := 2 ^ 159) (by positivity)
  have e : rdT tt v = (tt * v + 2 ^ 159) >>> 160 := rfl
  rw [e, Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 160 = 2 * 2 ^ 159 by norm_num]
  refine (le_of_eq ?_).trans h
  congr 2
  unfold uu
  push_cast
  ring
set_option maxRecDepth 100000 in
def qd (c s q : ℕ) : SI × SI :=
  @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk false c) (SI.mk false s))
    (fun q _ => @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk true s) (SI.mk false c))
      (fun q _ => @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk true c) (SI.mk true s)) (fun _ _ => Prod.mk (SI.mk false s) (SI.mk true c)) q) q) q
set_option maxRecDepth 100000 in
theorem csL_qd (tt N m : ℕ) :
    csL tt N m = qd (rdT tt (csU (m % (N / 4) * (12582912 / N))).c) (rdT tt (csU (m % (N / 4) * (12582912 / N))).s) (m / (N / 4)) := rfl
set_option maxRecDepth 100000 in
theorem neg_near {x y t e : ℝ} (h : |x - t * y| ≤ e) : |-x - t * -y| ≤ e := by
  rwa [show -x - t * -y = -(x - t * y) by ring, abs_neg]
set_option maxRecDepth 100000 in
theorem quad {c s q tt : ℕ} (hq : q < 4) {θ eT : ℝ} (c1 : |(c : ℝ) - tt * Real.cos θ| ≤ eT) (s1 : |(s : ℝ) - tt * Real.sin θ| ≤ eT) :
    |((qd c s q).1.z : ℝ) - tt * Real.cos (θ + q * (π / 2))| ≤ eT ∧ |((qd c s q).2.z : ℝ) - tt * Real.sin (θ + q * (π / 2))| ≤ eT := by
  interval_cases q
  · rw [show (qd c s 0).1.z = (c : ℤ) from rfl, show (qd c s 0).2.z = (s : ℤ) from rfl, show θ + ((0 : ℕ) : ℝ) * (π / 2) = θ by simp]
    simp only [Int.cast_natCast]
    exact ⟨c1, s1⟩
  · rw [show (qd c s 1).1.z = -(s : ℤ) from rfl, show (qd c s 1).2.z = (c : ℤ) from rfl, show θ + ((1 : ℕ) : ℝ) * (π / 2) = θ + π / 2 by simp,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp only [Int.cast_neg, Int.cast_natCast]
    exact ⟨neg_near s1, c1⟩
  · rw [show (qd c s 2).1.z = -(c : ℤ) from rfl, show (qd c s 2).2.z = -(s : ℤ) from rfl, show θ + ((2 : ℕ) : ℝ) * (π / 2) = θ + π by push_cast; ring,
      Real.cos_add_pi, Real.sin_add_pi]
    simp only [Int.cast_neg, Int.cast_natCast]
    exact ⟨neg_near c1, neg_near s1⟩
  · rw [show (qd c s 3).1.z = (s : ℤ) from rfl, show (qd c s 3).2.z = -(c : ℤ) from rfl, show θ + ((3 : ℕ) : ℝ) * (π / 2) = θ + π / 2 + π by push_cast; ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]
    simp only [Int.cast_neg, Int.cast_natCast]
    exact ⟨s1, neg_near c1⟩
set_option maxRecDepth 100000 in
theorem trig_core {tt N : ℕ} (h4 : 4 ∣ N) (hN : N ∣ 12582912) (h0 : 0 < N) {E eT : ℝ}
    (H : ∀ r < N / 4, |(rdT tt (csU (r * (12582912 / N))).c : ℝ) - tt * ((csU (r * (12582912 / N))).c * uu)| ≤ E ∧
      |(rdT tt (csU (r * (12582912 / N))).s : ℝ) - tt * ((csU (r * (12582912 / N))).s * uu)| ≤ E)
    (he : E + tt * (512 * uu) ≤ eT) : TrigN tt N (ctN tt N) (snN tt N) eT := by
  intro k
  have z1 : ctN tt N k = (csL tt N (k % N)).1.z := rfl
  have z2 : snN tt N k = (csL tt N (k % N)).2.z := rfl
  rw [z1, z2, csL_qd]
  obtain ⟨M, rfl⟩ := h4
  obtain ⟨d, hd⟩ := hN
  have M0 : 0 < M := by omega
  have e1 : 4 * M / 4 = M := by omega
  have e2 : 12582912 / (4 * M) = d := by rw [hd, Nat.mul_div_cancel_left _ h0]
  rw [e1, e2] at H ⊢
  have hr : k % (4 * M) % M < M := Nat.mod_lt _ M0
  have hq : k % (4 * M) / M < 4 := Nat.div_lt_of_lt_mul ((Nat.mod_lt k h0).trans_eq (mul_comm 4 M))
  have hk : k = 4 * M * (k / (4 * M)) + (M * (k % (4 * M) / M) + k % (4 * M) % M) := by rw [Nat.div_add_mod, Nat.div_add_mod]
  have hx : k % (4 * M) % M * d ≤ 3145728 := by
    have h1 : k % (4 * M) % M * d ≤ M * d := Nat.mul_le_mul_right d hr.le
    have h2 : 4 * (M * d) = 12582912 := by rw [← mul_assoc]; exact hd.symm
    omega
  generalize k % (4 * M) % M = r at *
  generalize k % (4 * M) / M = q at *
  generalize k / (4 * M) = u at *
  have hA : 2 * π * k / ((4 * M : ℕ) : ℝ) = ang (r * d) + q * (π / 2) + u * (2 * π) := by
    have M1 : (0 : ℝ) < ((4 * M : ℕ) : ℝ) := by exact_mod_cast h0
    have k' : (k : ℝ) = 4 * M * u + (M * q + r) := by exact_mod_cast hk
    have d' : (12582912 : ℝ) = 4 * M * d := by exact_mod_cast hd
    rw [div_eq_iff M1.ne']
    unfold ang
    push_cast
    linear_combination (2 * π) * k' + (π / 6 * r / 2 ^ 20) * d'
  rw [hA, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  obtain ⟨p1, p2⟩ := parts_of_norm (csU_err hx)
  obtain ⟨h1, h2⟩ := H r hr
  have tt0 : (0 : ℝ) ≤ tt := Nat.cast_nonneg tt
  have near : ∀ {R v y : ℝ}, |R - tt * v| ≤ E → |v - y| ≤ 512 * uu → |R - tt * y| ≤ eT := fun {R v y} a b => by
    rw [show R - tt * y = (R - tt * v) + tt * (v - y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg tt0]
    linarith [mul_le_mul_of_nonneg_left b tt0]
  exact quad hq (near h1 p1) (near h2 p2)
set_option maxRecDepth 100000 in
def rdOK (tt e v : Nat) : Bool :=
  andB (Nat.ble (Nat.mul (rdT tt v) (Nat.pow 2 160)) (Nat.add (Nat.mul tt v) e)) (Nat.ble (Nat.mul tt v) (Nat.add (Nat.mul (rdT tt v) (Nat.pow 2 160)) e))
set_option maxRecDepth 100000 in
def trigOK (tt N e : Nat) : Bool :=
  allL (fun k : Nat => (fun w : Cs => andB (rdOK tt e w.c) (rdOK tt e w.s)) (csU (Nat.mul k (Nat.div 12582912 N)))) (iota 0 (Nat.div N 4))
set_option maxRecDepth 100000 in
theorem rdOK_sound {tt e v : ℕ} (h : rdOK tt e v = true) : |(rdT tt v : ℝ) - tt * (v * uu)| ≤ e * uu := by
  unfold rdOK at h
  rw [andB_iff, ble_iff, ble_iff] at h
  have a : (rdT tt v : ℝ) * 2 ^ 160 ≤ tt * v + e := by exact_mod_cast h.1
  have b : (tt : ℝ) * v ≤ rdT tt v * 2 ^ 160 + e := by exact_mod_cast h.2
  have k : (rdT tt v : ℝ) * 2 ^ 160 * uu = rdT tt v := by rw [mul_assoc, mul_comm _ uu, uu_mul, mul_one]
  have a' := mul_le_mul_of_nonneg_right a uu_pos.le
  have b' := mul_le_mul_of_nonneg_right b uu_pos.le
  rw [add_mul, k] at a' b'
  rw [abs_le]
  constructor <;> linarith
end Num
open E99Hoop.Slim.S02.Lev.Num
set_option maxRecDepth 100000 in
theorem trigN_of {tt N e : ℕ} (h4 : 4 ∣ N) (hN : N ∣ 12582912) (h0 : 0 < N) (h : trigOK tt N e = true) {eT : ℝ} (he : ((e : ℝ) + tt * 512) / 2 ^ 160 ≤ eT) :
    TrigN tt N (ctN tt N) (snN tt N) eT := by
  refine trig_core h4 hN h0 (E := e * uu) (fun r hr => ?_) (le_trans (le_of_eq (by unfold uu; ring)) he)
  have h1 := allL_mem _ _ h r (by rw [iota_eq]; exact List.mem_range'_1.2 ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hr⟩)
  obtain ⟨h2, h3⟩ := andB_iff.1 h1
  exact ⟨rdOK_sound h2, rdOK_sound h3⟩
set_option maxRecDepth 100000 in
theorem trigN_half {tt N : ℕ} (h4 : 4 ∣ N) (hN : N ∣ 12582912) (h0 : 0 < N) {eT : ℝ} (he : 1 / 2 + (tt : ℝ) * 512 / 2 ^ 160 ≤ eT) :
    TrigN tt N (ctN tt N) (snN tt N) eT :=
  trig_core h4 hN h0 (E := 1 / 2) (fun _ _ => ⟨rd_err _ _, rd_err _ _⟩) (le_trans (le_of_eq (by unfold uu; ring)) he)
set_option maxRecDepth 100000 in
theorem trigN_le {tt N : ℕ} {ct sn : ℕ → ℤ} {eT : ℝ} (h : TrigN tt N ct sn eT) (h1 : eT < 1) (k : ℕ) : |ct k| ≤ tt ∧ |sn k| ≤ tt := by
  have key : ∀ {z : ℤ} {y : ℝ}, |(z : ℝ) - tt * y| ≤ eT → |y| ≤ 1 → |z| ≤ tt := fun {z y} a b => by
    have h2 := abs_add_le ((z : ℝ) - tt * y) (tt * y)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (Nat.cast_nonneg tt : (0 : ℝ) ≤ tt)] at h2
    have h3 := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg tt : (0 : ℝ) ≤ tt)
    have h4 : |(z : ℝ)| < tt + 1 := by linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast h4)
  exact ⟨key (h k).1 (Real.abs_cos_le_one _), key (h k).2 (Real.abs_sin_le_one _)⟩
set_option maxRecDepth 100000 in
theorem sd_of {P : Par} {a : ℕ} (ha : a ≤ 1048576) (hJ : 20 + P.ff ≤ 62) {offs : List Off} {s : Sd}
    (h : sdOK (tabAt (20 + P.ff)) (20 + P.ff) P.st (csU (1048576 + a)).s offs s = true) :
    SdFits P offs.length s ∧ (offs.getD s.e1 ⟨0, 0, 0⟩).f = s.p1 % P.st ∧ (offs.getD s.e2 ⟨0, 0, 0⟩).f = s.p2 % P.st ∧ (s.p1 + 2 * s.A) % 12582912 = s.p2 ∧
      |fine P s.B - Real.arccos (circR (π / 6 + ang a) * Real.sin (ang s.A))| ≤ fine P 1 := by
  unfold sdOK at h
  simp only [andB_iff, ble_iff] at h
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d⟩ := h
  rw [S03.PackW.lenL_eq] at b1 b2
  have c1' := Nat.eq_of_beq_eq_true c1
  have c2' := Nat.eq_of_beq_eq_true c2
  rw [nthL_eq, List.getD_eq_getElem _ _ b1] at c1'
  rw [nthL_eq, List.getD_eq_getElem _ _ b2] at c2'
  obtain ⟨g0, g1⟩ := ang_in a3
  obtain ⟨r1, r2⟩ := arcOK_sound hJ (sin_lo ha) (sa_err ha) (Real.sin_nonneg_of_nonneg_of_le_pi g0 g1) (sinU_err a3) d
  refine ⟨⟨a1, a2, a3, (Nat.le_succ _).trans r1, b1, b2⟩, ?_, ?_, Nat.eq_of_beq_eq_true a4, r2⟩
  · rw [List.getD_eq_getElem _ _ b1]; exact c1'.symm
  · rw [List.getD_eq_getElem _ _ b2]; exact c2'.symm
set_option maxRecDepth 100000 in
theorem off_of {P : Par} {a : ℕ} (ha : a ≤ 1048576) {offs : List Off} (h : allL (offOK (Nat.pow 2 (Nat.add P.su 1)) P.st (csU (1048576 + a)).s) offs = true) (d : Off) :
    ∀ e < offs.length, OffOK P (circR (π / 6 + ang a)) (offs.getD e d) ∧ (offs.getD e d).f ≤ P.st := fun e he => by
  rw [List.getD_eq_getElem _ _ he]
  exact offOK_sound (sin_lo ha) (sa_err ha) (allL_mem _ _ h _ (List.getElem_mem he))
set_option maxRecDepth 100000 in
theorem kapStmt : KapStmt := fun _ _ ha hA => kap_of K_ok ha hA
end
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.S02.LPack
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03
namespace LPack
theorem and_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [andB]
theorem idx {n K D : ℕ} (hn : 0 < n) (hD : D < K * n) (s : ℕ) : D / n * n + (D % n + s) % n < K * n := by
  have h1 : D / n < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hD)
  calc D / n * n + (D % n + s) % n < D / n * n + n := Nat.add_lt_add_left (Nat.mod_lt _ hn) _
    _ = (D / n + 1) * n := by ring
    _ ≤ K * n := Nat.mul_le_mul_right _ h1
variable {P : Par} {kw : ℕ}
theorem turn (hG : P.Good) {x s : ℕ} {g : ℕ → ℤ} {b : ℤ} (hx : IsPack P.F (2 * kw * P.n) x (fun D => g D + b))
    (hb : ∀ D < 2 * kw * P.n, 0 ≤ g D + b ∧ g D + b < 2 ^ P.F) (hs : s ≤ P.n) :
    IsPack P.F (2 * kw * P.n) (rotW (conW P kw) x s) (fun D => trn P.n s g D + b) := rotWStmt P kw x s _ hG hx hb hs
theorem rotz (hG : P.Good) {x s : ℕ} {g : ℕ → ℤ} {b : ℤ} (hx : IsPack P.F (2 * kw * P.n) x (fun D => g D + b))
    (hb : ∀ D < 2 * kw * P.n, 0 ≤ g D + b ∧ g D + b < 2 ^ P.F) (hs : s ≤ P.n) :
    IsPack P.F (2 * kw * P.n) (rotZ (conW P kw) x s) (fun D => trn P.n s g D + b) := by
  cases s with
  | zero => exact hx.congr fun D _ => by unfold trn; rw [Nat.add_zero, Nat.mod_mod, Nat.div_add_mod']
  | succ s => exact turn hG hx hb hs
theorem room {l : LP} {Dc : ℕ} (hR : PackRoom P l Dc) : (128 : ℤ) * 2 ^ P.sx ≤ 2 ^ P.F := by
  calc (128 : ℤ) * 2 ^ P.sx = 2 ^ (P.sx + 7) := by rw [pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by have := hR.sx; omega)
end LPack
open LPack
theorem ctlStmt : CtlStmt := by
  intro P kw x l Dc g hG hR hx hg
  have S0 : (0 : ℤ) < 2 ^ P.sx := by positivity
  have r := room hR
  have hb : ∀ D < 2 * kw * P.n, 0 ≤ g D + 4 * 2 ^ P.sx ∧ g D + 4 * 2 ^ P.sx < 2 ^ P.F := fun D hD => by
    have := abs_le.1 (hg D hD)
    constructor <;> linarith
  have t : ∀ s D, D < 2 * kw * P.n → |trn P.n s g D| ≤ 3 * 2 ^ P.sx := fun s D hD => hg _ (idx hG.n_pos hD s)
  have e : ctlT (conW P kw) (conN (conW P kw) P l Dc) x =
      (8 * x + 2 ^ (P.sx + 5) * rep P.F (2 * kw * P.n)) - (rotW (conW P kw) x 1 + rotW (conW P kw) x (P.n - 1)) := by
    rw [← conW_d2]
    rfl
  rw [e]
  refine ⟨(((hx.smul 8).add (const_pack hG.F_pos _ (2 ^ (P.sx + 5)))).sub ((turn hG hx hb hG.n_pos).add (turn hG hx hb (Nat.sub_le _ 1))) fun D hD => ?_).congr fun D _ => ?_,
    fun D hD => ?_⟩
  · have a := abs_le.1 (hg D hD)
    have b := abs_le.1 (t 1 D hD)
    have c := abs_le.1 (t (P.n - 1) D hD)
    push_cast
    rw [pow_add]
    linarith
  · unfold ctD
    push_cast
    rw [pow_add]
    ring
  · have a := abs_le.1 (hg D hD)
    have b := abs_le.1 (t 1 D hD)
    have c := abs_le.1 (t (P.n - 1) D hD)
    unfold ctD
    rw [abs_le]
    constructor <;> linarith
namespace LPack
theorem sums (r : List Tm) : sumS false Tm.w r + sumS true Tm.w r = (r.map Tm.w).sum ∧ (sumS false Tm.w r : ℤ) - sumS true Tm.w r = (r.map Tm.z).sum := by
  induction r with
  | nil => exact ⟨rfl, rfl⟩
  | cons t r ih =>
    obtain ⟨i, s, b, w⟩ := t
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← ih.1, ← ih.2]
    cases b
    · have e1 : sumS false Tm.w (⟨i, s, false, w⟩ :: r) = w + sumS false Tm.w r := rfl
      have e2 : sumS true Tm.w (⟨i, s, false, w⟩ :: r) = sumS true Tm.w r := rfl
      have e3 : Tm.z ⟨i, s, false, w⟩ = w := by simp [Tm.z]
      rw [e1, e2, e3]
      dsimp only
      push_cast
      constructor <;> ring
    · have e1 : sumS false Tm.w (⟨i, s, true, w⟩ :: r) = sumS false Tm.w r := rfl
      have e2 : sumS true Tm.w (⟨i, s, true, w⟩ :: r) = w + sumS true Tm.w r := rfl
      have e3 : Tm.z ⟨i, s, true, w⟩ = -w := by simp [Tm.z]
      rw [e1, e2, e3]
      dsimp only
      push_cast
      constructor <;> ring
def run (W : ConW) (xs : List ℕ) (l : List Tm) : ℕ → ℕ :=
  @List.rec Tm (fun _ => Nat → Nat) (fun acc => acc)
    (fun t _ ih acc => ih (@Bool.rec (fun _ => Nat) (Nat.add acc (Nat.mul t.w (rotZ W (nthL 0 xs t.i) t.r))) (Nat.sub acc (Nat.mul t.w (rotZ W (nthL 0 xs t.i) t.r))) t.ng)) l
variable {P : Par} {kw : ℕ} {xs : List ℕ} {h : ℕ → ℕ → ℤ}
theorem recD_cons (n : ℕ) (t : Tm) (r : List Tm) (D : ℕ) : recD n h (t :: r) D = t.z * trn n t.r (h t.i) D + recD n h r D := by
  simp only [recD, List.map_cons, List.sum_cons]
theorem run_pack (hG : P.Good) (hF : (128 : ℤ) * 2 ^ P.sx ≤ 2 ^ P.F)
    (H : ∀ i < xs.length, IsPack P.F (2 * kw * P.n) (xs.getD i 0) (fun D => h i D + 56 * 2 ^ P.sx) ∧ ∀ D < 2 * kw * P.n, |h i D| ≤ 40 * 2 ^ P.sx) (r : List Tm) :
    ∀ (acc : ℕ) (f : ℕ → ℤ), (∀ t ∈ r, t.i < xs.length ∧ t.r ≤ P.n) → IsPack P.F (2 * kw * P.n) acc f →
      (∀ D < 2 * kw * P.n, 96 * 2 ^ P.sx * (((r.map Tm.w).sum : ℕ) : ℤ) ≤ f D) →
      IsPack P.F (2 * kw * P.n) (run (conW P kw) xs r acc) (fun D => f D + recD P.n h r D + 56 * 2 ^ P.sx * (r.map Tm.z).sum) := by
  have S0 : (0 : ℤ) < 2 ^ P.sx := by positivity
  induction r with
  | nil => intro acc f _ ha _; exact ha.congr fun D _ => by simp [recD]
  | cons t r ih =>
    intro acc f hr ha hf
    obtain ⟨hi, hs⟩ := hr t List.mem_cons_self
    obtain ⟨H1, H2⟩ := H t.i hi
    have hr' : ∀ t ∈ r, t.i < xs.length ∧ t.r ≤ P.n := fun t' ht => hr t' (List.mem_cons_of_mem _ ht)
    have hy := (rotz hG H1 (fun D hD => by have := abs_le.1 (H2 D hD); constructor <;> linarith) hs).smul t.w
    rw [← nthL_eq] at hy
    have hT : ∀ D < 2 * kw * P.n, 0 ≤ (t.w : ℤ) * (trn P.n t.r (h t.i) D + 56 * 2 ^ P.sx) ∧
        (t.w : ℤ) * (trn P.n t.r (h t.i) D + 56 * 2 ^ P.sx) + 96 * 2 ^ P.sx * (((r.map Tm.w).sum : ℕ) : ℤ) ≤ f D := fun D hD => by
      have a : |trn P.n t.r (h t.i) D| ≤ 40 * 2 ^ P.sx := H2 _ (idx hG.n_pos hD t.r)
      have a := abs_le.1 a
      have b := hf D hD
      rw [List.map_cons, List.sum_cons, Nat.cast_add] at b
      have w0 : (0 : ℤ) ≤ t.w := Nat.cast_nonneg _
      have c := mul_le_mul_of_nonneg_left (show trn P.n t.r (h t.i) D + 56 * 2 ^ P.sx ≤ 96 * 2 ^ P.sx by linarith) w0
      exact ⟨mul_nonneg w0 (by linarith), by linarith⟩
    have hS : (0 : ℤ) ≤ 96 * 2 ^ P.sx * (((r.map Tm.w).sum : ℕ) : ℤ) := by positivity
    obtain ⟨i, s, b, w⟩ := t
    cases b
    · refine (ih _ _ hr' (ha.add hy) fun D hD => ?_).congr fun D _ => ?_
      · have := hT D hD
        have := hf D hD
        rw [List.map_cons, List.sum_cons, Nat.cast_add] at this
        have w0 : (0 : ℤ) ≤ 96 * 2 ^ P.sx * (w : ℤ) := by positivity
        dsimp only at *
        linarith
      · rw [recD_cons, List.map_cons, List.sum_cons, show Tm.z ⟨i, s, false, w⟩ = w by simp [Tm.z]]
        ring
    · refine (ih _ _ hr' (ha.sub hy fun D hD => ?_) fun D hD => ?_).congr fun D _ => ?_
      · have := hT D hD
        linarith
      · have := hT D hD
        linarith
      · rw [recD_cons, List.map_cons, List.sum_cons, show Tm.z ⟨i, s, true, w⟩ = -w by simp [Tm.z]]
        ring
theorem recD_le (hG : P.Good) (H : ∀ i < xs.length, ∀ D < 2 * kw * P.n, |h i D| ≤ 40 * 2 ^ P.sx) {D : ℕ} (hD : D < 2 * kw * P.n) (r : List Tm) :
    (∀ t ∈ r, t.i < xs.length) → |recD P.n h r D| ≤ 40 * 2 ^ P.sx * (((r.map Tm.w).sum : ℕ) : ℤ) := by
  induction r with
  | nil => intro _; simp [recD]
  | cons t r ih =>
    intro hr
    have a : |trn P.n t.r (h t.i) D| ≤ 40 * 2 ^ P.sx := H _ (hr t List.mem_cons_self) _ (idx hG.n_pos hD t.r)
    have z : |t.z| = (t.w : ℤ) := by unfold Tm.z; split <;> simp
    have b := ih fun t' ht => hr t' (List.mem_cons_of_mem _ ht)
    rw [recD_cons, List.map_cons, List.sum_cons, Nat.cast_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, z]
    have c := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℤ) t.w)
    linarith
end LPack
theorem recStmt : RecStmt := by
  intro P kw l Dc xs h r hG hR H hok
  obtain ⟨o1, o2⟩ := and_iff.1 hok
  obtain ⟨o3, o4⟩ := and_iff.1 o2
  rw [allL_eq, List.all_eq_true] at o1
  have hm : ∀ t ∈ r, t.i < xs.length ∧ t.r ≤ P.n := fun t ht => by
    have := and_iff.1 (o1 t ht)
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  have b3 : sumS false Tm.w r = Dc + sumS true Tm.w r := Nat.eq_of_beq_eq_true o3
  have b4 : sumS false Tm.w r + sumS true Tm.w r ≤ l.Wm := Nat.le_of_ble_eq_true o4
  obtain ⟨s1, s2⟩ := sums r
  rw [s1] at b4
  have hz : (r.map Tm.z).sum = (Dc : ℤ) := by rw [← s2, b3]; push_cast; ring
  have b5 : (((r.map Tm.w).sum : ℕ) : ℤ) ≤ l.Wm := by exact_mod_cast b4
  have S0 : (0 : ℤ) < 2 ^ P.sx := by positivity
  have b6 := mul_le_mul_of_nonneg_left b5 S0.le
  have b7 : (96 : ℤ) * 2 ^ P.sx * l.Wm ≤ l.kR := by exact_mod_cast hR.kR_lo
  have e : recW (conW P kw) (conN (conW P kw) P l Dc) xs r = run (conW P kw) xs r (l.kR * rep P.F (2 * kw * P.n)) := by
    rw [← conW_d2]
    rfl
  rw [e]
  refine ⟨(run_pack hG (room hR) H r _ _ hm (const_pack hG.F_pos _ l.kR) fun D _ => by linarith).congr fun D _ => ?_, fun D hD => ?_⟩
  · rw [hz]
    ring
  · have := recD_le hG (fun i hi => (H i hi).2) hD r fun t ht => (hm t ht).1
    linarith
namespace LPack
theorem and_shift (q s M : ℕ) : q &&& (2 ^ s * M) = 2 ^ s * ((q >>> s) &&& M) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_shiftRight]
  by_cases h : s ≤ i
  · have := Nat.add_sub_cancel' h
    simp [h, this]
  · simp [h]
theorem cut {F N m b b0 x q : ℕ} {X : ℕ → ℤ} (m0 : 1 ≤ m) (mF : m ≤ F) (bF : b + 3 ≤ F) (hd : 2 ^ m ∣ b0) (hb : b0 ≤ 2 ^ (F - 3))
    (hx : IsPack F N x (fun D => X D + (b0 : ℤ))) (hX : ∀ D < N, |X D| ≤ b0)
    (hq : q = (((x + 2 ^ (m - 1) * rep F N) >>> m) &&& ((2 ^ (F - m) - 1) * rep F N)) + (2 ^ (F - 2) + 2 ^ b - b0 >>> m) * rep F N)
    (ht : q &&& ((2 ^ F - 2 ^ (b + 1)) * rep F N) = 2 ^ (F - 2) * rep F N) :
    ∃ z : ℕ → ℤ, IsPack F N (q - 2 ^ (F - 2) * rep F N) (fun D => z D + 2 ^ b) ∧ ∀ D < N, -2 ^ b ≤ z D ∧ z D < 2 ^ b ∧ 2 * |2 ^ m * z D - X D| ≤ 2 ^ m := by
  obtain ⟨c, rfl⟩ := hd
  have F0 : 0 < F := by omega
  have p0 : (1 : ℤ) ≤ 2 ^ (m - 1) := one_le_pow₀ (by norm_num)
  have T0 : (1 : ℤ) ≤ 2 ^ (F - 3) := one_le_pow₀ (by norm_num)
  have b0 : (0 : ℤ) < 2 ^ b := by positivity
  have c0 : (0 : ℤ) ≤ c := Nat.cast_nonneg _
  have pm : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have pF : (2 : ℤ) ^ F = 8 * 2 ^ (F - 3) := by rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have pF2 : (2 : ℤ) ^ (F - 2) = 2 * 2 ^ (F - 3) := by rw [← pow_succ']; congr 1; omega
  have pb : (2 : ℤ) ^ b ≤ 2 ^ (F - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ph : (2 : ℤ) ^ (m - 1) ≤ 4 * 2 ^ (F - 3) := by
    calc (2 : ℤ) ^ (m - 1) ≤ 2 ^ (F - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 4 * 2 ^ (F - 3) := by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hb' : (2 : ℤ) ^ m * c ≤ 2 ^ (F - 3) := by exact_mod_cast hb
  have cT : (c : ℤ) ≤ 2 ^ (F - 3) := by nlinarith
  have es : (2 ^ m * c) >>> m = c := by rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]
  have hX' : ∀ D < N, -(2 ^ m * c) ≤ X D ∧ X D ≤ 2 ^ m * c := fun D hD => by
    have := abs_le.1 (hX D hD)
    push_cast at this
    exact this
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, z = fun D => (X D + 2 ^ (m - 1)) / 2 ^ m := ⟨_, rfl⟩
  have zf : ∀ D, z D * 2 ^ m ≤ X D + 2 ^ (m - 1) ∧ X D + 2 ^ (m - 1) < (z D + 1) * 2 ^ m := fun D => by
    rw [hz]
    exact ⟨Int.ediv_mul_le _ (by positivity), Int.lt_ediv_add_one_mul_self _ (by positivity)⟩
  have zb : ∀ D < N, 0 ≤ z D + 2 ^ b + 2 ^ (F - 2) ∧ z D + 2 ^ b + 2 ^ (F - 2) < 2 ^ F := fun D hD => by
    obtain ⟨a1, a2⟩ := zf D
    obtain ⟨a3, a4⟩ := hX' D hD
    have g1 : 0 ≤ z D + c := by
      by_contra hc
      have : z D + c + 1 ≤ 0 := by omega
      have := mul_nonneg_of_nonpos_of_nonpos (a := z D + c + 1) (b := -(2 ^ m)) this (by linarith)
      linarith
    have g2 : z D ≤ 2 ^ (F - 3) + 1 := by
      by_contra hc
      have h1 : 0 ≤ z D - 2 ^ (F - 3) - 2 := by omega
      have h2 := mul_nonneg h1 (by linarith : (0 : ℤ) ≤ 2 ^ (m - 1))
      have h3 := mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ (m - 1) - 1) (by linarith : (0 : ℤ) ≤ 2 ^ (F - 3))
      rw [pm] at a1 a4 hb'
      linarith
    constructor <;> linarith
  have y0 : ∀ D < N, 0 ≤ X D + ((2 ^ m * c : ℕ) : ℤ) + ((2 ^ (m - 1) : ℕ) : ℤ) ∧ X D + ((2 ^ m * c : ℕ) : ℤ) + ((2 ^ (m - 1) : ℕ) : ℤ) < 2 ^ F := fun D hD => by
    have := hX' D hD
    push_cast
    constructor <;> linarith
  have p1 := (hx.add (const_pack F0 N (2 ^ (m - 1)))).mask (s := m) (m := F - m) F0 (fun D hD => (y0 D hD).1) (fun D hD => (y0 D hD).2) (by omega)
    (fun D hD => by rw [Nat.add_sub_cancel' mF]; exact (y0 D hD).2)
  have p3 : IsPack F N q (fun D => z D + 2 ^ b + 2 ^ (F - 2)) := by
    rw [hq]
    refine (p1.add (const_pack F0 N _)).congr fun D _ => ?_
    have hc : c ≤ 2 ^ (F - 2) + 2 ^ b := by
      have : (c : ℤ) ≤ 2 ^ (F - 2) + 2 ^ b := by linarith
      exact_mod_cast this
    rw [es, Nat.cast_sub hc, hz]
    push_cast
    rw [show X D + 2 ^ m * (c : ℤ) + 2 ^ (m - 1) = X D + 2 ^ (m - 1) + c * 2 ^ m by ring, Int.add_mul_ediv_right _ _ (by positivity)]
    ring
  have p4 := p3.mask (s := b + 1) (m := F - (b + 1)) F0 (fun D hD => (zb D hD).1) (fun D hD => (zb D hD).2) (by omega)
    (fun D hD => by rw [Nat.add_sub_cancel' (by omega)]; exact (zb D hD).2)
  have e1 : (2 ^ F - 2 ^ (b + 1)) * rep F N = 2 ^ (b + 1) * ((2 ^ (F - (b + 1)) - 1) * rep F N) := by
    have : 2 ^ F = 2 ^ (b + 1) * 2 ^ (F - (b + 1)) := by rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc, Nat.mul_sub, mul_one]
  have e3 : 2 ^ (F - 2) * rep F N = 2 ^ (b + 1) * (2 ^ (F - 3 - b) * rep F N) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [e1, and_shift, e3] at ht
  rw [Nat.eq_of_mul_eq_mul_left (by positivity) ht] at p4
  have p6 := const_pack F0 N (2 ^ (F - 3 - b))
  refine ⟨z, (p3.sub (const_pack F0 N (2 ^ (F - 2))) fun D hD => ?_).congr fun D _ => by push_cast; ring, fun D hD => ?_⟩
  all_goals
    have h1 := (p4.digit (fun D hD => Int.ediv_nonneg (zb D hD).1 (by positivity)) (fun D hD => (Int.ediv_le_self _ (zb D hD).1).trans_lt (zb D hD).2) hD).symm.trans
      (p6.digit (fun _ _ => by positivity) (fun _ _ => by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)) hD)
    have h2 := Int.ediv_mul_le (z D + 2 ^ b + 2 ^ (F - 2)) (b := 2 ^ (b + 1)) (by positivity)
    have h3 := Int.lt_ediv_add_one_mul_self (z D + 2 ^ b + 2 ^ (F - 2)) (b := 2 ^ (b + 1)) (by positivity)
    have h4 : (2 : ℤ) ^ (F - 3 - b) * 2 ^ (b + 1) = 2 ^ (F - 2) := by rw [← pow_add]; congr 1; omega
    have h5 : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := pow_succ' _ _
    beta_reduce at h1
    rw [h1] at h2 h3
    push_cast at h2 h3 ⊢
  · linarith
  · obtain ⟨a1, a2⟩ := zf D
    refine ⟨by linarith, by linarith, ?_⟩
    have : |2 ^ m * z D - X D| ≤ 2 ^ (m - 1) := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
end LPack
theorem cutStmt : CutStmt := by
  intro P kw l Dc c up x X hG hR hc hx hX hn
  have hb : c * bR P l Dc ≤ 2 ^ (P.F - 3) := by
    have a := Nat.mul_le_mul_left (2 ^ P.sx) hR.Dc_le
    have a1 := hR.kR_lo
    have a2 := hR.kR_hi
    have e : bR P l Dc = l.kR + 56 * 2 ^ P.sx * Dc := rfl
    have pF : 2 ^ P.F = 8 * 2 ^ (P.F - 3) := by
      rw [show 8 = 2 ^ 3 by norm_num, ← pow_add]
      congr 1
      have := hR.bw
      omega
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
  have h := cut (q := cutQ (conN (conW P kw) P l Dc) l up x) hR.m1_lo (by have := hR.m1_hi; have := hR.sx; omega) hR.bw (Dvd.dvd.mul_left hR.dvd c) hb hx hX
    (by
      rw [← conW_d2 P kw]
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [one_mul]
        rfl
      · rfl)
    (by
      rw [← conW_d2 P kw]
      exact Nat.eq_of_beq_eq_true hn)
  rw [← conW_d2 P kw] at h
  exact h
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.S02.LReal
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.PairCert.Round
noncomputable section
namespace LReal_
theorem trig1 {tt N : ℕ} {ct sn : ℕ → ℤ} {eT : ℝ} (ht : (0 : ℝ) < tt) (hT : TrigN tt N ct sn eT) (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ) :
    ‖cz (ct k, s * sn k) / ((tt : ℝ) : ℂ) - Complex.exp (((s : ℝ) * (2 * π * k / N) : ℝ) * Complex.I)‖ ≤ √2 * (eT / tt) := by
  have htc : ((tt : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  obtain ⟨h1, h2⟩ := hT k
  have h3 : ‖cz (ct k, s * sn k) - ((tt : ℝ) : ℂ) * Complex.exp (((s : ℝ) * (2 * π * k / N) : ℝ) * Complex.I)‖ ≤ √2 * eT := by
    have e1 : ((-1 : ℤ) : ℝ) * (2 * π * k / N) = -(2 * π * k / N) := by push_cast; ring
    apply cz_err
    · rw [Complex.exp_ofReal_mul_I_re]
      rcases hs with rfl | rfl
      · simpa only [Int.cast_one, one_mul] using h1
      · rwa [e1, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im]
      rcases hs with rfl | rfl
      · simpa only [Int.cast_one, one_mul] using h2
      · rw [e1, Real.sin_neg]
        rw [abs_sub_comm] at h2
        refine (le_of_eq ?_).trans h2
        push_cast
        congr 1
        ring
  have e1 : ∀ u : ℂ, cz (ct k, s * sn k) / ((tt : ℝ) : ℂ) - u = (cz (ct k, s * sn k) - ((tt : ℝ) : ℂ) * u) / ((tt : ℝ) : ℂ) := fun u => by field_simp
  rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact (div_le_div_of_nonneg_right h3 ht.le).trans (le_of_eq (mul_div_assoc _ _ _))
theorem pos1 {tt N : ℕ} {ct sn : ℕ → ℤ} {eT : ℝ} (ht : (0 : ℝ) < tt) (hT : TrigN tt N ct sn eT) (w : WaveCoef) (p : ℕ) (hp : w.p = (p : ℤ)) (x y : ℕ) :
    ‖cz (ct (w.q.natAbs * y), PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ * sn (w.q.natAbs * y)) / ((tt : ℝ) : ℂ) * (cz (ct (p * x), 1 * sn (p * x)) / ((tt : ℝ) : ℂ)) -
      w.E (S04.gridN N x y)‖ ≤ √2 * (eT / tt) * (2 + √2 * (eT / tt)) := by
  have hs : PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ = 1 ∧ (w.q.natAbs : ℤ) = w.q ∨ PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ = -1 ∧ (w.q.natAbs : ℤ) = -w.q := by
    unfold PairCert.Wave.sg
    by_cases h0 : 0 ≤ w.q
    · left; simp only [h0, decide_true, if_true, true_and]; omega
    · right; simp only [h0, decide_false, Bool.false_eq_true, if_false, true_and]; omega
  have hq : ((PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) : ℝ) * ((w.q.natAbs : ℕ) : ℝ) = (w.q : ℝ) := by
    have h1 : PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ * ((w.q.natAbs : ℕ) : ℤ) = w.q := by
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> ring
    have h2 := congrArg (Int.cast : ℤ → ℝ) h1
    rwa [Int.cast_mul, Int.cast_natCast] at h2
  have h1 := trig1 ht hT _ (hs.imp And.left And.left) (w.q.natAbs * y)
  have h2 := trig1 ht hT 1 (Or.inl rfl) (p * x)
  have hpr : (w.p : ℝ) = (p : ℝ) := by rw [hp, Int.cast_natCast]
  have hE : w.E (S04.gridN N x y) = Complex.exp ((((PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) : ℝ) * (2 * π * ((w.q.natAbs * y : ℕ) : ℝ) / N) : ℝ) * Complex.I) *
      Complex.exp ((((1 : ℤ) : ℝ) * (2 * π * ((p * x : ℕ) : ℝ) / N) : ℝ) * Complex.I) := by
    rw [S04.gridN, w.E_cell, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hpr, ← hq, Nat.cast_mul, Nat.cast_mul, Int.cast_one]
    congr 3
    ring
  rw [hE]
  exact (prod_err h1 (Complex.norm_exp_ofReal_mul_I _).le (Complex.norm_exp_ofReal_mul_I _).le h2).trans (le_of_eq (by ring))
theorem half {P : Par} (h : P.Good) (td : Dig) (p i j : ℕ) (l m : List Node) (en r : ℕ) {L : ℂ} {q : ℝ}
    (hd : ‖cnd P (fun r j => cz (td r p i j)) l j - cnd P (fun r j => cz (td r p i j)) m j - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * L‖ ≤
      √2 * (5 / 2 * 2 ^ P.sw + 8) + 2 ^ P.sm * q) :
    ‖cz (Gint P td ⟨l, m, en, r⟩ p i j) / ((2 ^ P.sm : ℝ) : ℂ) - L‖ ≤ √2 * 3.108 * (1 / 2 ^ P.sm) + 1 / 2 ^ P.sw * q := by
  have hS : (0 : ℝ) < 2 ^ P.sm := by positivity
  have hW : (0 : ℝ) < 2 ^ P.sw := by positivity
  have hSc : ((2 ^ P.sm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hWc : ((2 ^ P.sw : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have n1 : ‖((2 ^ P.sm : ℝ) : ℂ)‖ = 2 ^ P.sm := by rw [Complex.norm_real, Real.norm_of_nonneg hS.le]
  have n2 : ‖((2 ^ P.sw : ℝ) : ℂ)‖ = 2 ^ P.sw := by rw [Complex.norm_real, Real.norm_of_nonneg hW.le]
  have hcut := cut_err2 (ndSum P (fun r j => (td r p i j).1) l j - ndSum P (fun r j => (td r p i j).1) m j)
    (ndSum P (fun r j => (td r p i j).2) l j - ndSum P (fun r j => (td r p i j).2) m j) (m := P.sw) (by have := h.sw_lo; omega)
  have hAB : cz (ndSum P (fun r j => (td r p i j).1) l j - ndSum P (fun r j => (td r p i j).1) m j,
      ndSum P (fun r j => (td r p i j).2) l j - ndSum P (fun r j => (td r p i j).2) m j) =
        cnd P (fun r j => cz (td r p i j)) l j - cnd P (fun r j => cz (td r p i j)) m j := by
    rw [cnd_cz P (fun r j => td r p i j), cnd_cz P (fun r j => td r p i j)]
    apply Complex.ext <;> simp [cz]
  rw [hAB] at hcut
  change ‖cz (Gint P td ⟨l, m, en, r⟩ p i j) - _‖ ≤ _ at hcut
  generalize cnd P (fun r j => cz (td r p i j)) l j - cnd P (fun r j => cz (td r p i j)) m j = Y at hd hcut
  generalize cz (Gint P td ⟨l, m, en, r⟩ p i j) = Z at hcut ⊢
  have e : Z / ((2 ^ P.sm : ℝ) : ℂ) - L = (Z - Y / ((2 ^ P.sw : ℝ) : ℂ)) / ((2 ^ P.sm : ℝ) : ℂ) +
      (Y - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * L) / (((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ)) := by
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, n1, n2]
  refine (add_le_add (div_le_div_of_nonneg_right hcut hS.le) (div_le_div_of_nonneg_right hd (mul_pos hS hW).le)).trans ?_
  have hW2 : (1024 : ℝ) ≤ 2 ^ P.sw := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ P.sw := pow_le_pow_right₀ (by norm_num) h.sw_lo
  have h8 : (8 : ℝ) / 2 ^ P.sw ≤ 0.108 := by rw [div_le_iff₀ hW]; linarith
  have e2 : √2 * (1 / 2) / 2 ^ P.sm + (√2 * (5 / 2 * 2 ^ P.sw + 8) + 2 ^ P.sm * q) / (2 ^ P.sm * 2 ^ P.sw) =
      √2 * (3 + 8 / 2 ^ P.sw) * (1 / 2 ^ P.sm) + 1 / 2 ^ P.sw * q := by
    field_simp
    ring
  rw [e2]
  have h9 : √2 * (3 + 8 / 2 ^ P.sw) * (1 / 2 ^ P.sm) ≤ √2 * 3.108 * (1 / 2 ^ P.sm) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)) (by positivity)
  linarith
theorem ends {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (td : Dig) (p i : ℕ)
    (hz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P g (r + P.mm * j)‖ ≤ √2) (β β' j en r : ℕ) (k : ℤ) {γ γ' : ℝ}
    (e1 : γ = 2 * π * j / P.n + fine P β + k * (2 * π)) (e2 : γ' = 2 * π * j / P.n + fine P β' + k * (2 * π)) :
    ‖cz (Gint P td ⟨(interp P.con β).1 ++ (interp P.con β').1, (interp P.con β).2 ++ (interp P.con β').2, en, r⟩ p i j) / ((2 ^ P.sm : ℝ) : ℂ) -
        (lag4 P.nn g γ + lag4 P.nn g γ')‖ ≤ √2 * 3.108 * (1 / 2 ^ P.sm) + 1 / 2 ^ P.sw * (Round.nodeQ P β j g + Round.nodeQ P β' j g) ∧
      ‖cz (Gint P td ⟨(interp P.con β).2 ++ (interp P.con β').2, (interp P.con β).1 ++ (interp P.con β').1, en, r⟩ p i j) / ((2 ^ P.sm : ℝ) : ℂ) -
        -(lag4 P.nn g γ + lag4 P.nn g γ')‖ ≤ √2 * 3.108 * (1 / 2 ^ P.sm) + 1 / 2 ^ P.sw * (Round.nodeQ P β j g + Round.nodeQ P β' j g) ∧
      ‖lag4 P.nn g γ + lag4 P.nn g γ'‖ ≤ Round.nodeB P β j g + Round.nodeB P β' j g := by
  have d1 := dirErr h hg (fun r j => cz (td r p i j)) hz β j k
  have d2 := dirErr h hg (fun r j => cz (td r p i j)) hz β' j k
  have b1 := norm_lag4_le h hg β j k
  have b2 := norm_lag4_le h hg β' j k
  rw [← e1] at d1 b1
  rw [← e2] at d2 b2
  have d := (norm_add_le _ _).trans (add_le_add d1 d2)
  refine ⟨half h td p i j _ _ en r ?_, half h td p i j _ _ en r ?_, (norm_add_le _ _).trans (add_le_add b1 b2)⟩
  · rw [cnd_append, cnd_append]
    refine le_trans (le_of_eq ?_) (d.trans (le_of_eq (by ring)))
    congr 1
    ring
  · rw [cnd_append, cnd_append, ← norm_neg]
    refine le_trans (le_of_eq ?_) (d.trans (le_of_eq (by ring)))
    congr 1
    ring
theorem cut2 {P : Par} (h : P.Good) (td ed : Dig) (C₁ C₂ : Corner) (p i j : ℕ) :
    ‖cz (Xint P td ed [C₁, C₂] p i j) / ((2 ^ P.sx : ℝ) : ℂ) -
        (cz (Gint P td C₁ p i j) / ((2 ^ P.sm : ℝ) : ℂ) * (cz (ed C₁.e p i ((j + C₁.rot) % P.n)) / ((2 ^ P.se : ℝ) : ℂ)) +
          cz (Gint P td C₂ p i j) / ((2 ^ P.sm : ℝ) : ℂ) * (cz (ed C₂.e p i ((j + C₂.rot) % P.n)) / ((2 ^ P.se : ℝ) : ℂ)) + 0 * 0) / 2‖ ≤
      √2 * (1 / 2) * (1 / 2 ^ P.sx) := by
  have k := Xint_cut h td ed C₁ C₂ ⟨[], [], 0, 0⟩ p i j
  have hs : (2 : ℤ) ^ (P.sw - 1) / 2 ^ P.sw = 0 := Int.ediv_eq_zero_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by have := h.sw_lo; omega))
  have e0 : Gint P td ⟨[], [], 0, 0⟩ p i j = (0, 0) := by simp only [Gint, ndSum, List.map_nil, List.sum_nil, sub_self, zero_add, hs]
  have e : Xint P td ed [C₁, C₂, ⟨[], [], 0, 0⟩] p i j = Xint P td ed [C₁, C₂] p i j := by
    simp only [Xint, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, zero_mul, sub_zero, add_zero]
  have c0 : cz (0, 0) = 0 := by apply Complex.ext <;> simp [cz]
  rw [e, e0, c0, zero_div, zero_mul] at k
  rw [mul_zero]
  exact k
def sQ (P : Par) (s : Sd) (j : ℕ) (g : ℝ → ℂ) : ℝ :=
  Round.nodeQ P (Round.dl P s.p1 s.A + s.B) j g + Round.nodeQ P (Round.dl P s.p1 s.A - s.B) j g +
    (Round.nodeQ P (Round.dr P s.p2 s.A + s.B) j g + Round.nodeQ P (Round.dr P s.p2 s.A - s.B) j g)
def sB (P : Par) (s : Sd) (j : ℕ) (g : ℝ → ℂ) : ℝ :=
  Round.nodeB P (Round.dl P s.p1 s.A + s.B) j g + Round.nodeB P (Round.dl P s.p1 s.A - s.B) j g + (Round.nodeB P (Round.dr P s.p2 s.A + s.B) j g + Round.nodeB P (Round.dr P s.p2 s.A - s.B) j g)
def fourE (w : WaveCoef) (g : ℝ → ℂ) (O z₁ z₂ : R2d) (γ₁ γ₂ γ₃ γ₄ : ℝ) : ℂ := w.E O * (((g γ₁ + g γ₂) * w.E z₁ + -(g γ₃ + g γ₄) * w.E z₂) / 2)
theorem oneWave {P : Par} (h : P.Good) (w : WaveCoef) (p i : ℕ) (hp : w.p = (p : ℤ)) (td ed : Dig) {tt N : ℕ} {ct sn : ℕ → ℤ} {t eT : ℝ} (ht : (0 : ℝ) < tt)
    (hT : TrigN tt N ct sn eT) (hz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P (gw w) (r + P.mm * j)‖ ≤ √2) (s : Sd)
    (hA : s.A ≤ 6291456) (hB : s.B ≤ 3 * 2 ^ (20 + P.ff)) (R : ℝ)
    (hd : ∀ z : ℕ × ℕ, z = (s.e1, s.p1) ∨ z = (s.e2, s.p2) → ∀ j < P.n,
      |((ed z.1 p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang (z.2 % P.st)) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t ∧
      |((ed z.1 p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang (z.2 % P.st)) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t)
    (x y j : ℕ) (l : ℤ) {θ₁ θ₂ γ₁ γ₂ γ₃ γ₄ : ℝ} (h1 : θ₁ = 2 * π * j / P.n + ang s.p1 + ((0 : ℤ) : ℝ) * (2 * π)) (h2 : θ₂ = 2 * π * j / P.n + ang s.p2 + l * (2 * π))
    (g1 : γ₁ = θ₁ + ang s.A + π / 2 + fine P s.B) (g2 : γ₂ = θ₁ + ang s.A + π / 2 - fine P s.B) (g3 : γ₃ = θ₂ + 3 * π / 2 - ang s.A + fine P s.B)
    (g4 : γ₄ = θ₂ + 3 * π / 2 - ang s.A - fine P s.B) {ε τ : ℝ} (hε : ε = √2 * (1 / 2 ^ P.se + t)) (hτ : τ = √2 * (eT / tt) * (2 + √2 * (eT / tt))) :
    ‖cz (ct (w.q.natAbs * y), PairCert.Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ * sn (w.q.natAbs * y)) / ((tt : ℝ) : ℂ) * (cz (ct (p * x), 1 * sn (p * x)) / ((tt : ℝ) : ℂ)) *
        (cz (Xint P td ed [cP P s, cM P s] p i j) / ((2 ^ P.sx : ℝ) : ℂ)) -
      fourE w (lag4 P.nn (gw w)) (S04.gridN N x y) (R • e θ₁) (R • e θ₂) γ₁ γ₂ γ₃ γ₄‖ ≤
      (1 + τ) * (√2 * (1 / 2) * (1 / 2 ^ P.sx) + (1 + ε) * (3 * (√2 * 5.6 * (0.37 * (1 / 2 ^ P.sm)))) / 2) + (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw) * sQ P s j (gw w) +
        ((1 + τ) * ε + τ) / 2 * sB P s j (gw w) := by
  obtain ⟨a1, a2, -, -⟩ := dirs (P := P) s.p1 s.A s.B s.A s.B hB hB hA
  obtain ⟨-, -, a3, a4⟩ := dirs (P := P) s.p2 s.A s.B s.A s.B hB hB hA
  obtain ⟨G1, -, N1⟩ := ends h (gw_per w) td p i hz (Round.dl P s.p1 s.A + s.B) (Round.dl P s.p1 s.A - s.B) j s.e1 (s.p1 / P.st) 0 (γ := γ₁) (γ' := γ₂)
    (by rw [a1, g1, h1]; ring) (by rw [a2, g2, h1]; ring)
  obtain ⟨-, G2, N2⟩ := ends h (gw_per w) td p i hz (Round.dr P s.p2 s.A + s.B) (Round.dr P s.p2 s.A - s.B) j s.e2 (s.p2 / P.st) l (γ := γ₃) (γ' := γ₄)
    (by rw [a3, g3, h2]; ring) (by rw [a4, g4, h2]; ring)
  rw [← norm_neg] at N2
  have E1 := ed_one h w p hp R (ed s.e1 p i) t s.p1 _ rfl (hd (s.e1, s.p1) (Or.inl rfl)) j 0 h1
  have E2 := ed_one h w p hp R (ed s.e2 p i) t s.p2 _ rfl (hd (s.e2, s.p2) (Or.inr rfl)) j l h2
  have hP := pos1 ht hT w p hp x y
  rw [← hε] at E1 E2
  rw [← hτ] at hP
  have ε0 : ‖(0 : ℂ) - 0‖ ≤ ε := by rw [sub_zero, norm_zero]; exact (norm_nonneg _).trans E1
  have key := waveErr (G₃ := 0) (G₃' := 0) (E₃ := 0) (E₃' := 0) (γ₃ := 0) (b₃ := 0) (w.norm_E _).le hP G1 G2 (by simp) N1 N2 (by simp) (w.norm_E _).le (w.norm_E _).le (by simp)
    E1 E2 ε0 (cut2 h td ed (cP P s) (cM P s) p i j)
  simp only [mul_zero, add_zero] at key
  refine key.trans (le_of_eq ?_)
  unfold sQ sB
  ring
theorem four_sum (ws : List WaveCoef) (G : WaveCoef → ℝ → ℂ) (O z₁ z₂ : R2d) (γ₁ γ₂ γ₃ γ₄ : ℝ) :
    (ws.map fun w : WaveCoef => (fourE w (G w) O z₁ z₂ γ₁ γ₂ γ₃ γ₄).re).sum =
      (sumW ws G γ₁ (O + z₁) + sumW ws G γ₂ (O + z₁) - sumW ws G γ₃ (O + z₂) - sumW ws G γ₄ (O + z₂)) / 2 := by
  induction ws with
  | nil => simp [sumW]
  | cons w ws ih =>
    have e1 : fourE w (G w) O z₁ z₂ γ₁ γ₂ γ₃ γ₄ =
        (G w γ₁ * w.E (O + z₁) + G w γ₂ * w.E (O + z₁) - G w γ₃ * w.E (O + z₂) - G w γ₄ * w.E (O + z₂)) / ((2 : ℝ) : ℂ) := by
      rw [fourE, w.E_add, w.E_add]
      push_cast
      ring
    rw [List.map_cons, List.sum_cons, ih, e1, Complex.div_ofReal_re, Complex.sub_re, Complex.sub_re, Complex.add_re, sumW_cons, sumW_cons, sumW_cons, sumW_cons]
    ring
theorem ang_le {a b : ℕ} (h : a ≤ b) : ang a ≤ ang b := by
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  unfold ang
  gcongr
theorem bs_val (ws : List WaveCoef) (m : R2d) (t : ℝ) {R A : ℝ} (hR : R ≤ 1) (h0 : 0 ≤ A) (h1 : A ≤ π) :
    Sound.sideVal ws m t (S04.Bs R A) = Sound.sideVal ws m t (Real.arccos (R * Real.sin A)) := by
  unfold S04.Bs
  split_ifs with h
  · rfl
  · have e1 : R = 1 := le_antisymm hR (not_lt.1 h)
    rw [e1, one_mul, ← Real.cos_pi_div_two_sub]
    rcases le_total A (π / 2) with h2 | h2
    · rw [Real.arccos_cos (by linarith) (by linarith)]
    · rw [← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith), Sound.sideVal_neg]
theorem sd_eq (ws : List WaveCoef) (O : R2d) {R : ℝ} (hR : R ≤ 1) (n : ℕ) (s : Sd) (hA : s.A ≤ 6291456) (j : ℕ) {ψ : ℝ} (hψ : ψ = 2 * π * j / n + ang s.p1 + ang s.A) :
    sdG ws O R n s j + shr R s.A = Sound.sideVal ws (O + (R * Real.cos (ang s.A)) • e ψ) (ψ + π / 2) (Real.arccos (R * Real.sin (ang s.A))) := by
  have h1 : ang s.A ≤ π := by rw [← ang_half]; exact ang_le hA
  have h0 : 0 ≤ ang s.A := by unfold ang; positivity
  have e1 : 2 * π / (n : ℝ) * ((j : ℤ) : ℝ) + ang s.p1 = ψ - ang s.A := by rw [hψ, Int.cast_natCast]; ring
  rw [← bs_val ws _ _ hR h0 h1, sdG, e1, S04.Gs, shr, show (ψ - ang s.A + 2 * ang s.A - (ψ - ang s.A)) / 2 = ang s.A by ring,
    show (ψ - ang s.A + (ψ - ang s.A + 2 * ang s.A)) / 2 = ψ by ring, show ψ - ang s.A + 2 * ang s.A - (ψ - ang s.A) = 2 * ang s.A by ring]
  ring
end LReal_
open LReal_
theorem realSideStmt : RealSideStmt := by
  intro P Ws C D1 td ed ct sn tt N eT gs a offs s h hW hC hO _ hT _ heT heT2 htt hgs _ hnode hsu hs hf1 hf2 hp ha hB hd x y j _
  obtain ⟨hlen, hwp⟩ := hW
  have htt1 : (1024 : ℝ) ≤ tt := by exact_mod_cast htt
  have htt0 : (0 : ℝ) < tt := by linarith
  have hsu0 : (0 : ℝ) < 2 ^ P.su := by positivity
  set R : ℝ := circR (π / 6 + ang a) with hRdef
  have hR : 0 ≤ R ∧ R ≤ 1 := by
    have a0 : 0 ≤ ang a := by unfold ang; positivity
    have a1 := ang_le ha
    rw [Round.ang_unit] at a1
    exact Sound.Tree_.circR_nonneg (by linarith) (by linarith)
  set ε : ℝ := √2 * (1 / 2 ^ P.se + 2560 / 2 ^ P.su) with hε
  set τ : ℝ := √2 * (eT / tt) * (2 + √2 * (eT / tt)) with hτ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = 2 * π * j / P.n + ang s.p1 + ang s.A := ⟨_, rfl⟩
  have t1 : ψ - ang s.A = 2 * π * j / P.n + ang s.p1 + ((0 : ℤ) : ℝ) * (2 * π) := by rw [hψ, Int.cast_zero]; ring
  obtain ⟨l, t2⟩ : ∃ l : ℤ, ψ + ang s.A = 2 * π * j / P.n + ang s.p2 + (l : ℝ) * (2 * π) := by
    refine ⟨(((s.p1 + 2 * s.A) / 12582912 : ℕ) : ℤ), ?_⟩
    rw [← hp, ang_mod, two_mul s.A, Round.ang_add, Round.ang_add, hψ]
    generalize (s.p1 + (s.A + s.A)) / 12582912 = q
    push_cast
    ring
  have hν : ∀ ν : ℕ, ∑ z ∈ pairs Ws, ‖nv P (gw (waveAt Ws z.1 z.2)) ν‖ ≤ gs := by
    intro ν
    have h1 := hnode ν
    rw [flat_sum hlen] at h1
    exact h1
  have hcard : ((pairs Ws).card : ℝ) = (Ws.flatten.length : ℝ) := by
    have h1 := flat_sum hlen (fun _ : WaveCoef => (1 : ℝ))
    rw [List.map_const', List.sum_replicate, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h1
    exact h1.symm
  set b : ℝ := fine P s.B
  set B : ℝ := Real.arccos (R * Real.sin (ang s.A)) with hBdef
  have hcB : Real.cos B = R * Real.sin (ang s.A) := by
    have s0 : 0 ≤ Real.sin (ang s.A) := Real.sin_nonneg_of_nonneg_of_le_pi (by unfold ang; positivity) (by rw [← ang_half]; exact ang_le hs.A)
    exact Real.cos_arccos (by linarith [mul_nonneg hR.1 s0]) (mul_le_one₀ hR.2 s0 (Real.sin_le_one _))
  rw [sd_eq Ws.flatten _ hR.2 P.n s hs.A j hψ, sideVal_eq _ _ _ _ _ _ hcB]
  set O : R2d := S04.gridN N x y with hOdef
  have hD : 0 ≤ D1 := (add_nonneg (Sound.derivSum_nonneg _ 1 0 0) (Sound.derivSum_nonneg _ 0 1 0)).trans (hC.first 0)
  have hB' : |-(b - B)| ≤ fine P 1 := by rwa [abs_neg]
  have v1 := value_err (δ := fine P 1) hC hD P.nn_pos (O + R • e (ψ - ang s.A)) (β := ψ + π / 2 + b) (γ := ψ + π / 2 + B) (by rwa [show ψ + π / 2 + b - (ψ + π / 2 + B) = b - B by ring])
  have v2 := value_err (δ := fine P 1) hC hD P.nn_pos (O + R • e (ψ - ang s.A)) (β := ψ + π / 2 - b) (γ := ψ + π / 2 - B) (by rwa [show ψ + π / 2 - b - (ψ + π / 2 - B) = -(b - B) by ring])
  have v3 := value_err (δ := fine P 1) hC hD P.nn_pos (O + R • e (ψ + ang s.A)) (β := ψ + π / 2 + b + π) (γ := ψ + π / 2 + B + π)
    (by rwa [show ψ + π / 2 + b + π - (ψ + π / 2 + B + π) = b - B by ring])
  have v4 := value_err (δ := fine P 1) hC hD P.nn_pos (O + R • e (ψ + ang s.A)) (β := ψ + π / 2 - b + π) (γ := ψ + π / 2 - B + π)
    (by rwa [show ψ + π / 2 - b + π - (ψ + π / 2 - B + π) = -(b - B) by ring])
  have hM := four_sum Ws.flatten (fun w : WaveCoef => lag4 P.nn (gw w)) O (R • e (ψ - ang s.A)) (R • e (ψ + ang s.A)) (ψ + π / 2 + b) (ψ + π / 2 - b) (ψ + π / 2 + b + π)
    (ψ + π / 2 - b + π)
  rw [flat_sum hlen] at hM
  have hV : (Vint (wavesOf Ws) ct sn (Xint P td ed [cP P s, cM P s]) 1 x y j : ℝ) / (2 ^ P.sx * (tt : ℝ) ^ 2) =
      ∑ z ∈ pairs Ws, (cz (ct ((waveAt Ws z.1 z.2).q.natAbs * y), (PairCert.Wave.sg ⟨(waveAt Ws z.1 z.2).q.natAbs, decide (0 ≤ (waveAt Ws z.1 z.2).q)⟩) *
          sn ((waveAt Ws z.1 z.2).q.natAbs * y)) / ((tt : ℝ) : ℂ) * (cz (ct (z.1 * x), 1 * sn (z.1 * x)) / ((tt : ℝ) : ℂ)) *
            (cz (Xint P td ed [cP P s, cM P s] z.1 z.2 j) / ((2 ^ P.sx : ℝ) : ℂ))).re := by
    rw [Vint_re, pairs, Finset.sum_sigma, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [wavesOf_num, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wavesOf_at]
    rw [← Complex.div_ofReal_re]
    congr 1
    push_cast
    field_simp
  have hone : ∀ z ∈ pairs Ws, |(cz (ct ((waveAt Ws z.1 z.2).q.natAbs * y), (PairCert.Wave.sg ⟨(waveAt Ws z.1 z.2).q.natAbs, decide (0 ≤ (waveAt Ws z.1 z.2).q)⟩) *
          sn ((waveAt Ws z.1 z.2).q.natAbs * y)) / ((tt : ℝ) : ℂ) * (cz (ct (z.1 * x), 1 * sn (z.1 * x)) / ((tt : ℝ) : ℂ)) *
            (cz (Xint P td ed [cP P s, cM P s] z.1 z.2 j) / ((2 ^ P.sx : ℝ) : ℂ))).re -
        (fourE (waveAt Ws z.1 z.2) (lag4 P.nn (gw (waveAt Ws z.1 z.2))) O (R • e (ψ - ang s.A)) (R • e (ψ + ang s.A)) (ψ + π / 2 + b) (ψ + π / 2 - b) (ψ + π / 2 + b + π)
          (ψ + π / 2 - b + π)).re| ≤
      (1 + τ) * (√2 * (1 / 2) * (1 / 2 ^ P.sx) + (1 + ε) * (3 * (√2 * 5.6 * (0.37 * (1 / 2 ^ P.sm)))) / 2) +
        (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw) * sQ P s j (gw (waveAt Ws z.1 z.2)) + ((1 + τ) * ε + τ) / 2 * sB P s j (gw (waveAt Ws z.1 z.2)) := by
    intro z hzm
    obtain ⟨p, i⟩ := z
    rw [pairs, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hzm
    obtain ⟨hp5, hi⟩ := hzm
    simp only at hp5 hi ⊢
    have hw := (hwp p hp5).2 _ (waveAt_mem hi)
    have hzz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P (gw (waveAt Ws p i)) (r + P.mm * j)‖ ≤ √2 := by
      intro r hr j' hj'
      obtain ⟨c1, c2⟩ := hO r hr p hp5 i hi j' hj'
      have h1 := cz_err (d := td r p i j') (c := nv P (gw (waveAt Ws p i)) (r + P.mm * j')) c1 c2
      rwa [mul_one] at h1
    have h1 := oneWave h (waveAt Ws p i) p i hw.1 td ed htt0 hT hzz s hs.A hs.B R (t := 2560 / 2 ^ P.su) (fun z hz j' hj' => by
      rcases hz with rfl | rfl
      · have h1 := hd s.e1 hs.e1 p hp5 i (by rw [wavesOf_num]; exact hi) j' hj'
        rwa [wavesOf_at, hf1] at h1
      · have h1 := hd s.e2 hs.e2 p hp5 i (by rw [wavesOf_num]; exact hi) j' hj'
        rwa [wavesOf_at, hf2] at h1) x y j l t1 t2 (γ₁ := ψ + π / 2 + b) (γ₂ := ψ + π / 2 - b) (γ₃ := ψ + π / 2 + b + π) (γ₄ := ψ + π / 2 - b + π)
      (by ring) (by ring) (by ring) (by ring) hε hτ
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h1
  have hI := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hone)
  rw [Finset.sum_sub_distrib, ← hV, hM, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hcard] at hI
  have hQ : ∑ z ∈ pairs Ws, sQ P s j (gw (waveAt Ws z.1 z.2)) ≤ 72 * (gs / 3) := by
    simp only [sQ, Finset.sum_add_distrib]
    have q := fun β => nodeQ_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hν β j
    linarith [q (Round.dl P s.p1 s.A + s.B), q (Round.dl P s.p1 s.A - s.B), q (Round.dr P s.p2 s.A + s.B), q (Round.dr P s.p2 s.A - s.B)]
  have hBs : ∑ z ∈ pairs Ws, sB P s j (gw (waveAt Ws z.1 z.2)) ≤ 15 * (gs / 3) := by
    simp only [sB, Finset.sum_add_distrib]
    have q := fun β => nodeB_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hgs hν β j
    linarith [q (Round.dl P s.p1 s.A + s.B), q (Round.dl P s.p1 s.A - s.B), q (Round.dr P s.p2 s.A + s.B), q (Round.dr P s.p2 s.A - s.B)]
  have u0 : 0 ≤ eT / tt := by positivity
  have u1 : eT / tt ≤ 1 / 1000 := by rw [div_le_iff₀ htt0]; linarith
  have w2 : (2560 : ℝ) / 2 ^ P.su ≤ 1 / 1000 := by rw [div_le_iff₀ hsu0]; linarith
  have w1 : (1 : ℝ) / 2 ^ P.se ≤ 1 / 256 := one_div_le_one_div_of_le (by norm_num) (by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ P.se := pow_le_pow_right₀ (by norm_num) h.se_lo)
  have num := errNum (K := (Ws.flatten.length : ℝ)) (gs := gs / 3) (S := 0.37 * (1 / 2 ^ P.sm)) (W := 1 / 2 ^ P.sw) (V := 1 / 2 ^ P.sx) (Nat.cast_nonneg _) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by linarith) u0 u1 hε hτ
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have m1 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw))
  have m2 := mul_le_mul_of_nonneg_left hBs (by positivity : (0 : ℝ) ≤ ((1 + τ) * ε + τ) / 2)
  have hI2 := (hI.trans (add_le_add (add_le_add le_rfl m1) m2)).trans num
  have k1 : 0 ≤ (Ws.flatten.length : ℝ) * (1 / 2 ^ P.sm) := by positivity
  have k2 : 0 ≤ gs * (1 / 2 ^ P.sw) := by positivity
  have eS : ESide P C D1 eT gs tt Ws.flatten.length = 40 * ((Ws.flatten.length : ℝ) * (1 / 2 ^ P.sm)) + 40 * (gs * (1 / 2 ^ P.sw)) + 4 * gs * (1 / 2 ^ P.se + 2560 / 2 ^ P.su) +
      3 / 4 * Ws.flatten.length * (1 / 2 ^ P.sx) + 8 * gs * (eT / tt) + 2 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2) + D1 * fine P 1) := by
    unfold ESide
    ring
  rw [eS]
  rw [abs_le] at v1 v2 v3 v4 hI2 ⊢
  constructor <;> linarith [v1.1, v1.2, v2.1, v2.2, v3.1, v3.2, v4.1, v4.2, hI2.1, hI2.2]
end
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.S02.LSide
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03
noncomputable section
namespace LSide
structure HalfOK (P : Par) (C : Corner) : Prop where
  pos : ∀ nd ∈ C.pos, NodeOK P nd
  neg : ∀ nd ∈ C.neg, NodeOK P nd
  wt : 8 * ((C.pos.map Node.w).sum + (C.neg.map Node.w).sum) ≤ 20 * 2 ^ P.sw + 64
  rot : C.rot < P.n
def cL (P : Par) (l B e rot : ℕ) : Corner :=
  ⟨(interp P.con (l + B)).1 ++ (interp P.con (l - B)).1, (interp P.con (l + B)).2 ++ (interp P.con (l - B)).2, e, rot⟩
def cR (P : Par) (l B e rot : ℕ) : Corner :=
  ⟨(interp P.con (l + B)).2 ++ (interp P.con (l - B)).2, (interp P.con (l + B)).1 ++ (interp P.con (l - B)).1, e, rot⟩
theorem half_ok {P : Par} (h : P.Good) (l B e : ℕ) {rot : ℕ} (hr : rot < P.n) : HalfOK P (cL P l B e rot) ∧ HalfOK P (cR P l B e rot) := by
  obtain ⟨a1, b1, c1, d1⟩ := interp_ok h (l + B)
  obtain ⟨a2, b2, c2, d2⟩ := interp_ok h (l - B)
  have p : ∀ nd ∈ (interp P.con (l + B)).1 ++ (interp P.con (l - B)).1, NodeOK P nd := fun nd hn => (List.mem_append.1 hn).elim (a1 nd) (a2 nd)
  have q : ∀ nd ∈ (interp P.con (l + B)).2 ++ (interp P.con (l - B)).2, NodeOK P nd := fun nd hn => (List.mem_append.1 hn).elim (b1 nd) (b2 nd)
  refine ⟨⟨p, q, ?_, hr⟩, ⟨q, p, ?_, hr⟩⟩
  · simp only [cL, List.map_append, List.sum_append]; omega
  · simp only [cR, List.map_append, List.sum_append]; omega
theorem sw_big {P : Par} (h : P.Good) : (1024 : ℤ) ≤ 2 ^ P.sw := by
  calc (1024 : ℤ) = 2 ^ 10 := by norm_num
    _ ≤ 2 ^ P.sw := pow_le_pow_right₀ (by norm_num) h.sw_lo
theorem sm_big {P : Par} (h : P.Good) : (1024 : ℤ) ≤ 2 ^ P.sm := by
  calc (1024 : ℤ) = 2 ^ 10 := by norm_num
    _ ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) (by have := h.sm_lo; omega)
theorem half_gint {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} {td : Dig} (hB : CircBd P groups td) {C : Corner} (hC : HalfOK P C) {p i : ℕ} (hp : p < 5)
    (hi : i < waveNum groups p) (j : ℕ) : |(Gint P td C p i j).1| + |(Gint P td C p i j).2| ≤ 2 * 2 ^ P.sm := by
  have t1 := asum_total h hB j C.pos hC.pos
  have t2 := asum_total h hB j C.neg hC.neg
  have one : ∀ l : List Node, asum P td l p i j ≤ ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), asum P td l p i j := fun l =>
    (Finset.single_le_sum (f := fun i => asum P td l p i j) (fun _ _ => asum_nonneg _ _ _ _ _ _) (Finset.mem_range.mpr hi)).trans
      (Finset.single_le_sum (f := fun p => ∑ i ∈ Finset.range (waveNum groups p), asum P td l p i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => asum_nonneg _ _ _ _ _ _) (Finset.mem_range.mpr hp))
  have a := gint_abs h td C p i j
  have hw : 8 * (((C.pos.map Node.w).sum : ℕ) + ((C.neg.map Node.w).sum : ℕ) : ℤ) ≤ 20 * 2 ^ P.sw + 64 := by exact_mod_cast hC.wt
  have hS := sw_big h
  have hM := sm_big h
  have hw' := mul_le_mul_of_nonneg_right hw (show (0 : ℤ) ≤ 2 ^ P.sm by positivity)
  have m1 := mul_le_mul_of_nonneg_right hS (show (0 : ℤ) ≤ 2 ^ P.sm by positivity)
  have m2 := mul_le_mul_of_nonneg_right hM (show (0 : ℤ) ≤ 2 ^ P.sw by positivity)
  refine le_of_mul_le_mul_right ?_ (show (0 : ℤ) < 2 ^ P.sw by positivity)
  linarith [one C.pos, one C.neg]
theorem half_cut {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {td : Dig} (hB : CircBd P groups td) {C : Corner} (hC : HalfOK P C)
    (rot : ℕ) {y : ℕ} (hy : IsPack P.F (2 * kwOf groups * P.n) y (fun D => ndSum P (hh P groups td D) C.pos ((D % P.n + P.n - rot) % P.n) -
      ndSum P (hh P groups td D) C.neg ((D % P.n + P.n - rot) % P.n) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)))) :
    IsPack P.F (2 * kwOf groups * P.n) ((y >>> P.sw) &&& ((2 ^ (P.sm + 3) - 1) * rep P.F (2 * kwOf groups * P.n)))
      (wd groups P.n fun im p i j => part im (Gint P td C p i ((j + P.n - rot) % P.n)) + 3 * 2 ^ P.sm) := by
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hS := sw_big h
  have hM1 := sm_big h
  have hMS := mul_le_mul_of_nonneg_right hM1 (show (0 : ℤ) ≤ 2 ^ P.sw by positivity)
  have eS : (2 : ℤ) ^ P.sw = 2 * 2 ^ (P.sw - 1) := PairCert.pow_pred (by have := h.sw_lo; omega)
  have hS' : (0 : ℤ) < 2 ^ (P.sw - 1) := by positivity
  have hbig : (2 : ℤ) ^ (P.sw + (P.sm + 3)) = 8 * (2 ^ P.sm * 2 ^ P.sw) := by rw [pow_add, pow_add]; ring
  have hFF : (2 : ℤ) ^ (P.sw + (P.sm + 3)) ≤ 2 ^ P.F := pow_le_pow_right₀ (by norm_num) (by have := h.smsw; omega)
  have hw : 8 * (((C.pos.map Node.w).sum : ℕ) + ((C.neg.map Node.w).sum : ℕ) : ℤ) ≤ 20 * 2 ^ P.sw + 64 := by exact_mod_cast hC.wt
  have hw' := mul_le_mul_of_nonneg_left (hw.trans (show _ ≤ 32 * (2 : ℤ) ^ P.sw by linarith)) hM.le
  have key : ∀ D < 2 * kwOf groups * P.n,
      0 ≤ ndSum P (hh P groups td D) C.pos ((D % P.n + P.n - rot) % P.n) - ndSum P (hh P groups td D) C.neg ((D % P.n + P.n - rot) % P.n) +
        (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)) ∧
      ndSum P (hh P groups td D) C.pos ((D % P.n + P.n - rot) % P.n) - ndSum P (hh P groups td D) C.neg ((D % P.n + P.n - rot) % P.n) +
        (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)) < 2 ^ (P.sw + (P.sm + 3)) := by
    intro D hD
    have b1 := ndSum_bd h.n_pos (hh_bd slotStmt hg hB hD) ((D % P.n + P.n - rot) % P.n) C.pos hC.pos
    have b2 := ndSum_bd h.n_pos (hh_bd slotStmt hg hB hD) ((D % P.n + P.n - rot) % P.n) C.neg hC.neg
    generalize ndSum P (hh P groups td D) C.pos ((D % P.n + P.n - rot) % P.n) = a at b1 ⊢
    generalize ndSum P (hh P groups td D) C.neg ((D % P.n + P.n - rot) % P.n) = b at b2 ⊢
    rw [hbig]
    have a1 := le_abs_self a
    have a2 := neg_abs_le a
    have a3 := le_abs_self b
    have a4 := neg_abs_le b
    constructor <;> linarith
  refine (hy.mask h.F_pos (s := P.sw) (m := P.sm + 3) (fun D hD => (key D hD).1) (fun D hD => lt_of_lt_of_le (key D hD).2 hFF) (by have := h.smsw; omega)
    (fun D hD => (key D hD).2)).congr fun D _ => ?_
  rw [target_digit P groups td C rot D, ← Int.add_mul_ediv_right _ _ (show (2 : ℤ) ^ P.sw ≠ 0 by positivity)]
  congr 1
  ring
theorem dir_pack {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) (β : ℕ) {rot : ℕ} (hr : rot < P.n) :
    IsPack P.F (2 * kwOf groups * P.n) (dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot β).d
        (fun D => ndSum P (hh P groups td D) (interp P.con β).1 ((D % P.n + P.n - rot) % P.n) - ndSum P (hh P groups td D) (interp P.con β).2 ((D % P.n + P.n - rot) % P.n) +
          2 ^ P.sm * ((dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot β).w : ℤ)) ∧
      8 * (dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot β).w ≤ 10 * 2 ^ P.sw + 32 := by
  have d := dir_holds slotStmt (wideTStmt slotStmt) rotWStmt h hg hT hB β hr
  unfold DirHolds at d
  obtain ⟨-, -, -, -, k, -⟩ := d
  refine ⟨k, ?_⟩
  obtain ⟨-, -, ws, w8⟩ := interp_ok h β
  obtain ⟨a0, a1, b0, b1, hk⟩ : ∃ a0 a1 b0 b1 : Node, interp P.con β = ([a0, a1], [b0, b1]) := ⟨_, _, _, _, rfl⟩
  rw [dirOf_eq _ _ _ _ _ a0 a1 b0 b1 hk]
  rw [hk] at ws w8
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ws w8
  show 8 * (a0.w + a1.w + (b0.w + b1.w)) ≤ _
  omega
theorem halfP_eq (W : ConW) (K : Con) (TV : List Var) (rot l B : ℕ) : halfP W K TV rot l B =
    (((dirOf W K TV rot (l + B)).d + (dirOf W K TV rot (l - B)).d + (W.kg - W.bm * ((dirOf W K TV rot (l + B)).w + (dirOf W K TV rot (l - B)).w)) * W.d2) >>> K.sw) &&& W.mG := rfl
theorem halfM_eq (W : ConW) (K : Con) (TV : List Var) (rot l B : ℕ) : halfM W K TV rot l B =
    (((W.kg + W.bm * ((dirOf W K TV rot (l + B)).w + (dirOf W K TV rot (l - B)).w)) * W.d2 - ((dirOf W K TV rot (l + B)).d + (dirOf W K TV rot (l - B)).d)) >>> K.sw) &&& W.mG := rfl
theorem kg_eq (P : Par) (kw : ℕ) : (conW P kw).kg = 3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) := rfl
theorem bm_eq (P : Par) (kw : ℕ) : (conW P kw).bm = 2 ^ P.sm := rfl
theorem halfP_pack {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) (l B e : ℕ) {rot : ℕ} (hr : rot < P.n) :
    IsPack P.F (2 * kwOf groups * P.n) (halfP (conW P (kwOf groups)) P.con (tvOf P groups T) rot l B)
      (wd groups P.n fun im p i j => part im (Gint P td (cL P l B e rot) p i ((j + P.n - rot) % P.n)) + 3 * 2 ^ P.sm) := by
  obtain ⟨ka, wa⟩ := dir_pack h hg hT hB (l + B) hr
  obtain ⟨kb, wb⟩ := dir_pack h hg hT hB (l - B) hr
  rw [halfP_eq, mG_eq, d2_eq, kg_eq, bm_eq, Par.con_sw]
  generalize dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot (l + B) = da at *
  generalize dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot (l - B) = db at *
  have hS : 1024 ≤ 2 ^ P.sw := by exact_mod_cast sw_big h
  have le : 2 ^ P.sm * (da.w + db.w) ≤ 3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) := by
    have := Nat.mul_le_mul_left (2 ^ P.sm) (show da.w + db.w ≤ 3 * 2 ^ P.sw by omega)
    calc _ ≤ _ := this
      _ = 3 * 2 ^ P.sm * 2 ^ P.sw := by ring
      _ ≤ _ := Nat.le_add_right _ _
  refine half_cut h hg hB (half_ok h l B e hr).1 rot (((ka.add kb).add (const_pack h.F_pos _ _)).congr fun D _ => ?_)
  rw [Nat.cast_sub le]
  simp only [cL, ndSum_append]
  push_cast
  ring
theorem halfM_pack {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) (l B e : ℕ) {rot : ℕ} (hr : rot < P.n) :
    IsPack P.F (2 * kwOf groups * P.n) (halfM (conW P (kwOf groups)) P.con (tvOf P groups T) rot l B)
      (wd groups P.n fun im p i j => part im (Gint P td (cR P l B e rot) p i ((j + P.n - rot) % P.n)) + 3 * 2 ^ P.sm) := by
  obtain ⟨ka, wa⟩ := dir_pack h hg hT hB (l + B) hr
  obtain ⟨kb, wb⟩ := dir_pack h hg hT hB (l - B) hr
  rw [halfM_eq, mG_eq, d2_eq, kg_eq, bm_eq, Par.con_sw]
  generalize dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot (l + B) = da at *
  generalize dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot (l - B) = db at *
  have hok := (half_ok h l B e hr).2
  have hS := sw_big h
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hS' : (0 : ℤ) < 2 ^ (P.sw - 1) := by positivity
  have hw : 8 * ((((cR P l B e rot).pos.map Node.w).sum : ℕ) + (((cR P l B e rot).neg.map Node.w).sum : ℕ) : ℤ) ≤ 20 * 2 ^ P.sw + 64 := by exact_mod_cast hok.wt
  have hw' := mul_le_mul_of_nonneg_left (hw.trans (show _ ≤ 32 * (2 : ℤ) ^ P.sw by linarith)) hM.le
  have hMS := mul_pos hM (show (0 : ℤ) < 2 ^ P.sw by positivity)
  refine half_cut h hg hB hok rot (((const_pack h.F_pos _ _).sub (ka.add kb) fun D hD => ?_).congr fun D _ => ?_)
  · have b1 := ndSum_bd h.n_pos (hh_bd slotStmt hg hB hD) ((D % P.n + P.n - rot) % P.n) _ hok.pos
    have b2 := ndSum_bd h.n_pos (hh_bd slotStmt hg hB hD) ((D % P.n + P.n - rot) % P.n) _ hok.neg
    have a1 := neg_abs_le (ndSum P (hh P groups td D) (cR P l B e rot).pos ((D % P.n + P.n - rot) % P.n))
    have a2 := le_abs_self (ndSum P (hh P groups td D) (cR P l B e rot).neg ((D % P.n + P.n - rot) % P.n))
    have e1 : ndSum P (hh P groups td D) (cR P l B e rot).pos ((D % P.n + P.n - rot) % P.n) = _ := ndSum_append _ _ _ _ _
    have e2 : ndSum P (hh P groups td D) (cR P l B e rot).neg ((D % P.n + P.n - rot) % P.n) = _ := ndSum_append _ _ _ _ _
    push_cast
    linarith
  · simp only [cR, ndSum_append]
    push_cast
    ring
theorem half_prod {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {td : Dig} (hB : CircBd P groups td)
    {Es : List (List (List (List Pr)))} {ed : Dig} {C : Corner} (hC : HalfOK P C) (hce : C.e < Es.length) (hE : ETabHolds P groups (Es.getD C.e []) (ed C.e))
    (hEb : EBd P groups (ed C.e)) {g : ℕ}
    (g4 : IsPack P.F (2 * kwOf groups * P.n) g (wd groups P.n fun im p i j => part im (Gint P td C p i ((j + P.n - C.rot) % P.n)) + 3 * 2 ^ P.sm)) :
    IsPack P.F (2 * kwOf groups * P.n) (rotW (conW P (kwOf groups)) (prodW (conW P (kwOf groups)) g (nthL (EW.mk List.nil 0) (ewsOf P groups Es) C.e)) C.rot)
      (wd groups P.n fun im p i j => part im (ProdW.zc P td ed C p i j) + 2 ^ (P.sm + P.se + 2)) := by
  have hn := h.n_pos
  obtain ⟨e5r, e5i⟩ := denseEStmt slotStmt P groups (Es.getD C.e []) (ed C.e) h hg hE hEb
  have gG : IsPack P.F (2 * kwOf groups * P.n) g
      (ProdW.dd (kwOf groups * P.n) (fun k => ProdW.sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - C.rot) % P.n)).1) k + 3 * 2 ^ P.sm)
        (fun k => ProdW.sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - C.rot) % P.n)).2) k + 3 * 2 ^ P.sm)) :=
    g4.congr fun D hD => by
      rw [ProdW.wd_dd groups hn _ hD]
      rfl
  obtain ⟨pp, pb⟩ := ProdW.prodW_pack mulWStmt h (kwOf groups) (d := denseE (conW P (kwOf groups)) P.con (Es.getD C.e []))
    (Er := ProdW.sd groups P.n (fun p i j => (ed C.e p i j).1)) (Ei := ProdW.sd groups P.n (fun p i j => (ed C.e p i j).2)) gG
    (fun k hk => by
      obtain ⟨hp, hi⟩ := ProdW.sl_idx slotStmt hg hn hk
      unfold ProdW.sd
      exact (half_gint h hB hC hp hi _).trans (by linarith [show (0 : ℤ) < 2 ^ P.sm by positivity])) e5r e5i
    (fun k hk => by
      obtain ⟨hp, hi⟩ := ProdW.sl_idx slotStmt hg hn hk
      unfold ProdW.sd
      exact hEb _ hp _ hi (k % P.n) (Nat.mod_lt _ hn))
  have pp' : IsPack P.F (2 * kwOf groups * P.n) (prodW (conW P (kwOf groups)) g (ewOf (conW P (kwOf groups)) (denseE (conW P (kwOf groups)) P.con (Es.getD C.e []))))
      (wd groups P.n (ProdW.zr P td ed C C.e C.rot)) := pp.congr fun D hD => by
    rw [ProdW.wd_dd groups hn _ hD]
    rfl
  have pb' : ∀ D < 2 * kwOf groups * P.n, 0 ≤ wd groups P.n (ProdW.zr P td ed C C.e C.rot) D ∧ wd groups P.n (ProdW.zr P td ed C C.e C.rot) D < 2 ^ P.F := fun D hD => by
    rw [ProdW.wd_dd groups hn _ hD]
    exact pb D hD
  have pr := rotWStmt P (kwOf groups) _ C.rot _ h pp' pb' hC.rot.le
  have e1 : nthL (EW.mk [] 0) (ewsOf P groups Es) C.e = ewOf (conW P (kwOf groups)) (denseE (conW P (kwOf groups)) P.con (Es.getD C.e [])) := by
    unfold ewsOf
    rw [nthL_eq, mapL_eq, ProdW.getD_map' _ _ _ [] _ hce]
  rw [e1]
  refine pr.congr fun D _ => ?_
  have e2 := ProdW.rot_back (Nat.mod_lt D hn) hC.rot.le
  show wd groups P.n (ProdW.zr P td ed C C.e C.rot) (D / P.n * P.n + (D % P.n + C.rot) % P.n) = _
  rw [ProdW.wd_rot groups hn _ D _ (Nat.mod_lt _ hn)]
  simp only [wd, ProdW.zr, ProdW.zc, e2]
theorem zc_half {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} {td ed : Dig} (hB : CircBd P groups td) {C : Corner} (hC : HalfOK P C)
    (hEb : EBd P groups (ed C.e)) {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) (j : ℕ) (im : Bool) :
    -(34 * (2 ^ P.sm * 2 ^ P.se)) ≤ 16 * part im (ProdW.zc P td ed C p i j) ∧ 16 * part im (ProdW.zc P td ed C p i j) ≤ 34 * (2 ^ P.sm * 2 ^ P.se) := by
  have e := hEb p hp i hi ((j + C.rot) % P.n) (Nat.mod_lt _ h.n_pos)
  have r := prod_abs (g1 := (Gint P td C p i j).1) (g2 := (Gint P td C p i j).2) e.1 e.2
  have m := mul_le_mul_of_nonneg_right (half_gint h hB hC hp hi j) (show (0 : ℤ) ≤ 17 * 2 ^ P.se by positivity)
  exact ProdW.part_bd im _ _ (r.1.trans (by linarith)) (r.2.trans (by linarith))
theorem xint_two (P : Par) (td ed : Dig) (C0 C1 : Corner) (im : Bool) (p i j : ℕ) :
    part im (Xint P td ed [C0, C1] p i j) = (part im (ProdW.zc P td ed C0 p i j) + part im (ProdW.zc P td ed C1 p i j) + 2 ^ (P.sX - 1)) / 2 ^ P.sX := by
  cases im
  · show (Xint P td ed [C0, C1] p i j).1 = ((ProdW.zc P td ed C0 p i j).1 + (ProdW.zc P td ed C1 p i j).1 + 2 ^ (P.sX - 1)) / 2 ^ P.sX
    simp only [Xint, ProdW.zc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · show (Xint P td ed [C0, C1] p i j).2 = ((ProdW.zc P td ed C0 p i j).2 + (ProdW.zc P td ed C1 p i j).2 + 2 ^ (P.sX - 1)) / 2 ^ P.sX
    simp only [Xint, ProdW.zc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
theorem sideW_eq (W : ConW) (K : Con) (TV : List Var) (Es : List EW) (s : Sd) : sideW W K TV Es s =
    ((rotW W (prodW W (halfP W K TV (s.p1 / K.st) (Nat.shiftLeft (Nat.add (Nat.add s.p1 s.A) 3145728) K.ff) s.B) (nthL (EW.mk List.nil 0) Es s.e1)) (s.p1 / K.st) +
      rotW W (prodW W (halfM W K TV (s.p2 / K.st) (Nat.shiftLeft (Nat.sub (Nat.add s.p2 9437184) s.A) K.ff) s.B) (nthL (EW.mk List.nil 0) Es s.e2)) (s.p2 / K.st) + W.rnd) >>>
        W.sX) &&& W.mX := rfl
end LSide
open LSide in
theorem sideStmt : SideStmt := by
  intro P groups T td Es ed s h hg _ hT hB hE hs
  have hF := h.F_pos
  have rt : ∀ x : ℕ, x < 12582912 → x / P.st < P.n := fun x hx => Nat.div_lt_of_lt_mul (by rw [h.st_eq]; exact hx)
  have eP : cP P s = cL P (Nat.shiftLeft (Nat.add (Nat.add s.p1 s.A) 3145728) P.ff) s.B s.e1 (s.p1 / P.st) := by
    unfold cP cL
    rw [k_shl, Nat.shiftLeft_eq]
    rfl
  have eM : cM P s = cR P (Nat.shiftLeft (Nat.sub (Nat.add s.p2 9437184) s.A) P.ff) s.B s.e2 (s.p2 / P.st) := by
    unfold cM cR
    rw [k_shl, Nat.shiftLeft_eq]
    rfl
  have g0 := halfP_pack h hg hT hB (Nat.shiftLeft (Nat.add (Nat.add s.p1 s.A) 3145728) P.ff) s.B s.e1 (rt _ hs.p1)
  have g1 := halfM_pack h hg hT hB (Nat.shiftLeft (Nat.sub (Nat.add s.p2 9437184) s.A) P.ff) s.B s.e2 (rt _ hs.p2)
  have o0 := (half_ok h (Nat.shiftLeft (Nat.add (Nat.add s.p1 s.A) 3145728) P.ff) s.B s.e1 (rt _ hs.p1)).1
  have o1 := (half_ok h (Nat.shiftLeft (Nat.sub (Nat.add s.p2 9437184) s.A) P.ff) s.B s.e2 (rt _ hs.p2)).2
  rw [← eP] at g0 o0
  rw [← eM] at g1 o1
  have q0 := half_prod (C := cP P s) h hg hB o0 hs.e1 (hE _ hs.e1).1 (hE _ hs.e1).2 g0
  have q1 := half_prod (C := cM P s) h hg hB o1 hs.e2 (hE _ hs.e2).1 (hE _ hs.e2).2 g1
  have z0 := fun {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) => zc_half (ed := ed) h hB o0 (hE _ hs.e1).2 hp hi
  have z1 := fun {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) => zc_half (ed := ed) h hB o1 (hE _ hs.e2).2 hp hi
  have hXY : (0 : ℤ) < 2 ^ P.sm * 2 ^ P.se := by positivity
  have e4 : (2 : ℤ) ^ (P.sm + P.se + 2) = 4 * (2 ^ P.sm * 2 ^ P.se) := by rw [pow_add, pow_add]; ring
  have eXx : (2 : ℤ) ^ P.sX * 2 ^ P.sx = 2 * (2 ^ P.sm * 2 ^ P.se) := by rw [← pow_add, h.sX_add, pow_succ, pow_add]; ring
  have hsum : P.sX + (P.sx + 4) = P.sm + P.se + 5 := by have := h.sX_add; omega
  have e32 : (2 : ℤ) ^ (P.sX + (P.sx + 4)) = 32 * (2 ^ P.sm * 2 ^ P.se) := by rw [hsum, pow_add, pow_add]; ring
  have hsF : P.sX + (P.sx + 4) ≤ P.F := by have := h.smse; omega
  have hr0 : (0 : ℤ) < 2 ^ (P.sX - 1) := by positivity
  have hr2 : (2 : ℤ) ^ P.sX = 2 * 2 ^ (P.sX - 1) := PairCert.pow_pred (by have := h.sX_lo; omega)
  have hT0 : (0 : ℤ) < 2 ^ P.sX := by positivity
  have hx1 : (1 : ℤ) ≤ 2 ^ P.sx := one_le_pow₀ (by norm_num)
  have hTX : (2 : ℤ) ^ P.sX ≤ 2 ^ P.sX * 2 ^ P.sx := le_mul_of_one_le_right hT0.le hx1
  have prnd : IsPack P.F (2 * kwOf groups * P.n) (2 ^ (P.sX - 1) * rep P.F (2 * kwOf groups * P.n)) (fun _ => 2 ^ (P.sX - 1)) :=
    (const_pack hF _ (2 ^ (P.sX - 1))).congr fun _ _ => by norm_num
  have psum := ((q0.add q1).add prnd).congr (g := wd groups P.n fun im p i j =>
      part im (ProdW.zc P td ed (cP P s) p i j) + part im (ProdW.zc P td ed (cM P s) p i j) + 2 ^ (P.sX - 1) + 4 * 2 ^ P.sx * 2 ^ P.sX) fun D _ => by
    simp only [wd]
    rw [e4]
    linear_combination (-4 : ℤ) * eXx
  have bd : ∀ D < 2 * kwOf groups * P.n, 0 ≤ wd groups P.n (fun im p i j =>
      part im (ProdW.zc P td ed (cP P s) p i j) + part im (ProdW.zc P td ed (cM P s) p i j) + 2 ^ (P.sX - 1) + 4 * 2 ^ P.sx * 2 ^ P.sX) D ∧
      wd groups P.n (fun im p i j =>
      part im (ProdW.zc P td ed (cP P s) p i j) + part im (ProdW.zc P td ed (cM P s) p i j) + 2 ^ (P.sX - 1) + 4 * 2 ^ P.sx * 2 ^ P.sX) D < 2 ^ (P.sX + (P.sx + 4)) := by
    intro D hD
    obtain ⟨hp, hi⟩ := ProdW.wd_idx slotStmt hg hD
    obtain ⟨u0, v0⟩ := z0 hp hi (D % P.n) (decide (kwOf groups ≤ D / P.n))
    obtain ⟨u1, v1⟩ := z1 hp hi (D % P.n) (decide (kwOf groups ≤ D / P.n))
    simp only [wd]
    rw [e32]
    constructor <;> linarith
  have pm := IsPack.mask hF psum (fun D hD => (bd D hD).1) (fun D hD => lt_of_lt_of_le (bd D hD).2 (pow_le_pow_right₀ (by norm_num) hsF)) hsF (fun D hD => (bd D hD).2)
  constructor
  · rw [sideW_eq, ProdW.cw_rnd, ProdW.cw_sX, ProdW.cw_mX, Par.con_st, Par.con_ff]
    refine pm.congr fun D _ => ?_
    simp only [wd]
    rw [xint_two, Int.add_mul_ediv_right _ _ hT0.ne']
  · intro p hp i hi j _ im
    obtain ⟨u0, v0⟩ := z0 hp hi j im
    obtain ⟨u1, v1⟩ := z1 hp hi j im
    rw [xint_two]
    have l1 := add_le_add u0 u1
    have l2 := add_le_add v0 v1
    rw [← mul_add] at l1 l2
    generalize part im (ProdW.zc P td ed (cP P s) p i j) + part im (ProdW.zc P td ed (cM P s) p i j) = v at l1 l2 ⊢
    have d1 := Int.ediv_mul_le (v + 2 ^ (P.sX - 1)) hT0.ne'
    have d2 := Int.lt_ediv_add_one_mul_self (v + 2 ^ (P.sX - 1)) hT0
    generalize (v + 2 ^ (P.sX - 1)) / 2 ^ P.sX = E at d1 d2 ⊢
    rw [abs_le]
    constructor
    · exact Int.lt_add_one_iff.1 (lt_of_mul_lt_mul_right (a := (2 : ℤ) ^ P.sX) (by linarith) hT0.le)
    · exact le_of_mul_le_mul_right (a := (2 : ℤ) ^ P.sX) (by linarith) hT0
end
end E99Hoop.Slim.S02.Lev
end
