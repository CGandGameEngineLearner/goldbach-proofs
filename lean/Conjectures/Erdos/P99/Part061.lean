import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part034
import Conjectures.Erdos.P99.Part049
import Conjectures.Erdos.P99.Part051
import Conjectures.Erdos.P99.Part052
import Conjectures.Erdos.P99.Part054
import Conjectures.Erdos.P99.Part055
import Conjectures.Erdos.P99.Part057
import Conjectures.Erdos.P99.Part058
import Conjectures.Erdos.P99.Part059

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

section -- E99Hoop.Slim.W3.SideCub
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S18
namespace E99Hoop.Slim.W3
noncomputable section
theorem norm_three {g v0 v1 v2 v3 b1 b2 b3 a1 a2 a3 : ℂ} {T1 T2 T3 X1 X2 X3 : ℝ} (hg : ‖g‖ ≤ 1) (h1 : ‖b1‖ ≤ T1) (h2 : ‖b2‖ ≤ T2)
    (h3 : ‖b3‖ ≤ T3) (k1 : ‖a1‖ ≤ X1) (k2 : ‖a2‖ ≤ X2) (k3 : ‖a3‖ ≤ X3) :
    ‖(b1 * b1 * b1 * v3 + 3 * (b1 * b2 * v2) + b3 * v1) * g + 3 * ((b1 * b1 * v2 + b2 * v1) * (g * a1)) +
        3 * (b1 * v1 * (g * (a1 * a1 + a2))) + v0 * (g * (a1 * a1 * a1 + 3 * (a1 * a2) + a3))‖ ≤
      (T1 * T1 * T1 * ‖v3‖ + 3 * (T1 * T2 * ‖v2‖) + T3 * ‖v1‖) * 1 + 3 * ((T1 * T1 * ‖v2‖ + T2 * ‖v1‖) * (1 * X1)) +
        3 * (T1 * ‖v1‖ * (1 * (X1 * X1 + X2))) + ‖v0‖ * (1 * (X1 * X1 * X1 + 3 * (X1 * X2) + X3)) := by
  have mm : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x * y‖ ≤ p * q := fun hx hy => by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have pp : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x + y‖ ≤ p + q := fun hx hy => (norm_add_le _ _).trans (add_le_add hx hy)
  have n3 : ‖(3 : ℂ)‖ ≤ 3 := by simp
  have r : ∀ x : ℂ, ‖x‖ ≤ ‖x‖ := fun _ => le_rfl
  refine pp (pp (pp (mm ?_ hg) (mm n3 (mm ?_ (mm hg k1)))) (mm n3 (mm (mm h1 (r v1)) (mm hg ?_)))) (mm (r v0) (mm hg ?_))
  · exact pp (pp (mm (mm (mm h1 h1) h1) (r v3)) (mm n3 (mm (mm h1 h2) (r v2)))) (mm h3 (r v1))
  · exact pp (mm (mm h1 h1) (r v2)) (mm h2 (r v1))
  · exact pp (mm k1 k1) k2
  · exact pp (pp (mm (mm k1 k1) k1) (mm n3 (mm k1 k2))) k3
def cS (N : ℕ → ℕ → ℝ) (T1 T2 T3 Z1 Z2 Z3 : ℝ) : ℝ :=
  N 3 0 * T1 ^ 3 + 3 * N 2 0 * T1 * T2 + N 1 0 * T3 + 3 * Z1 * (N 2 1 * T1 ^ 2 + N 1 1 * T2) + 3 * T1 * (N 1 2 * Z1 ^ 2 + N 1 1 * Z2) +
    (N 0 3 * Z1 ^ 3 + 3 * N 0 2 * Z1 * Z2 + N 0 1 * Z3)
def cK (K : K3 ℝ) (T1 T2 T3 Z1 Z2 Z3 : ℝ) : ℝ :=
  K.c30 * T1 ^ 3 + 3 * K.c20 * T1 * T2 + K.c10 * T3 + 3 * Z1 * (K.c21 * T1 ^ 2 + K.c11 * T2) + 3 * T1 * (K.c12 * Z1 ^ 2 + K.c11 * Z2) +
    (K.c03 * Z1 ^ 3 + 3 * K.c02 * Z1 * Z2 + K.c01 * Z3)
theorem wave_cub (w : WaveCoef) {β β1 β2 β3 β4 : ℝ → ℝ} {y y1 y2 y3 y4 : ℝ → R2d} (hβ : TurnH.Chain4 β β1 β2 β3 β4) (hy : TurnH.Chain4 y y1 y2 y3 y4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => (w.W (e (β s)) * w.E (y s)).re) F1 F2 F3 F4 ∧
      ∀ s T1 T2 T3 Z1 Z2 Z3 : ℝ, |β1 s| ≤ T1 → |β2 s| ≤ T2 → |β3 s| ≤ T3 → 2 * ‖y1 s‖ ≤ Z1 → 2 * ‖y2 s‖ ≤ Z2 → 2 * ‖y3 s‖ ≤ Z3 →
        |F3 s| ≤ cS (fun j i : ℕ => (π * ‖w.k‖) ^ i * ‖iteratedDeriv j (wt w) (β s)‖) T1 T2 T3 Z1 Z2 Z3 := by
  have hW := chain4_comp (f := fun j : ℕ => iteratedDeriv j (wt w)) (hasDerivAt_wt w) hβ
  refine ⟨_, _, _, _, (chain4_re (chain4_mul hW (chain4_E w hy))).congr fun s => ?_, fun s T1 T2 T3 Z1 Z2 Z3 h1 h2 h3 k1 k2 k3 => ?_⟩
  · rw [iteratedDeriv_zero]
    rfl
  · have hK : 0 ≤ π * ‖w.k‖ := mul_nonneg Real.pi_pos.le (norm_nonneg _)
    have c : ∀ {x T : ℝ}, |x| ≤ T → ‖(x : ℂ)‖ ≤ T := fun h => by rwa [Complex.norm_real, Real.norm_eq_abs]
    have a : ∀ {v : R2d} {Z : ℝ}, 2 * ‖v‖ ≤ Z → ‖TurnH.D w.k v‖ ≤ π * ‖w.k‖ * Z := fun {v Z} h => by
      refine (TurnH.norm_D_le _ _).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hK))
      ring
    refine (Complex.abs_re_le_norm _).trans ((norm_three (w.norm_E _).le (c h1) (c h2) (c h3) (a k1) (a k2) (a k3)).trans (le_of_eq ?_))
    simp only [cS]
    ring
theorem step_cub (ws : List WaveCoef) {β β1 β2 β3 β4 : ℝ → ℝ} {y y1 y2 y3 y4 : ℝ → R2d} (hβ : TurnH.Chain4 β β1 β2 β3 β4)
    (hy : TurnH.Chain4 y y1 y2 y3 y4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => stepU ws (β s) (y s)) F1 F2 F3 F4 ∧
      ∀ s T1 T2 T3 Z1 Z2 Z3 : ℝ, |β1 s| ≤ T1 → |β2 s| ≤ T2 → |β3 s| ≤ T3 → 2 * ‖y1 s‖ ≤ Z1 → 2 * ‖y2 s‖ ≤ Z2 → 2 * ‖y3 s‖ ≤ Z3 →
        |F3 s| ≤ cS (fun j i : ℕ => derivSum ws j i (β s)) T1 T2 T3 Z1 Z2 Z3 := by
  induction ws with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ⟨fun s => ?_, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0,
      fun s => hasDerivAt_const s 0⟩, fun s T1 T2 T3 Z1 Z2 Z3 _ _ _ _ _ _ => by simp [cS, derivSum]⟩
    simpa [stepU] using hasDerivAt_const s (0 : ℝ)
  | cons w ws ih =>
    obtain ⟨F1, F2, F3, F4, hF, hb⟩ := ih
    obtain ⟨G1, G2, G3, G4, hG, hg⟩ := wave_cub w hβ hy
    refine ⟨_, _, _, _, by simpa only [stepU, List.map_cons, List.sum_cons] using hG.add hF, fun s T1 T2 T3 Z1 Z2 Z3 h1 h2 h3 k1 k2 k3 => ?_⟩
    refine (abs_add_le _ _).trans ((add_le_add (hg s _ _ _ _ _ _ h1 h2 h3 k1 k2 k3) (hb s _ _ _ _ _ _ h1 h2 h3 k1 k2 k3)).trans (le_of_eq ?_))
    simp only [cS, derivSum_eq, List.map_cons, List.sum_cons]
    ring
theorem Three.nonneg {ws : List WaveCoef} {K : K3 ℝ} (h : Three ws K) :
    0 ≤ K.c30 ∧ 0 ≤ K.c21 ∧ 0 ≤ K.c12 ∧ 0 ≤ K.c03 ∧ 0 ≤ K.c20 ∧ 0 ≤ K.c11 ∧ 0 ≤ K.c02 ∧ 0 ≤ K.c10 ∧ 0 ≤ K.c01 :=
  ⟨(derivSum_nonneg ws 3 0 0).trans (h.k30 0), (derivSum_nonneg ws 2 1 0).trans (h.k21 0), (derivSum_nonneg ws 1 2 0).trans (h.k12 0),
    (derivSum_nonneg ws 0 3 0).trans (h.k03 0), (derivSum_nonneg ws 2 0 0).trans (h.k20 0), (derivSum_nonneg ws 1 1 0).trans (h.k11 0),
    (derivSum_nonneg ws 0 2 0).trans (h.k02 0), (derivSum_nonneg ws 1 0 0).trans (h.k10 0), (derivSum_nonneg ws 0 1 0).trans (h.k01 0)⟩
theorem cS_le {ws : List WaveCoef} {K : K3 ℝ} (h : Three ws K) (t : ℝ) {T1 T2 T3 Z1 Z2 Z3 : ℝ} (t1 : 0 ≤ T1) (t2 : 0 ≤ T2) (t3 : 0 ≤ T3)
    (z1 : 0 ≤ Z1) (z2 : 0 ≤ Z2) (z3 : 0 ≤ Z3) : cS (fun j i : ℕ => derivSum ws j i t) T1 T2 T3 Z1 Z2 Z3 ≤ cK K T1 T2 T3 Z1 Z2 Z3 := by
  have c30 := h.k30 t
  have c21 := h.k21 t
  have c12 := h.k12 t
  have c03 := h.k03 t
  have c20 := h.k20 t
  have c11 := h.k11 t
  have c02 := h.k02 t
  have c10 := h.k10 t
  have c01 := h.k01 t
  simp only [cS, cK]
  gcongr
theorem two_speeds (u v : R2d) {a b r : ℝ} (ha : 0 ≤ a) (hu : 4 * ‖u‖ ^ 2 ≤ a ^ 2) (hv : ‖v‖ ≤ b) (hr : 0 ≤ r) (hab : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    let P := 2 * ‖u + (-(1 / 2) : ℝ) • v‖
    let Q := 2 * ‖u + (1 / 2 : ℝ) • v‖
    P + Q ≤ 2 * r ∧ P ^ 2 + Q ^ 2 ≤ 2 * r ^ 2 ∧ P ^ 3 + Q ^ 3 ≤ (a + b) * (2 * r ^ 2) := by
  intro P Q
  have hP : 0 ≤ P := mul_nonneg zero_le_two (norm_nonneg _)
  have hQ : 0 ≤ Q := mul_nonneg zero_le_two (norm_nonneg _)
  have hb : 0 ≤ b := (norm_nonneg _).trans hv
  have hu1 : 2 * ‖u‖ ≤ a := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith only [hu]) ha)
  have hvb : ‖v‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hn : ‖(1 / 2 : ℝ) • v‖ = 1 / 2 * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have eP : P = 2 * ‖u - (1 / 2 : ℝ) • v‖ := by
    show 2 * ‖u + (-(1 / 2) : ℝ) • v‖ = _
    rw [neg_smul, ← sub_eq_add_neg]
  have h1 := parallelogram_law_with_norm ℝ u ((1 / 2 : ℝ) • v)
  rw [hn] at h1
  have h2 : P ^ 2 + Q ^ 2 = 2 * (4 * ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [eP]
    show (2 * ‖u - (1 / 2 : ℝ) • v‖) ^ 2 + (2 * ‖u + (1 / 2 : ℝ) • v‖) ^ 2 = _
    linear_combination 4 * h1
  have h3 : P ^ 2 + Q ^ 2 ≤ 2 * r ^ 2 := by linarith only [h2, hu, hvb, hab]
  have hP1 : P ≤ a + b := by
    have h := norm_sub_le u ((1 / 2 : ℝ) • v)
    rw [hn] at h
    rw [eP]
    linarith only [h, hu1, hv]
  have hQ1 : Q ≤ a + b := by
    have h := norm_add_le u ((1 / 2 : ℝ) • v)
    rw [hn] at h
    show 2 * ‖u + (1 / 2 : ℝ) • v‖ ≤ a + b
    linarith only [h, hu1, hv]
  refine ⟨(le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg zero_le_two hr)), h3, ?_⟩
  · have h4 := sq_nonneg (P - Q)
    linarith only [h3, h4]
  · have k1 := mul_le_mul_of_nonneg_left hP1 (sq_nonneg P)
    have k2 := mul_le_mul_of_nonneg_left hQ1 (sq_nonneg Q)
    have k3 := mul_le_mul_of_nonneg_left h3 (add_nonneg ha hb)
    linarith only [k1, k2, k3]
theorem pair_arith {ws : List WaveCoef} {K : K3 ℝ} (hK : Three ws K) {T b a r e2 e3 C2 C3 P Q : ℝ} (hT : 0 ≤ T) (he2 : 0 ≤ e2) (hC2 : 0 ≤ C2)
    (h1 : P + Q ≤ 2 * r) (h2 : P ^ 2 + Q ^ 2 ≤ 2 * r ^ 2) (h3 : P ^ 3 + Q ^ 3 ≤ (a + b) * (2 * r ^ 2)) :
    cK K T e2 e3 P (2 * C2 + ej2 b e2) (2 * C3 + ej3 b e2 e3) + cK K T e2 e3 Q (2 * C2 + ej2 b e2) (2 * C3 + ej3 b e2 e3) ≤ pr K T b a r e2 e3 C2 C3 := by
  obtain ⟨-, c21, c12, c03, -, c11, c02, -, -⟩ := hK.nonneg
  have m1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * K.c21 * T ^ 2)
  have m2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * K.c12 * T)
  have m3 := mul_le_mul_of_nonneg_left h3 c03
  have m4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * K.c11 * e2)
  have m5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * K.c02 * (2 * C2 + (b ^ 2 + e2)))
  simp only [cK, pr, ej2, ej3]
  linarith only [m1, m2, m3, m4, m5]
theorem n_mid {κ : ℝ} (hκ : |κ| = 1 / 2) {u v : R2d} {x y : ℝ} (hu : ‖u‖ ≤ x) (hv : ‖v‖ ≤ y) : 2 * ‖u + κ • v‖ ≤ 2 * x + y := by
  have h := norm_add_le u (κ • v)
  rw [norm_smul, Real.norm_eq_abs, hκ] at h
  linarith only [h, hu, hv]
theorem pair_cub {ws : List WaveCoef} {K : K3 ℝ} (hK : Three ws K) {α α1 α2 α3 α4 β β1 β2 β3 β4 : ℝ → ℝ} {c c1 c2 c3 c4 : ℝ → R2d}
    (hα : TurnH.Chain4 α α1 α2 α3 α4) (hβ : TurnH.Chain4 β β1 β2 β3 β4) (hc : TurnH.Chain4 c c1 c2 c3 c4) :
    ∃ S1 S2 S3 S4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => stepU ws (α s) (c s + (-(1 / 2) : ℝ) • e (β s)) + stepU ws (α s) (c s + (1 / 2 : ℝ) • e (β s)))
      S1 S2 S3 S4 ∧ ∀ s T b a r e2 e3 C2 C3 : ℝ, |α1 s| ≤ T → |β1 s| ≤ b → |α2 s| ≤ e2 → |β2 s| ≤ e2 → |α3 s| ≤ e3 → |β3 s| ≤ e3 → 0 ≤ a →
        4 * ‖c1 s‖ ^ 2 ≤ a ^ 2 → ‖c2 s‖ ≤ C2 → ‖c3 s‖ ≤ C3 → 0 ≤ r → a ^ 2 + b ^ 2 ≤ r ^ 2 → |S3 s| ≤ pr K T b a r e2 e3 C2 C3 := by
  obtain ⟨E1, E2, E3, E4, hE, bE⟩ := ePath _ _ _ _ _ hβ
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := step_cub ws hα (hc.add (chain_smul hE (-(1 / 2))))
  obtain ⟨G1, G2, G3, G4, hG, bG⟩ := step_cub ws hα (hc.add (chain_smul hE (1 / 2)))
  refine ⟨_, _, _, _, hF.add hG, fun s T b a r e2 e3 C2 C3 h1 k1 h2 k2 h3 k3 ha hu hC2 hC3 hr hab => ?_⟩
  obtain ⟨n1, n2, n3, -⟩ := bE s b e2 e3 _ k1 k2 k3 le_rfl
  have i1 : |(-(1 / 2) : ℝ)| = 1 / 2 := by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have i2 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  obtain ⟨s1, s2, s3⟩ := two_speeds (c1 s) (E1 s) ha hu n1 hr hab
  have T0 : 0 ≤ T := (abs_nonneg _).trans h1
  have e20 : 0 ≤ e2 := (abs_nonneg _).trans h2
  have e30 : 0 ≤ e3 := (abs_nonneg _).trans h3
  have b0 : 0 ≤ b := (abs_nonneg _).trans k1
  have C20 : 0 ≤ C2 := (norm_nonneg _).trans hC2
  have C30 : 0 ≤ C3 := (norm_nonneg _).trans hC3
  have Y2 : 0 ≤ 2 * C2 + ej2 b e2 := by
    rw [ej2]
    positivity
  have Y3 : 0 ≤ 2 * C3 + ej3 b e2 e3 := by
    rw [ej3]
    positivity
  have q1 := (bF s T e2 e3 _ _ _ h1 h2 h3 le_rfl (n_mid i1 hC2 n2) (n_mid i1 hC3 n3)).trans
    (cS_le hK _ T0 e20 e30 (mul_nonneg zero_le_two (norm_nonneg _)) Y2 Y3)
  have q2 := (bG s T e2 e3 _ _ _ h1 h2 h3 le_rfl (n_mid i2 hC2 n2) (n_mid i2 hC3 n3)).trans
    (cS_le hK _ T0 e20 e30 (mul_nonneg zero_le_two (norm_nonneg _)) Y2 Y3)
  exact (abs_add_le _ _).trans ((add_le_add q1 q2).trans (pair_arith hK T0 e20 C20 s1 s2 s3))
theorem hd_frame {a b : ℝ → ℝ} {a' b' s : ℝ} (φ₀ p : ℝ) (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun x : ℝ => a x • e (φ₀ + p * x) + b x • J (e (φ₀ + p * x)))
      ((a' - b s * p) • e (φ₀ + p * s) + (b' + a s * p) • J (e (φ₀ + p * s))) s := by
  have hβ := TurnH.hasDerivAt_lin φ₀ p s
  have h1 := (hasDerivAt_e (φ₀ + p * s)).scomp s hβ
  have h2 := (hasDerivAt_J_e (φ₀ + p * s)).scomp s hβ
  refine ((ha.smul h1).add (hb.smul h2)).congr_deriv ?_
  simp only [Function.comp_apply]
  module
theorem n_frame (x y θ : ℝ) : ‖x • e θ + y • J (e θ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_J_self, norm_e_mul, norm_Je_mul, sq_abs, sq_abs]
  simp
theorem n_frame_le (x y θ : ℝ) {A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : ‖x • e θ + y • J (e θ)‖ ≤ A + B := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_e_mul, norm_Je_mul]
  exact add_le_add hx hy
theorem chain_mid (m : R2d) (φ₀ p : ℝ) {h h1 h2 h3 h4 : ℝ → ℝ} (hh : TurnH.Chain4 h h1 h2 h3 h4) :
    ∃ c1 c2 c3 c4 : ℝ → R2d, TurnH.Chain4 (fun s : ℝ => m - h s • e (φ₀ + p * s)) c1 c2 c3 c4 ∧ ∀ s : ℝ,
      ‖c1 s‖ ^ 2 = h1 s ^ 2 + (h s * p) ^ 2 ∧ ‖c2 s‖ ≤ |h2 s| + 2 * |h1 s| * |p| + |h s| * p ^ 2 ∧
        ‖c3 s‖ ≤ |h3 s| + 3 * |h2 s| * |p| + 3 * |h1 s| * p ^ 2 + |h s| * |p| ^ 3 := by
  refine ⟨fun s => (-h1 s) • e (φ₀ + p * s) + (-(h s * p)) • J (e (φ₀ + p * s)),
    fun s => (-h2 s + h s * p ^ 2) • e (φ₀ + p * s) + (-(2 * h1 s * p)) • J (e (φ₀ + p * s)),
    fun s => (-h3 s + 3 * h1 s * p ^ 2) • e (φ₀ + p * s) + (-(3 * h2 s * p) + h s * p ^ 3) • J (e (φ₀ + p * s)),
    fun s => (-h4 s + 6 * h2 s * p ^ 2 - h s * p ^ 4) • e (φ₀ + p * s) + (-(4 * h3 s * p) + 4 * h1 s * p ^ 3) • J (e (φ₀ + p * s)),
    ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩, fun s => ⟨?_, ?_, ?_⟩⟩
  · have k := ((hh.d1 s).smul ((hasDerivAt_e (φ₀ + p * s)).scomp s (TurnH.hasDerivAt_lin φ₀ p s))).const_sub m
    refine k.congr_deriv ?_
    simp only [Function.comp_apply]
    module
  · refine (hd_frame φ₀ p (hh.d2 s).neg ((hh.d1 s).mul_const p).neg).congr_deriv ?_
    simp only [Pi.neg_apply]
    module
  · refine (hd_frame φ₀ p ((hh.d3 s).neg.add ((hh.d1 s).mul_const (p ^ 2))) (((hh.d2 s).const_mul 2).mul_const p).neg).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply]
    module
  · refine (hd_frame φ₀ p ((hh.d4 s).neg.add (((hh.d2 s).const_mul 3).mul_const (p ^ 2)))
      ((((hh.d3 s).const_mul 3).mul_const p).neg.add ((hh.d1 s).mul_const (p ^ 3)))).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply]
    module
  · rw [n_frame]
    ring
  · refine (n_frame_le _ _ _ (A := |h2 s| + |h s| * p ^ 2) (B := 2 * |h1 s| * |p|) ((abs_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_)).trans (le_of_eq ?_)
    · rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg p)]
    · rw [abs_neg, abs_mul, abs_mul, abs_two]
    · ring
  · have a3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
    refine (n_frame_le _ _ _ (A := |h3 s| + 3 * |h1 s| * p ^ 2) (B := 3 * |h2 s| * |p| + |h s| * |p| ^ 3) ((abs_add_le _ _).trans (le_of_eq ?_))
      ((abs_add_le _ _).trans (le_of_eq ?_))).trans (le_of_eq ?_)
    · rw [abs_neg, abs_mul, abs_mul, a3, abs_of_nonneg (sq_nonneg p)]
    · rw [abs_neg, abs_mul, abs_mul, abs_mul, a3, abs_pow]
    · ring
theorem sideCub : SideCubStmt := by
  intro ws K hK m φ₀ p θ₀ τ h h1 h2 h3 h4 B B1 B2 B3 B4 hh hB
  obtain ⟨c1, c2, c3, c4, hc, bc⟩ := chain_mid m φ₀ p hh
  have hP : TurnH.Chain4 (fun s : ℝ => θ₀ + τ * s + B s) (fun s : ℝ => τ + B1 s) B2 B3 B4 :=
    ⟨fun s => (TurnH.hasDerivAt_lin θ₀ τ s).add (hB.d1 s), fun s => (hB.d2 s).const_add τ, hB.d3, hB.d4⟩
  have hM : TurnH.Chain4 (fun s : ℝ => θ₀ + τ * s - B s) (fun s : ℝ => τ - B1 s) (fun s : ℝ => -B2 s) (fun s : ℝ => -B3 s) (fun s : ℝ => -B4 s) :=
    ⟨fun s => (TurnH.hasDerivAt_lin θ₀ τ s).sub (hB.d1 s), fun s => (hB.d2 s).const_sub τ, fun s => (hB.d3 s).neg, fun s => (hB.d4 s).neg⟩
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := pair_cub hK hP hM hc
  obtain ⟨G1, G2, G3, G4, hG, bG⟩ := pair_cub hK hM hP hc
  refine ⟨_, _, _, _, ((hF.add hG).const_mul (1 / 2)).congr fun s => ?_, fun s Tp Tm e2 e3 a C2 C3 rp rm t1 t2 k2 k3 ha hu hC2 hC3 hp hp2 hm hm2 => ?_⟩
  · have g : ∀ u v : R2d, u - (1 / 2 : ℝ) • v = u + (-(1 / 2) : ℝ) • v := fun u v => by rw [neg_smul, sub_eq_add_neg]
    rw [sideVal, g _ (e (θ₀ + τ * s - B s)), g _ (e (θ₀ + τ * s + B s))]
    ring
  · obtain ⟨n1, n2, n3⟩ := bc s
    have k2' : |-B2 s| ≤ e2 := (abs_neg _).le.trans k2
    have k3' : |-B3 s| ≤ e3 := (abs_neg _).le.trans k3
    have r1 := abs_le.1 (bF s Tp Tm a rp e2 e3 C2 C3 t1 t2 k2 k2' k3 k3' ha (by rw [n1]; exact hu) (n2.trans hC2) (n3.trans hC3) hp hp2)
    have r2 := abs_le.1 (bG s Tm Tp a rm e2 e3 C2 C3 t2 t1 k2' k2 k3' k3 ha (by rw [n1]; exact hu) (n2.trans hC2) (n3.trans hC3) hm hm2)
    show |1 / 2 * (F3 s + G3 s)| ≤ _
    exact abs_le.2 ⟨by linarith only [r1.1, r2.1], by linarith only [r1.2, r2.2]⟩
end
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.W3.HalfGen
open Real E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S04.V2 E99Hoop.Slim.S04.V2.Paths_
namespace E99Hoop.Slim.W3
noncomputable section
namespace Half_
theorem mvt {F F' : ℝ → ℝ} {M : ℝ} (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → HasDerivAt F (F' s) s) (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |F' s| ≤ M)
    (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : |F s - F 0| ≤ M := by
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F') (C := M) (s := Set.Icc (0 : ℝ) 1) (x := 0) (y := s)
    (fun x hx => (h x hx.1 hx.2).hasDerivWithinAt) (fun x hx => hM x hx.1 hx.2) (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg h0] at h2
  have h3 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl zero_le_one)
  exact h2.trans (mul_le_of_le_one_right h3 h1)
theorem mb {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
theorem pb {x X : ℝ} (hx : |x| ≤ X) (n : ℕ) : |x ^ n| ≤ X ^ n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx n
theorem grow {x y Y M : ℝ} (h : |x - y| ≤ M) (hy : |y| ≤ Y) : |x| ≤ Y + M := by
  have h1 := abs_le.1 h
  have h2 := abs_le.1 hy
  exact abs_le.2 ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
theorem aB3_le {c : ℕ → ℝ} {S U H1 H2 H3 : ℝ} (hS0 : 0 < S) (hS : S ^ 2 ≤ 1 - U ^ 2) (h0 : |c 0| ≤ U) (h1 : |c 1| ≤ H1) (h2 : |c 2| ≤ H2) (h3 : |c 3| ≤ H3) :
    S18.aB c 3 ≤ e3F S U H1 H2 H3 := by
  have e0 : c 0 ^ 2 ≤ U ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hq : S ≤ √(1 - c 0 ^ 2) := Real.le_sqrt_of_sq_le (by linarith only [hS, e0])
  have k3 : 0 ≤ H3 := (abs_nonneg _).trans h3
  have k1 : 0 ≤ H1 := (abs_nonneg _).trans h1
  have m := mb (mb h0 h1) h2
  have m0 : 0 ≤ U * H1 * H2 := (abs_nonneg _).trans m
  rw [aB3, e3F]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact div_le_div₀ k3 h3 hS0 hq
  · refine div_le_div₀ ?_ ?_ (pow_pos hS0 3) (pow_le_pow_left₀ hS0.le hq 3)
    · linarith only [m0]
    · linarith only [m]
  · refine div_le_div₀ (by positivity) ?_ (pow_pos hS0 5) (pow_le_pow_left₀ hS0.le hq 5)
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 3) (by linarith only [e0]) (by positivity) (by positivity)
theorem side_of {f : ℝ → ℝ} {c : ℝ → ℕ → ℝ} (hc : S18.IsCh 0 1 c) {S u0 y1 y2 H3 z2 b1 i0 : ℝ} (hf : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f s = c s 0)
    (hS0 : 0 < S) (hS : S ^ 2 ≤ 1 - (mkSB S u0 y1 y2 H3 z2).U ^ 2) (h0 : |c 0 0| ≤ u0) (h1 : |c 0 1| ≤ y1) (h2 : |c 0 2| ≤ y2)
    (h3 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c s 3| ≤ H3) (hi0 : 0 < i0) (hi : i0 ^ 2 * (1 - c 0 0 ^ 2) = 1) (hb1 : -(c 0 1 * i0) = b1) (hz : |c 0 2 * i0 + c 0 0 * c 0 1 ^ 2 * i0 ^ 3| ≤ z2) :
    SideBd f (mkSB S u0 y1 y2 H3 z2) b1 := by
  obtain ⟨H2, eH2⟩ : ∃ x : ℝ, x = y2 + H3 := ⟨_, rfl⟩
  obtain ⟨H1, eH1⟩ : ∃ x : ℝ, x = y1 + H2 := ⟨_, rfl⟩
  obtain ⟨U, eU⟩ : ∃ x : ℝ, x = u0 + H1 := ⟨_, rfl⟩
  obtain ⟨e3, ee⟩ : ∃ x : ℝ, x = e3F S U H1 H2 H3 := ⟨_, rfl⟩
  have eM : mkSB S u0 y1 y2 H3 z2 = ⟨U, H1, H2, H3, z2 + e3, e3⟩ := by
    subst ee eU eH1 eH2
    rfl
  rw [eM] at hS ⊢
  replace hS : S ^ 2 ≤ 1 - U ^ 2 := hS
  have hc' : S18.ChainOn 0 1 (fun a : ℝ => c a 0) (fun a : ℝ => c a 1) (fun a : ℝ => c a 2) (fun a : ℝ => c a 3) (fun a : ℝ => c a 4) := hc
  have k2 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c s 2| ≤ H2 := fun s a b => by
    rw [eH2]
    exact grow (mvt hc'.d3 h3 s a b) h2
  have k1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c s 1| ≤ H1 := fun s a b => by
    rw [eH1]
    exact grow (mvt hc'.d2 k2 s a b) h1
  have k0 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c s 0| ≤ U := fun s a b => by
    rw [eU]
    exact grow (mvt hc'.d1 k1 s a b) h0
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (k0 0 le_rfl zero_le_one)
  have hU1 : U < 1 := by nlinarith only [pow_pos hS0 2, hS, hU0]
  have hlt : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c s 0| < 1 := fun s a b => (k0 s a b).trans_lt hU1
  obtain ⟨B2, B3, B4, hB, bB⟩ := arcPathStmt 0 1 c hc' hlt
  have j3 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |B3 s| ≤ e3 := fun s a b => by
    rw [ee]
    exact (bB s a b).2.1.trans (aB3_le hS0 hS (k0 s a b) (k1 s a b) (k2 s a b) (h3 s a b))
  have l0 : |c 0 0| < 1 := hlt 0 le_rfl zero_le_one
  have ei : iv c 0 = i0 := by
    have h4 : iv c 0 ^ 2 = i0 ^ 2 := mul_right_cancel₀ (one_sub_pos l0).ne' ((iv_sq l0).trans hi.symm)
    exact (pow_left_inj₀ (iv_pos l0).le hi0.le two_ne_zero).1 h4
  have e2 : B2 0 = b2 c 0 := by
    have d0 : HasDerivAt (fun x : ℝ => c x 0) (c 0 1) 0 := hc'.d1 0 le_rfl zero_le_one
    have d1 : HasDerivAt (fun x : ℝ => c x 1) (c 0 2) 0 := hc'.d2 0 le_rfl zero_le_one
    have di := d_iv l0 d0
    refine (hB.d2 0 le_rfl zero_le_one).unique ?_
    rw [show (fun x : ℝ => S18.aB (c x) 1) = fun x : ℝ => -(c x 1 * iv c x) from funext fun x => by rw [aB1, iv, div_eq_mul_inv]]
    refine ((d1.mul di).neg).congr_deriv ?_
    rw [b2]
    ring
  have j20 : |B2 0| ≤ z2 := by
    rw [e2, b2, ei, abs_neg]
    refine le_trans (le_of_eq (congrArg _ ?_)) hz
    ring
  have j2 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |B2 s| ≤ z2 + e3 := fun s a b => grow (mvt hB.d3 j3 s a b) j20
  have eb : S18.aB (c 0) 1 = b1 := by
    rw [aB1, ← hb1, ← ei, iv, div_eq_mul_inv]
  have j1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |S18.aB (c s) 1 - b1| ≤ z2 + e3 := fun s a b => by
    rw [← eb]
    exact mvt hB.d2 j2 s a b
  obtain ⟨G, G1, G2, G3, G4, cG, eG⟩ := extendStmt 0 1 _ _ _ _ _ zero_le_one hc'
  obtain ⟨A, A1, A2, A3, A4, cA, eA⟩ := extendStmt 0 1 _ _ _ _ _ zero_le_one hB
  refine ⟨G, G1, G2, G3, G4, A, A1, A2, A3, A4, cG, cA, fun s a b => ?_⟩
  obtain ⟨g0, g1, g2, g3, -⟩ := eG s a b
  obtain ⟨a0, a1, a2, a3, -⟩ := eA s a b
  rw [g0, g1, g2, g3, a0, a1, a2, a3, hf s a b]
  exact ⟨rfl, rfl, hlt s a b, k0 s a b, k1 s a b, k2 s a b, h3 s a b, j1 s a b, j2 s a b, j3 s a b⟩
def chA (a₀ p β s : ℝ) : ℕ → ℝ
  | 0 => (Real.cos (β * s) + S18.kD (a₀ + p * s) 0 * Real.sin (β * s)) / 2
  | 1 => (-(β * Real.sin (β * s)) + p * S18.kD (a₀ + p * s) 1 * Real.sin (β * s) + β * S18.kD (a₀ + p * s) 0 * Real.cos (β * s)) / 2
  | 2 => (-(β ^ 2 * Real.cos (β * s)) + p ^ 2 * S18.kD (a₀ + p * s) 2 * Real.sin (β * s) + 2 * p * β * S18.kD (a₀ + p * s) 1 * Real.cos (β * s) -
      β ^ 2 * S18.kD (a₀ + p * s) 0 * Real.sin (β * s)) / 2
  | 3 => (β ^ 3 * Real.sin (β * s) + p ^ 3 * S18.kD (a₀ + p * s) 3 * Real.sin (β * s) + 3 * p ^ 2 * β * S18.kD (a₀ + p * s) 2 * Real.cos (β * s) -
      3 * p * β ^ 2 * S18.kD (a₀ + p * s) 1 * Real.sin (β * s) - β ^ 3 * S18.kD (a₀ + p * s) 0 * Real.cos (β * s)) / 2
  | 4 => (β ^ 4 * Real.cos (β * s) + p ^ 4 * S18.kD (a₀ + p * s) 4 * Real.sin (β * s) + 4 * p ^ 3 * β * S18.kD (a₀ + p * s) 3 * Real.cos (β * s) -
      6 * p ^ 2 * β ^ 2 * S18.kD (a₀ + p * s) 2 * Real.sin (β * s) - 4 * p * β ^ 3 * S18.kD (a₀ + p * s) 1 * Real.cos (β * s) +
      β ^ 4 * S18.kD (a₀ + p * s) 0 * Real.sin (β * s)) / 2
  | _ => 0
theorem lin_d (a₀ p s : ℝ) : HasDerivAt (fun x : ℝ => a₀ + p * x) p s := (((hasDerivAt_id' s).const_mul p).const_add a₀).congr_deriv (mul_one p)
theorem mul_d (p s : ℝ) : HasDerivAt (fun x : ℝ => p * x) p s := ((hasDerivAt_id' s).const_mul p).congr_deriv (mul_one p)
theorem sinl_d (β s : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (β * x)) (Real.cos (β * s) * β) s := (mul_d β s).sin
theorem cosl_d (β s : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (β * x)) (-Real.sin (β * s) * β) s := (mul_d β s).cos
theorem along {F : ℝ → ℝ} {F' a₀ p s : ℝ} (h : HasDerivAt F F' (a₀ + p * s)) : HasDerivAt (fun x : ℝ => F (a₀ + p * x)) (F' * p) s := h.comp s (lin_d a₀ p s)
theorem isCh_A {a₀ p β : ℝ} (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sin (a₀ + p * s) ≠ 0) : S18.IsCh 0 1 (chA a₀ p β) := by
  refine ⟨fun s a b => ?_, fun s a b => ?_, fun s a b => ?_, fun s a b => ?_⟩
  all_goals
    have hs := h s a b
    have k0 := along (Chains.k0 hs)
    have k1 := along (Chains.k1 hs)
    have k2 := along (Chains.k2 hs)
    have k3 := along (Chains.k3 hs)
    have S := sinl_d β s
    have C := cosl_d β s
    simp only [chA]
  · refine ((C.add (k0.mul S)).div_const 2).congr_deriv ?_
    ring
  · refine ((((S.const_mul β).neg.add ((k1.const_mul p).mul S)).add ((k0.const_mul β).mul C)).div_const 2).congr_deriv ?_
    ring
  · refine (((((C.const_mul (β ^ 2)).neg.add ((k2.const_mul (p ^ 2)).mul S)).add ((k1.const_mul (2 * p * β)).mul C)).sub ((k0.const_mul (β ^ 2)).mul S)).div_const
      2).congr_deriv ?_
    ring
  · refine (((((((S.const_mul (β ^ 3)).add ((k3.const_mul (p ^ 3)).mul S)).add ((k2.const_mul (3 * p ^ 2 * β)).mul C)).sub ((k1.const_mul (3 * p * β ^ 2)).mul S)).sub
      ((k0.const_mul (β ^ 3)).mul C))).div_const 2).congr_deriv ?_
    ring
theorem sin_le_b {β b s : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ b) (s0 : 0 ≤ s) (s1 : s ≤ 1) : |Real.sin (β * s)| ≤ b := by
  have h2 : 0 ≤ β * s := mul_nonneg h0 s0
  have h3 : β * s ≤ β := mul_le_of_le_one_right h0 s1
  have h4 := Real.sin_le h2
  have h6 : -(β * s) ≤ Real.sin (β * s) := by
    rcases le_or_gt (β * s) 1 with h | h
    · have h7 := Real.sin_nonneg_of_nonneg_of_le_pi h2 (by linarith only [h, Real.pi_gt_three])
      linarith only [h2, h7]
    · linarith only [h, Real.neg_one_le_sin (β * s)]
  exact abs_le.2 ⟨by linarith only [h6, h3, h1], by linarith only [h4, h3, h1]⟩
theorem kD_le {a k K0 K1 K2 K3 : ℝ} (h0 : 0 ≤ S18.kt a) (h : S18.kt a ≤ k) (e0 : k ≤ K0) (e1 : 1 + k ^ 2 ≤ K1) (e2 : 2 * k * (1 + k ^ 2) ≤ K2)
    (e3 : 2 * (1 + k ^ 2) * (1 + 3 * k ^ 2) ≤ K3) :
    |S18.kD a 0| ≤ K0 ∧ |S18.kD a 1| ≤ K1 ∧ |S18.kD a 2| ≤ K2 ∧ |S18.kD a 3| ≤ K3 := by
  have hq : S18.kt a ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ h0 h 2
  have k0 : 0 ≤ k := h0.trans h
  have q0 : 0 ≤ S18.kt a ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |S18.kt a| ≤ K0
    rw [abs_of_nonneg h0]
    exact h.trans e0
  · show |-(1 + S18.kt a ^ 2)| ≤ K1
    rw [abs_neg, abs_of_nonneg (by linarith only [q0])]
    linarith only [hq, e1]
  · show |2 * S18.kt a * (1 + S18.kt a ^ 2)| ≤ K2
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul (by linarith only [h]) (by linarith only [hq]) (by positivity) (by positivity)).trans e2
  · show |-(2 * (1 + S18.kt a ^ 2) * (1 + 3 * S18.kt a ^ 2))| ≤ K3
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (by linarith only [hq]) (by linarith only [hq]) (by positivity) (by positivity)).trans e3
theorem chA3_le {a₀ p β s P b K0 K1 K2 K3 : ℝ} (hp : |p| ≤ P) (h0 : 0 ≤ β) (h1 : β ≤ b) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hk : |S18.kD (a₀ + p * s) 0| ≤ K0 ∧ |S18.kD (a₀ + p * s) 1| ≤ K1 ∧ |S18.kD (a₀ + p * s) 2| ≤ K2 ∧ |S18.kD (a₀ + p * s) 3| ≤ K3) :
    |chA a₀ p β s 3| ≤ (3 * K2 * P ^ 2 * b + K0 * b ^ 3 + (b ^ 3 + K3 * P ^ 3 + 3 * K1 * P * b ^ 2) * b) / 2 := by
  obtain ⟨k0, k1, k2, k3⟩ := hk
  have hb : |β| ≤ b := by rwa [abs_of_nonneg h0]
  have hS := sin_le_b h0 h1 s0 s1
  have hC := Real.abs_cos_le_one (β * s)
  have t1 := abs_le.1 (mb (pb hb 3) hS)
  have t2 := abs_le.1 (mb (mb (pb hp 3) k3) hS)
  have t3 := abs_le.1 (mb (mb (mb (pb hp 2) hb) k2) hC)
  have t4 := abs_le.1 (mb (mb (mb hp (pb hb 2)) k1) hS)
  have t5 := abs_le.1 (mb (mb (pb hb 3) k0) hC)
  simp only [chA]
  exact abs_le.2 ⟨by linarith only [t1.1, t2.1, t3.1, t4.2, t5.2], by linarith only [t1.2, t2.2, t3.2, t4.1, t5.1]⟩
def gD (a : ℝ) : ℕ → ℝ
  | 0 => S18.rD a 0 - Real.sin a
  | 1 => S18.rD a 1 - Real.cos a
  | 2 => S18.rD a 2 + Real.sin a
  | 3 => S18.rD a 3 + Real.cos a
  | 4 => S18.rD a 4 - Real.sin a
  | _ => 0
theorem gD_d {a : ℝ} (h : 0 < Real.sin a) : HasDerivAt (fun x : ℝ => gD x 0) (gD a 1) a ∧ HasDerivAt (fun x : ℝ => gD x 1) (gD a 2) a ∧
    HasDerivAt (fun x : ℝ => gD x 2) (gD a 3) a ∧ HasDerivAt (fun x : ℝ => gD x 3) (gD a 4) a := by
  have hr : S18.IsCh a a S18.rD := (levelChains.1 a a fun x h0 h1 => by rwa [le_antisymm h1 h0]).1
  have r1 : HasDerivAt (fun x : ℝ => S18.rD x 0) (S18.rD a 1) a := hr.d1 a le_rfl le_rfl
  have r2 : HasDerivAt (fun x : ℝ => S18.rD x 1) (S18.rD a 2) a := hr.d2 a le_rfl le_rfl
  have r3 : HasDerivAt (fun x : ℝ => S18.rD x 2) (S18.rD a 3) a := hr.d3 a le_rfl le_rfl
  have r4 : HasDerivAt (fun x : ℝ => S18.rD x 3) (S18.rD a 4) a := hr.d4 a le_rfl le_rfl
  have S := Real.hasDerivAt_sin a
  have C := Real.hasDerivAt_cos a
  simp only [gD]
  exact ⟨r1.sub S, (r2.sub C).congr_deriv (by ring), r3.add S, (r4.add C).congr_deriv (by ring)⟩
def chB (a₀ p σ s : ℝ) : ℕ → ℝ
  | 0 => Real.cos (a₀ + p * s) * Real.cos (σ * s) + gD (a₀ + p * s) 0 * Real.sin (σ * s)
  | 1 => -(p * Real.sin (a₀ + p * s) * Real.cos (σ * s)) - σ * Real.cos (a₀ + p * s) * Real.sin (σ * s) + p * gD (a₀ + p * s) 1 * Real.sin (σ * s) +
      σ * gD (a₀ + p * s) 0 * Real.cos (σ * s)
  | 2 => -(p ^ 2 * Real.cos (a₀ + p * s) * Real.cos (σ * s)) + 2 * p * σ * Real.sin (a₀ + p * s) * Real.sin (σ * s) -
      σ ^ 2 * Real.cos (a₀ + p * s) * Real.cos (σ * s) + p ^ 2 * gD (a₀ + p * s) 2 * Real.sin (σ * s) + 2 * p * σ * gD (a₀ + p * s) 1 * Real.cos (σ * s) -
      σ ^ 2 * gD (a₀ + p * s) 0 * Real.sin (σ * s)
  | 3 => p ^ 3 * Real.sin (a₀ + p * s) * Real.cos (σ * s) + 3 * p ^ 2 * σ * Real.cos (a₀ + p * s) * Real.sin (σ * s) +
      3 * p * σ ^ 2 * Real.sin (a₀ + p * s) * Real.cos (σ * s) + σ ^ 3 * Real.cos (a₀ + p * s) * Real.sin (σ * s) +
      p ^ 3 * gD (a₀ + p * s) 3 * Real.sin (σ * s) + 3 * p ^ 2 * σ * gD (a₀ + p * s) 2 * Real.cos (σ * s) -
      3 * p * σ ^ 2 * gD (a₀ + p * s) 1 * Real.sin (σ * s) - σ ^ 3 * gD (a₀ + p * s) 0 * Real.cos (σ * s)
  | 4 => p ^ 4 * Real.cos (a₀ + p * s) * Real.cos (σ * s) - 4 * p ^ 3 * σ * Real.sin (a₀ + p * s) * Real.sin (σ * s) +
      6 * p ^ 2 * σ ^ 2 * Real.cos (a₀ + p * s) * Real.cos (σ * s) - 4 * p * σ ^ 3 * Real.sin (a₀ + p * s) * Real.sin (σ * s) +
      σ ^ 4 * Real.cos (a₀ + p * s) * Real.cos (σ * s) + p ^ 4 * gD (a₀ + p * s) 4 * Real.sin (σ * s) + 4 * p ^ 3 * σ * gD (a₀ + p * s) 3 * Real.cos (σ * s) -
      6 * p ^ 2 * σ ^ 2 * gD (a₀ + p * s) 2 * Real.sin (σ * s) - 4 * p * σ ^ 3 * gD (a₀ + p * s) 1 * Real.cos (σ * s) +
      σ ^ 4 * gD (a₀ + p * s) 0 * Real.sin (σ * s)
  | _ => 0
theorem isCh_B {a₀ p σ : ℝ} (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < Real.sin (a₀ + p * s)) : S18.IsCh 0 1 (chB a₀ p σ) := by
  refine ⟨fun s a b => ?_, fun s a b => ?_, fun s a b => ?_, fun s a b => ?_⟩
  all_goals
    obtain ⟨r0, r1, r2, r3⟩ := gD_d (h s a b)
    have g0 := along r0
    have g1 := along r1
    have g2 := along r2
    have g3 := along r3
    have x := along (Real.hasDerivAt_sin (a₀ + p * s))
    have y := along (Real.hasDerivAt_cos (a₀ + p * s))
    have S := sinl_d σ s
    have C := cosl_d σ s
    simp only [chB]
  · refine ((y.mul C).add (g0.mul S)).congr_deriv ?_
    ring
  · refine (((((x.const_mul p).mul C).neg.sub ((y.const_mul σ).mul S)).add ((g1.const_mul p).mul S)).add ((g0.const_mul σ).mul C)).congr_deriv ?_
    ring
  · refine (((((((y.const_mul (p ^ 2)).mul C).neg.add ((x.const_mul (2 * p * σ)).mul S)).sub ((y.const_mul (σ ^ 2)).mul C)).add ((g2.const_mul (p ^ 2)).mul S)).add
      ((g1.const_mul (2 * p * σ)).mul C)).sub ((g0.const_mul (σ ^ 2)).mul S)).congr_deriv ?_
    ring
  · refine (((((((((x.const_mul (p ^ 3)).mul C).add ((y.const_mul (3 * p ^ 2 * σ)).mul S)).add ((x.const_mul (3 * p * σ ^ 2)).mul C)).add
      ((y.const_mul (σ ^ 3)).mul S)).add ((g3.const_mul (p ^ 3)).mul S)).add ((g2.const_mul (3 * p ^ 2 * σ)).mul C)).sub ((g1.const_mul (3 * p * σ ^ 2)).mul S)).sub
      ((g0.const_mul (σ ^ 3)).mul C)).congr_deriv ?_
    ring
theorem chB3_le {a₀ p σ s P t X Y G0 G1 G2 G3 : ℝ} (hp : |p| ≤ P) (h0 : 0 ≤ σ) (h1 : σ ≤ t) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hX : |Real.sin (a₀ + p * s)| ≤ X) (hY : |Real.cos (a₀ + p * s)| ≤ Y)
    (hg : |gD (a₀ + p * s) 0| ≤ G0 ∧ |gD (a₀ + p * s) 1| ≤ G1 ∧ |gD (a₀ + p * s) 2| ≤ G2 ∧ |gD (a₀ + p * s) 3| ≤ G3) :
    |chB a₀ p σ s 3| ≤ X * P ^ 3 + 3 * G2 * P ^ 2 * t + 3 * X * P * t ^ 2 + G0 * t ^ 3 +
      (G3 * P ^ 3 * t + 3 * Y * P ^ 2 * t ^ 2 + 3 * G1 * P * t ^ 3 + Y * t ^ 4) := by
  obtain ⟨g0, g1, g2, g3⟩ := hg
  have hb : |σ| ≤ t := by rwa [abs_of_nonneg h0]
  have hS := sin_le_b h0 h1 s0 s1
  have hC := Real.abs_cos_le_one (σ * s)
  have t1 := abs_le.1 (mb (mb (pb hp 3) hX) hC)
  have t2 := abs_le.1 (mb (mb (mb (pb hp 2) hb) hY) hS)
  have t3 := abs_le.1 (mb (mb (mb hp (pb hb 2)) hX) hC)
  have t4 := abs_le.1 (mb (mb (pb hb 3) hY) hS)
  have t5 := abs_le.1 (mb (mb (pb hp 3) g3) hS)
  have t6 := abs_le.1 (mb (mb (mb (pb hp 2) hb) g2) hC)
  have t7 := abs_le.1 (mb (mb (mb hp (pb hb 2)) g1) hS)
  have t8 := abs_le.1 (mb (mb (pb hb 3) g0) hC)
  simp only [chB]
  exact abs_le.2 ⟨by linarith only [t1.1, t2.1, t3.1, t4.1, t5.1, t6.1, t7.2, t8.2], by linarith only [t1.2, t2.2, t3.2, t4.2, t5.2, t6.2, t7.1, t8.1]⟩
end Half_
end
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.S04.Asm
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04
noncomputable section
theorem panStmt_holds : PanStmt :=
  panStmt S18.cellLe_holds S18.sideFour_holds posStmt S18.rule_zero S18.rule_one S18.rule_two
structure PanE where
  p : Pan
  n1 : ℕ
  n3 : ℕ
  m' : ℕ
def PanE.toRec (e : PanE) : Rec := e.p.toRec e.m'
def errsB (cn : KConst) (l : List PanE) : Bool :=
  @List.rec PanE (fun _ => Bool) true (fun e _ ih => andB (panErrB cn e.p e.n1 e.n3 e.m') ih) l
theorem errsB_ok {cn : KConst} {l : List PanE} (h : errsB cn l = true) : ∀ e ∈ l, panErrB cn e.p e.n1 e.n3 e.m' = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' : andB (panErrB cn a.p a.n1 a.n3 a.m') (errsB cn l) = true := h
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact ih h2 e he
structure GridOK (ws : List WaveCoef) (s : List ℤ) (N : ℕ) (C : StepConst) (cn : KConst) : Prop where
  len : s.length + 3 ≤ N
  pos : ∀ i ≤ 3, 0 < kb s i
  deg : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3
  norm : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖
  four : FourBounds (ws.map (chg s)) C
  is : cn.Is C
theorem GridOK.claims {ws : List WaveCoef} {s : List ℤ} {N : ℕ} {C : StepConst} {cn : KConst} (g : GridOK ws s N C cn) {l : List PanE}
    (hH : ∀ e ∈ l, e.p.Holds (ws.map (chg s)) N) (hE : errsB cn l = true) : ∀ r ∈ l.map PanE.toRec, r.Claim (tablePhi ws) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  exact panStmt_holds ws C s N 3 g.len g.pos g.deg g.norm g.four e.p e.m' (hH e he) (panErrB_ok g.is (errsB_ok hE e he))
theorem sortedCert_of_panels {ws : List WaveCoef} {C C₁ C₂ : StepConst} {K : LConst} {cn₁ cn₂ : KConst} {s₁ s₂ : List ℤ} {N₁ N₂ : ℕ} (hK : K.Is C) (hC : StepBounds ws C)
    (hG : Good C) (hs : ClaimSymm (tablePhi ws)) (g₁ : GridOK ws s₁ N₁ C₁ cn₁) (g₂ : GridOK ws s₂ N₂ C₂ cn₂) {l₁ l₂ sw₁ sw₂ : List PanE}
    (h₁ : ∀ e ∈ l₁, e.p.Holds (ws.map (chg s₁)) N₁) (h₂ : ∀ e ∈ l₂, e.p.Holds (ws.map (chg s₂)) N₂)
    (hw₁ : ∀ e ∈ sw₁, e.p.Holds (ws.map (chg s₁)) N₁) (hw₂ : ∀ e ∈ sw₂, e.p.Holds (ws.map (chg s₂)) N₂)
    (e₁ : errsB cn₁ l₁ = true) (e₂ : errsB cn₂ l₂ = true) (f₁ : errsB cn₁ sw₁ = true) (f₂ : errsB cn₂ sw₂ = true) {w : ℕ} {T : LvT} {R : List Rec}
    (hR : R = l₁.map PanE.toRec ++ (l₂.map PanE.toRec ++ ((sw₁.map PanE.toRec ++ sw₂.map PanE.toRec).map Rec.swap))) (ht : tipRB K w R = true)
    (h : covB K w R T 0 1048576 0 1572864 0 1572864 = true) : SortedCert (tablePhi ws) := by
  refine sortedCert_of_records hK hC hG (fun w hw => ⟨(g₁.deg w hw).1.trans (by norm_num), (g₁.deg w hw).2.trans (by norm_num)⟩) hs (R := R) ?_ ht h
  intro r hr
  rw [hR] at hr
  rcases List.mem_append.1 hr with hr | hr
  · exact g₁.claims h₁ e₁ r hr
  · rcases List.mem_append.1 hr with hr | hr
    · exact g₂.claims h₂ e₂ r hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      refine Rec.claim_swap hs ?_
      rcases List.mem_append.1 hq with hq | hq
      · exact g₁.claims hw₁ f₁ q hq
      · exact g₂.claims hw₂ f₂ q hq
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Box.VertLine
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory Set
namespace E99Hoop.Box.Ve
noncomputable section
def jump (U : Set ℝ) (h : ℝ) : Set ℝ := {x | (x ∈ Ioo (0 : ℝ) 1 ∧ x + h ∈ Ioo (0 : ℝ) 1) ∧ ¬(x ∈ U ↔ x + h ∈ U)}
theorem measurableSet_jump {U : Set ℝ} (hU : MeasurableSet U) (h : ℝ) : MeasurableSet (jump U h) := by
  have ha : Measurable fun x : ℝ => x + h := measurable_id.add_const h
  have h1 : MeasurableSet {x : ℝ | x + h ∈ U} := ha hU
  have h2 : MeasurableSet {x : ℝ | x + h ∈ Ioo (0 : ℝ) 1} := ha measurableSet_Ioo
  have h3 : MeasurableSet {x : ℝ | x ∈ U ↔ x + h ∈ U} := MeasurableSet.iff hU h1
  exact (measurableSet_Ioo.inter h2).inter h3.compl
theorem abs_sub_le_jump {U : Set ℝ} (hU : MeasurableSet U) {p q h : ℝ} (hp : 0 < p) (hq : 0 < q) (hh : 0 < h) (hp1 : p + h < 1) (hq1 : q + h < 1) :
    |(∫ x in p..p + h, U.indicator (fun _ => (1 : ℝ)) x) - ∫ x in q..q + h, U.indicator (fun _ => (1 : ℝ)) x| ≤ volume.real (jump U h) := by
  set f : ℝ → ℝ := U.indicator (fun _ => (1 : ℝ)) with hf
  have hfl : LocallyIntegrable f volume := (locallyIntegrable_const (1 : ℝ)).indicator hU
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b =>
    intervalIntegrable_iff.2 ((LocallyIntegrable.integrableOn_isCompact hfl isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hi' : ∀ a b, IntervalIntegrable (fun x => f (x + h)) volume a b := fun a b => by
    have h1 := (hi (a + h) (b + h)).comp_add_right h
    simpa using h1
  have hJ := measurableSet_jump hU h
  have hJf : volume (jump U h) ≠ ⊤ := ((measure_mono (fun _ hx => hx.1.1 : jump U h ⊆ Ioo (0 : ℝ) 1)).trans_lt (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 1))).ne
  rw [intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _), ← intervalIntegral.integral_comp_add_right,
    ← intervalIntegral.integral_sub (hi _ _) (hi' _ _), ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have h3 : volume.real (jump U h) = ∫ x, (jump U h).indicator (fun _ => (1 : ℝ)) x := by
    rw [integral_indicator hJ, setIntegral_const, smul_eq_mul, mul_one]
  rw [h3, ← integral_indicator measurableSet_uIoc]
  have hg : Integrable ((jump U h).indicator fun _ => (1 : ℝ)) volume := (integrable_indicator_iff hJ).2 (integrableOn_const hJf)
  refine integral_mono_of_nonneg (ae_of_all _ fun x => indicator_nonneg (fun _ _ => norm_nonneg _) x) hg (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ uIoc p q
  · rw [indicator_of_mem hx]
    have hx2 := mem_uIoc.1 hx
    have hx3 : x ∈ Ioo (0 : ℝ) 1 ∧ x + h ∈ Ioo (0 : ℝ) 1 := by
      simp only [mem_Ioo]
      rcases hx2 with h4 | h4 <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h4.1, h4.2]
    by_cases h5 : x ∈ U ↔ x + h ∈ U
    · have h6 : f x - f (x + h) = 0 := by
        by_cases h7 : x ∈ U
        · rw [hf, indicator_of_mem h7, indicator_of_mem (h5.1 h7), sub_self]
        · rw [hf, indicator_of_notMem h7, indicator_of_notMem (fun h8 => h7 (h5.2 h8)), sub_self]
      rw [h6, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) x
    · rw [indicator_of_mem (show x ∈ jump U h from ⟨hx3, h5⟩)]
      have a1 : 0 ≤ f x := indicator_nonneg (fun _ _ => zero_le_one) x
      have a2 : 0 ≤ f (x + h) := indicator_nonneg (fun _ _ => zero_le_one) _
      have a3 : f x ≤ 1 := indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) x
      have a4 : f (x + h) ≤ 1 := indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) _
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  · rw [indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => zero_le_one) x
theorem one_le_liminf {U : Set ℝ} (hU : MeasurableSet U) (hUs : U ⊆ Ioo 0 1) (h0 : volume U ≠ 0) (h1 : volume (Ioo (0 : ℝ) 1 \ U) ≠ 0) :
    1 ≤ liminf (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1) * volume (jump U (1 / ((n : ℝ) + 1)))) atTop := by
  set f : ℝ → ℝ := U.indicator (fun _ => (1 : ℝ)) with hf
  have hfl : LocallyIntegrable f volume := (locallyIntegrable_const (1 : ℝ)).indicator hU
  have hD := LocallyIntegrable.ae_hasDerivAt_integral hfl
  obtain ⟨p, hpU, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h0 (ae_restrict_of_ae hD)
  obtain ⟨q, hqU, hq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h1 (ae_restrict_of_ae hD)
  have hp0 := hUs hpU
  have hq0 := hqU.1
  have hh0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun n => mem_Ioi.2 (by positivity)⟩
  have key : ∀ x, (∀ c, HasDerivAt (fun x => ∫ t in c..x, f t) (f x) x) →
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∫ t in x..x + 1 / ((n : ℝ) + 1), f t) atTop (𝓝 (f x)) := by
    intro x hx
    refine ((hx x).tendsto_slope_zero_right.comp hh).congr fun n => ?_
    simp [Function.comp_apply]
  have hfp : f p = 1 := indicator_of_mem hpU _
  have hfq : f q = 0 := indicator_of_notMem hqU.2 _
  have hlim := ((key p hp).sub (key q hq)).abs
  rw [hfp, hfq, sub_zero, abs_one] at hlim
  have hlim2 := (ENNReal.continuous_ofReal.tendsto _).comp hlim
  rw [ENNReal.ofReal_one] at hlim2
  rw [← hlim2.liminf_eq]
  refine liminf_le_liminf ?_
  have e1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < 1 - p := hh0.eventually_lt_const (by linarith [hp0.2])
  have e2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < 1 - q := hh0.eventually_lt_const (by linarith [hq0.2])
  filter_upwards [e1, e2] with n h3 h4
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h5 := abs_sub_le_jump hU hp0.1 hq0.1 (h := 1 / ((n : ℝ) + 1)) (by positivity) (by linarith) (by linarith)
  have hJf : volume (jump U (1 / ((n : ℝ) + 1))) ≠ ⊤ := ((measure_mono (fun _ hx => hx.1.1 : jump U (1 / ((n : ℝ) + 1)) ⊆ Ioo (0 : ℝ) 1)).trans_lt (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 1))).ne
  rw [← ENNReal.ofReal_toReal hJf, ← ENNReal.ofReal_mul hn.le]
  refine ENNReal.ofReal_le_ofReal ?_
  beta_reduce
  rw [← mul_sub, abs_mul, abs_of_pos hn]
  exact mul_le_mul_of_nonneg_left h5 hn.le
end
end E99Hoop.Box.Ve
end

section -- E99Hoop.Interfaces.PairStructure
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop
noncomputable section
def ClassesIso : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ L : HoopLimit A, ∃ C : ℝ, 0 ≤ C ∧ Dens.Iso (Metric.ball (0 : R2d) 1) L.μ L.E C
def PairPrice (b : ℝ) : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ L : HoopLimit A, Priced b (L.μ.restrict (Metric.ball 0 1)) L.E
theorem HoopLimit.isPartition {A : ℕ → Finset R2d} (L : HoopLimit A) : Dens.IsPartition (Metric.ball (0 : R2d) 1) L.E :=
  ⟨L.meas, L.disj, L.sub, L.cover⟩
theorem traceCover_of (h : ClassesIso) : TraceCover := by
  intro A hA L
  obtain ⟨C, hC, hiso⟩ := h A hA L
  exact Dens.ae_exists_trace L.isPartition hC hiso
theorem oneClassOfNoMass_of (h : ClassesIso) : OneClassOfNoMass := by
  intro A hA L h0
  obtain ⟨C, hC, hiso⟩ := h A hA L
  obtain ⟨i, hi⟩ := Dens.one_class_trace L.isPartition hiso ((measureReal_eq_zero_iff).1 h0)
  exact ⟨i, Eventually.of_forall hi⟩
theorem fluxBound_of {b : ℝ} (hb : 0 < b) (h : ClassesIso) (hp : PairPrice b) : FluxBound b := by
  intro A hA L ψ Λ κ h1 h2
  obtain ⟨C, hC, hiso⟩ := h A hA L
  exact (trace_and_flux hC hb L.isPartition hiso (hp A hA L)).2 ψ Λ κ h1 h2
end
end E99Hoop
end

section -- Erdos99Lean.FaceExcess
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def diamClassOf (A : Finset R2d) (p : {x // x ∈ A}) : E99.StrictStress.DiamClass A := Quot.mk _ p
def contactCompOf (A : Finset R2d) (p : {x // x ∈ A}) : E99.StrictStress.ContactComponent A := Quot.mk _ p
noncomputable def corePts (A : Finset R2d) : Finset {x // x ∈ A} :=
  A.attach.filter (fun p => p.1 ∈ core A)
noncomputable def numNc (A : Finset R2d) : ℕ := ((core A).filter (fun p => p ∉ diamPoints A)).card
noncomputable def mD (A : Finset R2d) : ℕ := ((core A).filter (fun p => p ∈ diamPoints A)).card
noncomputable def hPrime (A : Finset R2d) : ℕ :=
  (((corePts A).filter (fun p => p.1 ∈ diamPoints A)).image (diamClassOf A)).card
noncomputable def kappaC (A : Finset R2d) : ℕ := ((corePts A).image (contactCompOf A)).card
noncomputable def compsIn (A : Finset R2d) (K : Finset R2d) :
    Finset (E99.StrictStress.ContactComponent A) :=
  ((corePts A).filter (fun p => p.1 ∈ K)).image (contactCompOf A)
noncomputable def allUnitFaces (S : Finset R2d) : Finset (Set ℂ) :=
  if h : (unitFaces S).Finite then h.toFinset else ∅
noncomputable def totalFaceExcess (S : Finset R2d) : ℤ :=
  ∑ f ∈ allUnitFaces S, ((unitSideLen S f : ℤ) - 4)
theorem mem_corePts {A : Finset R2d} (p : {x // x ∈ A}) : p ∈ corePts A ↔ p.1 ∈ core A := by
  unfold corePts
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_attach _ _, h⟩⟩
theorem mem_allUnitFaces (S : Finset R2d) (hS : Erdos99.IsSeparated S) (f : Set ℂ) :
    f ∈ allUnitFaces S ↔ f ∈ unitFaces S := by
  unfold allUnitFaces
  rw [dif_pos (unitFaces_finite S hS), Set.Finite.mem_toFinset]
theorem totalFaceExcess_eq (S : Finset R2d) (hS : Erdos99.IsSeparated S) :
    totalFaceExcess S = ((ellOut S : ℤ) - 4) + excessB S := by
  have hsplit : ∑ f ∈ (allUnitFaces S).filter (fun f => Bornology.IsBounded f),
        ((unitSideLen S f : ℤ) - 4) +
      ∑ f ∈ (allUnitFaces S).filter (fun f => ¬ Bornology.IsBounded f), ((unitSideLen S f : ℤ) - 4) =
      ∑ f ∈ allUnitFaces S, ((unitSideLen S f : ℤ) - 4) :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hb : (allUnitFaces S).filter (fun f => Bornology.IsBounded f) = boundedFaces S := by
    ext f
    rw [Finset.mem_filter, mem_allUnitFaces S hS, mem_boundedFaces S hS]
  have hnb : (allUnitFaces S).filter (fun f => ¬ Bornology.IsBounded f) = {outerFace S} := by
    ext f
    rw [Finset.mem_filter, mem_allUnitFaces S hS, Finset.mem_singleton]
    constructor
    · rintro ⟨hf, hfb⟩
      exact eq_outerFace S hS hf hfb
    · rintro rfl
      exact outerFace_spec S hS
  rw [hb, hnb, Finset.sum_singleton] at hsplit
  unfold totalFaceExcess excessB ellOut
  linarith
noncomputable def symEdgeFun : Sym2 R2d → (R2d → R2d) →ₗ[ℝ] ℝ :=
  Sym2.lift ⟨fun p q => E99.StrictStress.edgeFun p q,
    fun p q => LinearMap.ext (fun v => (E99.StrictStress.edgeFun_swap p q v).symm)⟩
theorem symEdgeFun_mk (p q : R2d) : symEdgeFun s(p, q) = E99.StrictStress.edgeFun p q :=
  Sym2.lift_mk _ p q
theorem IsNormalForm.two_mul_card_diamClass_le {A : Finset R2d} (hA : IsNormalForm A) :
    2 * Nat.card (E99.StrictStress.DiamClass A) ≤
      (unitEdges A).card + 2 * Nat.card (E99.StrictStress.ContactComponent A) := by
  obtain ⟨L, hL, -⟩ := E99.StrictStress.exists_extension (M := R2d) A (diamClassOf A)
  have hLD : ∀ (w : E99.StrictStress.DiamClass A → R2d), ∀ p ∈ A, ∀ q ∈ A,
      dist p q = Metric.diam (A : Set R2d) → L w p = L w q := by
    intro w p hp q hq h
    rw [hL w p hp, hL w q hq]
    exact congrArg w (Quot.sound h)
  have hg : ∀ w : E99.StrictStress.DiamClass A → R2d,
      (∀ e ∈ unitEdges A,
        ((symEdgeFun e).comp L) w = 0) →
      LinearMap.funLeft ℝ R2d
        (fun κ : E99.StrictStress.ContactComponent A =>
          (Quot.mk _ (Quot.out κ) : E99.StrictStress.DiamClass A)) w = 0 →
      w = 0 := by
    intro w hw hσ
    have hu : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → L w p = L w q := by
      refine hA (L w) (fun p hp q hq hpq => ?_) (hLD w)
      have h0 := hw s(p, q) ((mk_mem_unitEdges A p q).2 ⟨hp, hq, hpq⟩)
      rw [symEdgeFun_mk, LinearMap.comp_apply, E99.StrictStress.edgeFun_apply] at h0
      exact le_of_eq h0.symm
    have hK : ∀ a b : {x // x ∈ A},
        (dist (a : R2d) b = 1 ∨ dist (a : R2d) b = Metric.diam (A : Set R2d)) →
        w (diamClassOf A a) = w (diamClassOf A b) := by
      intro a b h
      rcases h with h | h
      · have h1 := hu a.1 a.2 b.1 b.2 h
        rw [hL w a.1 a.2, hL w b.1 b.2] at h1
        exact h1
      · exact congrArg w (Quot.sound h)
    obtain ⟨f, hf⟩ : ∃ f : E99.StrictStress.ContactComponent A → R2d,
        ∀ a : {x // x ∈ A}, f (contactCompOf A a) = w (diamClassOf A a) :=
      ⟨Quot.lift (fun a => w (diamClassOf A a)) hK, fun _ => rfl⟩
    funext c
    obtain ⟨p, rfl⟩ := Quot.exists_rep c
    have h1 : f (contactCompOf A (Quot.out (contactCompOf A p))) = f (contactCompOf A p) :=
      congrArg f (Quot.out_eq _)
    rw [hf, hf] at h1
    have h2 : w (diamClassOf A (Quot.out (contactCompOf A p))) = 0 :=
      congrFun hσ (contactCompOf A p)
    exact h1.symm.trans h2
  have key := E99.StrictStress.finrank_le_of_common_kernel (unitEdges A)
    (fun e => (symEdgeFun e).comp L)
    (LinearMap.funLeft ℝ R2d
      (fun κ : E99.StrictStress.ContactComponent A =>
        (Quot.mk _ (Quot.out κ) : E99.StrictStress.DiamClass A))) hg
  rw [E99.StrictStress.finrank_fun_plane, E99.StrictStress.finrank_fun_plane] at key
  omega
theorem diamClassOf_eq_of_not_mem {A : Finset R2d} {p q : {x // x ∈ A}} (hp : p.1 ∉ diamPoints A)
    (h : diamClassOf A p = diamClassOf A q) : p = q := by
  have key : ∀ a b : {x // x ∈ A},
      Relation.EqvGen (fun x y : {x // x ∈ A} => dist (x : R2d) y = Metric.diam (A : Set R2d)) a b →
      (a.1 ∉ diamPoints A → a = b) ∧ (b.1 ∉ diamPoints A → a = b) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      have hx : x.1 ∈ diamPoints A := (mem_diamPoints A x.1).2 ⟨x.2, y.1, y.2, hxy⟩
      have hy : y.1 ∈ diamPoints A :=
        (mem_diamPoints A y.1).2 ⟨y.2, x.1, x.2, by rw [dist_comm]; exact hxy⟩
      exact ⟨fun hn => absurd hx hn, fun hn => absurd hy hn⟩
    | refl x => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm x y _ ih => exact ⟨fun hn => (ih.2 hn).symm, fun hn => (ih.1 hn).symm⟩
    | trans x y z _ _ ih1 ih2 =>
      refine ⟨fun hn => ?_, fun hn => ?_⟩
      · have hxy := ih1.1 hn
        have hy : y.1 ∉ diamPoints A := by rw [← hxy]; exact hn
        exact hxy.trans (ih2.1 hy)
      · have hyz := ih2.2 hn
        have hy : y.1 ∉ diamPoints A := by rw [hyz]; exact hn
        exact (ih1.2 hy).trans hyz
  unfold diamClassOf at h
  exact (key p q (Quot.eq.1 h)).1 hp
theorem card_corePts_not_diam (A : Finset R2d) :
    ((corePts A).filter (fun p => p.1 ∉ diamPoints A)).card = numNc A := by
  unfold numNc
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    exact ⟨(mem_corePts p).1 hp1, hp2⟩
  · rintro ⟨hxC, hxT⟩
    exact ⟨⟨x, core_subset A hxC⟩, Finset.mem_filter.2 ⟨(mem_corePts _).2 hxC, hxT⟩, rfl⟩
theorem numNc_add_hPrime_le (A : Finset R2d) :
    numNc A + hPrime A ≤ ((corePts A).image (diamClassOf A)).card := by
  have hinj : Set.InjOn (diamClassOf A)
      (((corePts A).filter (fun p => p.1 ∉ diamPoints A) : Finset {x // x ∈ A}) :
        Set {x // x ∈ A}) := by
    intro p hp q _ h
    exact diamClassOf_eq_of_not_mem (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2 h
  have h1 : (((corePts A).filter (fun p => p.1 ∉ diamPoints A)).image (diamClassOf A)).card =
      numNc A := by
    rw [Finset.card_image_of_injOn hinj, card_corePts_not_diam]
  have hdisj : Disjoint (((corePts A).filter (fun p => p.1 ∉ diamPoints A)).image (diamClassOf A))
      (((corePts A).filter (fun p => p.1 ∈ diamPoints A)).image (diamClassOf A)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc1
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hc2
    have hpq := diamClassOf_eq_of_not_mem (Finset.mem_filter.1 hp).2 hqp.symm
    exact (Finset.mem_filter.1 hp).2 (by rw [hpq]; exact (Finset.mem_filter.1 hq).2)
  have hsub : ((corePts A).filter (fun p => p.1 ∉ diamPoints A)).image (diamClassOf A) ∪
      ((corePts A).filter (fun p => p.1 ∈ diamPoints A)).image (diamClassOf A) ⊆
        (corePts A).image (diamClassOf A) :=
    Finset.union_subset (Finset.image_subset_image (Finset.filter_subset _ _))
      (Finset.image_subset_image (Finset.filter_subset _ _))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, h1] at hcard
  unfold hPrime
  exact hcard
theorem IsNormalForm.cor6 {A : Finset R2d} (hA : IsNormalForm A) :
    2 * (numNc A + hPrime A) ≤ (unitEdges A).card + 2 * kappaC A := by
  have hrank := hA.two_mul_card_diamClass_le
  have hM := numNc_add_hPrime_le A
  let _ : Fintype (E99.StrictStress.DiamClass A) := Fintype.ofFinite _
  let _ : Fintype (E99.StrictStress.ContactComponent A) := Fintype.ofFinite _
  have hc : Nat.card (E99.StrictStress.DiamClass A) =
      (Finset.univ \ (corePts A).image (diamClassOf A)).card +
        ((corePts A).image (diamClassOf A)).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)).symm
  have hk : Nat.card (E99.StrictStress.ContactComponent A) =
      (Finset.univ \ (corePts A).image (contactCompOf A)).card +
        ((corePts A).image (contactCompOf A)).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)).symm
  let φ : E99.StrictStress.DiamClass A → E99.StrictStress.ContactComponent A :=
    Quot.lift (contactCompOf A) (fun a b h => Quot.sound (Or.inr h))
  have hsub : Finset.univ \ (corePts A).image (contactCompOf A) ⊆
      (Finset.univ \ (corePts A).image (diamClassOf A)).image φ := by
    intro k hk
    obtain ⟨p, rfl⟩ := Quot.exists_rep k
    rw [Finset.mem_sdiff] at hk
    refine Finset.mem_image.2 ⟨diamClassOf A p,
      Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hMp => ?_⟩, rfl⟩
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hMp
    exact hk.2 (Finset.mem_image.2 ⟨q, hq, congrArg φ hqp⟩)
  have hr := (Finset.card_le_card hsub).trans Finset.card_image_le
  unfold kappaC
  omega
theorem contactCompOf_eq_of_chain {A : Finset R2d} {x y : R2d}
    (h : Relation.ReflTransGen (fun a b => a ∈ core A ∧ b ∈ core A ∧ dist a b = 1) x y) :
    ∀ (hx : x ∈ A) (hy : y ∈ A), contactCompOf A ⟨x, hx⟩ = contactCompOf A ⟨y, hy⟩ := by
  induction h with
  | refl => intro hx hy; rfl
  | @tail b c _ hbc ih =>
    intro hx hy
    have hb : b ∈ A := core_subset A hbc.1
    rw [ih hx hb]
    exact Quot.sound (Or.inl hbc.2.2)
theorem kappaC_le_numUnitComps (A : Finset R2d) : kappaC A ≤ numUnitComps (core A) := by
  rw [← card_unitComps]
  have hsub : (corePts A).image (contactCompOf A) ⊆ (unitComps (core A)).biUnion (compsIn A) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
    have hpC : p.1 ∈ core A := (mem_corePts p).1 hp
    have hK : unitComp (core A) p.1 ∈ unitComps (core A) := by
      unfold unitComps
      exact Finset.mem_image_of_mem (unitComp (core A)) hpC
    refine Finset.mem_biUnion.2 ⟨unitComp (core A) p.1, hK, ?_⟩
    unfold compsIn
    exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, self_mem_unitComp hpC⟩, rfl⟩
  have hle : ∀ K ∈ unitComps (core A), (compsIn A K).card ≤ 1 := by
    intro K hK
    unfold unitComps at hK
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.1 hK
    have hxA : x ∈ A := core_subset A hxC
    have hall : ∀ k ∈ compsIn A (unitComp (core A) x), k = contactCompOf A ⟨x, hxA⟩ := by
      intro k hk
      unfold compsIn at hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
      have hq2 := (Finset.mem_filter.1 hq).2
      obtain ⟨-, hch⟩ := mem_unitComp_iff.1 hq2
      exact (contactCompOf_eq_of_chain hch hxA q.2).symm
    exact Finset.card_le_one.2 (fun a ha b hb => (hall a ha).trans (hall b hb).symm)
  calc kappaC A = ((corePts A).image (contactCompOf A)).card := rfl
    _ ≤ ((unitComps (core A)).biUnion (compsIn A)).card := Finset.card_le_card hsub
    _ ≤ ∑ K ∈ unitComps (core A), (compsIn A K).card := Finset.card_biUnion_le
    _ ≤ ∑ K ∈ unitComps (core A), 1 := Finset.sum_le_sum hle
    _ = (unitComps (core A)).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
theorem IsNormalForm.hPrime_pos {A : Finset R2d} (hA : IsNormalForm A) (hne : (core A).Nonempty) :
    0 < hPrime A := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨t, htT, hch⟩ := hA.exists_chain_to_diamPoint x hx
  have htC : t ∈ core A := by
    rcases Relation.ReflTransGen.cases_tail hch with h | ⟨c, _, hct⟩
    · rw [h]
      exact hx
    · exact hct.2.1
  have htA : t ∈ A := core_subset A htC
  unfold hPrime
  exact Finset.card_pos.2 ⟨diamClassOf A ⟨t, htA⟩, Finset.mem_image.2
    ⟨⟨t, htA⟩, Finset.mem_filter.2 ⟨(mem_corePts _).2 htC, htT⟩, rfl⟩⟩
theorem card_core_eq (A : Finset R2d) : (core A).card = numNc A + mD A := by
  unfold numNc mD
  rw [add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := core A) (fun p => p ∈ diamPoints A)).symm
theorem IsNormalForm.faceExcess_le {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) :
    totalFaceExcess (core A) ≤
      4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) := by
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  rw [totalFaceExcess_eq (core A) hS]
  have heul := core_euler_sides hsep htf
  have h6 : (2 * (numNc A + hPrime A) : ℤ) ≤ (unitEdges A).card + 2 * kappaC A := by
    exact_mod_cast hA.cor6
  have hC : ((core A).card : ℤ) = numNc A + mD A := by
    exact_mod_cast card_core_eq A
  linarith
theorem IsNormalForm.faceExcess_bound_le {A : Finset R2d} (hA : IsNormalForm A) (hne : (core A).Nonempty) :
    4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ≤
      4 * ((mD A : ℤ) - 2) := by
  have h1 := hA.hPrime_pos hne
  have h2 := kappaC_le_numUnitComps A
  have h1' : (1 : ℤ) ≤ hPrime A := by omega
  have h2' : (kappaC A : ℤ) ≤ numUnitComps (core A) := by exact_mod_cast h2
  linarith
theorem IsNormalForm.theorem8a {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hU : 3 ≤ (unitEdges A).card) :
    totalFaceExcess (core A) ≤
        4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ∧
      4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ≤
        4 * ((mD A : ℤ) - 2) := by
  refine ⟨hA.faceExcess_le hsep htf, hA.faceExcess_bound_le ?_⟩
  have hpos : 0 < (unitEdges A).card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
  obtain ⟨p, q, -, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e he
  exact ⟨p, (mem_core A p).2 ⟨hp, q, hq, hpq⟩⟩
theorem IsStandingH.theorem8a {n : ℕ} {A : Finset R2d} (h : IsStandingH n A)
    (hU : 3 ≤ (unitEdges A).card) :
    totalFaceExcess (core A) ≤
        4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ∧
      4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ≤
        4 * ((mD A : ℤ) - 2) :=
  h.2.1.theorem8a h.1.sep h.2.2 hU
theorem IsStandingH.faceExcess_chain {n : ℕ} {A : Finset R2d} (h : IsStandingH n A) :
    totalFaceExcess (core A) ≤
        4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ∧
      4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ≤
        4 * ((mD A : ℤ) - 2) :=
  ⟨h.2.1.faceExcess_le h.1.sep h.2.2, h.2.1.faceExcess_bound_le (core_nonempty A h.1.2.1)⟩
theorem IsMinimalOptimum.theorem8a {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) :
    totalFaceExcess (core A) ≤
        4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ∧
      4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ≤
        4 * ((mD A : ℤ) - 2) :=
  h.isStandingH.faceExcess_chain
theorem IsLexMinimalOptimum.theorem8a {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    totalFaceExcess (core A) ≤
        4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ∧
      4 * ((mD A : ℤ) - hPrime A - 1) - 4 * ((numUnitComps (core A) : ℤ) - kappaC A) ≤
        4 * ((mD A : ℤ) - 2) :=
  h.1.theorem8a
theorem IsNormalForm.ellOut_le {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) :
    (ellOut (core A) : ℤ) ≤ 4 * ((mD A : ℤ) - hPrime A) := by
  have h := hA.faceExcess_le hsep htf
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  rw [totalFaceExcess_eq (core A) hS] at h
  have hB := excessB_nonneg hsep htf (core_subset A)
  have h2 : (kappaC A : ℤ) ≤ numUnitComps (core A) := by exact_mod_cast kappaC_le_numUnitComps A
  linarith
theorem IsLexMinimalOptimum.mD_eq {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    mD A = (diamPoints A).card := by
  unfold mD
  congr 1
  ext p
  rw [Finset.mem_filter]
  exact ⟨fun hp => hp.2, fun hp => ⟨diamPoints_subset_core n A h hp, hp⟩⟩
theorem IsLexMinimalOptimum.totalFaceExcess_le_pi {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    (totalFaceExcess (core A) : ℝ) ≤ 4 * (Real.pi * Metric.diam (A : Set R2d) - 2) := by
  have h1 := h.theorem8a
  have h2 : totalFaceExcess (core A) ≤ 4 * ((mD A : ℤ) - 2) := h1.1.trans h1.2
  rw [h.mD_eq] at h2
  have h3 : (totalFaceExcess (core A) : ℝ) ≤ 4 * (((diamPoints A).card : ℝ) - 2) := by
    exact_mod_cast h2
  have h4 := h.card_diamPoints_le_pi_mul_diam
  linarith
end Erdos99Lean
end

section -- Erdos99Lean.K01Toolkit
open scoped EuclideanGeometry
namespace Erdos99Lean
theorem isCaseH_of_lexMin_seq_LC8 (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric)
    {ν : ℕ → ℕ} {A : ℕ → Finset R2d} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq hZ4 hZ5 hK5 diamUpper hRF hIso barbierBound perimeterMono hν hA hδ
theorem caseH_of_not_G3oLex_LC8 (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex hZ4 hZ5 hK5 diamUpper hRF hIso barbierBound perimeterMono hG
end Erdos99Lean
end

section -- Erdos99Lean.Tube
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def frame (c e p : R2d) : ℝ × ℝ :=
  (inner ℝ (Erdos99.rot e) (p - c), inner ℝ e (p - c))
def walkTube (p : ℕ → R2d) (m : ℕ) (w : ℝ) : Set R2d :=
  {z | ∃ i < m, ∃ q ∈ segment ℝ (p i) (p (i + 1)), dist z q ≤ w}
noncomputable def walkLength (p : ℕ → R2d) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, dist (p i) (p (i + 1))
theorem rot_zero (e : R2d) : Erdos99.rot e 0 = -(e 1) := by simp [Erdos99.rot]
theorem rot_one (e : R2d) : Erdos99.rot e 1 = e 0 := by simp [Erdos99.rot]
theorem unit_coord {e : R2d} (he : ‖e‖ = 1) : e 0 ^ 2 + e 1 ^ 2 = 1 := by
  have h := Erdos99.norm_sq_coord e
  rw [he] at h
  linarith
theorem inner_rot_self_rot {e : R2d} (he : ‖e‖ = 1) : inner ℝ (Erdos99.rot e) (Erdos99.rot e) = 1 := by
  rw [Erdos99.inner_coord, rot_zero, rot_one]
  have := unit_coord he
  linarith
theorem inner_rot_self (e : R2d) : inner ℝ (Erdos99.rot e) e = 0 := by
  rw [Erdos99.inner_coord, rot_zero, rot_one]; ring
theorem inner_self_rot (e : R2d) : inner ℝ e (Erdos99.rot e) = 0 := by
  rw [Erdos99.inner_coord, rot_zero, rot_one]; ring
theorem norm_sq_eq_frame {e : R2d} (he : ‖e‖ = 1) (v : R2d) :
    ‖v‖ ^ 2 = inner ℝ (Erdos99.rot e) v ^ 2 + inner ℝ e v ^ 2 := by
  have h1 := unit_coord he
  rw [Erdos99.norm_sq_coord, Erdos99.inner_coord, Erdos99.inner_coord, rot_zero, rot_one]
  linear_combination (-(v 0 ^ 2 + v 1 ^ 2)) * h1
theorem measurePreserving_frame {e : R2d} (he : ‖e‖ = 1) (c : R2d) :
    MeasureTheory.MeasurePreserving (frame c e) MeasureTheory.volume MeasureTheory.volume := by
  have h00 := inner_rot_self_rot he
  have h01 := inner_rot_self e
  have h10 := inner_self_rot e
  have h11 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hrn : ‖Erdos99.rot e‖ = 1 := by
    have hsq : ‖Erdos99.rot e‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact h00
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  have hon : Orthonormal ℝ ![Erdos99.rot e, e] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, hrn, he]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![Erdos99.rot e, e]) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  set b := OrthonormalBasis.mk hon hsp with hbdef
  have hcomp : MeasureTheory.MeasurePreserving
      (fun p : R2d => MeasurableEquiv.finTwoArrow (WithLp.ofLp (b.repr (p - c))))
      MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp
        (b.measurePreserving_repr.comp (MeasureTheory.measurePreserving_sub_right _ c)))
  have hfun : frame c e = fun p : R2d => MeasurableEquiv.finTwoArrow (WithLp.ofLp (b.repr (p - c))) := by
    funext p
    have e0 : b.repr (p - c) 0 = inner ℝ (Erdos99.rot e) (p - c) := by
      rw [b.repr_apply_apply, hbdef, OrthonormalBasis.coe_mk]; rfl
    have e1 : b.repr (p - c) 1 = inner ℝ e (p - c) := by
      rw [b.repr_apply_apply, hbdef, OrthonormalBasis.coe_mk]; rfl
    simp only [frame, MeasurableEquiv.finTwoArrow_apply]
    rw [← e0, ← e1]
  rw [hfun]
  exact hcomp
theorem volume_frame_preimage {e : R2d} (he : ‖e‖ = 1) (c : R2d) {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) :
    MeasureTheory.volume (frame c e ⁻¹' R) = MeasureTheory.volume R :=
  (measurePreserving_frame he c).measure_preimage hR.nullMeasurableSet
theorem volume_frame_rect {e : R2d} (he : ‖e‖ = 1) (c : R2d) {y₀ y₁ x₀ x₁ : ℝ} (hy : y₀ ≤ y₁) (hx : x₀ ≤ x₁) :
    MeasureTheory.volume (frame c e ⁻¹' (Set.Icc y₀ y₁ ×ˢ Set.Icc x₀ x₁)) =
      ENNReal.ofReal ((y₁ - y₀) * (x₁ - x₀)) := by
  rw [volume_frame_preimage he c (measurableSet_Icc.prod measurableSet_Icc),
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
theorem volume_stadium_diff_le {c e : R2d} (he : ‖e‖ = 1) {ℓ w : ℝ} (hℓ : 0 ≤ ℓ) (hw : 0 ≤ w) :
    MeasureTheory.volume ({z : R2d | ∃ τ ∈ Set.Icc (0 : ℝ) ℓ, dist z (c + τ • e) ≤ w} \
      Metric.closedBall c w) ≤ ENNReal.ofReal (2 * w * ℓ) := by
  set E := {z : R2d | ∃ τ ∈ Set.Icc (0 : ℝ) ℓ, dist z (c + τ • e) ≤ w} \ Metric.closedBall c w
  set sfun : ℝ → ℝ := fun y => Real.sqrt (w ^ 2 - y ^ 2) with hsfun
  have hsc : Continuous sfun := Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hbound : ∀ δ : ℝ, 0 < δ → MeasureTheory.volume E ≤ ENNReal.ofReal (2 * w * (ℓ + δ)) := by
    intro δ hδ
    set gfun : ℝ → ℝ := fun y => ℓ + δ + sfun y with hgfun
    have hgc : Continuous gfun := continuous_const.add hsc
    have hsub : E ⊆ frame c e ⁻¹' regionBetween sfun gfun (Set.Icc (-w) w) := by
      rintro z ⟨⟨τ, ⟨hτ0, hτℓ⟩, hz⟩, hzc⟩
      have hzc' : w < dist z c := by
        simp only [Metric.mem_closedBall, not_le] at hzc
        exact hzc
      set v := z - c with hv
      have ea : z - (c + τ • e) = v - τ • e := by rw [hv]; abel
      have hdv : dist z c = ‖v‖ := by rw [hv]; exact dist_eq_norm z c
      clear_value v
      set y := inner ℝ (Erdos99.rot e) v with hy
      set x := inner ℝ e v with hx
      have hn1 : ‖v‖ ^ 2 = y ^ 2 + x ^ 2 := norm_sq_eq_frame he v
      have hn2 : ‖z - (c + τ • e)‖ ^ 2 = y ^ 2 + (x - τ) ^ 2 := by
        have h := norm_sq_eq_frame he (v - τ • e)
        rw [ea, h, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          inner_rot_self, real_inner_self_eq_norm_sq, he]
        ring
      have hd1 : w ^ 2 < y ^ 2 + x ^ 2 := by
        rw [← hn1, ← hdv]
        exact pow_lt_pow_left₀ hzc' hw (by norm_num)
      have hd2 : y ^ 2 + (x - τ) ^ 2 ≤ w ^ 2 := by
        rw [← hn2, ← dist_eq_norm]
        exact pow_le_pow_left₀ dist_nonneg hz 2
      have hyw : y ^ 2 ≤ w ^ 2 := by nlinarith
      have hs2 : sfun y ^ 2 = w ^ 2 - y ^ 2 := by
        simp only [hsfun]
        exact Real.sq_sqrt (by linarith)
      have hs0 : 0 ≤ sfun y := Real.sqrt_nonneg _
      have hx0 : 0 < x := by
        by_contra hneg
        push_neg at hneg
        nlinarith
      have hxs : sfun y < x := by nlinarith
      have hxt : x - τ ≤ sfun y := by nlinarith
      have hfz : frame c e z = (y, x) := by rw [hy, hx, hv]; rfl
      show frame c e z ∈ regionBetween sfun gfun (Set.Icc (-w) w)
      rw [hfz]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · show -w ≤ y
        nlinarith [abs_le_of_sq_le_sq' hyw hw]
      · show y ≤ w
        nlinarith [abs_le_of_sq_le_sq' hyw hw]
      · exact hxs
      · show x < ℓ + δ + sfun y
        linarith
    have hreg : MeasurableSet (regionBetween sfun gfun (Set.Icc (-w) w)) :=
      measurableSet_regionBetween hsc.measurable hgc.measurable measurableSet_Icc
    calc MeasureTheory.volume E ≤ MeasureTheory.volume (frame c e ⁻¹' regionBetween sfun gfun (Set.Icc (-w) w)) :=
          MeasureTheory.measure_mono hsub
      _ = MeasureTheory.volume (regionBetween sfun gfun (Set.Icc (-w) w)) := volume_frame_preimage he c hreg
      _ = ENNReal.ofReal (∫ y in Set.Icc (-w) w, (gfun - sfun) y) := by
          rw [MeasureTheory.Measure.volume_eq_prod]
          exact volume_regionBetween_eq_integral (hsc.integrableOn_Icc) (hgc.integrableOn_Icc)
            measurableSet_Icc (fun y _ => by simp only [hgfun]; linarith)
      _ = ENNReal.ofReal (2 * w * (ℓ + δ)) := by
          congr 1
          have hfg : ∀ y, (gfun - sfun) y = ℓ + δ := by
            intro y; simp only [Pi.sub_apply, hgfun]; ring
          simp_rw [hfg]
          rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hδ : (0 : ℝ) < ε / (2 * w + 1) := div_pos hε (by linarith)
  refine (hbound _ hδ).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 2 * w * (ε / (2 * w + 1)) ≤ ε := by
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith
theorem volume_segTube_diff_le (a b : R2d) {w : ℝ} (hw : 0 ≤ w) :
    MeasureTheory.volume ({z : R2d | ∃ q ∈ segment ℝ a b, dist z q ≤ w} \ Metric.closedBall a w) ≤
      ENNReal.ofReal (2 * w * dist a b) := by
  by_cases hab : a = b
  · subst hab
    have : {z : R2d | ∃ q ∈ segment ℝ a a, dist z q ≤ w} \ Metric.closedBall a w = ∅ := by
      ext z
      simp only [Set.mem_diff, Set.mem_setOf_eq, segment_same, Set.mem_singleton_iff,
        Metric.mem_closedBall, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      rintro ⟨q, rfl, hq⟩
      exact hq
    rw [this]; simp
  · set ℓ := dist a b with hℓ
    have hℓ0 : 0 < ℓ := dist_pos.2 hab
    set e : R2d := ℓ⁻¹ • (b - a) with he
    have hen : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hℓ0, ← dist_eq_norm, dist_comm, ← hℓ]
      exact inv_mul_cancel₀ hℓ0.ne'
    have hsub : {z : R2d | ∃ q ∈ segment ℝ a b, dist z q ≤ w} \ Metric.closedBall a w ⊆
        {z : R2d | ∃ τ ∈ Set.Icc (0 : ℝ) ℓ, dist z (a + τ • e) ≤ w} \ Metric.closedBall a w := by
      rintro z ⟨⟨q, hq, hzq⟩, hza⟩
      refine ⟨?_, hza⟩
      rw [segment_eq_image'] at hq
      obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hq
      refine ⟨θ * ℓ, ⟨by positivity, by nlinarith⟩, ?_⟩
      have : a + (θ * ℓ) • e = a + θ • (b - a) := by
        rw [he, smul_smul, mul_assoc, mul_inv_cancel₀ hℓ0.ne', mul_one]
      rw [this]; exact hzq
    exact (MeasureTheory.measure_mono hsub).trans (volume_stadium_diff_le hen hℓ0.le hw)
theorem volume_walkTube_union_le (p : ℕ → R2d) {w : ℝ} (hw : 0 ≤ w) (m : ℕ) :
    MeasureTheory.volume (walkTube p m w ∪ Metric.closedBall (p 0) w) ≤
      ENNReal.ofReal (2 * w * walkLength p m + Real.pi * w ^ 2) := by
  induction m with
  | zero =>
    have h0 : walkTube p 0 w = ∅ := by
      ext z; simp [walkTube]
    rw [h0, Set.empty_union, EuclideanSpace.volume_closedBall_fin_two, walkLength,
      Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, ← ENNReal.ofReal_pow hw,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  | succ m ih =>
    set E := {z : R2d | ∃ q ∈ segment ℝ (p m) (p (m + 1)), dist z q ≤ w} \ Metric.closedBall (p m) w
    have hball : Metric.closedBall (p m) w ⊆ walkTube p m w ∪ Metric.closedBall (p 0) w := by
      intro z hz
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; exact Or.inr hz
      · left
        refine ⟨m - 1, by omega, p m, ?_, Metric.mem_closedBall.1 hz⟩
        have : m - 1 + 1 = m := by omega
        rw [this]
        exact right_mem_segment ℝ _ _
    have hsub : walkTube p (m + 1) w ∪ Metric.closedBall (p 0) w ⊆
        (walkTube p m w ∪ Metric.closedBall (p 0) w) ∪ E := by
      rintro z (⟨i, hi, q, hq, hzq⟩ | hz)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · exact Or.inl (Or.inl ⟨i, hi', q, hq, hzq⟩)
        · by_cases hzb : z ∈ Metric.closedBall (p i) w
          · exact Or.inl (hball hzb)
          · exact Or.inr ⟨⟨q, hq, hzq⟩, hzb⟩
      · exact Or.inl (Or.inr hz)
    have hE := volume_segTube_diff_le (p m) (p (m + 1)) hw
    calc MeasureTheory.volume (walkTube p (m + 1) w ∪ Metric.closedBall (p 0) w)
        ≤ MeasureTheory.volume ((walkTube p m w ∪ Metric.closedBall (p 0) w) ∪ E) :=
          MeasureTheory.measure_mono hsub
      _ ≤ MeasureTheory.volume (walkTube p m w ∪ Metric.closedBall (p 0) w) + MeasureTheory.volume E :=
          MeasureTheory.measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * w * walkLength p m + Real.pi * w ^ 2) +
            ENNReal.ofReal (2 * w * dist (p m) (p (m + 1))) := add_le_add ih hE
      _ = ENNReal.ofReal (2 * w * walkLength p (m + 1) + Real.pi * w ^ 2) := by
          have hL : 0 ≤ walkLength p m := Finset.sum_nonneg fun i _ => dist_nonneg
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          simp only [walkLength, Finset.sum_range_succ]
          ring
theorem volume_walkTube_le (p : ℕ → R2d) {w : ℝ} (hw : 0 ≤ w) (m : ℕ) :
    MeasureTheory.volume (walkTube p m w) ≤ ENNReal.ofReal (2 * w * walkLength p m + Real.pi * w ^ 2) :=
  (MeasureTheory.measure_mono Set.subset_union_left).trans (volume_walkTube_union_le p hw m)
theorem planeArea_walkTube_le (p : ℕ → R2d) {w : ℝ} (hw : 0 ≤ w) (m : ℕ) :
    planeArea (walkTube p m w) ≤ 2 * w * walkLength p m + Real.pi * w ^ 2 := by
  have hL : 0 ≤ walkLength p m := Finset.sum_nonneg fun i _ => dist_nonneg
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_walkTube_le p hw m)
end Erdos99Lean
end

section -- Erdos99Lean.LC4Examples
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean.LC4Ex
noncomputable def pt (a b : ℝ) : R2d := !₂[a, b]
noncomputable def disc : Set R2d := Metric.closedBall (0 : R2d) 1
noncomputable def pair : Finset R2d := {pt (-1) 0, pt 1 0}
theorem pt_apply_zero (a b : ℝ) : pt a b 0 = a := rfl
theorem pt_apply_one (a b : ℝ) : pt a b 1 = b := rfl
theorem dist_pt (a b c d : ℝ) : dist (pt a b) (pt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt_apply_zero, pt_apply_zero, pt_apply_one, pt_apply_one,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
theorem norm_pt_one : ‖pt 1 0‖ = 1 ∧ ‖pt (-1) 0‖ = 1 := by
  constructor
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, pt_apply_zero, pt_apply_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    norm_num
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, pt_apply_zero, pt_apply_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    norm_num
theorem disc_width : ∀ u : R2d, ‖u‖ = 1 → dirWidth disc u = 2 := by
  intro u hu
  rw [disc, dirWidth_closedBall 0 zero_le_one hu]
  norm_num
theorem disc_barbier : convexPerimeter disc = Real.pi * 2 :=
  barbier ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isBounded_closedBall disc_width
theorem disc_perimeter : convexPerimeter disc = 2 * Real.pi * 1 :=
  convexPerimeter_closedBall 0 zero_le_one
theorem disc_incircle :
    Metric.closedBall (encCentre disc) (2 - encRadius disc) ⊆ disc ∧ inRadius disc = 2 - encRadius disc :=
  constWidth_incircle ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (isCompact_closedBall 0 1)
    (convex_closedBall 0 1) disc_width
theorem encRadius_disc : encRadius disc = 1 := by
  apply le_antisymm
  · exact encRadius_le ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (subset_refl _)
  · have h1 : pt 1 0 ∈ disc := by
      rw [disc, Metric.mem_closedBall, dist_zero_right, norm_pt_one.1]
    have h2 : pt (-1) 0 ∈ disc := by
      rw [disc, Metric.mem_closedBall, dist_zero_right, norm_pt_one.2]
    have h := half_dist_le_encRadius (K := disc) Metric.isBounded_closedBall h1 h2
    rw [dist_pt] at h
    have e : Real.sqrt ((1 - -1) ^ 2 + (0 - 0) ^ 2) = 2 := by
      rw [show ((1 : ℝ) - -1) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e] at h
    linarith
theorem inRadius_disc : inRadius disc = 1 := by
  rw [disc_incircle.2, encRadius_disc]
  norm_num
theorem planeArea_disc : planeArea disc = Real.pi := by
  rw [planeArea, disc, EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le]
theorem bonnesen_hyps_disc : IsCompact disc ∧ Convex ℝ disc ∧ (interior disc).Nonempty :=
  ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
    interior_nonempty_of_closedBall_subset zero_lt_one (subset_refl _)⟩
theorem bonnesenAt_disc : BonnesenAt disc := by
  unfold BonnesenAt
  rw [encRadius_disc, inRadius_disc, disc_perimeter, planeArea_disc]
  apply le_of_eq
  ring
theorem diam_pair : Metric.diam (pair : Set R2d) = 2 := by
  rw [pair, Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair, dist_pt,
    show ((-1 : ℝ) - 1) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
theorem pair_nonempty : pair.Nonempty := ⟨pt (-1) 0, Finset.mem_insert_self _ _⟩
theorem pair_subset_disc : (pair : Set R2d) ⊆ disc := by
  intro z hz
  rw [pair, Finset.coe_insert, Finset.coe_singleton] at hz
  rw [disc, Metric.mem_closedBall, dist_zero_right]
  rcases Set.mem_insert_iff.1 hz with h | h
  · rw [h, norm_pt_one.2]
  · rw [Set.mem_singleton_iff.1 h, norm_pt_one.1]
theorem l4AreaAt_pair : L4AreaAt pair := by
  unfold L4AreaAt
  rw [diam_pair]
  have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1 : Real.pi ≤ 2 * Real.pi / Real.sqrt 3 * 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith [Real.pi_pos]
  have h2 : (0 : ℝ) ≤ planeArea (convexHull ℝ (pair : Set R2d)) := ENNReal.toReal_nonneg
  linarith [h1, h2]
theorem s0a_of_body_instance :
    encRadius disc - Metric.diam (pair : Set R2d) / 2 ≤
      Real.sqrt (2 * Metric.diam (pair : Set R2d) / Real.sqrt 3) :=
  s0a_of_body pair_nonempty pair_subset_disc (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (fun u hu => by rw [disc_width u hu, diam_pair]) bonnesenAt_disc l4AreaAt_pair
theorem pair_instance : encRadius disc ≤ 9 / 10 * 2 := by
  have h1 : pt 1 0 ∈ disc := by
    rw [disc, Metric.mem_closedBall, dist_zero_right, norm_pt_one.1]
  have h2 : pt (-1) 0 ∈ disc := by
    rw [disc, Metric.mem_closedBall, dist_zero_right, norm_pt_one.2]
  obtain ⟨hD0, hdist⟩ := dist_le_of_constWidth (K := disc) ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isBounded_closedBall disc_width
  have h12 : dist (pt 1 0) (pt (-1) 0) = 2 := by
    rw [dist_pt, show ((1 : ℝ) - -1) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact encRadius_le_of_pair hD0 hdist h1 h2 h12
theorem disc_widths : convexPerimeter disc = ∫ θ in (0 : ℝ)..Real.pi, dirWidth disc (Erdos99.unitVec θ) :=
  convexPerimeter_eq_integral_dirWidth ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isBounded_closedBall
theorem disc_barbier_le : 0 ≤ convexPerimeter disc ∧ convexPerimeter disc ≤ Real.pi * Metric.diam disc :=
  convexPerimeter_le_pi_mul_diam ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isBounded_closedBall
theorem pair_perimeter_le : convexPerimeter (pair : Set R2d) ≤ convexPerimeter disc :=
  convexPerimeter_mono (Finset.coe_nonempty.2 pair_nonempty) Metric.isBounded_closedBall pair_subset_disc
theorem pair_s0b :
    dist (midpoint ℝ (pt (-1) 0) (pt 1 0)) (hullCentre pair) ≤ hullRho pair ∧
      Metric.infDist (hullCentre pair) (affineSpan ℝ {pt (-1) 0, pt 1 0} : Set R2d) ≤ hullRho pair := by
  have h12 : dist (pt (-1) 0) (pt 1 0) = Metric.diam (pair : Set R2d) := by
    rw [diam_pair, dist_pt, show ((-1 : ℝ) - 1) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact s0b_hull (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h12
noncomputable def sing : Finset R2d := {0}
theorem sing_nonempty : sing.Nonempty := Finset.singleton_nonempty 0
theorem hull_sing : convexHull ℝ (sing : Set R2d) = {0} := by
  rw [sing, Finset.coe_singleton, convexHull_singleton]
theorem diam_sing : Metric.diam (sing : Set R2d) = 0 := by
  rw [sing, Finset.coe_singleton, Metric.diam_singleton]
theorem supportFn_zero (u : R2d) : supportFn ({0} : Set R2d) u = 0 := by
  unfold supportFn
  rw [Set.image_singleton, csSup_singleton, inner_zero_left]
theorem convexPerimeter_zero : convexPerimeter ({0} : Set R2d) = 0 := by
  unfold convexPerimeter
  simp only [supportFn_zero]
  exact intervalIntegral.integral_zero
theorem planeArea_zero : planeArea ({0} : Set R2d) = 0 := by
  unfold planeArea
  rw [MeasureTheory.measure_singleton, ENNReal.toReal_zero]
theorem encRadius_zero : encRadius ({0} : Set R2d) = 0 := by
  apply le_antisymm
  · exact encRadius_le (Set.singleton_nonempty 0)
      (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self le_rfl))
  · have h := half_dist_le_encRadius (K := ({0} : Set R2d)) (Set.finite_singleton 0).isBounded
      (Set.mem_singleton 0) (Set.mem_singleton 0)
    rwa [dist_self, zero_div] at h
theorem inRadius_zero : inRadius ({0} : Set R2d) = 0 := by
  apply le_antisymm
  · have h := inRadius_le_sub (K := ({0} : Set R2d)) (D := 0) (Set.singleton_nonempty 0) (by
      intro x hx y hy
      rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy, dist_self])
    rwa [encRadius_zero, sub_zero] at h
  · exact le_inRadius (Set.finite_singleton 0).isBounded (by rw [Metric.closedBall_zero])
theorem bonnesenAt_hull_sing : BonnesenAt (convexHull ℝ (sing : Set R2d)) := by
  unfold BonnesenAt
  rw [hull_sing, encRadius_zero, inRadius_zero, convexPerimeter_zero, planeArea_zero]
  norm_num
theorem l4AreaAt_sing : L4AreaAt sing := by
  unfold L4AreaAt
  rw [diam_sing]
  have h2 : (0 : ℝ) ≤ planeArea (convexHull ℝ (sing : Set R2d)) := ENNReal.toReal_nonneg
  norm_num
  exact h2
theorem s0a_hull_instance :
    hullRadius sing - Metric.diam (sing : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (sing : Set R2d) / Real.sqrt 3) :=
  s0a_hull_of_area sing_nonempty bonnesenAt_hull_sing l4AreaAt_sing
end Erdos99Lean.LC4Ex
end

section -- E99Hoop.Slim.S02.LPart
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Sound
def allNd (L : Lvl) : List Nd := flatL (mapL PanE.nds L.pe)
def subL (a c : Nat) (l : List Nd) : List Nd := mapL (fun j : Nat => nthL (Nd.mk 0 0 0 0) l (Nat.add a j)) (iota 0 (Nat.min c (Nat.sub (lenL l) a)))
def partL (c i : Nat) (L : Lvl) : Lvl :=
  { a := L.a
    g := L.g
    fs := L.fs
    sd := L.sd
    rP := L.rP
    rM := L.rM
    rV := L.rV
    cV := L.cV
    ks := L.ks
    pe := [PanE.mk 0 0 (subL (Nat.mul i c) c (allNd L))]
    Dc := L.Dc
    m := L.m
    md := L.md }
def headOK (st c k : Nat) (ps : List S04.Pan) : Bool :=
  (fun L : Lvl => andB (lnkOK st ps L) (andB (Nat.ble 1 c) (Nat.ble (lenL (allNd L)) (Nat.mul c k)))) (lvlOf st 324 ps)
def partOK (P : Par) (l : LP) (G : Glob) (T : Circ) (c i : Nat) (ps : List S04.Pan) : Bool := levOK P l G T (partL c i (lvlOf P.con.st 324 ps))
theorem mem_part {L : Lvl} {c k : ℕ} (hc : 1 ≤ c) (hk : (allNd L).length ≤ c * k) {e : PanE} (he : e ∈ L.pe) {d : Nd} (hd : d ∈ e.nds) :
    ∃ i < k, d ∈ subL (Nat.mul i c) c (allNd L) := by
  have hm : d ∈ allNd L := by
    rw [allNd, PackW.flatL_eq, mapL_eq]
    exact List.mem_flatten.2 ⟨e.nds, List.mem_map.2 ⟨e, he, rfl⟩, hd⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
  have hq : j / c < k := Nat.div_lt_of_lt_mul (hj.trans_le hk)
  refine ⟨j / c, hq, ?_⟩
  have h1 : c * (j / c) + j % c = j := Nat.div_add_mod j c
  have h2 : j % c < c := Nat.mod_lt _ hc
  rw [subL, mapL_eq, iota_eq]
  refine List.mem_map.2 ⟨j % c, ?_, ?_⟩
  · rw [List.mem_range'_1]
    refine ⟨Nat.zero_le _, ?_⟩
    show j % c < 0 + min c ((lenL (allNd L)) - (j / c) * c)
    rw [PackW.lenL_eq, Nat.zero_add]
    have h3 : j / c * c = c * (j / c) := Nat.mul_comm _ _
    exact lt_min h2 (by omega)
  · show nthL (Nd.mk 0 0 0 0) (allNd L) (j / c * c + j % c) = _
    rw [nthL_eq, Nat.mul_comm, h1, List.getD_eq_getElem _ _ hj]
theorem pan_parts {Ws : List (List WaveCoef)} {P : Par} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {l : LP} {ps : List S04.Pan} (hT : TabL Ws P G circ gs)
    (hR : LevRoom Ws P C D1 gs l 324) {c k : ℕ} (h0 : headOK P.con.st c k ps = true) (h : ∀ i < k, partOK P l G circ c i ps = true) :
    ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := by
  intro p hp hn
  obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (lnkOK P.con.st ps (lvlOf P.con.st 324 ps)) (andB (Nat.ble 1 c) (Nat.ble (lenL (allNd (lvlOf P.con.st 324 ps))) (Nat.mul c k))) = true from h0)
  obtain ⟨h3, h4⟩ := andB_iff.1 h2
  have hc : 1 ≤ c := Nat.le_of_ble_eq_true h3
  have hk : (allNd (lvlOf P.con.st 324 ps)).length ≤ c * k := by
    have := Nat.le_of_ble_eq_true h4
    rwa [PackW.lenL_eq] at this
  refine S18.linkStmt Ws.flatten (2 * l.H) P.n P.con.st ps _ hT.good.n_pos ((Nat.mul_comm P.n P.st).trans hT.good.st_eq) h1 ?_ p hp hn
  intro e he d hd x y hx hy t
  obtain ⟨i, hi, hd'⟩ := mem_part hc hk he hd
  have hD : (partL c i (lvlOf P.con.st 324 ps)).Dc = 324 := lvl_Dc _ _ _
  have hR' : LevRoom Ws P C D1 gs l (partL c i (lvlOf P.con.st 324 ps)).Dc := hD.symm ▸ hR
  exact coreStmt Ws P G circ C D1 gs l (partL c i (lvlOf P.con.st 324 ps)) hT hR' (h i hi) _ (List.mem_singleton.2 rfl) d hd' x y hx hy t
theorem parts_nil {q : ℕ → Prop} : ∀ i < 0, q i := fun _ h => absurd h (Nat.not_lt_zero _)
theorem parts_snoc {q : ℕ → Prop} {k : ℕ} (h : ∀ i < k, q i) (hk : q k) : ∀ i < k + 1, q i := fun i hi =>
  (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h i) fun e => e ▸ hk
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.W5.LevP
namespace E99Hoop.Slim.W5
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev E99Hoop.Slim
def foldAt (k z : Nat) : Nat := Nat.add (Nat.land z (Nat.sub (Nat.shiftLeft 1 k) 1)) (Nat.shiftRight z k)
theorem foldAt_mod (s j z : ℕ) : foldAt (s * j) z % (2 ^ s - 1) = z % (2 ^ s - 1) := by
  have h1 : 1 ≡ 2 ^ s [MOD 2 ^ s - 1] := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl
  have hj : 1 ≡ 2 ^ (s * j) [MOD 2 ^ s - 1] := by simpa [pow_mul] using h1.pow j
  have e : foldAt (s * j) z = z % 2 ^ (s * j) + 1 * (z / 2 ^ (s * j)) := by
    change (z &&& (1 <<< (s * j)) - 1) + z >>> (s * j) = _
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, one_mul]
  rw [e]
  calc (z % 2 ^ (s * j) + 1 * (z / 2 ^ (s * j))) % (2 ^ s - 1)
      = (z % 2 ^ (s * j) + 2 ^ (s * j) * (z / 2 ^ (s * j))) % (2 ^ s - 1) := (hj.mul_right _).add_left _
    _ = z % (2 ^ s - 1) := by rw [Nat.mod_add_div]
def modF (s z : Nat) : Nat :=
  Nat.mod (foldAt s (foldAt (Nat.mul s 2) (foldAt (Nat.mul s 4) (foldAt (Nat.mul s 8) (foldAt (Nat.mul s 16) z))))) (Nat.sub (Nat.pow 2 s) 1)
theorem modF_eq (s z : ℕ) : modF s z = z % (2 ^ s - 1) := by
  change foldAt s (foldAt (s * 2) (foldAt (s * 4) (foldAt (s * 8) (foldAt (s * 16) z)))) % (2 ^ s - 1) = _
  have h := foldAt_mod s 1 (foldAt (s * 2) (foldAt (s * 4) (foldAt (s * 8) (foldAt (s * 16) z))))
  rw [mul_one] at h
  rw [h, foldAt_mod, foldAt_mod, foldAt_mod, foldAt_mod]
section
variable (K : Con) (M : Nat → Nat → Nat)
def subMulM (C x y : Nat) : Nat := Nat.sub (Nat.mul (Nat.add C (Nat.pow 2 (Nat.add K.su 2))) K.r1) (M x y)
def dblCM (x : Nat) : Nat := Nat.sub (Nat.mul (Nat.mul 7 (Nat.pow 2 K.su)) K.r1) (Nat.mul 2 (M x x))
def dblSM (x y : Nat) : Nat := Nat.sub (Nat.mul 2 (M x y)) K.b1
def hornerM (t : Nat) (l : List Nat) (last : Nat) : Nat := @List.rec Nat (fun _ => Nat) last (fun C _ ih => subMulM K M C t ih) l
def powersUM (one zero c3 s3 : Nat) : Pw :=
  (fun d s : Nat => Pw.mk [one, c3, d, Nat.sub (Nat.add (M d c3) K.b1) (M s s3), dblCM K M s]
      [zero, s3, s, Nat.sub (Nat.add (M d s3) (M s c3)) K.b1, dblSM K M s d]) (dblCM K M s3) (dblSM K M s3 c3)
def dbl3M (one zero c0 s0 : Nat) : Pw :=
  (fun c1 s1 : Nat => (fun c2 s2 : Nat => powersUM K M one zero (dblCM K M s2) (dblSM K M s2 c2)) (dblCM K M s1) (dblSM K M s1 c1)) (dblCM K M s0) (dblSM K M s0 c0)
def powersM (cs sn : List Nat) (cl sl one zero : Nat) (w : Nat) : Pw :=
  (fun t : Nat => dbl3M K M one zero (hornerM K M t cs cl) (M w (hornerM K M t sn sl))) (M w w)
end
def denseEM (R : Nat → Nat) (K : Con) (e : List (List (List Pr))) : Pr :=
  (fun fl : List Pr => Pr.mk (catL K.fc (mapL (fun x : Pr => R x.re) fl)) (catL K.fc (mapL (fun x : Pr => R x.im) fl))) (flatL (flatL e))
def esWM (M : Nat → Nat → Nat) (R : Nat → Nat) (W : ConW) (K : Con) (G : Glob) (offs : List Off) : List EW :=
  mapL (fun o : Off => ewOf W (denseEM R K (eTable K G.groups (mapL (powersM K M G.cs G.sn G.cl G.sl G.one G.zero) (wChunks K G.sinT G.cosT o.x1 o.x2))))) offs
theorem esWM_eq (P : Par) (kw : ℕ) (G : Glob) (offs : List Off) :
    esWM (mulD P.con) (fun x => Nat.mod x (Nat.sub (Nat.pow 2 (Nat.mul 46 P.F)) 1)) (conW P kw) P.con G offs = esW (conW P kw) P.con G offs := rfl
def mulF (K : Con) (s x y : Nat) : Nat :=
  modF s (Nat.land (Nat.shiftRight (Nat.add K.kpD (Nat.mul (Nat.add x K.topD) (Nat.add (Nat.land (Nat.mul y K.r46) K.m47) K.topS))) K.su) K.m48D)
theorem mulF_con (P : Par) : mulF P.con (Nat.mul P.F 47) = mulD P.con := by
  funext x y
  unfold mulF
  rw [modF_eq]
  rfl
def esWF (W : ConW) (P : Par) (G : Glob) (offs : List Off) : List EW := esWM (mulF P.con (Nat.mul P.F 47)) (modF (Nat.mul 46 P.F)) W P.con G offs
theorem esWF_eq (P : Par) (kw : ℕ) (G : Glob) (offs : List Off) : esWF (conW P kw) P G offs = esW (conW P kw) P.con G offs := by
  unfold esWF
  rw [mulF_con, show modF (Nat.mul 46 P.F) = fun x => Nat.mod x (Nat.sub (Nat.pow 2 (Nat.mul 46 P.F)) 1) from funext fun x => modF_eq _ x]
  exact esWM_eq P kw G offs
section
variable (W : ConW) (Q : ConN) (pos : Nat → Nat → Bool)
def ndP (l : LP) (μ n z : Nat) (kP kM kV gP gM gV : List Nat) (d : S02.Lev.Nd) : Bool :=
  andB (andB (Nat.ble d.s n) (andB (Nat.ble 1 (nthL 0 kP d.x)) (andB (Nat.ble 1 (nthL 0 kM d.y)) (Nat.ble 1 (nthL 0 kV d.v)))))
    ((fun q : Nat => andB (nodeC Q q) (pos (nodeZ Q q) (aOf μ (Nat.add (Nat.add (Nat.add (nthL 0 kP d.x) (nthL 0 kM d.y)) (nthL 0 kV d.v)) z))))
      (cutQ Q l Q.up3 (Nat.add (Nat.add (nthL 0 gP d.x) (nthL 0 gM d.y)) (rotZ W (nthL 0 gV d.v) d.s))))
def runP (l : LP) (μ n : Nat) (xs ks : List Nat) (L : Lvl) : Bool :=
  allL (fun e : S02.Lev.PanE => allL (ndP W Q pos l μ n (Nat.add (Nat.mul L.Dc L.m) l.er) (mapL (kapR l.e1 ks) L.rP) (mapL (kapR l.e1 ks) L.rM) (mapL (kapR l.e1 ks) L.rV)
    (mapL (recW W Q xs) L.rP) (mapL (recW W Q xs) L.rM) (mapL (recW W Q xs) L.rV)) e.nds) L.pe
end
def levOKP (pos : Nat → Nat → Bool) (P : Par) (l : LP) (G : Glob) (T : Circ) (L : Lvl) : Bool :=
  (fun (K : Con) (W : ConW) (tab : List Cs) (sa n : Nat) => (fun Q : ConN =>
    (fun (offs : List Off) (sds : List Sd) => andB (levC P l tab sa offs sds L)
        ((fun (TV : List Var) (Es : List EW) (ks : List Nat) =>
            (fun xs : List Nat => runP W Q pos l (Nat.mul (Nat.mul 6 (Nat.pow 2 (Nat.sub P.sx l.m1))) l.tt) n xs ks L)
              (mapL (fun d : Sd => ctlT W Q (sideW W K TV Es d)) sds))
          (mapL (fun cls : List (List Pr) => varOf W (wideT W cls)) T) (esWF W P G offs) (mapL (fun d : Sd => kapU sa d.A) sds)))
      (mapL (offA P.su sa) L.fs) (mapL (fillB (tabAt (Nat.add 21 P.ff)) sa) L.sd)) (conN W P l L.Dc))
    P.con (conW P (lenL (flatL G.groups))) (tabAt (Nat.add 20 P.ff)) (Cs.s (csU (Nat.add 1048576 L.a))) (Nat.mul P.c P.nc)
def panOKP (pos : Nat → Nat → Bool) (P : Par) (l : LP) (G : Glob) (T : Circ) (ps : List S04.Pan) : Bool :=
  (fun L : Lvl => andB (lnkOK P.con.st ps L) (levOKP pos P l G T L)) (lvlOf P.con.st 324 ps)
def PosOK (pos : ℕ → ℕ → Bool) (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (θ : ℕ) : Prop :=
  ∀ (Z a : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), ZHolds P l groups Z z → pos Z a = true → ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ
open LPack LInt
variable {P : Par} {l : LP} {groups : List (List PairCert.Wave)} {L : Lvl} {td : Dig} {ed : Dig} {xs : List ℕ}
theorem testP (hK : CutStmt) {pos : ℕ → ℕ → Bool} (hP : PosOK pos P l groups (thMax P l L.Dc)) (hG : P.Good) (hgr : GrpOK groups) (hR : PackRoom P l L.Dc)
    (hrec : ∀ r, r ∈ L.rP ∨ r ∈ L.rM ∨ r ∈ L.rV → RecP P l groups L.Dc (sdV P td ed L) (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs r) r) {d : S02.Lev.Nd}
    (h : ndP (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) pos l (muN P l) P.n (Nat.add (Nat.mul L.Dc L.m) l.er)
      (mapL (kapR l.e1 (kapsOf P L)) L.rP) (mapL (kapR l.e1 (kapsOf P L)) L.rM) (mapL (kapR l.e1 (kapsOf P L)) L.rV)
      (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rP) (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rM)
      (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rV) d = true) : TestInt P l L groups td ed d := by
  obtain ⟨a, q⟩ := and_iff.1 h
  obtain ⟨a1, a⟩ := and_iff.1 a
  obtain ⟨a2, a⟩ := and_iff.1 a
  obtain ⟨a3, a4⟩ := and_iff.1 a
  replace a1 := Nat.le_of_ble_eq_true a1
  replace a2 := Nat.le_of_ble_eq_true a2
  replace a3 := Nat.le_of_ble_eq_true a3
  replace a4 := Nat.le_of_ble_eq_true a4
  have x1 : d.x < L.rP.length := nth_lt (Nat.pos_iff_ne_zero.1 a2)
  have x2 : d.y < L.rM.length := nth_lt (Nat.pos_iff_ne_zero.1 a3)
  have x3 : d.v < L.rV.length := nth_lt (Nat.pos_iff_ne_zero.1 a4)
  obtain ⟨q1, q2⟩ := and_iff.1 q
  rw [nth_map _ _ _ [] _ x1] at a2
  rw [nth_map _ _ _ [] _ x2] at a3
  rw [nth_map _ _ _ [] _ x3] at a4
  rw [nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3] at q1
  rw [nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3, nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3] at q2
  obtain ⟨p1, b1⟩ := hrec _ (Or.inl (getD_mem [] x1))
  obtain ⟨p2, b2⟩ := hrec _ (Or.inr (Or.inl (getD_mem [] x2)))
  obtain ⟨p3, b3⟩ := hrec _ (Or.inr (Or.inr (getD_mem [] x3)))
  obtain ⟨r1, -⟩ := bR_le hR
  have F1 : (0 : ℤ) < 2 ^ P.F := by positivity
  have p4 := (p1.add p2).add (rotz hG p3 (fun D hD => by have := abs_le.1 (b3 D hD); constructor <;> linarith) a1)
  rw [trn_wd hG.n_pos] at p4
  have e : ∀ D, wd groups P.n (fun im p i j => tsV P.n (sdV P td ed L im p i) L d j) D = wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rP.getD d.x []) j) D +
      wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rM.getD d.y []) j) D +
      wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) ((j + d.s) % P.n)) D := fun _ => rfl
  obtain ⟨z, hz, hc⟩ := cutZ (c := 3) (X := fun im p i j => tsV P.n (sdV P td ed L im p i) L d j) hK hG hgr.len hR (Or.inr ⟨rfl, rfl⟩)
    (p4.congr fun D _ => by rw [e]; push_cast; ring)
    (fun D hD => by
      have c1 := abs_le.1 (b1 D hD)
      have c2 := abs_le.1 (b2 D hD)
      have c3 : |trn P.n d.s (wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) j)) D| ≤ ((bR P l L.Dc : ℕ) : ℤ) := b3 _ (idx hG.n_pos hD d.s)
      rw [trn_wd hG.n_pos] at c3
      have c3 := abs_le.1 c3
      rw [e, abs_le]
      push_cast
      constructor <;> linarith) q1
  have M0 : (0 : ℤ) < 2 ^ l.m1 := by positivity
  exact ⟨x1, x2, x3, a1, a2, a3, a4, _, z, aOf_ge (muN P l) _, fun p hp i hi j hj im => (hc p hp i hi j hj im).trans (by linarith), hP _ _ z hz q2⟩
theorem intP (hS : SideStmt) (hC : CtlStmt) (hR : RecStmt) (hK : CutStmt) {G : Glob} {circ : Circ} {pos : ℕ → ℕ → Bool} (hP : PosOK pos P l G.groups (thMax P l L.Dc)) (hG : P.Good)
    (hgr : GrpOK G.groups) (hRo : PackRoom P l L.Dc) (hCi : CircHolds P G.groups circ td) (hCb : CircBd P G.groups td)
    (hE : ∀ e < L.fs.length, ETabHolds P G.groups ((esL P G (offsOf P L)).getD e []) (ed e) ∧ EBd P G.groups (ed e)) (h : levOKP pos P l G circ L = true) :
    levS P l L = true ∧ ∀ e ∈ L.pe, ∀ d ∈ e.nds, TestInt P l L G.groups td ed d := by
  have ek : lenL (flatL G.groups) = kwOf G.groups := (slotStmt G.groups).2.2
  have es : esW (conW P (kwOf G.groups)) P.con G (offsOf P L) = ewsOf P G.groups (esL P G (offsOf P L)) := by
    unfold esW ewsOf esL
    rw [mapL_eq, mapL_eq, mapL_eq, List.map_map]
    rfl
  unfold levOKP at h
  rw [ek] at h
  obtain ⟨h1, h2⟩ := and_iff.1 h
  have h1 : levS P l L = true := h1
  refine ⟨h1, fun e he d hd => ?_⟩
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = mapL (fun d : Sd => ctlT (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc)
      (sideW (conW P (kwOf G.groups)) P.con (tvOf P G.groups circ) (esWF (conW P (kwOf G.groups)) P G (offsOf P L)) d)) (sdsOf P L) := ⟨_, rfl⟩
  have h3 : runP (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) pos l (muN P l) P.n xs (kapsOf P L) L = true := by
    rw [hxs]
    exact h2
  rw [esWF_eq, es] at hxs
  obtain ⟨-, b⟩ := and_iff.1 h1
  obtain ⟨b1, b⟩ := and_iff.1 b
  obtain ⟨b2, b⟩ := and_iff.1 b
  obtain ⟨b3, b4⟩ := and_iff.1 b
  have hl : xs.length = lenL L.sd := by rw [hxs, len_map, PackW.lenL_eq]; unfold sdsOf; rw [len_map]
  have hsd := sides hS hC hG hgr hRo hCi hCb hE (fun s hs => fits (by rw [PackW.lenL_eq]; unfold offsOf; rw [len_map]) (all_mem b1 hs)) hxs
  have hrec : ∀ r, r ∈ L.rP ∨ r ∈ L.rM ∨ r ∈ L.rV →
      RecP P l G.groups L.Dc (sdV P td ed L) (recW (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) xs r) r := fun r hr => by
    refine recP hR hG hRo hsd ?_
    rw [hl]
    rcases hr with hr | hr | hr
    · exact all_mem b2 hr
    · exact all_mem b3 hr
    · exact all_mem b4 hr
  unfold runP at h3
  have h5 := all_mem h3 he
  have h6 := all_mem (l := e.nds) h5 hd
  exact testP hK hP hG hgr hRo hrec h6
theorem panP {Ws : List (List WaveCoef)} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {pos : ℕ → ℕ → Bool} {ps : List S04.Pan} (hT : TabL Ws P G circ gs)
    (hL : LevRoom Ws P C D1 gs l 324) (hP : PosOK pos P l G.groups (thMax P l 324)) (h : panOKP pos P l G circ ps = true) : ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := by
  intro p hp hn
  obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (lnkOK P.con.st ps (lvlOf P.con.st 324 ps)) (levOKP pos P l G circ (lvlOf P.con.st 324 ps)) = true from h)
  have hD : (lvlOf P.con.st 324 ps).Dc = 324 := lvl_Dc _ _ _
  generalize lvlOf P.con.st 324 ps = L at h1 h2 hD
  have hL' : LevRoom Ws P C D1 gs l L.Dc := hD.symm ▸ hL
  have hP' : PosOK pos P l G.groups (thMax P l L.Dc) := hD.symm ▸ hP
  have hS : levS P l L = true := (andB_iff.1 (show andB (levS P l L) _ = true from h2)).1
  obtain ⟨ed, e1, e2⟩ := eStmt Ws P G circ gs l L hT hS
  obtain ⟨td, t1, t2, t3⟩ := hT.tab
  have g : G.groups = wavesOf Ws := hT.groups
  obtain ⟨-, hd⟩ := intP sideStmt ctlStmt recStmt cutStmt hP' hT.good (g ▸ hT.grp) hL'.pack t1 t2 e1 h2
  exact S18.linkStmt Ws.flatten (2 * l.H) P.n P.con.st ps L hT.good.n_pos ((Nat.mul_comm P.n P.st).trans hT.good.st_eq) h1
    (fun e he d hd' x y hx hy t => S18.realStmt Ws P C D1 gs l L td ed hT.good hT.waves t3 (g ▸ t2) hT.gsum hT.gs_mem.1 hT.gs_mem.2 hT.EE_le hL' hS (g ▸ e2) d
      (g ▸ hd e he d hd') x y hx hy t) p hp hn
theorem posOK_ok {Ws : List (List WaveCoef)} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} (hT : TabL Ws P G circ gs) (hL : LevRoom Ws P C D1 gs l 324) :
    PosOK (fun Z a => posOK (cT P l (kwOf G.groups) 0) (dT P l G.groups 0 (Nat.sub (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.succ (thMax P l 324)))) Z a) P l G.groups (thMax P l 324) :=
  fun Z a z hz h => posStmt xStmt P G.groups l Z a (thMax P l 324) z hT.good (hT.groups.symm ▸ hT.grp) hL.trans hL.θ_le hz h
end E99Hoop.Slim.W5
end

section -- E99Hoop.Slim.W4.PosHF
namespace E99Hoop.Slim.W4.H
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL)
open E99Hoop.Slim.S02.Lev
def dblN (k s x : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat) (fun _ x => x) (fun _ ih s x => ih (Nat.mul 2 s) (Nat.add x (Nat.shiftLeft x s))) k s x
def repR (f n : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => 0) (fun _ ih n => @Bool.rec (fun _ => Nat)
    ((fun h r : Nat => Nat.add (Nat.add r (Nat.shiftLeft r (Nat.mul 1024 h))) (Nat.mul (Nat.mod n 2) (Nat.shiftLeft 1 (Nat.mul 2048 h)))) (Nat.div n 2) (ih (Nat.div n 2)))
    0 (Nat.beq n 0)) f n
def cmD (n : Nat) : Cm :=
  (fun r o u : Nat =>
    { m0 := Nat.mul 4294967295 r
      a0 := Nat.shiftLeft (Nat.add (Nat.mul 64 u) (Nat.mul 2199023321088 (Nat.mul o r))) 1024
      ml := Nat.mul 33554431 (Nat.mul o (Nat.add r u))
      on := Nat.mul o r
      tp := Nat.mul 2199023255552 (Nat.mul o r)
      zb := Nat.mul 4194304 (Nat.mul (repS 32 30) r)
      kf := fun g => Nat.sub (Nat.mul g u) (Nat.mul 16777216 (Nat.mul o r)) }) (repR n n) (repS 42 24) (Nat.shiftLeft 1 (Nat.mul 1024 n))
def cutD (C : Cm) (g x : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight x 1041) C.ml) (C.kf g)
def rD (C : Cm) (gs : List (List PairCert.Wave)) (Z : Nat) (im : Bool) (p st g : Nat) : Nat := cutD C g (rowN C Z (tNG im (nthL List.nil gs p) st))
def c0D (a θ : Nat) : Nat := Nat.shiftRight (Nat.sub (Nat.add 288230386750259200 (Nat.mul 32312 a)) θ) 17
def posD (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool :=
  (fun (C : Cm) (c0 s1 s2 s3 : Nat) =>
      andB (andB (Nat.ble 1374389534720 c0) (Nat.ble c0 3023656976384))
        (xOKN C (Nat.add (Nat.mul 32312 (rD C gs Z false 0 0 64)) (Nat.mul c0 C.on)) (rD C gs Z false 1 s1 4) (rD C gs Z false 2 s2 16) (rD C gs Z false 3 s3 1)
          (rD C gs Z true 1 s1 4) (rD C gs Z true 2 s2 16) (rD C gs Z true 3 s3 1)))
    (cmD n) (c0D a θ) (lenL (nthL List.nil gs 0)) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))
    (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))
def blkN (k q : Nat) : Nat := dblN k (Nat.mul 128 q) (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 q)) 1) (Nat.mul 64 q))
def swD (n p k : Nat) : Sw :=
  (fun full W B : Nat => (fun up dn : Nat => Sw.mk (Nat.sub (Nat.sub full up) dn) up dn (Nat.mul 64 (Nat.mul p (Nat.sub n 1))))
      (Nat.land (Nat.sub full W) B) (Nat.land W (Nat.sub full B)))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1) (blkN k (Nat.mul n p)) (Nat.mul (blkN k p) (repR n n))
def convD (n Z : Nat) : Nat := swap1 (swD n 8 0) (swap1 (swD n 4 1) (swap1 (swD n 2 2) (swap1 (swD n 1 3) (foldG n Z))))
def posGD (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool := posD n gs (convD n Z) a θ
end E99Hoop.Slim.W4.H
end

section -- E99Hoop.Slim.W4.SwapG
namespace E99Hoop.Slim.W4
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev
set_option maxRecDepth 100000 in
def Lm (N : ℕ) (P : ℕ → Bool) (M : ℕ) : Prop := IsPack 64 N M fun D => if P D then 2 ^ 64 - 1 else 0
variable {N M M' x : ℕ} {P Q : ℕ → Bool} {g : ℕ → ℤ}
set_option maxRecDepth 100000 in
theorem Lm.congr (h : Lm N P M) (e : ∀ D < N, P D = Q D) : Lm N Q M := IsPack.congr h fun D hD => by rw [e D hD]
set_option maxRecDepth 100000 in
theorem Lm.land (h : Lm N P M) (hx : IsPack 64 N x g) (h0 : ∀ D < N, 0 ≤ g D) (h1 : ∀ D < N, g D < 2 ^ 64) : IsPack 64 N (x &&& M) fun D => if P D then g D else 0 := by
  have hb : ∀ D < N, (0 : ℤ) ≤ (if P D then 2 ^ 64 - 1 else 0) := fun D _ => by split_ifs <;> norm_num
  have hb' : ∀ D < N, (if P D then (2 : ℤ) ^ 64 - 1 else 0) < 2 ^ 64 := fun D _ => by split_ifs <;> norm_num
  have hN := natsum_pack 64 N fun D => if P D then (g D).toNat else 0
  have e : x &&& M = ∑ i ∈ Finset.range N, (if P i then (g i).toNat else 0) * 2 ^ (64 * i) := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hlt : ∀ D < N, (if P D then (g D).toNat else 0) < 2 ^ 64 := fun D hD => by
      split_ifs
      · exact IsPack.toNat_lt (h1 D hD)
      · positivity
    rw [Nat.testBit_and, hx.testBit (by norm_num) h0 h1, IsPack.testBit (by norm_num) h hb hb', natsum_bit (by norm_num) _ N hlt]
    by_cases hi : i / 64 < N
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hP : P (i / 64) = true
      · have hm : i % 64 < 64 := Nat.mod_lt _ (by norm_num)
        have e2 : ((2 : ℤ) ^ 64 - 1).toNat = 2 ^ 64 - 1 := by rw [show (2 : ℤ) ^ 64 - 1 = ((2 ^ 64 - 1 : ℕ) : ℤ) by norm_num, Int.toNat_natCast]
        simp only [hP, if_true]
        rw [e2, Nat.testBit_two_pow_sub_one]
        simp [hm]
      · simp only [hP, if_false, Bool.false_eq_true, Int.toNat_zero, Nat.zero_testBit, Bool.and_false]
    · simp only [hi, decide_false, Bool.false_and]
  rw [e]
  refine hN.congr fun D hD => ?_
  split_ifs
  · exact Int.toNat_of_nonneg (h0 D hD)
  · rfl
set_option maxRecDepth 100000 in
theorem Lm.meet (h : Lm N P M) (h' : Lm N Q M') : Lm N (fun D => P D && Q D) (M &&& M') := by
  refine IsPack.congr (h'.land h (fun D _ => by split_ifs <;> norm_num) (fun D _ => by split_ifs <;> norm_num)) fun D _ => ?_
  beta_reduce
  rcases hp : P D with _ | _ <;> rcases hq : Q D with _ | _ <;> simp
set_option maxRecDepth 100000 in
theorem fullL (N : ℕ) : IsPack 64 N (2 ^ (64 * N) - 1) fun _ => 2 ^ 64 - 1 := by
  have h := rep_mul (w := 64) (by norm_num) N
  have h2 := pz_const (w := 64) (by norm_num) N (2 ^ 64 - 1)
  show ((2 ^ (64 * N) - 1 : ℕ) : ℤ) = pz 64 N _
  rw [h2, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]
  push_cast
  linarith
set_option maxRecDepth 100000 in
theorem Lm.full (N : ℕ) : Lm N (fun _ => true) (2 ^ (64 * N) - 1) := IsPack.congr (fullL N) fun _ _ => (if_pos rfl).symm
set_option maxRecDepth 100000 in
theorem Lm.compl (h : Lm N P M) : Lm N (fun D => !P D) (2 ^ (64 * N) - 1 - M) := by
  refine IsPack.congr (IsPack.sub (fullL N) h fun D _ => ?_) fun D _ => ?_
  · beta_reduce; split_ifs <;> norm_num
  · beta_reduce; rcases hp : P D with _ | _ <;> simp
set_option maxRecDepth 100000 in
theorem bitM_Lm {n q c : ℕ} (hq : 0 < q) (hc : 8 * n = q * c) : Lm (16 * n) (fun D => decide (q ≤ D % (2 * q))) (bitM n q) := by
  have e : bitM n q = rep (2 * q * 64) c * (0 + (2 ^ (64 * q) - 1) * 2 ^ (64 * q)) := by
    show Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 q)) 1) (Nat.mul 64 q)) (repS (Nat.mul 128 q) (Nat.div (Nat.mul 8 n) q)) = _
    rw [repS_eq]
    show (((1 <<< (64 * q)) - 1) <<< (64 * q)) * rep (128 * q) (8 * n / q) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, hc, Nat.mul_div_cancel_left _ hq, zero_add, mul_comm, show 128 * q = 2 * q * 64 by ring]
  have h1 : IsPack 64 (q + q) (0 + (2 ^ (64 * q) - 1) * 2 ^ (64 * q)) _ := (zero_pack 64 q).append (Lm.full q)
  rw [← two_mul] at h1
  have h2 := (rep_pack (w := 2 * q * 64) (by omega) c).nest h1
  show IsPack 64 (16 * n) (bitM n q) _
  rw [e, show 16 * n = 2 * q * c by rw [mul_assoc, ← hc]; ring]
  refine h2.congr fun D _ => ?_
  by_cases h : D % (2 * q) < q
  · have h' : ¬ q ≤ D % (2 * q) := by omega
    simp [h, h']
  · have h' : q ≤ D % (2 * q) := by omega
    simp [h, h']
set_option maxRecDepth 100000 in
def wB (n p D : ℕ) : Bool := Nat.ble (n * p) (D % (2 * (n * p)))
set_option maxRecDepth 100000 in
def bB (p D : ℕ) : Bool := Nat.ble p (D % (2 * p))
set_option maxRecDepth 100000 in
def upB (n p D : ℕ) : Bool := !wB n p D && bB p D
set_option maxRecDepth 100000 in
def dnB (n p D : ℕ) : Bool := wB n p D && !bB p D
set_option maxRecDepth 100000 in
def srcB (n p D : ℕ) : ℕ := if upB n p D then D + p * (n - 1) else if dnB n p D then D - p * (n - 1) else D
set_option maxRecDepth 100000 in
def SwOK (n p : ℕ) : Prop := (∀ D < 16 * n, upB n p D = true → D + p * (n - 1) < 16 * n ∧ dnB n p (D + p * (n - 1)) = true) ∧
  ∀ D < 16 * n, dnB n p D = true → p * (n - 1) ≤ D ∧ upB n p (D - p * (n - 1)) = true
set_option maxRecDepth 100000 in
theorem swap1_pack {n p c c' : ℕ} (hp : 0 < p) (hn : 0 < n) (hc : 8 * n = n * p * c) (hc' : 8 * n = p * c') (ok : SwOK n p) (hx : IsPack 64 (16 * n) x g)
    (h0 : ∀ D < 16 * n, 0 ≤ g D) (h1 : ∀ D < 16 * n, g D < 2 ^ 64) : IsPack 64 (16 * n) (swap1 (swOf n p) x) fun D => g (srcB n p D) := by
  set δ := p * (n - 1) with hδ
  have hW : Lm (16 * n) (wB n p) (bitM n (n * p)) := (bitM_Lm (Nat.mul_pos hn hp) hc).congr fun D _ => by
    unfold wB; rcases Nat.lt_or_ge (D % (2 * (n * p))) (n * p) with h | h
    · rw [decide_eq_false (by omega)]; exact (Bool.eq_false_iff.2 fun h' => by have := Nat.le_of_ble_eq_true h'; omega).symm
    · rw [decide_eq_true h]; exact (Nat.ble_eq_true_of_le h).symm
  have hB : Lm (16 * n) (bB p) (bitM n p) := (bitM_Lm hp hc').congr fun D _ => by
    unfold bB; rcases Nat.lt_or_ge (D % (2 * p)) p with h | h
    · rw [decide_eq_false (by omega)]; exact (Bool.eq_false_iff.2 fun h' => by have := Nat.le_of_ble_eq_true h'; omega).symm
    · rw [decide_eq_true h]; exact (Nat.ble_eq_true_of_le h).symm
  have hfull : Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1 = 2 ^ (64 * (16 * n)) - 1 := by
    show (1 <<< (1024 * n)) - 1 = _
    rw [Nat.shiftLeft_eq, one_mul, show 64 * (16 * n) = 1024 * n by ring]
  have hup : Lm (16 * n) (upB n p) (swOf n p).up := by
    have h := hW.compl.meet hB
    show Lm (16 * n) _ (Nat.land (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1) (bitM n (Nat.mul n p))) (bitM n p))
    rw [hfull]; exact h
  have hdn : Lm (16 * n) (dnB n p) (swOf n p).dn := by
    have h := hW.meet hB.compl
    show Lm (16 * n) _ (Nat.land (bitM n (Nat.mul n p)) (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1) (bitM n p)))
    rw [hfull]; exact h
  have hm0 : Lm (16 * n) (fun D => !upB n p D && !dnB n p D) (swOf n p).m0 := by
    have hx1 : ∀ D, ¬ (upB n p D = true ∧ dnB n p D = true) := fun D => by unfold upB dnB; rcases wB n p D with _ | _ <;> simp
    have h : IsPack 64 (16 * n) (2 ^ (64 * (16 * n)) - 1 - (swOf n p).up - (swOf n p).dn)
        (fun D => (2 ^ 64 - 1 - (if upB n p D = true then 2 ^ 64 - 1 else 0) : ℤ) - (if dnB n p D = true then 2 ^ 64 - 1 else 0)) := by
      refine IsPack.sub (IsPack.sub (fullL (16 * n)) hup fun D _ => ?_) hdn fun D _ => ?_
      · beta_reduce; split_ifs <;> norm_num
      · beta_reduce
        by_cases hu : upB n p D = true
        · rw [if_pos hu, if_neg fun hd => hx1 D ⟨hu, hd⟩]; norm_num
        · rw [if_neg hu]; split_ifs <;> norm_num
    show Lm (16 * n) _ (Nat.sub (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1) (swOf n p).up) (swOf n p).dn)
    rw [hfull]
    refine IsPack.congr h fun D _ => ?_
    beta_reduce
    by_cases hu : upB n p D = true
    · have hd : dnB n p D = false := by
        rcases hq : dnB n p D with _ | _
        · rfl
        · exact absurd ⟨hu, hq⟩ (hx1 D)
      rw [hu, hd]; norm_num
    · have hu' : upB n p D = false := by simpa using hu
      rcases hq : dnB n p D with _ | _ <;> rw [hu'] <;> norm_num
  have hd : (swOf n p).d = 64 * δ := rfl
  have a0 := hm0.land hx h0 h1
  have a1 := hup.land hx h0 h1
  have a2 := hdn.land hx h0 h1
  have b1 : ∀ D < 16 * n, (0 : ℤ) ≤ (if dnB n p D then g D else 0) := fun D hD => by split_ifs; exacts [h0 D hD, le_rfl]
  have b2 : ∀ D < 16 * n, (if dnB n p D then g D else 0) < (2 : ℤ) ^ 64 := fun D hD => by split_ifs; exacts [h1 D hD, by norm_num]
  have c1 := (zero_pack 64 δ).append a1
  have c0 := a0.pad (Nat.le_add_left (16 * n) δ)
  have c2 := (a2.dropz b1 b2 δ).pad (Nat.le_add_left (16 * n) δ)
  have e : swap1 (swOf n p) x = (x &&& (swOf n p).m0) + (0 + (x &&& (swOf n p).up) * 2 ^ (64 * δ)) + ((x &&& (swOf n p).dn) >>> (64 * δ)) := by
    show ((x &&& (swOf n p).m0) + ((x &&& (swOf n p).up) <<< (swOf n p).d)) + ((x &&& (swOf n p).dn) >>> (swOf n p).d) = _
    rw [hd, Nat.shiftLeft_eq, zero_add]
  have hs := (c0.add c1).add c2
  rw [← e] at hs
  have key : ∀ D < δ + 16 * n, (if D < 16 * n then (if (!upB n p D && !dnB n p D) = true then g D else 0) else 0) +
      (if D < δ then 0 else (if upB n p (D - δ) = true then g (D - δ) else 0)) +
      (if D < 16 * n then (if δ + D < 16 * n then (if dnB n p (δ + D) = true then g (δ + D) else 0) else 0) else 0) = if D < 16 * n then g (srcB n p D) else 0 := by
    intro D hD
    have hx1 : ¬ (upB n p D = true ∧ dnB n p D = true) := by unfold upB dnB; cases wB n p D <;> simp
    have r1 : D < 16 * n → ((δ ≤ D ∧ upB n p (D - δ) = true) ↔ dnB n p D = true) := fun h => by
      constructor
      · rintro ⟨h2, h3⟩
        have := (ok.1 (D - δ) (by omega) h3).2
        rwa [show D - δ + p * (n - 1) = D by omega] at this
      · exact fun h2 => ok.2 D h h2
    have r2 : D < 16 * n → ((δ + D < 16 * n ∧ dnB n p (δ + D) = true) ↔ upB n p D = true) := fun h => by
      constructor
      · rintro ⟨h2, h3⟩
        have := (ok.2 (δ + D) h2 h3).2
        rwa [show δ + D - p * (n - 1) = D by omega] at this
      · intro h2
        have := ok.1 D h h2
        rwa [show D + p * (n - 1) = δ + D by omega] at this
    by_cases h : D < 16 * n
    · simp only [if_pos h]
      by_cases hu : upB n p D = true
      · have hdF : dnB n p D = false := by
          rcases hq : dnB n p D with _ | _
          · rfl
          · exact absurd ⟨hu, hq⟩ hx1
        obtain ⟨u1, u2⟩ := (r2 h).2 hu
        have hno : ¬ (δ ≤ D ∧ upB n p (D - δ) = true) := fun hc => by have := (r1 h).1 hc; rw [hdF] at this; exact Bool.false_ne_true this
        have hs2 : srcB n p D = δ + D := by unfold srcB; rw [if_pos hu]; omega
        rw [hs2, if_pos u1, if_pos u2]
        have : (if D < δ then (0 : ℤ) else (if upB n p (D - δ) = true then g (D - δ) else 0)) = 0 := by
          by_cases hD2 : D < δ
          · rw [if_pos hD2]
          · rw [if_neg hD2, if_neg fun hc => hno ⟨by omega, hc⟩]
        rw [this, hu]; simp
      · have huF : upB n p D = false := by simpa using hu
        have hno2 : (if δ + D < 16 * n then (if dnB n p (δ + D) = true then g (δ + D) else 0) else (0 : ℤ)) = 0 := by
          by_cases hD2 : δ + D < 16 * n
          · rw [if_pos hD2, if_neg fun hc => hu ((r2 h).1 ⟨hD2, hc⟩)]
          · rw [if_neg hD2]
        rw [hno2]
        by_cases hdT : dnB n p D = true
        · obtain ⟨v1, v2⟩ := (r1 h).2 hdT
          have hs2 : srcB n p D = D - δ := by unfold srcB; rw [if_neg hu, if_pos hdT]
          rw [hs2, if_neg (by omega : ¬ D < δ), if_pos v2, huF, hdT]; simp
        · have hdF : dnB n p D = false := by simpa using hdT
          have hs2 : srcB n p D = D := by unfold srcB; rw [if_neg hu, if_neg hdT]
          have : (if D < δ then (0 : ℤ) else (if upB n p (D - δ) = true then g (D - δ) else 0)) = 0 := by
            by_cases hD2 : D < δ
            · rw [if_pos hD2]
            · rw [if_neg hD2, if_neg fun hc => hdT ((r1 h).1 ⟨by omega, hc⟩)]
          rw [hs2, this, huF, hdF]; simp
    · simp only [if_neg h]
      by_cases hD2 : D < δ
      · rw [if_pos hD2]; ring
      · have : ¬ upB n p (D - δ) = true := fun hc => by have := (ok.1 (D - δ) (by omega) hc).1; omega
        rw [if_neg hD2, if_neg this]; ring
  have hs' := hs.congr (g := fun D => if D < 16 * n then g (srcB n p D) else 0) fun D hD => key D hD
  have ht := hs'.trunc (n := 16 * n) (by omega) fun i hi _ => if_neg (by omega)
  exact ht.congr fun D hD => if_pos hD
end E99Hoop.Slim.W4
end
