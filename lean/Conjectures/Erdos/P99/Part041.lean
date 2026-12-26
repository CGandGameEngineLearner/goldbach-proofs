import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part037
import Conjectures.Erdos.P99.Part038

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

section -- E99Hoop.Sound.Fourth
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
namespace TurnH
structure Chain4 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F F1 F2 F3 F4 : ℝ → G) : Prop where
  d1 : ∀ s : ℝ, HasDerivAt F (F1 s) s
  d2 : ∀ s : ℝ, HasDerivAt F1 (F2 s) s
  d3 : ∀ s : ℝ, HasDerivAt F2 (F3 s) s
  d4 : ∀ s : ℝ, HasDerivAt F3 (F4 s) s
theorem Chain4.iteratedDeriv_four {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F F1 F2 F3 F4 : ℝ → G} (h : Chain4 F F1 F2 F3 F4) :
    iteratedDeriv 4 F = F4 := by
  have e1 : deriv F = F1 := funext fun s => (h.d1 s).deriv
  have e2 : deriv F1 = F2 := funext fun s => (h.d2 s).deriv
  have e3 : deriv F2 = F3 := funext fun s => (h.d3 s).deriv
  have e4 : deriv F3 = F4 := funext fun s => (h.d4 s).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero, e1, e2, e3, e4]
theorem Chain4.add {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F F1 F2 F3 F4 H H1 H2 H3 H4 : ℝ → G} (h : Chain4 F F1 F2 F3 F4)
    (k : Chain4 H H1 H2 H3 H4) : Chain4 (fun s : ℝ => F s + H s) (fun s : ℝ => F1 s + H1 s) (fun s : ℝ => F2 s + H2 s)
      (fun s : ℝ => F3 s + H3 s) (fun s : ℝ => F4 s + H4 s) :=
  ⟨fun s => (h.d1 s).add (k.d1 s), fun s => (h.d2 s).add (k.d2 s), fun s => (h.d3 s).add (k.d3 s), fun s => (h.d4 s).add (k.d4 s)⟩
def D (k y : R2d) : ℂ := ((2 * π * inner ℝ k y : ℝ) : ℂ) * Complex.I
theorem D_neg (k y : R2d) : D k (-y) = -D k y := by
  rw [D, D, inner_neg_right, mul_neg, Complex.ofReal_neg, neg_mul]
theorem norm_D_le (k y : R2d) : ‖D k y‖ ≤ 2 * (π * ‖k‖) * ‖y‖ := abs_two_pi_inner_le k y
theorem hasDerivAt_D (k : R2d) {Z : ℝ → R2d} {z : R2d} {s : ℝ} (h : HasDerivAt Z z s) : HasDerivAt (fun x : ℝ => D k (Z x)) (D k z) s := by
  have h1 : HasDerivAt (fun x : ℝ => inner ℝ k (Z x)) (inner ℝ k z) s := by
    simpa using (hasDerivAt_const s k).inner ℝ h
  exact ((h1.const_mul (2 * π)).ofReal_comp).mul_const Complex.I
theorem hasDerivAt_lin (c₀ c₁ s : ℝ) : HasDerivAt (fun x : ℝ => c₀ + c₁ * x) c₁ s := by
  simpa using ((hasDerivAt_id s).const_mul c₁).const_add c₀
theorem hasDerivAt_wt_lin (w : WaveCoef) (t₀ σ : ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => ((σ ^ j : ℝ) : ℂ) * iteratedDeriv j (wt w) (t₀ + σ * x))
      (((σ ^ (j + 1) : ℝ) : ℂ) * iteratedDeriv (j + 1) (wt w) (t₀ + σ * s)) s := by
  have h := ((hasDerivAt_wt w j (t₀ + σ * s)).scomp s (hasDerivAt_lin t₀ σ s)).const_mul ((σ ^ j : ℝ) : ℂ)
  refine h.congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring
theorem wave_turn (w : WaveCoef) (m : R2d) (t₀ φ : ℝ) {σ τ r : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1) (hr : 0 ≤ r) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => (w.W (e (t₀ + σ * s)) * w.E (m + r • e (φ + τ * s))).re) F1 F2 F3 F4 ∧ ∀ s : ℝ, |F4 s| ≤
      (π * ‖w.k‖) ^ 0 * ‖iteratedDeriv 4 (wt w) (t₀ + σ * s)‖ +
      4 * (2 * r) * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 3 (wt w) (t₀ + σ * s)‖) +
      6 * ((2 * r) ^ 2 * ((π * ‖w.k‖) ^ 2 * ‖iteratedDeriv 2 (wt w) (t₀ + σ * s)‖) +
        (2 * r) * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 2 (wt w) (t₀ + σ * s)‖)) +
      4 * ((2 * r) ^ 3 * ((π * ‖w.k‖) ^ 3 * ‖iteratedDeriv 1 (wt w) (t₀ + σ * s)‖) +
        3 * (2 * r) ^ 2 * ((π * ‖w.k‖) ^ 2 * ‖iteratedDeriv 1 (wt w) (t₀ + σ * s)‖) +
        (2 * r) * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 1 (wt w) (t₀ + σ * s)‖)) +
      ((2 * r) ^ 4 * ((π * ‖w.k‖) ^ 4 * ‖iteratedDeriv 0 (wt w) (t₀ + σ * s)‖) +
        6 * (2 * r) ^ 3 * ((π * ‖w.k‖) ^ 3 * ‖iteratedDeriv 0 (wt w) (t₀ + σ * s)‖) +
        7 * (2 * r) ^ 2 * ((π * ‖w.k‖) ^ 2 * ‖iteratedDeriv 0 (wt w) (t₀ + σ * s)‖) +
        (2 * r) * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 0 (wt w) (t₀ + σ * s)‖)) := by
  have hττ : τ * τ = 1 := by rw [← abs_mul_abs_self, hτ, one_mul]
  set U : ℕ → ℝ → ℂ := fun j x => ((σ ^ j : ℝ) : ℂ) * iteratedDeriv j (wt w) (t₀ + σ * x) with hU
  have dU : ∀ (j : ℕ) (s : ℝ), HasDerivAt (U j) (U (j + 1) s) s := fun j s => hasDerivAt_wt_lin w t₀ σ j s
  have nU : ∀ (j : ℕ) (s : ℝ), ‖U j s‖ = ‖iteratedDeriv j (wt w) (t₀ + σ * s)‖ := by
    intro j s
    rw [hU]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, hσ, one_pow, one_mul]
  set G : ℝ → ℂ := fun x => w.E (m + r • e (φ + τ * x)) with hG
  set A : ℝ → ℂ := fun x => D w.k ((r * τ) • J (e (φ + τ * x))) with hA
  set B : ℝ → ℂ := fun x => D w.k (-(r • e (φ + τ * x))) with hB
  have dZ : ∀ s : ℝ, HasDerivAt (fun x : ℝ => r • e (φ + τ * x)) ((r * τ) • J (e (φ + τ * s))) s := by
    intro s
    refine (((hasDerivAt_e (φ + τ * s)).scomp s (hasDerivAt_lin φ τ s)).const_smul r).congr_deriv ?_
    rw [smul_smul]
  have dG : ∀ s : ℝ, HasDerivAt G (G s * A s) s := fun s => (hasDerivAt_D w.k ((dZ s).const_add m)).cexp
  have dA : ∀ s : ℝ, HasDerivAt A (B s) s := by
    intro s
    refine hasDerivAt_D w.k ((((hasDerivAt_J_e (φ + τ * s)).scomp s (hasDerivAt_lin φ τ s)).const_smul (r * τ)).congr_deriv ?_)
    rw [smul_smul, mul_assoc, hττ, mul_one, smul_neg]
  have dB : ∀ s : ℝ, HasDerivAt B (-A s) s := by
    intro s
    refine (hasDerivAt_D w.k (dZ s).neg).congr_deriv ?_
    rw [D_neg]
  have nG : ∀ s : ℝ, ‖G s‖ = 1 := fun s => w.norm_E _
  have nA : ∀ s : ℝ, ‖A s‖ ≤ 2 * r * (π * ‖w.k‖) := by
    intro s
    refine (norm_D_le _ _).trans (le_of_eq ?_)
    rw [norm_Je_mul, abs_mul, hτ, abs_of_nonneg hr]
    ring
  have nB : ∀ s : ℝ, ‖B s‖ ≤ 2 * r * (π * ‖w.k‖) := by
    intro s
    refine (norm_D_le _ _).trans (le_of_eq ?_)
    rw [norm_neg, norm_e_mul, abs_of_nonneg hr]
    ring
  set G2 : ℝ → ℂ := fun x => G x * (A x * A x + B x) with hG2
  set G3 : ℝ → ℂ := fun x => G x * (A x * A x * A x + 3 * (A x * B x) - A x) with hG3
  set G4 : ℝ → ℂ := fun x => G x * (A x * A x * A x * A x + 6 * (A x * A x * B x) + 3 * (B x * B x) - 4 * (A x * A x) - B x) with hG4
  have d1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => G x * A x) (G2 s) s := by
    intro s
    refine ((dG s).mul (dA s)).congr_deriv ?_
    rw [hG2]
    ring
  have d2 : ∀ s : ℝ, HasDerivAt G2 (G3 s) s := by
    intro s
    refine ((dG s).mul (((dA s).mul (dA s)).add (dB s))).congr_deriv ?_
    rw [hG3]
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  have d3 : ∀ s : ℝ, HasDerivAt G3 (G4 s) s := by
    intro s
    refine ((dG s).mul (((((dA s).mul (dA s)).mul (dA s)).add (((dA s).mul (dB s)).const_mul 3)).sub (dA s))).congr_deriv ?_
    rw [hG4]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  refine ⟨fun s => (U 1 s * G s + U 0 s * (G s * A s)).re,
    fun s => (U 2 s * G s + 2 * (U 1 s * (G s * A s)) + U 0 s * G2 s).re,
    fun s => (U 3 s * G s + 3 * (U 2 s * (G s * A s)) + 3 * (U 1 s * G2 s) + U 0 s * G3 s).re,
    fun s => (U 4 s * G s + 4 * (U 3 s * (G s * A s)) + 6 * (U 2 s * G2 s) + 4 * (U 1 s * G3 s) + U 0 s * G4 s).re,
    ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩, fun s => ?_⟩
  · have h := hasDerivAt_re ((dU 0 s).mul (dG s))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [hU, hG, Pi.mul_apply, pow_zero, Complex.ofReal_one, one_mul, iteratedDeriv_zero]
    rfl
  · refine hasDerivAt_re ((((dU 1 s).mul (dG s)).add ((dU 0 s).mul (d1 s))).congr_deriv ?_)
    ring
  · refine hasDerivAt_re (((((dU 2 s).mul (dG s)).add (((dU 1 s).mul (d1 s)).const_mul 2)).add ((dU 0 s).mul (d2 s))).congr_deriv ?_)
    ring
  · refine hasDerivAt_re ((((((dU 3 s).mul (dG s)).add (((dU 2 s).mul (d1 s)).const_mul 3)).add (((dU 1 s).mul (d2 s)).const_mul 3)).add
      ((dU 0 s).mul (d3 s))).congr_deriv ?_)
    ring
  · refine (Complex.abs_re_le_norm _).trans ?_
    have a0 := nG s
    have a1 := nA s
    have a2 := nB s
    rw [← nU 0 s, ← nU 1 s, ← nU 2 s, ← nU 3 s, ← nU 4 s]
    have hK : 0 ≤ π * ‖w.k‖ := by have := Real.pi_pos; positivity
    simp only [hG2, hG3, hG4]
    generalize U 0 s = u0
    generalize U 1 s = u1
    generalize U 2 s = u2
    generalize U 3 s = u3
    generalize U 4 s = u4
    generalize G s = g at *
    generalize A s = a at *
    generalize B s = b at *
    generalize π * ‖w.k‖ = K at *
    generalize hx : 2 * r * K = x at *
    have hx0 : 0 ≤ x := by rw [← hx]; positivity
    have aa : ‖a * a‖ ≤ x ^ 2 := by rw [norm_mul, sq]; gcongr
    have ab : ‖a * b‖ ≤ x ^ 2 := by rw [norm_mul, sq]; gcongr
    have bb : ‖b * b‖ ≤ x ^ 2 := by rw [norm_mul, sq]; gcongr
    have aaa : ‖a * a * a‖ ≤ x ^ 3 := by rw [norm_mul, pow_succ]; gcongr
    have aab : ‖a * a * b‖ ≤ x ^ 3 := by rw [norm_mul, pow_succ]; gcongr
    have aaaa : ‖a * a * a * a‖ ≤ x ^ 4 := by rw [norm_mul, pow_succ]; gcongr
    have n3 : ‖(3 : ℂ)‖ = 3 := by simp
    have n4 : ‖(4 : ℂ)‖ = 4 := by simp
    have n6 : ‖(6 : ℂ)‖ = 6 := by simp
    have p2 : ‖a * a + b‖ ≤ x ^ 2 + x := (norm_add_le _ _).trans (add_le_add aa a2)
    have p3 : ‖a * a * a + 3 * (a * b) - a‖ ≤ x ^ 3 + 3 * x ^ 2 + x := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add aaa ?_)) a1)
      rw [norm_mul, n3]
      linarith
    have p4 : ‖a * a * a * a + 6 * (a * a * b) + 3 * (b * b) - 4 * (a * a) - b‖ ≤ x ^ 4 + 6 * x ^ 3 + 3 * x ^ 2 + 4 * x ^ 2 + x := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add aaaa ?_)) ?_)) ?_)) a2)
      · rw [norm_mul, n6]
        linarith
      · rw [norm_mul, n3]
        linarith
      · rw [norm_mul, n4]
        linarith
    have q0 : ‖u4 * g‖ ≤ ‖u4‖ := by rw [norm_mul, a0, mul_one]
    have q1 : ‖4 * (u3 * (g * a))‖ ≤ 4 * (‖u3‖ * x) := by
      rw [norm_mul, norm_mul, norm_mul, a0, one_mul, n4]
      gcongr
    have q2 : ‖6 * (u2 * (g * (a * a + b)))‖ ≤ 6 * (‖u2‖ * (x ^ 2 + x)) := by
      rw [norm_mul, norm_mul, norm_mul, a0, one_mul, n6]
      gcongr
    have q3 : ‖4 * (u1 * (g * (a * a * a + 3 * (a * b) - a)))‖ ≤ 4 * (‖u1‖ * (x ^ 3 + 3 * x ^ 2 + x)) := by
      rw [norm_mul, norm_mul, norm_mul, a0, one_mul, n4]
      gcongr
    have q4 : ‖u0 * (g * (a * a * a * a + 6 * (a * a * b) + 3 * (b * b) - 4 * (a * a) - b))‖ ≤
        ‖u0‖ * (x ^ 4 + 6 * x ^ 3 + 3 * x ^ 2 + 4 * x ^ 2 + x) := by
      rw [norm_mul, norm_mul, a0, one_mul]
      gcongr
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add q0 q1)) q2)) q3)) q4).trans (le_of_eq ?_))
    rw [← hx]
    ring
theorem stepU_chain {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (m : R2d) (t₀ φ : ℝ) {σ τ r : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1)
    (hr : 0 ≤ r) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => stepU ws (t₀ + σ * s) (m + r • e (φ + τ * s))) F1 F2 F3 F4 ∧ ∀ s : ℝ, |F4 s| ≤ C.d4 r := by
  have key : ∀ ws : List WaveCoef, ∃ F1 F2 F3 F4 : ℝ → ℝ, Chain4 (fun s : ℝ => stepU ws (t₀ + σ * s) (m + r • e (φ + τ * s))) F1 F2 F3 F4 ∧
      ∀ s : ℝ, |F4 s| ≤ derivSum ws 4 0 (t₀ + σ * s) + 4 * (2 * r) * derivSum ws 3 1 (t₀ + σ * s) +
        6 * ((2 * r) ^ 2 * derivSum ws 2 2 (t₀ + σ * s) + (2 * r) * derivSum ws 2 1 (t₀ + σ * s)) +
        4 * ((2 * r) ^ 3 * derivSum ws 1 3 (t₀ + σ * s) + 3 * (2 * r) ^ 2 * derivSum ws 1 2 (t₀ + σ * s) +
          (2 * r) * derivSum ws 1 1 (t₀ + σ * s)) +
        ((2 * r) ^ 4 * derivSum ws 0 4 (t₀ + σ * s) + 6 * (2 * r) ^ 3 * derivSum ws 0 3 (t₀ + σ * s) +
          7 * (2 * r) ^ 2 * derivSum ws 0 2 (t₀ + σ * s) + (2 * r) * derivSum ws 0 1 (t₀ + σ * s)) := by
    intro ws
    induction ws with
    | nil =>
      refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ⟨fun s => ?_, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0,
        fun s => hasDerivAt_const s 0⟩, fun s => by simp [derivSum]⟩
      simpa [stepU] using hasDerivAt_const s (0 : ℝ)
    | cons w ws ih =>
      obtain ⟨F1, F2, F3, F4, hF, hb⟩ := ih
      obtain ⟨G1, G2, G3, G4, hG, hg⟩ := wave_turn w m t₀ φ hσ hτ hr
      refine ⟨_, _, _, _, by simpa only [stepU, List.map_cons, List.sum_cons] using hG.add hF, fun s => ?_⟩
      refine (abs_add_le _ _).trans ((add_le_add (hg s) (hb s)).trans (le_of_eq ?_))
      simp only [derivSum_eq, List.map_cons, List.sum_cons]
      ring
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := key ws
  refine ⟨F1, F2, F3, F4, hc, fun s => (hb s).trans ?_⟩
  rw [StepConst.d4]
  gcongr
  · exact hF.k40 _
  · exact hF.k31 _
  · exact hF.k22 _
  · exact hF.k21 _
  · exact hF.k13 _
  · exact hF.k12 _
  · exact hF.k11 _
  · exact hF.k04 _
  · exact hF.k03 _
  · exact hF.k02 _
  · exact hF.k01 _
theorem contDiff_E (w : WaveCoef) {n : WithTop ℕ∞} : ContDiff ℝ n w.E := by
  have h1 : ContDiff ℝ n fun z : R2d => ((2 * π * inner ℝ w.k z : ℝ) : ℂ) :=
    contDiff_ofReal'.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))
  exact (h1.mul contDiff_const).cexp
theorem contDiff_stepU (ws : List WaveCoef) {n : WithTop ℕ∞} {T : ℝ → ℝ} {Y : ℝ → R2d} (hT : ContDiff ℝ n T) (hY : ContDiff ℝ n Y) :
    ContDiff ℝ n fun s : ℝ => stepU ws (T s) (Y s) := by
  induction ws with
  | nil => simpa [stepU] using contDiff_const
  | cons w ws ih =>
    have h1 : ContDiff ℝ n fun s : ℝ => (w.W (e (T s)) * w.E (Y s)).re :=
      Complex.reCLM.contDiff.comp (((contDiff_wt w).comp hT).mul ((contDiff_E w).comp hY))
    simpa only [stepU, List.map_cons, List.sum_cons] using h1.add ih
end TurnH
theorem stepU_turn {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (m : R2d) (t₀ φ : ℝ) {σ τ r : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1) (hr : 0 ≤ r) :
    ContDiff ℝ 4 (fun s : ℝ => stepU ws (t₀ + σ * s) (m + r • e (φ + τ * s))) ∧
      ∀ s : ℝ, |iteratedDeriv 4 (fun s : ℝ => stepU ws (t₀ + σ * s) (m + r • e (φ + τ * s))) s| ≤ C.d4 r := by
  constructor
  · have h1 : ContDiff ℝ 4 fun s : ℝ => e (φ + τ * s) := contDiff_e.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have h2 : ContDiff ℝ 4 fun s : ℝ => r • e (φ + τ * s) := h1.const_smul r
    exact TurnH.contDiff_stepU ws (contDiff_const.add (contDiff_const.mul contDiff_id)) (contDiff_const.add h2)
  · obtain ⟨F1, F2, F3, F4, hc, hb⟩ := TurnH.stepU_chain hF m t₀ φ hσ hτ hr
    rw [hc.iteratedDeriv_four]
    exact hb
end
end E99Hoop.Sound
end

section -- E99Hoop.Sound.Position
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
namespace Pos
def ep (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)
theorem ep_add (x y : ℝ) : ep (x + y) = ep x * ep y := by
  rw [ep, ep, ep, ← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem ep_zero : ep 0 = 1 := by simp [ep]
theorem ep_conj (x : ℝ) : (starRingEnd ℂ) (ep x) = ep (-x) := by
  rw [ep, ep, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring
theorem ep_nat_mul (n : ℕ) (x : ℝ) : ep (n * x) = ep x ^ n := by
  rw [ep, ep, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem ep_eq_one_iff (x : ℝ) : ep x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [ep, Complex.exp_eq_one_iff]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((2 * π * x : ℝ) : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]
      push_cast
      ring
    have h2 : 2 * π * x = n * (2 * π) := by exact_mod_cast h1
    exact mul_left_cancel₀ hpi (by rw [h2]; ring)
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩
theorem sum_ep (n : ℤ) (h : n.natAbs < 48) : ∑ i ∈ Finset.range 48, ep (n * ((i : ℝ) / 48)) = if n = 0 then 48 else 0 := by
  split_ifs with h0
  · subst h0
    simp [ep_zero]
  · have h1 : ∀ i ∈ Finset.range 48, ep (n * ((i : ℝ) / 48)) = ep ((n : ℝ) / 48) ^ i := fun i _ => by
      rw [← ep_nat_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl h1]
    have h2 : ep ((n : ℝ) / 48) ≠ 1 := by
      rw [Ne, ep_eq_one_iff]
      rintro ⟨m, hm⟩
      have h3 : (n : ℝ) = 48 * m := by
        rw [← hm]
        ring
      have h4 : n = 48 * m := by exact_mod_cast h3
      omega
    have h5 : ep ((n : ℝ) / 48) ^ 48 = 1 := by
      rw [← ep_nat_mul, ep_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    have h6 := geom_sum_mul (ep ((n : ℝ) / 48)) 48
    rw [h5, sub_self] at h6
    exact (mul_eq_zero.1 h6).resolve_right (sub_ne_zero.2 h2)
def num (n : ℕ) : ℤ := ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum
theorem kerB_num (n : ℕ) : kerB n = (num n : ℝ) / (num 0 : ℝ) := rfl
theorem num_zero_pos : 0 < num 0 := by
  rw [num]
  decide +kernel
theorem num_pairs (p : ℤ) (hp : p.natAbs ≤ 4) :
    (∑ j ∈ Finset.range 44, ∑ l ∈ Finset.range 44, if p - ((j : ℤ) - (l : ℤ)) = 0 then kerS.getD j 0 * kerS.getD l 0 else 0) = num p.natAbs := by
  have h : ∀ q ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ),
      (∑ j ∈ Finset.range 44, ∑ l ∈ Finset.range 44, if q - ((j : ℤ) - (l : ℤ)) = 0 then kerS.getD j 0 * kerS.getD l 0 else 0) =
        ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + q.natAbs) 0).sum := by decide +kernel
  refine h p ?_
  have h1 : -4 ≤ p ∧ p ≤ 4 := by omega
  obtain ⟨h2, h3⟩ := h1
  interval_cases p <;> simp
def amp (x : ℝ) : ℂ := ∑ j ∈ Finset.range 44, ((kerS.getD j 0 : ℤ) : ℂ) * ep (j * x)
def ker (x : ℝ) (i : ℕ) : ℝ := Complex.normSq (amp (x - (i : ℝ) / 48)) / (48 * (num 0 : ℝ))
theorem ker_nonneg (x : ℝ) (i : ℕ) : 0 ≤ ker x i := by
  have h : (0 : ℝ) < (num 0 : ℝ) := by exact_mod_cast num_zero_pos
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
theorem normSq_amp (u : ℝ) : ((Complex.normSq (amp u) : ℝ) : ℂ) =
    ∑ j ∈ Finset.range 44, ∑ l ∈ Finset.range 44, ((kerS.getD j 0 * kerS.getD l 0 : ℤ) : ℂ) * ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * u) := by
  rw [← Complex.mul_conj, amp, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_intCast, ep_conj, show (((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * u = j * u + -(l * u) by push_cast; ring, ep_add]
  push_cast
  ring
theorem pair_sum (p : ℤ) (hp : p.natAbs ≤ 4) (x : ℝ) {j l : ℕ} (hj : j < 44) (hl : l < 44) :
    ∑ i ∈ Finset.range 48, ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * (x - (i : ℝ) / 48)) * ep (p * ((i : ℝ) / 48)) =
      if p - ((j : ℤ) - (l : ℤ)) = 0 then 48 * ep (p * x) else 0 := by
  have h1 : ∀ i ∈ Finset.range 48, ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * (x - (i : ℝ) / 48)) * ep (p * ((i : ℝ) / 48)) =
      ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * x) * ep (((p - ((j : ℤ) - (l : ℤ)) : ℤ) : ℝ) * ((i : ℝ) / 48)) := fun i _ => by
    rw [← ep_add, ← ep_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_ep _ (by omega)]
  split_ifs with h
  · rw [show ((j : ℤ) - (l : ℤ)) = p by omega, mul_comm]
  · rw [mul_zero]
theorem ker_sum (p : ℤ) (hp : p.natAbs ≤ 4) (x : ℝ) :
    ∑ i ∈ Finset.range 48, (ker x i : ℂ) * ep (p * ((i : ℝ) / 48)) = (kerB p.natAbs : ℂ) * ep (p * x) := by
  have h0 : ((num 0 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast num_zero_pos.ne'
  have h1 : ∑ i ∈ Finset.range 48, ((Complex.normSq (amp (x - (i : ℝ) / 48)) : ℝ) : ℂ) * ep (p * ((i : ℝ) / 48)) =
      48 * ((num p.natAbs : ℤ) : ℂ) * ep (p * x) := by
    simp only [normSq_amp, Finset.sum_mul]
    rw [Finset.sum_comm, ← num_pairs p hp, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, pair_sum p hp x (Finset.mem_range.1 hj) (Finset.mem_range.1 hl)]
    split_ifs
    · ring
    · simp
  have h2 : ∀ i ∈ Finset.range 48, (ker x i : ℂ) * ep (p * ((i : ℝ) / 48)) =
      ((Complex.normSq (amp (x - (i : ℝ) / 48)) : ℝ) : ℂ) * ep (p * ((i : ℝ) / 48)) * (1 / (48 * ((num 0 : ℤ) : ℂ))) := fun i _ => by
    rw [ker]
    push_cast
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, h1, kerB_num]
  push_cast
  field_simp
theorem ker_total (x : ℝ) : ∑ i ∈ Finset.range 48, ker x i = 1 := by
  have h0 : (num 0 : ℝ) ≠ 0 := by exact_mod_cast num_zero_pos.ne'
  have h := ker_sum 0 (by norm_num) x
  simp only [Int.cast_zero, zero_mul, ep_zero, mul_one, Int.natAbs_zero] at h
  rw [kerB_num, div_self h0] at h
  exact_mod_cast h
theorem W_changed (w : WaveCoef) (u : R2d) : (changed w).W u = w.W u / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
  have h1 : (changed w).trigU u = w.trigU u / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
    rw [WaveCoef.trigU, WaveCoef.trigU, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [changed]
    ring
  rw [WaveCoef.W, WaveCoef.W, h1, k_changed]
  simp only [changed]
  ring
theorem E_changed (w : WaveCoef) (z : R2d) : (changed w).E z = w.E z := rfl
theorem chord_changed (w : WaveCoef) (α A ψ : ℝ) :
    (changed w).chord α A ψ = w.chord α A ψ / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) := by
  rw [WaveCoef.chord, WaveCoef.chord, WaveCoef.shape, WaveCoef.shape, W_changed, W_changed, E_changed, k_changed]
  ring
theorem E_ep (w : WaveCoef) (x y : ℝ) : w.E (x • e 0 + y • e (π / 3)) = ep (w.p * x) * ep (w.q * y) := by
  rw [w.E_cell, ← ep_add, ep]
theorem wave_mean (w : WaveCoef) (hp : w.p.natAbs ≤ 4) (hq : w.q.natAbs ≤ 4) (X : ℂ) (x y : ℝ) :
    ∑ i ∈ Finset.range 48, ∑ j ∈ Finset.range 48, ker x i * ker y j *
      (X / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) * w.E (gridPt i j)).re = (X * w.E (x • e 0 + y • e (π / 3))).re := by
  have hb1 : (kerB w.p.natAbs : ℂ) ≠ 0 := by exact_mod_cast (kerB_mem hp).1.ne'
  have hb2 : (kerB w.q.natAbs : ℂ) ≠ 0 := by exact_mod_cast (kerB_mem hq).1.ne'
  have h1 : ∑ i ∈ Finset.range 48, ∑ j ∈ Finset.range 48, ((ker x i * ker y j : ℝ) : ℂ) *
      (X / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) * w.E (gridPt i j)) = X * w.E (x • e 0 + y • e (π / 3)) := by
    have h2 : ∀ i ∈ Finset.range 48, ∀ j ∈ Finset.range 48, ((ker x i * ker y j : ℝ) : ℂ) *
        (X / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) * w.E (gridPt i j)) =
        X / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ) *
          (((ker x i : ℂ) * ep (w.p * ((i : ℝ) / 48))) * ((ker y j : ℂ) * ep (w.q * ((j : ℝ) / 48)))) := fun i _ j _ => by
      rw [gridPt, E_ep]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (h2 i hi)]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, ker_sum _ hp, ker_sum _ hq, E_ep]
    push_cast
    field_simp
  rw [← h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => (Complex.re_ofReal_mul _ _).symm
theorem table_mean (ws : List WaveCoef) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (α A₁ A₂ ω x y : ℝ) :
    ∑ i ∈ Finset.range 48, ∑ j ∈ Finset.range 48, ker x i * ker y j *
      circSum (tablePhi (ws.map changed)) (gridPt i j) ω α A₁ (π - A₁ - A₂) =
      circSum (tablePhi ws) (x • e 0 + y • e (π / 3)) ω α A₁ (π - A₁ - A₂) := by
  have hs : A₁ + A₂ + (π - A₁ - A₂) = π := by ring
  simp only [circSum_eq _ _ ω α A₁ A₂ (π - A₁ - A₂) hs]
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h1 := ih fun v hv => hws v (List.mem_cons_of_mem _ hv)
    obtain ⟨hp, hq⟩ := hws w List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [h1, ← wave_mean w hp hq _ x y]
    refine congrArg (· + _) ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [chord_changed, chord_changed, chord_changed, E_changed, ← add_div, ← add_div]
theorem exists_cell (O : R2d) : ∃ x y : ℝ, O = x • e 0 + y • e (π / 3) := by
  have h3 : √3 ≠ 0 := by positivity
  refine ⟨O 0 - O 1 / √3, 2 * O 1 / √3, ext2 ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_zero, Real.cos_pi_div_three]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_zero, Real.sin_pi_div_three]
    field_simp
    ring
end Pos
theorem positionLemma (ws : List WaveCoef) : PositionLemma ws := by
  intro hws α A₁ A₂ ω c h O
  obtain ⟨x, y, rfl⟩ := Pos.exists_cell O
  rw [← Pos.table_mean ws hws]
  calc _ ≤ ∑ i ∈ Finset.range 48, ∑ j ∈ Finset.range 48, Pos.ker x i * Pos.ker y j * c :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (h i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)) (mul_nonneg (Pos.ker_nonneg x i) (Pos.ker_nonneg y j))
    _ = c := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, Pos.ker_total, one_mul, mul_one]
end
end E99Hoop.Sound
end

section -- Erdos99Lean.Rim
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem sideLenIn_empty (A : Finset R2d) (F : Set ℂ) : sideLenIn A ∅ F = 0 := by
  unfold sideLenIn
  rw [Finset.filter_false_of_mem, Finset.sum_empty]
  intro e _ h
  exact Finset.notMem_empty _ (h e.out.1 (Sym2.out_fst_mem e))
theorem sideLenIn_eq_sideLen_of_bdry {A S : Finset R2d}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hbd : ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F,
      ∀ z ∈ e, Erdos99.toC.symm z ∈ S) :
    sideLenIn A S F = sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) F := by
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  unfold sideLenIn sideLen
  exact Finset.sum_filter_of_ne fun e he hne =>
    hbd e ((one_le_edgeSides_iff hPl he hF).1 (Nat.one_le_iff_ne_zero.2 hne))
theorem three_le_card_of_two_le_card_edges {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) (h : 2 ≤ E.card) : 3 ≤ V.card := by
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.1 h
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := fun h => hP.not_diag _ he1 (Sym2.mk_isDiag_iff.2 h)
      have hcd : c ≠ d := fun h => hP.not_diag _ he2 (Sym2.mk_isDiag_iff.2 h)
      have ha := hP.mem_V _ he1 a (Sym2.mem_mk_left a b)
      have hb := hP.mem_V _ he1 b (Sym2.mem_mk_right a b)
      have hc := hP.mem_V _ he2 c (Sym2.mem_mk_left c d)
      have hd := hP.mem_V _ he2 d (Sym2.mem_mk_right c d)
      have key : ∃ x ∈ V, x ≠ a ∧ x ≠ b := by
        by_cases hca : c = a
        · subst hca
          exact ⟨d, hd, fun h => hcd h.symm, fun hdb => hne (by rw [hdb])⟩
        · by_cases hcb : c = b
          · subst hcb
            exact ⟨d, hd, fun hda => hne (by rw [hda, Sym2.eq_swap]), fun h => hcd h.symm⟩
          · exact ⟨c, hc, hca, hcb⟩
      obtain ⟨x, hx, hxa, hxb⟩ := key
      have hsub : ({a, b, x} : Finset ℂ) ⊆ V := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have h3 : ({a, b, x} : Finset ℂ).card = 3 :=
        Finset.card_eq_three.2 ⟨a, b, x, hab, hxa.symm, hxb.symm, rfl⟩
      have := Finset.card_le_card hsub
      omega
theorem four_le_sideLen_of_bounded {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) {Y : Set ℂ} (hY : Y ∈ coreFaces A) (hb : Bornology.IsBounded Y) :
    4 ≤ sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y := by
  obtain ⟨f0, hf0, hf0b⟩ := exists_unbounded_unitFace (core A)
    (isSeparated_of_subset hsep (core_subset A))
  exact four_le_unitSideLen hsep htf (core_subset A) hf0 hY (fun h => hf0b (h ▸ hb))
theorem rim_coarea (A : Finset R2d) (R : ℝ) (hR : 0 < R) (hne : (deepCore A R).Nonempty) (K : ℝ)
    (hK : ∀ S : Finset R2d, S.Nonempty → deepCore A R ⊆ S → S ⊆ core A →
      (∀ p ∈ S, p ∉ diamPoints A) → K ≤ 2 * ((edgesLeaving A S).card : ℝ)) :
    R * K ≤ 2 * ((unitEdges A).card : ℝ) := by
  set ψ : R2d → ℝ := fun v => -Metric.infDist v (diamPoints A : Set R2d) with hψ
  have hψL : LipschitzWith 1 ψ := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [hψ, dist_neg_neg]
    exact (Metric.lipschitz_infDist_pt (diamPoints A : Set R2d)).dist_le_mul x y
  have hcut : ∀ r ∈ Set.Ioo (-R) 0, K / 2 ≤ ((edgesLeaving A (sublevelCore A ψ r)).card : ℝ) := by
    intro r hr
    have hsub : deepCore A R ⊆ sublevelCore A ψ r := by
      intro v hv
      have hv' := (mem_deepCore A R v).1 hv
      rw [mem_sublevelCore]
      refine ⟨hv'.1, ?_⟩
      show -Metric.infDist v (diamPoints A : Set R2d) < r
      linarith [hr.1, hv'.2]
    have hSC : sublevelCore A ψ r ⊆ core A := fun v hv => ((mem_sublevelCore A ψ r v).1 hv).1
    have hST : ∀ p ∈ sublevelCore A ψ r, p ∉ diamPoints A := by
      intro p hp hpT
      have h1 : -Metric.infDist p (diamPoints A : Set R2d) < r := ((mem_sublevelCore A ψ r p).1 hp).2
      rw [Metric.infDist_zero_of_mem (Finset.mem_coe.2 hpT)] at h1
      linarith [hr.2]
    have h := hK _ (hne.mono hsub) hsub hSC hST
    linarith
  have hint := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : -R ≤ (0 : ℝ))
    intervalIntegrable_const (intervalIntegrable_card_edgesLeaving A ψ (-R) 0) hcut
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, zero_add] at hint
  have hZ1 := coarea_sublevel A ψ hψL (-R) 0
  have hT : ((touchedEdges A ψ (-R) 0).card : ℝ) ≤ ((unitEdges A).card : ℝ) := by
    exact_mod_cast card_touchedEdges_le A ψ (-R) 0
  linarith
theorem IsPinned.rim_law_sides_sharp {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (R : ℝ) (hR : 0 < R) (hne : (deepCore A R).Nonempty) :
    R * (6 + (sideLenIn A (deepCore A R) F : ℝ)) ≤ 2 * ((unitEdges A).card : ℝ) := by
  refine rim_coarea A R hR hne _ fun S hS hsub hSC hST => ?_
  have h := hA.cut_ineq_one_face_sides hsep htf S hS hSC hST F hF
  have hmono : (sideLenIn A (deepCore A R) F : ℤ) ≤ (sideLenIn A S F : ℤ) := by
    exact_mod_cast sideLenIn_mono A hsub F
  have h' : (6 : ℤ) + (sideLenIn A (deepCore A R) F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
    linarith
  exact_mod_cast h'
theorem IsPinned.rim_law_sides {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hC : (core A).Nonempty) (R : ℝ) (hR : 0 < R) :
    (sideLenIn A (deepCore A R) F : ℝ) < 4 * ((core A).card : ℝ) / R := by
  have hU := card_unitEdges_add_two_le A hsep htf hC
  have hU' : ((unitEdges A).card : ℝ) + 2 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast hU
  have hC0 : (0 : ℝ) < ((core A).card : ℝ) := by exact_mod_cast hC.card_pos
  rw [lt_div_iff₀ hR]
  rcases (deepCore A R).eq_empty_or_nonempty with h0 | hne
  · rw [h0, sideLenIn_empty, Nat.cast_zero, zero_mul]
    linarith
  · have h := hA.rim_law_sides_sharp hsep htf hF R hR hne
    nlinarith
theorem IsFacePolygon.sideLenIn_deepCore {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hF : F ∈ coreFaces A) (R : ℝ) :
    sideLenIn A (deepCore A R) F = (sidesIn P (deepCore A R)).card :=
  hP.sideLenIn_eq hsep hF _
theorem IsPinned.rim_law_of_sides {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (R : ℝ) (hR : 0 < R) :
    ((sidesIn P (deepCore A R)).card : ℝ) < 4 * ((core A).card : ℝ) / R := by
  have hC : (core A).Nonempty := by
    have h1 := Finset.card_le_card hP.1
    rw [cVerts_card] at h1
    have h4 := hP.four_le_card hsep htf hF hb
    exact Finset.card_pos.1 (by omega)
  rw [← hP.sideLenIn_deepCore hsep hF R]
  exact hA.rim_law_sides hsep htf hF hC R hR
theorem IsPinned.rim_law_faces_sharp {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) (R : ℝ) (hR : 0 < R)
    (hne : (deepCore A R).Nonempty) :
    R * (6 + ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) - 4 * (𝓕.card : ℝ)) ≤
      2 * ((unitEdges A).card : ℝ) := by
  refine rim_coarea A R hR hne _ fun S hS hsub hSC hST => ?_
  have h := hA.cut_ineq_faces hsep htf S hS hSC hST 𝓕 h𝓕
  have hR' : ((6 + ∑ F ∈ 𝓕, (sideLenIn A S F : ℤ) - 4 * (𝓕.card : ℤ) : ℤ) : ℝ) ≤
      ((2 * ((edgesLeaving A S).card : ℤ) : ℤ) : ℝ) := Int.cast_le.2 h
  push_cast at hR'
  have hmono : ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) ≤ ∑ F ∈ 𝓕, (sideLenIn A S F : ℝ) :=
    Finset.sum_le_sum fun F _ => by exact_mod_cast sideLenIn_mono A hsub F
  linarith
theorem IsPinned.rim_law_faces {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) (hC : (core A).Nonempty)
    (R : ℝ) (hR : 0 < R) :
    ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) < 4 * ((core A).card : ℝ) / R + 4 * (𝓕.card : ℝ) := by
  have hU := card_unitEdges_add_two_le A hsep htf hC
  have hU' : ((unitEdges A).card : ℝ) + 2 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast hU
  have hC0 : (0 : ℝ) < ((core A).card : ℝ) := by exact_mod_cast hC.card_pos
  have hdiv : 0 < 4 * ((core A).card : ℝ) / R := div_pos (by linarith) hR
  have hF0 : (0 : ℝ) ≤ 4 * (𝓕.card : ℝ) := by positivity
  rcases (deepCore A R).eq_empty_or_nonempty with h0 | hne
  · rw [h0]
    simp only [sideLenIn_empty, Nat.cast_zero, Finset.sum_const_zero]
    linarith
  · have h := hA.rim_law_faces_sharp hsep htf 𝓕 h𝓕 R hR hne
    have hlt : ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) - 4 * (𝓕.card : ℝ) <
        4 * ((core A).card : ℝ) / R := by
      rw [lt_div_iff₀ hR]
      nlinarith
    linarith
theorem IsPinned.deep_faces_sharp {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (R : ℝ) (hR : 0 < R)
    (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        R < Metric.infDist (Erdos99.toC.symm z) (diamPoints A : Set R2d))
    (hne : 𝓨.Nonempty) :
    R * (6 + ∑ Y ∈ 𝓨,
      ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4)) ≤
      2 * ((unitEdges A).card : ℝ) := by
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  have hdeep : ∀ Y ∈ 𝓨, ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y,
      ∀ z ∈ e, Erdos99.toC.symm z ∈ deepCore A R := by
    intro Y hY e he z hz
    rw [mem_deepCore]
    refine ⟨Erdos99.mem_cVerts.1 (hPl.mem_V e (bdryEdges_subset _ Y he) z hz), (h𝓨 Y hY).2.2 e he z hz⟩
  have hsum : ∀ Y ∈ 𝓨, sideLenIn A (deepCore A R) Y =
      sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y :=
    fun Y hY => sideLenIn_eq_sideLen_of_bdry hsep (h𝓨 Y hY).1 (hdeep Y hY)
  obtain ⟨Y0, hY0⟩ := hne
  have hdne : (deepCore A R).Nonempty := by
    have h4 := four_le_sideLen_of_bounded hsep htf (h𝓨 Y0 hY0).1 (h𝓨 Y0 hY0).2.1
    have h2 := sideLen_le_two_mul_card_bdryEdges hPl (h𝓨 Y0 hY0).1
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega :
      0 < (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y0).card)
    exact ⟨_, hdeep Y0 hY0 e he e.out.1 (Sym2.out_fst_mem e)⟩
  have h := hA.rim_law_faces_sharp hsep htf 𝓨 (fun Y hY => (h𝓨 Y hY).1) R hR hdne
  have heq : ∑ Y ∈ 𝓨, (sideLenIn A (deepCore A R) Y : ℝ) =
      ∑ Y ∈ 𝓨, (sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) :=
    Finset.sum_congr rfl fun Y hY => by rw [hsum Y hY]
  rw [heq] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
theorem IsPinned.deep_faces {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (R : ℝ) (hR : 0 < R)
    (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        R < Metric.infDist (Erdos99.toC.symm z) (diamPoints A : Set R2d)) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 ((4 * ((core A).card : ℝ) - 8) / R - 6) := by
  rcases 𝓨.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    exact le_max_left _ _
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  have h := hA.deep_faces_sharp hsep htf R hR 𝓨 h𝓨 hne
  obtain ⟨Y0, hY0⟩ := hne
  have hC3 : 3 ≤ (core A).card := by
    have h4 := four_le_sideLen_of_bounded hsep htf (h𝓨 Y0 hY0).1 (h𝓨 Y0 hY0).2.1
    have h2 := sideLen_le_two_mul_card_bdryEdges hPl (h𝓨 Y0 hY0).1
    have h3 := Finset.card_le_card (bdryEdges_subset (Erdos99.cUnitEdges (core A)) Y0)
    have h5 := three_le_card_of_two_le_card_edges hPl (by omega)
    rwa [cVerts_card] at h5
  have hU := card_unitEdges_add_four_le A hsep htf hC3
  have hU' : ((unitEdges A).card : ℝ) + 4 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast hU
  refine le_max_of_le_right ?_
  rw [le_sub_iff_add_le, le_div_iff₀ hR]
  nlinarith
theorem IsPinned.deep_faces_lt {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (R : ℝ) (hR : 0 < R)
    (hC : (core A).Nonempty) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        R < Metric.infDist (Erdos99.toC.symm z) (diamPoints A : Set R2d)) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) <
      4 * ((core A).card : ℝ) / R := by
  have h := hA.deep_faces hsep htf R hR 𝓨 h𝓨
  have hC0 : (0 : ℝ) < ((core A).card : ℝ) := by exact_mod_cast hC.card_pos
  have hdiv : 0 < 4 * ((core A).card : ℝ) / R := div_pos (by linarith) hR
  have hlt : (4 * ((core A).card : ℝ) - 8) / R - 6 < 4 * ((core A).card : ℝ) / R := by
    have : (4 * ((core A).card : ℝ) - 8) / R < 4 * ((core A).card : ℝ) / R :=
      div_lt_div_of_pos_right (by linarith) hR
    linarith
  exact lt_of_le_of_lt h (max_lt hdiv hlt)
theorem IsNormalForm.rim_law_sides {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hC : (core A).Nonempty) (R : ℝ) (hR : 0 < R) :
    (sideLenIn A (deepCore A R) F : ℝ) < 4 * ((core A).card : ℝ) / R :=
  hA.isPinned.rim_law_sides hsep htf hF hC R hR
theorem IsNormalForm.rim_law_faces {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) (hC : (core A).Nonempty)
    (R : ℝ) (hR : 0 < R) :
    ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) < 4 * ((core A).card : ℝ) / R + 4 * (𝓕.card : ℝ) :=
  hA.isPinned.rim_law_faces hsep htf 𝓕 h𝓕 hC R hR
theorem IsNormalForm.deep_faces {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (R : ℝ) (hR : 0 < R)
    (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        R < Metric.infDist (Erdos99.toC.symm z) (diamPoints A : Set R2d)) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 ((4 * ((core A).card : ℝ) - 8) / R - 6) :=
  hA.isPinned.deep_faces hsep htf R hR 𝓨 h𝓨
theorem IsMinimalOptimum.rim_law_faces {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) (hC : (core A).Nonempty)
    (R : ℝ) (hR : 0 < R) :
    ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) < 4 * ((core A).card : ℝ) / R + 4 * (𝓕.card : ℝ) :=
  h.isNormalForm.rim_law_faces h.isOptimal.sep h.triangleFree 𝓕 h𝓕 hC R hR
theorem IsMinimalOptimum.deep_faces {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (R : ℝ) (hR : 0 < R) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        R < Metric.infDist (Erdos99.toC.symm z) (diamPoints A : Set R2d)) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 ((4 * ((core A).card : ℝ) - 8) / R - 6) :=
  h.isNormalForm.deep_faces h.isOptimal.sep h.triangleFree R hR 𝓨 h𝓨
end Erdos99Lean
end

section -- Erdos99Lean.Separation
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem toC_mem_segment_iff (a b y : R2d) :
    Erdos99.toC y ∈ segment ℝ (Erdos99.toC a) (Erdos99.toC b) ↔ y ∈ segment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, h⟩
    refine ⟨s, t, hs, ht, hst, Erdos99.toC.injective ?_⟩
    rw [map_add, map_smul, map_smul]
    exact h
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨s, t, hs, ht, hst, by rw [map_add, map_smul, map_smul]⟩
theorem toC_mem_convexHull_iff (X : Finset R2d) (x : R2d) :
    Erdos99.toC x ∈ convexHull ℝ (Erdos99.cVerts X : Set ℂ) ↔ x ∈ convexHull ℝ (X : Set R2d) := by
  have h := LinearMap.image_convexHull (Erdos99.toC.toLinearEquiv.toLinearMap) (X : Set R2d)
  have himg : (Erdos99.cVerts X : Set ℂ) =
      Erdos99.toC.toLinearEquiv.toLinearMap '' (X : Set R2d) := by
    unfold Erdos99.cVerts
    rw [Finset.coe_image]
    rfl
  rw [himg, ← h]
  constructor
  · rintro ⟨w, hw, hwx⟩
    have hwx' : Erdos99.toC w = Erdos99.toC x := hwx
    rw [Erdos99.toC.injective hwx'] at hw
    exact hw
  · intro hx
    exact ⟨x, hx, rfl⟩
theorem toC_mem_convexHull_cornersR (P : Finset ℂ) (x : R2d) :
    Erdos99.toC x ∈ convexHull ℝ (P : Set ℂ) ↔ x ∈ convexHull ℝ (cornersR P : Set R2d) := by
  have h := toC_mem_convexHull_iff (cornersR P) x
  have hc : Erdos99.cVerts (cornersR P) = P := Erdos99.cVerts_image_symm P
  rwa [hc] at h
theorem IsFacePolygon.closure_eq {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) :
    closure F = convexHull ℝ (P : Set ℂ) := by
  rw [hP.2.2.1, (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    (hP.nonempty_interior hF), (P.finite_toSet.isClosed_convexHull ℝ).closure_eq]
theorem IsFacePolygon.frontier_eq_hull_diff {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) :
    frontier F = convexHull ℝ (P : Set ℂ) \ interior (convexHull ℝ (P : Set ℂ)) := by
  rw [← closure_sdiff_interior, hP.closure_eq hF, hP.2.2.1, interior_interior]
theorem IsFacePolygon.frontier_eq_sides {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) :
    frontier F = {z : ℂ | ∃ a b : ℂ, Erdos99.IsCSide P a b ∧ z ∈ segment ℝ a b} := by
  rw [hP.frontier_eq_hull_diff hF]
  have hint := hP.nonempty_interior hF
  ext z
  constructor
  · rintro ⟨hzK, hzi⟩
    by_cases hzP : z ∈ P
    · have h3 : 3 ≤ (cornersR P).card := by
        rw [card_cornersR]
        exact Erdos99.three_le_card_of_interior hint
      have hzX : Erdos99.toC.symm z ∈ cornersR P := by
        rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
        exact hzP
      obtain ⟨w, hw⟩ := exists_isSide hP.inConvexPosition h3 _ hzX
      have hs := (isSide_iff_isCSide P _ _).1 hw
      rw [LinearIsometryEquiv.apply_symm_apply] at hs
      exact ⟨z, Erdos99.toC w, hs, left_mem_segment ℝ _ _⟩
    · obtain ⟨a, b, hs, hm⟩ := Erdos99.exists_side_of_frontier hint hzK hzi hzP
      exact ⟨a, b, hs, openSegment_subset_segment ℝ a b hm⟩
  · rintro ⟨a, b, hs, hz⟩
    refine ⟨(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hs.1))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hs.2.1)) hz, fun hzi => ?_⟩
    have h1 := Erdos99.side_pos hs hzi
    have h2 := Erdos99.wc_im_of_mem_segment hz
    linarith
theorem IsFacePolygon.mem_frontier_iff {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) (y : R2d) :
    Erdos99.toC y ∈ frontier F ↔ OnSide P y := by
  rw [hP.frontier_eq_sides hF, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, hs, hy⟩
    have ha : Erdos99.toC (Erdos99.toC.symm a) = a := LinearIsometryEquiv.apply_symm_apply _ a
    have hb : Erdos99.toC (Erdos99.toC.symm b) = b := LinearIsometryEquiv.apply_symm_apply _ b
    refine ⟨Erdos99.toC.symm a, Erdos99.toC.symm b, ?_, ?_⟩
    · rw [isSide_iff_isCSide, ha, hb]
      exact hs
    · rw [← toC_mem_segment_iff, ha, hb]
      exact hy
  · rintro ⟨a, b, hs, hy⟩
    exact ⟨Erdos99.toC a, Erdos99.toC b, (isSide_iff_isCSide P a b).1 hs,
      (toC_mem_segment_iff a b y).2 hy⟩
theorem IsFacePolygon.onSide_of_mem_frontier {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) {y : R2d}
    (hy : Erdos99.toC y ∈ frontier F) : OnSide P y :=
  (hP.mem_frontier_iff hF y).1 hy
theorem meets_frontier_of_isPreconnected {X : Type*} [TopologicalSpace X] {S t : Set X}
    (hS : IsPreconnected S) {a b : X} (ha : a ∈ S) (hat : a ∈ t) (hb : b ∈ S) (hbt : b ∉ t) :
    (S ∩ frontier t).Nonempty := by
  by_contra hno
  have hcover : S ⊆ interior t ∪ (closure t)ᶜ := by
    intro x hx
    by_cases hxi : x ∈ interior t
    · exact Or.inl hxi
    · refine Or.inr fun hxc => hno ⟨x, hx, ?_⟩
      rw [← closure_sdiff_interior]
      exact ⟨hxc, hxi⟩
  have hai : a ∈ interior t := by
    rcases hcover ha with h | h
    · exact h
    · exact absurd (subset_closure hat) h
  have hbc : b ∈ (closure t)ᶜ := by
    rcases hcover hb with h | h
    · exact absurd (interior_subset h) hbt
    · exact h
  obtain ⟨x, -, hx1, hx2⟩ := hS _ _ isOpen_interior isClosed_closure.isOpen_compl hcover
    ⟨a, ha, hai⟩ ⟨b, hb, hbc⟩
  exact hx2 (interior_subset_closure hx1)
noncomputable def coreDrawingR (A : Finset R2d) : Set R2d :=
  Erdos99.toC ⁻¹' EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
    (Erdos99.cUnitEdges (core A))
theorem mem_coreDrawingR (A : Finset R2d) (x : R2d) :
    x ∈ coreDrawingR A ↔ x ∈ core A ∨
      ∃ p ∈ core A, ∃ q ∈ core A, dist p q = 1 ∧ x ∈ segment ℝ p q := by
  unfold coreDrawingR EstablishedExternalResults.drawing
  rw [Set.mem_preimage, Set.mem_union, Finset.mem_coe, Erdos99.mem_cVerts,
    LinearIsometryEquiv.symm_apply_apply, Set.mem_iUnion₂]
  apply or_congr_right
  constructor
  · rintro ⟨e, he, hx⟩
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨p, rfl⟩ : ∃ p, Erdos99.toC p = a := ⟨_, LinearIsometryEquiv.apply_symm_apply _ a⟩
      obtain ⟨q, rfl⟩ : ∃ q, Erdos99.toC q = b := ⟨_, LinearIsometryEquiv.apply_symm_apply _ b⟩
      rw [EstablishedExternalResults.edgeSeg_mk, toC_mem_segment_iff] at hx
      obtain ⟨hp, hq, hpq⟩ := (mk_mem_cUnitEdges (core A) p q).1 he
      exact ⟨p, hp, q, hq, hpq, hx⟩
  · rintro ⟨p, hp, q, hq, hpq, hx⟩
    refine ⟨s(Erdos99.toC p, Erdos99.toC q), (mk_mem_cUnitEdges (core A) p q).2 ⟨hp, hq, hpq⟩, ?_⟩
    rw [EstablishedExternalResults.edgeSeg_mk, toC_mem_segment_iff]
    exact hx
theorem isClosed_coreDrawingR (A : Finset R2d) : IsClosed (coreDrawingR A) :=
  (EstablishedExternalResults.isClosed_drawing _ _).preimage Erdos99.toC.continuous
theorem not_mem_coreDrawingR_of_mem_face {A : Finset R2d} {F : Set ℂ} (hF : F ∈ coreFaces A)
    {x : R2d} (hx : Erdos99.toC x ∈ F) : x ∉ coreDrawingR A :=
  Erdos99.face_subset_compl hF hx
theorem exists_mem_coreFace {A : Finset R2d} {x : R2d} (hx : x ∉ coreDrawingR A) :
    ∃ F ∈ coreFaces A, Erdos99.toC x ∈ F :=
  ⟨_, EstablishedExternalResults.mem_faces_iff.2 ⟨Erdos99.toC x, hx, rfl⟩,
    mem_connectedComponentIn hx⟩
theorem coreFace_eq {A : Finset R2d} {F F' : Set ℂ} (hF : F ∈ coreFaces A)
    (hF' : F' ∈ coreFaces A) {z : ℂ} (hz : z ∈ F) (hz' : z ∈ F') : F = F' := by
  rw [Erdos99.face_eq_component hF hz, Erdos99.face_eq_component hF' hz']
theorem existsUnique_coreFace {A : Finset R2d} {x : R2d} (hx : x ∉ coreDrawingR A) :
    ∃! F, F ∈ coreFaces A ∧ Erdos99.toC x ∈ F := by
  obtain ⟨F, hF, hxF⟩ := exists_mem_coreFace hx
  exact ⟨F, ⟨hF, hxF⟩, fun F' hF' => coreFace_eq hF'.1 hF hF'.2 hxF⟩
theorem subset_coreFace {A : Finset R2d} {F : Set ℂ} (hF : F ∈ coreFaces A) {S : Set R2d}
    (hS : IsPreconnected S) (hSD : ∀ w ∈ S, w ∉ coreDrawingR A) {x : R2d} (hxS : x ∈ S)
    (hxF : Erdos99.toC x ∈ F) : ∀ w ∈ S, Erdos99.toC w ∈ F := by
  have h := Erdos99.subset_face hF (hS.image _ Erdos99.toC.continuous.continuousOn)
    (by
      rintro _ ⟨w, hw, rfl⟩
      exact hSD w hw)
    (Set.mem_image_of_mem _ hxS) hxF
  exact fun w hw => h (Set.mem_image_of_mem _ hw)
def IsFirstHit (D : Set R2d) (z₁ z₂ y : R2d) : Prop :=
  y ∈ segment ℝ z₁ z₂ ∧ y ∈ D ∧ ∀ w ∈ segment ℝ z₁ y, w ≠ y → w ∉ D
theorem exists_isFirstHit {D : Set R2d} (hD : IsClosed D) {z₁ z₂ : R2d}
    (h : (segment ℝ z₁ z₂ ∩ D).Nonempty) : ∃ y, IsFirstHit D z₁ z₂ y := by
  have hfc : Continuous (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) := by fun_prop
  have hsc : IsClosed (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D) :=
    isClosed_Icc.inter (hD.preimage hfc)
  have hsne : (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D).Nonempty := by
    obtain ⟨w, hw, hwD⟩ := h
    rw [segment_eq_image ℝ z₁ z₂] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    exact ⟨θ, hθ, hwD⟩
  have hsb : BddBelow (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D) :=
    ⟨0, fun θ hθ => hθ.1.1⟩
  have hτ := hsc.csInf_mem hsne hsb
  obtain ⟨⟨hτ0, hτ1⟩, hτD⟩ := hτ
  refine ⟨(1 - sInf (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D)) • z₁ +
    sInf (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D) • z₂, ?_, hτD, ?_⟩
  · rw [segment_eq_image ℝ z₁ z₂]
    exact ⟨_, ⟨hτ0, hτ1⟩, rfl⟩
  · intro w hw hwy hwD
    rw [segment_eq_image ℝ z₁ _] at hw
    obtain ⟨σ, hσ, rfl⟩ := hw
    set τ := sInf (Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D) with hτdef
    have e : (1 - σ) • z₁ + σ • ((1 - τ) • z₁ + τ • z₂) = (1 - σ * τ) • z₁ + (σ * τ) • z₂ := by
      module
    simp only [e] at hwy hwD
    have hσ1 : σ < 1 := by
      rcases hσ.2.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hwy
        rw [h1, one_mul]
    have hτpos : 0 < τ := by
      rcases hτ0.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hwy
        rw [← h1]
        simp
    have hlt : σ * τ < τ := by nlinarith [hσ.1]
    have hmem : σ * τ ∈ Set.Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (1 - θ) • z₁ + θ • z₂) ⁻¹' D :=
      ⟨⟨mul_nonneg hσ.1 hτ0, by nlinarith [hσ.1]⟩, hwD⟩
    exact notMem_of_lt_csInf hlt hsb hmem
theorem IsFirstHit.mem_frontier {A : Finset R2d} {z₁ z₂ y : R2d}
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hz₁ : Erdos99.toC z₁ ∈ F) : Erdos99.toC y ∈ frontier F := by
  have hz₁D : z₁ ∉ coreDrawingR A := not_mem_coreDrawingR_of_mem_face hF hz₁
  have hne : z₁ ≠ y := fun h => hz₁D (h ▸ hy.2.1)
  have hgc : Continuous (fun θ : ℝ => (1 - θ) • z₁ + θ • y) := by fun_prop
  have hgy : ∀ θ ∈ Set.Ico (0 : ℝ) 1, (1 - θ) • z₁ + θ • y ∉ coreDrawingR A := by
    intro θ hθ
    apply hy.2.2
    · rw [segment_eq_image ℝ z₁ y]
      exact ⟨θ, Set.Ico_subset_Icc_self hθ, rfl⟩
    · intro h
      have h1 : (1 - θ) • (z₁ - y) = 0 := by
        have e : (1 - θ) • z₁ + θ • y - y = (1 - θ) • (z₁ - y) := by module
        rw [← e, h, sub_self]
      rcases smul_eq_zero.1 h1 with h2 | h2
      · linarith [hθ.2]
      · exact hne (sub_eq_zero.1 h2)
  have hS : IsPreconnected ((fun θ : ℝ => (1 - θ) • z₁ + θ • y) '' Set.Ico 0 1) :=
    isPreconnected_Ico.image _ hgc.continuousOn
  have h0 : (fun θ : ℝ => (1 - θ) • z₁ + θ • y) 0 = z₁ := by
    simp only [sub_zero, one_smul, zero_smul, add_zero]
  have hsub := subset_coreFace hF hS (by
      rintro _ ⟨θ, hθ, rfl⟩
      exact hgy θ hθ)
    ⟨0, ⟨le_refl 0, zero_lt_one⟩, h0⟩ hz₁
  have hcl : Erdos99.toC y ∈ closure F := by
    have h1 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
      rw [closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_refl 1⟩
    have h2 := map_mem_closure (Erdos99.toC.continuous.comp hgc) h1
      (fun θ hθ => hsub _ ⟨θ, hθ, rfl⟩)
    have e : (Erdos99.toC ∘ fun θ : ℝ => (1 - θ) • z₁ + θ • y) 1 = Erdos99.toC y := by
      simp only [Function.comp_apply, sub_self, zero_smul, one_smul, zero_add]
    rwa [e] at h2
  have hyF : Erdos99.toC y ∉ F := fun h => not_mem_coreDrawingR_of_mem_face hF h hy.2.1
  rw [← closure_sdiff_interior, (EstablishedExternalResults.isOpen_face hF).interior_eq]
  exact ⟨hcl, hyF⟩
theorem diamPoint_not_mem_interior_convexHull (A : Finset R2d) {t : R2d} (ht : t ∈ diamPoints A) :
    t ∉ interior (convexHull ℝ (A : Set R2d)) := by
  obtain ⟨-, w, hw, htw⟩ := (mem_diamPoints A t).1 ht
  have hsub : convexHull ℝ (A : Set R2d) ⊆ Metric.closedBall w (Metric.diam (A : Set R2d)) :=
    convexHull_min (fun x hx => Metric.mem_closedBall.2 (dist_le_diam A x w hx hw))
      (convex_closedBall w _)
  intro hti
  have h := interior_mono hsub hti
  rw [interior_closedBall', Metric.mem_ball] at h
  linarith
theorem ball_subset_of_mem_segment {K : Set R2d} (hK : Convex ℝ K) {z₁ z₂ y : R2d} {ρ : ℝ}
    (h₁ : Metric.ball z₁ ρ ⊆ K) (h₂ : Metric.ball z₂ ρ ⊆ K) (hy : y ∈ segment ℝ z₁ z₂) :
    Metric.ball y ρ ⊆ K := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hx1 : x - (s • z₁ + t • z₂) + z₁ ∈ Metric.ball z₁ ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact hx
  have hx2 : x - (s • z₁ + t • z₂) + z₂ ∈ Metric.ball z₂ ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact hx
  have hmem := hK (h₁ hx1) (h₂ hx2) hs ht hst
  obtain rfl : t = 1 - s := by linarith
  convert hmem using 1
  module
theorem two_mul_le_diam_of_ball_subset {X : Finset R2d} {z : R2d} {ρ : ℝ} (hρ : 0 < ρ)
    (h : Metric.ball z ρ ⊆ convexHull ℝ (X : Set R2d)) : 2 * ρ ≤ Metric.diam (X : Set R2d) := by
  have hbd : Bornology.IsBounded (convexHull ℝ (X : Set R2d)) :=
    (X.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hun : ‖(EuclideanSpace.single 0 1 : R2d)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have key : ∀ s : ℝ, 0 ≤ s → s < ρ → 2 * s ≤ Metric.diam (X : Set R2d) := by
    intro s hs0 hs
    have h1 : z + s • (EuclideanSpace.single 0 1 : R2d) ∈ Metric.ball z ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hun, mul_one,
        Real.norm_of_nonneg hs0]
      exact hs
    have h2 : z - s • (EuclideanSpace.single 0 1 : R2d) ∈ Metric.ball z ρ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hun, mul_one,
        Real.norm_of_nonneg hs0]
      exact hs
    have h3 := Metric.dist_le_diam_of_mem hbd (h h1) (h h2)
    rw [convexHull_diam] at h3
    have h4 : dist (z + s • (EuclideanSpace.single 0 1 : R2d))
        (z - s • (EuclideanSpace.single 0 1 : R2d)) = 2 * s := by
      rw [dist_eq_norm]
      have e : z + s • (EuclideanSpace.single 0 1 : R2d) - (z - s • (EuclideanSpace.single 0 1 : R2d)) =
          (2 * s) • (EuclideanSpace.single 0 1 : R2d) := by module
      rw [e, norm_smul, hun, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  by_contra hcon
  have hlt := not_le.1 hcon
  have hd0 : 0 ≤ Metric.diam (X : Set R2d) := Metric.diam_nonneg
  have := key ((Metric.diam (X : Set R2d) / 2 + ρ) / 2) (by linarith) (by linarith)
  linarith
theorem IsFacePolygon.four_mul_le_card {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {z : R2d} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ∀ x ∈ Metric.ball z ρ, Erdos99.toC x ∈ F) : 4 * ρ ≤ P.card := by
  have hsub : Metric.ball z ρ ⊆ convexHull ℝ (cornersR P : Set R2d) := by
    intro x hx
    have h1 : Erdos99.toC x ∈ convexHull ℝ (P : Set ℂ) := by
      have h2 : Erdos99.toC x ∈ interior (convexHull ℝ (P : Set ℂ)) := by
        rw [← hP.2.2.1]
        exact h x hx
      exact interior_subset h2
    exact (toC_mem_convexHull_cornersR P x).1 h1
  have hd := two_mul_le_diam_of_ball_subset hρ hsub
  have h3 := hP.three_le_card hsep htf hF hb
  have hne : (cornersR P).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha, b, hb', hab⟩ := exists_dist_eq_diam (cornersR P) hne
  have h2 := hP.two_mul_dist_le_card hsep htf hF hb ((mem_cornersR P a).1 ha)
    ((mem_cornersR P b).1 hb')
  rw [dist_comm, hab] at h2
  linarith
theorem IsPinned.separation_law {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) (hz₁ : Erdos99.toC z₁ ∈ F)
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    OnSide P y ∧ 4 * ρ ≤ P.card ∧ (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  have hρ0 : 0 < ρ := by linarith
  have hyS : OnSide P y := hP.onSide_of_mem_frontier hF (hy.mem_frontier hF hz₁)
  have hdisc : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F :=
    subset_coreFace hF (convex_ball z₁ ρ).isPreconnected hG₁ (Metric.mem_ball_self hρ0) hz₁
  have hlen : 4 * ρ ≤ P.card := hP.four_mul_le_card hsep htf hF hb hρ0 hdisc
  have hball : Metric.ball y ρ ⊆ interior (convexHull ℝ (A : Set R2d)) :=
    interior_maximal (ball_subset_of_mem_segment (convex_convexHull ℝ _) hB₁ hB₂ hy.1)
      Metric.isOpen_ball
  have ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t := by
    intro t ht
    by_contra hlt
    apply diamPoint_not_mem_interior_convexHull A ht
    apply hball
    rw [Metric.mem_ball, dist_comm]
    exact not_le.1 hlt
  obtain ⟨h1, h2⟩ := hA.disc_law hsep htf hF hb hP hyS ρ hρ ha (by linarith)
  have hC : ((coreDisc A y (ρ + 1)).card : ℝ) ≤ ((core A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨hyS, hlen, ha, h1, h2, by linarith⟩
theorem IsNormalForm.separation_law {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) (hz₁ : Erdos99.toC z₁ ∈ F)
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    Erdos99.toC y ∈ frontier F ∧ (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
  obtain ⟨-, -, h3, -, h5, h6⟩ :=
    hA.isPinned.separation_law hsep htf hF hb hP ρ hρ hB₁ hB₂ hG₁ hz₁ hy
  exact ⟨hy.mem_frontier hF hz₁, h3, h5, h6⟩
theorem IsPinned.separation_bound {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) (hz₁ : Erdos99.toC z₁ ∈ F)
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  obtain ⟨y, hy⟩ := exists_isFirstHit (isClosed_coreDrawingR A) hmeet
  exact (hA.separation_law hsep htf hF hb hP ρ hρ hB₁ hB₂ hG₁ hz₁ hy).2.2.2.2.2
theorem IsNormalForm.separation_bound {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty)
    (hend : (∃ F ∈ coreFaces A, Bornology.IsBounded F ∧ Erdos99.toC z₁ ∈ F ∧
        ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) ∨
      (∃ F ∈ coreFaces A, Bornology.IsBounded F ∧ Erdos99.toC z₂ ∈ F ∧
        ∀ x ∈ Metric.ball z₂ ρ, x ∉ coreDrawingR A)) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  rcases hend with ⟨F, hF, hb, hz, hG⟩ | ⟨F, hF, hb, hz, hG⟩
  · obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
    exact hA.isPinned.separation_bound hsep htf hF hb hP ρ hρ hB₁ hB₂ hG hz hmeet
  · obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
    rw [segment_symm] at hmeet
    exact hA.isPinned.separation_bound hsep htf hF hb hP ρ hρ hB₂ hB₁ hG hz hmeet
theorem mem_convexHull_of_mem_boundedFace {A : Finset R2d}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hb : Bornology.IsBounded F) {x : R2d} (hx : Erdos99.toC x ∈ F) :
    x ∈ convexHull ℝ (A : Set R2d) := by
  have hplane := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  have h1 := Erdos99.boundedFace_subset_hull hplane hF hb hx
  rw [toC_mem_convexHull_iff] at h1
  exact convexHull_mono (Finset.coe_subset.2 (core_subset A)) h1
theorem IsPinned.two_fat_faces {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F₁ F₂ : Set ℂ} (hF₁ : F₁ ∈ coreFaces A) (hb₁ : Bornology.IsBounded F₁) {P₁ : Finset ℂ}
    (hP₁ : IsFacePolygon A F₁ P₁) (hF₂ : F₂ ∈ coreFaces A) (hb₂ : Bornology.IsBounded F₂)
    (hne : F₁ ≠ F₂) (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : R2d}
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F₁)
    (hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ F₂) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  have hρ0 : 0 < ρ := by linarith
  have hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d) :=
    fun x hx => mem_convexHull_of_mem_boundedFace hsep hF₁ hb₁ (hd₁ x hx)
  have hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d) :=
    fun x hx => mem_convexHull_of_mem_boundedFace hsep hF₂ hb₂ (hd₂ x hx)
  have hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A :=
    fun x hx => not_mem_coreDrawingR_of_mem_face hF₁ (hd₁ x hx)
  have hz₁ := hd₁ z₁ (Metric.mem_ball_self hρ0)
  have hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty := by
    by_contra hno
    have hsub := subset_coreFace hF₁ (convex_segment z₁ z₂).isPreconnected
      (fun w hw hwD => hno ⟨w, hw, hwD⟩) (left_mem_segment ℝ z₁ z₂) hz₁
    exact hne (coreFace_eq hF₁ hF₂ (hsub z₂ (right_mem_segment ℝ z₁ z₂))
      (hd₂ z₂ (Metric.mem_ball_self hρ0)))
  exact hA.separation_bound hsep htf hF₁ hb₁ hP₁ ρ hρ hB₁ hB₂ hG₁ hz₁ hmeet
theorem IsPinned.two_fat_faces_lt {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F₁ F₂ : Set ℂ} (hF₁ : F₁ ∈ coreFaces A) (hb₁ : Bornology.IsBounded F₁) {P₁ : Finset ℂ}
    (hP₁ : IsFacePolygon A F₁ P₁) (hF₂ : F₂ ∈ coreFaces A) (hb₂ : Bornology.IsBounded F₂)
    (hne : F₁ ≠ F₂) (ρ : ℝ) {z₁ z₂ : R2d}
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F₁)
    (hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ F₂) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  have hC4 : (4 : ℝ) ≤ ((core A).card : ℝ) := by
    have h1 := Finset.card_le_card hP₁.1
    rw [cVerts_card] at h1
    have h2 := hP₁.four_le_card hsep htf hF₁ hb₁
    exact_mod_cast h2.trans h1
  have hs2 : 2 ≤ Real.sqrt ((core A).card : ℝ) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  rcases le_or_gt ρ (1 / 2) with hρ | hρ
  · linarith
  · have h := hA.two_fat_faces hsep htf hF₁ hb₁ hP₁ hF₂ hb₂ hne ρ hρ hd₁ hd₂
    have hkey : (ρ / 2) ^ 2 < ((core A).card : ℝ) := by nlinarith
    have hsq : Real.sqrt ((ρ / 2) ^ 2) < Real.sqrt ((core A).card : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) hkey
    rw [Real.sqrt_sq (by linarith)] at hsq
    linarith
theorem IsNormalForm.two_fat_faces_lt {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F₁ F₂ : Set ℂ} (hF₁ : F₁ ∈ coreFaces A) (hb₁ : Bornology.IsBounded F₁)
    (hF₂ : F₂ ∈ coreFaces A) (hb₂ : Bornology.IsBounded F₂)
    (hne : F₁ ≠ F₂) (ρ : ℝ) {z₁ z₂ : R2d}
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F₁)
    (hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ F₂) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  obtain ⟨P₁, hP₁⟩ := hA.exists_facePolygon hsep hF₁ hb₁
  exact hA.isPinned.two_fat_faces_lt hsep htf hF₁ hb₁ hP₁ hF₂ hb₂ hne ρ hd₁ hd₂
theorem IsPinned.fat_face_and_disc_lt {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (ρ : ℝ) {z₁ z₂ : R2d}
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F)
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d)) (hz₂ : Erdos99.toC z₂ ∉ F) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  have hC4 : (4 : ℝ) ≤ ((core A).card : ℝ) := by
    have h1 := Finset.card_le_card hP.1
    rw [cVerts_card] at h1
    have h2 := hP.four_le_card hsep htf hF hb
    exact_mod_cast h2.trans h1
  have hs2 : 2 ≤ Real.sqrt ((core A).card : ℝ) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  rcases le_or_gt ρ (1 / 2) with hρ | hρ
  · linarith
  · have hρ0 : 0 < ρ := by linarith
    have hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d) :=
      fun x hx => mem_convexHull_of_mem_boundedFace hsep hF hb (hd₁ x hx)
    have hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A :=
      fun x hx => not_mem_coreDrawingR_of_mem_face hF (hd₁ x hx)
    have hz₁ := hd₁ z₁ (Metric.mem_ball_self hρ0)
    have hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty := by
      by_contra hno
      have hsub := subset_coreFace hF (convex_segment z₁ z₂).isPreconnected
        (fun w hw hwD => hno ⟨w, hw, hwD⟩) (left_mem_segment ℝ z₁ z₂) hz₁
      exact hz₂ (hsub z₂ (right_mem_segment ℝ z₁ z₂))
    have h := hA.separation_bound hsep htf hF hb hP ρ hρ hB₁ hB₂ hG₁ hz₁ hmeet
    have hkey : (ρ / 2) ^ 2 < ((core A).card : ℝ) := by nlinarith
    have hsq : Real.sqrt ((ρ / 2) ^ 2) < Real.sqrt ((core A).card : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) hkey
    rw [Real.sqrt_sq (by linarith)] at hsq
    linarith
theorem IsNormalForm.fat_face_and_disc_lt {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) (ρ : ℝ) {z₁ z₂ : R2d}
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F)
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d)) (hz₂ : Erdos99.toC z₂ ∉ F) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
  exact hA.isPinned.fat_face_and_disc_lt hsep htf hF hb hP ρ hd₁ hB₂ hz₂
theorem ball_subset_of_le_infDist_frontier {Q : Set R2d} {z : R2d} (hz : z ∈ Q) {r : ℝ}
    (hr : r ≤ Metric.infDist z (frontier Q)) : Metric.ball z r ⊆ Q := by
  intro w hw
  by_contra hwQ
  obtain ⟨p, hpS, hpF⟩ := meets_frontier_of_isPreconnected (convex_segment z w).isPreconnected
    (left_mem_segment ℝ z w) hz (right_mem_segment ℝ z w) hwQ
  have h1 := dist_add_dist_of_mem_segment hpS
  have h2 : Metric.infDist z (frontier Q) ≤ dist z p := Metric.infDist_le_dist_of_mem hpF
  have h3 := dist_nonneg (x := p) (y := w)
  rw [Metric.mem_ball, dist_comm] at hw
  linarith
theorem le_infDist_frontier_of_ball_subset {Q : Set R2d} (hne : (frontier Q).Nonempty) {z : R2d}
    {r : ℝ} (h : Metric.ball z r ⊆ Q) : r ≤ Metric.infDist z (frontier Q) := by
  rw [Metric.le_infDist hne]
  intro q hq
  by_contra hlt
  have hqb : q ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_comm]
    exact not_le.1 hlt
  have hqi : q ∈ interior Q := interior_maximal h Metric.isOpen_ball hqb
  rw [← closure_sdiff_interior] at hq
  exact hq.2 hqi
theorem le_infDist_frontier_of_mem_segment {Q : Set R2d} (hQ : Convex ℝ Q)
    (hne : (frontier Q).Nonempty) {x w p : R2d} (hx : x ∈ Q) (hw : w ∈ Q) (hp : p ∈ segment ℝ x w)
    {r : ℝ} (hrx : r ≤ Metric.infDist x (frontier Q)) (hrw : r ≤ Metric.infDist w (frontier Q)) :
    r ≤ Metric.infDist p (frontier Q) :=
  le_infDist_frontier_of_ball_subset hne (ball_subset_of_mem_segment hQ
    (ball_subset_of_le_infDist_frontier hx hrx) (ball_subset_of_le_infDist_frontier hw hrw) hp)
theorem diamPoints_subset_frontier (A : Finset R2d) :
    (diamPoints A : Set R2d) ⊆ frontier (convexHull ℝ (diamPoints A : Set R2d)) := by
  intro t ht
  rw [← closure_sdiff_interior]
  refine ⟨subset_closure (subset_convexHull ℝ _ ht), fun hti => ?_⟩
  have hsub : interior (convexHull ℝ (diamPoints A : Set R2d)) ⊆
      interior (convexHull ℝ (A : Set R2d)) :=
    interior_mono (convexHull_mono (Finset.coe_subset.2 (diamPoints_subset A)))
  exact diamPoint_not_mem_interior_convexHull A (Finset.mem_coe.1 ht) (hsub hti)
theorem diamPoints_nonempty {A : Finset R2d} (hA : A.Nonempty) : (diamPoints A).Nonempty := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_dist_eq_diam A hA
  exact ⟨p, (mem_diamPoints A p).2 ⟨hp, q, hq, hpq⟩⟩
theorem rho0_lt {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hC : 3 ≤ (core A).card) :
    Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) := by
  have h := card_unitEdges_add_four_le A hsep htf hC
  have h' : ((unitEdges A).card : ℝ) + 4 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast h
  have e : (2 * Real.sqrt ((core A).card : ℝ)) ^ 2 = 4 * ((core A).card : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  calc Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4)
      < Real.sqrt ((2 * Real.sqrt ((core A).card : ℝ)) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by rw [e]; linarith)
    _ = 2 * Real.sqrt ((core A).card : ℝ) := Real.sqrt_sq (by positivity)
theorem IsPinned.rim_width {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < P.card)
    {c : R2d} (hcQ : c ∈ convexHull ℝ (diamPoints A : Set R2d)) (hcF : Erdos99.toC c ∈ F)
    (hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist c (frontier (convexHull ℝ (diamPoints A : Set R2d)))) :
    (∀ z ∈ convexHull ℝ (diamPoints A : Set R2d),
        Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
          Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set R2d))) →
        Erdos99.toC z ∈ closure F) ∧
      ∀ v ∈ core A, v ∈ convexHull ℝ (diamPoints A : Set R2d) →
        Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set R2d))) ≤
          Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by
  have hAne : A.Nonempty := by
    have h3 := hP.three_le_card hsep htf hF hb
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (cornersR P).card by omega)
    exact ⟨x, core_subset A (hP.cornersR_subset_core hx)⟩
  have hTne := diamPoints_nonempty hAne
  have hTQ := diamPoints_subset_frontier A
  have hfne : (frontier (convexHull ℝ (diamPoints A : Set R2d))).Nonempty := by
    obtain ⟨t, ht⟩ := hTne
    exact ⟨t, hTQ (Finset.mem_coe.2 ht)⟩
  have hside : ∀ p : R2d, OnSide P p →
      Metric.infDist p (frontier (convexHull ℝ (diamPoints A : Set R2d))) ≤
        Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by
    intro p hp
    have h1 : Metric.infDist p (frontier (convexHull ℝ (diamPoints A : Set R2d))) ≤
        Metric.infDist p (diamPoints A : Set R2d) :=
      Metric.infDist_le_infDist_of_subset hTQ (Finset.coe_nonempty.2 hTne)
    have h2 := hA.depth_bound hsep htf hF hb hP hp hlen
    linarith
  have hdeep : ∀ z ∈ convexHull ℝ (diamPoints A : Set R2d),
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
        Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set R2d))) →
      Erdos99.toC z ∈ closure F := by
    intro z hzQ hz
    by_contra hzF
    have hS : IsPreconnected (Erdos99.toC '' segment ℝ c z) :=
      (convex_segment c z).isPreconnected.image _ Erdos99.toC.continuous.continuousOn
    obtain ⟨q, ⟨p, hp, rfl⟩, hq⟩ := meets_frontier_of_isPreconnected hS
      ⟨c, left_mem_segment ℝ c z, rfl⟩ (subset_closure hcF) ⟨z, right_mem_segment ℝ c z, rfl⟩ hzF
    have hpF : Erdos99.toC p ∈ frontier F := frontier_closure_subset hq
    have hpS : OnSide P p := hP.onSide_of_mem_frontier hF hpF
    have hpd := le_infDist_frontier_of_mem_segment (convex_convexHull ℝ _) hfne hcQ hzQ hp
      (min_le_left _ _) (min_le_right _ _)
    have h1 := hside p hpS
    have h2 := lt_min hc hz
    linarith
  refine ⟨hdeep, fun v hv hvQ => ?_⟩
  by_contra hcon
  have hvcl := hdeep v hvQ (not_le.1 hcon)
  have hvD : v ∈ coreDrawingR A := (mem_coreDrawingR A v).2 (Or.inl hv)
  have hvF : Erdos99.toC v ∉ F := fun h => not_mem_coreDrawingR_of_mem_face hF h hvD
  have hfr : Erdos99.toC v ∈ frontier F := by
    rw [← closure_sdiff_interior, (EstablishedExternalResults.isOpen_face hF).interior_eq]
    exact ⟨hvcl, hvF⟩
  have h1 := hside v (hP.onSide_of_mem_frontier hF hfr)
  linarith
theorem IsNormalForm.rim_width {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < faceLen (core A) F)
    {c : R2d} (hcQ : c ∈ convexHull ℝ (diamPoints A : Set R2d)) (hcF : Erdos99.toC c ∈ F)
    (hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist c (frontier (convexHull ℝ (diamPoints A : Set R2d)))) :
    (∀ z ∈ convexHull ℝ (diamPoints A : Set R2d),
        Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
          Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set R2d))) →
        Erdos99.toC z ∈ closure F) ∧
      ∀ v ∈ core A, v ∈ convexHull ℝ (diamPoints A : Set R2d) →
        Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set R2d))) ≤
          Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
  have hc' : faceLen (core A) F = P.card := hP.card_bdryEdges hF
  rw [hc'] at hlen
  exact hA.isPinned.rim_width hsep htf hF hb hP hlen hcQ hcF hc
theorem IsLexMinimalOptimum.core_subset_convexHull_diamPoints {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) :
    (core A : Set R2d) ⊆ convexHull ℝ (diamPoints A : Set R2d) := by
  have hKc : IsCompact (convexHull ℝ (core A : Set R2d)) :=
    (core A).finite_toSet.isCompact_convexHull ℝ
  have hext : Set.extremePoints ℝ (convexHull ℝ (core A : Set R2d)) ⊆ (diamPoints A : Set R2d) := by
    intro x hx
    have hxC : x ∈ core A := extremePoints_convexHull_subset hx
    exact (mem_diamPoints_iff_extremePoint h x hxC).2 hx
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (core A : Set R2d))).Finite :=
    (core A).finite_toSet.subset extremePoints_convexHull_subset
  have hKM := closure_convexHull_extremePoints hKc (convex_convexHull ℝ _)
  rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hKM
  intro v hv
  have hvK : v ∈ convexHull ℝ (core A : Set R2d) := subset_convexHull ℝ _ hv
  rw [← hKM] at hvK
  exact convexHull_mono hext hvK
theorem IsLexMinimalOptimum.rim_width {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < faceLen (core A) F)
    {c : R2d} (hcQ : c ∈ convexHull ℝ (diamPoints A : Set R2d)) (hcF : Erdos99.toC c ∈ F)
    (hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist c (frontier (convexHull ℝ (diamPoints A : Set R2d)))) :
    (∀ z ∈ convexHull ℝ (diamPoints A : Set R2d),
        Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
          Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set R2d))) →
        Erdos99.toC z ∈ closure F) ∧
      (∀ v ∈ core A,
        Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set R2d))) ≤
          Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4)) ∧
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) := by
  have hm := h.isMinimalOptimum
  have hNF := hm.isNormalForm
  have hsep := hm.isOptimal.sep
  have htf := hm.triangleFree
  obtain ⟨P, hP⟩ := hNF.exists_facePolygon hsep hF hb
  obtain ⟨h1, h2⟩ := hNF.rim_width hsep htf hF hb hlen hcQ hcF hc
  have hC3 : 3 ≤ (core A).card := by
    have h3 := hP.three_le_card hsep htf hF hb
    have h4 := Finset.card_le_card hP.cornersR_subset_core
    omega
  exact ⟨h1, fun v hv => h2 v hv (h.core_subset_convexHull_diamPoints (Finset.mem_coe.2 hv)),
    rho0_lt hsep htf hC3⟩
theorem IsNormalForm.diamPoint_of_extremePoint_core {A : Finset R2d} (hA : IsNormalForm A)
    {t : R2d} (htC : t ∈ core A)
    (hext : t ∈ Set.extremePoints ℝ (convexHull ℝ (core A : Set R2d))) : t ∈ diamPoints A := by
  by_contra htd
  have hfr : t ∈ frontier (convexHull ℝ (core A : Set R2d)) :=
    ⟨subset_closure hext.1, fun hi =>
      Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hext⟩
  obtain ⟨w, hw, hsupp⟩ := E99.Skeleton.exists_support_of_mem_frontier hfr
  obtain ⟨q, hq, htq, hpos⟩ := hA.not_in_closed_half_plane t htC htd w hw
  have hqC : q ∈ core A :=
    (mem_core A q).2 ⟨hq, t, core_subset A htC, by rw [dist_comm]; exact htq⟩
  exact absurd (hsupp q hqC) (not_le.mpr hpos)
theorem IsNormalForm.core_subset_convexHull_diamPoints {A : Finset R2d} (hA : IsNormalForm A) :
    (core A : Set R2d) ⊆ convexHull ℝ (diamPoints A : Set R2d) := by
  have hKc : IsCompact (convexHull ℝ (core A : Set R2d)) :=
    (core A).finite_toSet.isCompact_convexHull ℝ
  have hext : Set.extremePoints ℝ (convexHull ℝ (core A : Set R2d)) ⊆ (diamPoints A : Set R2d) := by
    intro x hx
    have hxC : x ∈ core A := extremePoints_convexHull_subset hx
    exact hA.diamPoint_of_extremePoint_core hxC hx
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (core A : Set R2d))).Finite :=
    (core A).finite_toSet.subset extremePoints_convexHull_subset
  have hKM := closure_convexHull_extremePoints hKc (convex_convexHull ℝ _)
  rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hKM
  intro v hv
  have hvK : v ∈ convexHull ℝ (core A : Set R2d) := subset_convexHull ℝ _ hv
  rw [← hKM] at hvK
  exact convexHull_mono hext hvK
theorem IsNormalForm.rim_width_core {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    (hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < faceLen (core A) F)
    {c : R2d} (hcQ : c ∈ convexHull ℝ (diamPoints A : Set R2d)) (hcF : Erdos99.toC c ∈ F)
    (hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist c (frontier (convexHull ℝ (diamPoints A : Set R2d)))) :
    (∀ z ∈ convexHull ℝ (diamPoints A : Set R2d),
        Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
          Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set R2d))) →
        Erdos99.toC z ∈ closure F) ∧
      (∀ v ∈ core A,
        Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set R2d))) ≤
          Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4)) ∧
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) := by
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
  obtain ⟨h1, h2⟩ := hA.rim_width hsep htf hF hb hlen hcQ hcF hc
  have hC3 : 3 ≤ (core A).card := by
    have h3 := hP.three_le_card hsep htf hF hb
    have h4 := Finset.card_le_card hP.cornersR_subset_core
    omega
  exact ⟨h1, fun v hv => h2 v hv (hA.core_subset_convexHull_diamPoints (Finset.mem_coe.2 hv)),
    rho0_lt hsep htf hC3⟩
end Erdos99Lean
end

section -- E99Hoop.SecOne.HalfPlane
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition not_isSide_both exists_isSide)
namespace E99Hoop.SecOne
theorem cross_sum_right {ι : Type*} (ξ : R2d) (T : Finset ι) (u : ι → R2d) :
    cross ξ (∑ i ∈ T, u i) = ∑ i ∈ T, cross ξ (u i) := by
  simp only [← inner_J_left]
  exact inner_sum _ _ _
theorem cross_cramer (u w x : R2d) : cross u w • x = cross x w • u + cross u x • w :=
  Erdos99Lean.det2_cramer u w x
theorem cross_cramer_right (z u w x : R2d) :
    cross u w * cross z x = cross x w * cross z u + cross u x * cross z w := by
  simp only [cross]
  ring
theorem cross_cramer_left (z u w x : R2d) :
    cross u w * cross x z = cross x w * cross u z + cross u x * cross w z := by
  simp only [cross]
  ring
theorem norm_sq_mul_cross (ξ v w : R2d) :
    ‖ξ‖ ^ 2 * cross v w = inner ℝ ξ v * cross ξ w - inner ℝ ξ w * cross ξ v := by
  simp only [norm_sq_eq, inner_eq, cross]
  ring
theorem cross_sq_add_inner_sq (v w : R2d) : cross v w ^ 2 + (inner ℝ v w) ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  simp only [norm_sq_eq, inner_eq, cross]
  ring
theorem inner_add_pos {a b x : R2d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : 0 < cross a b) (h1 : 0 < cross a x)
    (h2 : 0 < cross x b) : 0 < inner ℝ (a + b) x := by
  have hl := cross_sq_add_inner_sq a b
  rw [ha, hb] at hl
  have hi : 0 < 1 + inner ℝ a b := by
    by_contra hno
    push Not at hno
    nlinarith [mul_nonneg (neg_nonneg.2 hno) (by linarith : (0 : ℝ) ≤ 1 - inner ℝ a b), mul_pos hab hab]
  have haa : inner ℝ a a = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have h := congrArg (fun v => inner ℝ (a + b) v) (cross_cramer a b x)
  simp only [inner_add_right, inner_add_left, real_inner_smul_right, haa, hbb, real_inner_comm a b] at h
  rw [inner_add_left]
  have hs : 0 < cross a b * (inner ℝ a x + inner ℝ b x) := by
    nlinarith [mul_pos h1 hi, mul_pos h2 hi]
  exact (mul_pos_iff_of_pos_left hab).1 hs
theorem one_lt_norm_sum {ι : Type*} (u : ι → R2d) {ξ : R2d} (hξ : ξ ≠ 0) (T : Finset ι) :
    (∀ i ∈ T, 0 < cross ξ (u i)) → (∀ i ∈ T, ‖u i‖ = 1) →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → cross (u i) (u j) ≠ 0) →
    (∀ i ∈ T, ∀ j ∈ T, 0 < cross (u i) (u j) →
      (∀ l ∈ T, ¬ (0 < cross (u i) (u l) ∧ 0 < cross (u l) (u j))) → 1 < ‖u i + u j‖) →
    (T.Nonempty → 1 ≤ ‖∑ i ∈ T, u i‖) ∧ (2 ≤ T.card → 1 < ‖∑ i ∈ T, u i‖) := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hpos hunit hne hadj
  have hsuff : 2 ≤ T.card → 1 < ‖∑ i ∈ T, u i‖ := by
    intro hc
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    have hξ2 : 0 < ‖ξ‖ ^ 2 := by positivity
    obtain ⟨i, hi, himax⟩ := T.exists_max_image (fun l => inner ℝ ξ (u l) / cross ξ (u l)) hTne
    obtain ⟨j, hj, hjmin⟩ := T.exists_min_image (fun l => inner ℝ ξ (u l) / cross ξ (u l)) hTne
    have key : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
        inner ℝ ξ (u b) / cross ξ (u b) ≤ inner ℝ ξ (u a) / cross ξ (u a) → 0 < cross (u a) (u b) := by
      intro a ha b hb hab h
      rw [div_le_div_iff₀ (hpos b hb) (hpos a ha)] at h
      have h' := norm_sq_mul_cross ξ (u a) (u b)
      have h0 : 0 ≤ ‖ξ‖ ^ 2 * cross (u a) (u b) := by rw [h']; linarith
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h0 hξ2) (Ne.symm (hne a ha b hb hab))
    have hfst : ∀ l ∈ T, l ≠ i → 0 < cross (u i) (u l) := fun l hl hli => key i hi l hl (Ne.symm hli) (himax l hl)
    have hlst : ∀ l ∈ T, l ≠ j → 0 < cross (u l) (u j) := fun l hl hlj => key l hl j hj hlj (hjmin l hl)
    have hij : i ≠ j := by
      rintro rfl
      obtain ⟨l, hl, hli⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) i
      have h1 := hfst l hl hli
      have h2 := hlst l hl hli
      rw [cross_swap] at h2
      linarith
    have hcij := hfst j hj (Ne.symm hij)
    have hj' : j ∈ T.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
    have hsum : ∑ l ∈ T, u l = (u i + u j) + ∑ l ∈ (T.erase i).erase j, u l := by
      rw [← Finset.add_sum_erase T u hi, ← Finset.add_sum_erase (T.erase i) u hj', add_assoc]
    have hmem : ∀ l, l ∈ (T.erase i).erase j ↔ l ≠ j ∧ l ≠ i ∧ l ∈ T := by
      intro l
      rw [Finset.mem_erase, Finset.mem_erase]
    rcases ((T.erase i).erase j).eq_empty_or_nonempty with h0 | h0
    · rw [hsum, h0, Finset.sum_empty, add_zero]
      refine hadj i hi j hj hcij ?_
      rintro l hl ⟨h1, h2⟩
      by_cases hli : l = i
      · rw [hli, cross_self] at h1
        exact lt_irrefl _ h1
      · by_cases hlj : l = j
        · rw [hlj, cross_self] at h2
          exact lt_irrefl _ h2
        · have : l ∈ (T.erase i).erase j := (hmem l).2 ⟨hlj, hli, hl⟩
          rw [h0] at this
          exact Finset.notMem_empty _ this
    · have hss : (T.erase i).erase j ⊂ T :=
        lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hi)
      have hT : ∀ l ∈ (T.erase i).erase j, l ∈ T := fun l hl => ((hmem l).1 hl).2.2
      have hS := (ih _ hss (fun l hl => hpos l (hT l hl)) (fun l hl => hunit l (hT l hl))
        (fun a ha b hb => hne a (hT a ha) b (hT b hb)) (by
          intro a ha b hb hab hno
          refine hadj a (hT a ha) b (hT b hb) hab ?_
          rintro l hl ⟨h1, h2⟩
          by_cases hli : l = i
          · have h3 := hfst a (hT a ha) ((hmem a).1 ha).2.1
            rw [hli, cross_swap] at h1
            linarith
          · by_cases hlj : l = j
            · have h3 := hlst b (hT b hb) ((hmem b).1 hb).1
              rw [hlj, cross_swap] at h2
              linarith
            · exact hno l ((hmem l).2 ⟨hlj, hli, hl⟩) ⟨h1, h2⟩)).1 h0
      have hP : 0 < inner ℝ (u i + u j) (∑ l ∈ (T.erase i).erase j, u l) := by
        rw [inner_sum]
        refine Finset.sum_pos (fun l hl => ?_) h0
        obtain ⟨h1, h2, h3⟩ := (hmem l).1 hl
        exact inner_add_pos (hunit i hi) (hunit j hj) hcij (hfst l h3 h2) (hlst l h3 h1)
      rw [hsum]
      have hn := norm_add_sq_real (u i + u j) (∑ l ∈ (T.erase i).erase j, u l)
      have hsq : (1 : ℝ) ^ 2 < ‖(u i + u j) + ∑ l ∈ (T.erase i).erase j, u l‖ ^ 2 := by
        rw [hn]
        nlinarith [sq_nonneg ‖u i + u j‖]
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  refine ⟨fun hT => ?_, hsuff⟩
  by_cases hc : 2 ≤ T.card
  · exact (hsuff hc).le
  · have h1 : T.card = 1 := by
      have := Finset.card_pos.2 hT
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.sum_singleton, hunit i (Finset.mem_singleton_self i)]
theorem exists_pos_direction {ι : Type*} (u : ι → R2d) {ξ : R2d} (hξ : ξ ≠ 0) (T : Finset ι)
    (h0 : ∀ i ∈ T, 0 ≤ cross ξ (u i)) (hu : ∀ i ∈ T, u i ≠ 0)
    (h1 : ∀ i ∈ T, ∀ j ∈ T, cross ξ (u i) = 0 → cross ξ (u j) = 0 → i = j) :
    ∃ ξ' : R2d, ξ' ≠ 0 ∧ ∀ i ∈ T, 0 < cross ξ' (u i) := by
  by_cases hz : ∃ i ∈ T, cross ξ (u i) = 0
  · obtain ⟨i, hi, hi0⟩ := hz
    have hself : 0 < cross (-J (u i)) (u i) := by
      have h : cross (-J (u i)) (u i) = ‖u i‖ ^ 2 := by
        rw [norm_sq_eq]
        simp only [cross, PiLp.neg_apply, J_zero_coord, J_one_coord]
        ring
      rw [h]
      have := norm_pos_iff.2 (hu i hi)
      positivity
    have hlin : ∀ (t : ℝ) (l : ι), cross (ξ + t • -J (u i)) (u l) = cross ξ (u l) + t * cross (-J (u i)) (u l) := by
      intro t l
      rw [cross_add_left, cross_smul_left]
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ l ∈ T, 0 < cross (ξ + t • -J (u i)) (u l) := by
      rw [Filter.eventually_all_finset]
      intro l hl
      by_cases hli : l = i
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hlin, hli, hi0, zero_add]
        exact mul_pos ht hself
      · have hpos : 0 < cross ξ (u l) :=
          lt_of_le_of_ne (h0 l hl) (fun h => hli (h1 l hl i hi h.symm hi0))
        have hcont : Continuous (fun t : ℝ => cross ξ (u l) + t * cross (-J (u i)) (u l)) := by fun_prop
        have ht := (hcont.tendsto' 0 (cross ξ (u l)) (by ring)).eventually (lt_mem_nhds hpos)
        filter_upwards [nhdsWithin_le_nhds ht] with t ht
        rw [hlin]
        exact ht
    obtain ⟨t, ht⟩ := hev.exists
    refine ⟨_, ?_, ht⟩
    intro h
    have := ht i hi
    rw [h] at this
    simp [cross] at this
  · push Not at hz
    exact ⟨ξ, hξ, fun i hi => lt_of_le_of_ne (h0 i hi) (Ne.symm (hz i hi))⟩
theorem cross_side_nonneg {X : Finset R2d} {a b x : R2d} (h : IsSide X a b) (hx : x ∈ X) :
    0 ≤ cross (b - a) (x - b) := by
  have h1 : 0 ≤ cross (b - a) (x - a) := h.2.2.2 x hx
  have e : cross (b - a) (x - b) = cross (b - a) (x - a) := by
    simp only [cross, PiLp.sub_apply]
    ring
  rw [e]
  exact h1
theorem eq_or_eq_of_cross_eq_zero {X : Finset R2d} (hX : InConvexPosition X) {a b x : R2d} (h : IsSide X a b)
    (hx : x ∈ X) (h0 : cross (b - a) (x - a) = 0) : x = a ∨ x = b := by
  by_contra hno
  push Not at hno
  have h1 : 0 < cross (b - a) (x - a) := Erdos99Lean.det2_pos_of_isSide hX h hx hno.1 hno.2
  exact h1.ne' h0
theorem side_eq_of_parallel {X : Finset R2d} (hX : InConvexPosition X) {p q : R2d × R2d} (hp : p ∈ ccwSides X)
    (hq : q ∈ ccwSides X) {t : ℝ} (ht : 0 < t) (h : q.2 - q.1 = t • (p.2 - p.1)) : p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  rw [mem_ccwSides] at hp hq
  simp only at hp hq h
  have h1 : 0 ≤ cross (b - a) (c - a) := hp.2.2.2 c hq.1
  have h2 : 0 ≤ cross (d - c) (a - c) := hq.2.2.2 a hp.1
  rw [h, cross_smul_left] at h2
  have h3 : cross (b - a) (a - c) = - cross (b - a) (c - a) := by
    simp only [cross, PiLp.sub_apply]
    ring
  have h4 : 0 ≤ cross (b - a) (a - c) := nonneg_of_mul_nonneg_right h2 ht
  have hc0 : cross (b - a) (c - a) = 0 := by linarith
  have hd0 : cross (b - a) (d - a) = 0 := by
    have e : d - a = (d - c) + (c - a) := by abel
    rw [e, cross_add_right, h, cross_smul_right, cross_self, hc0]
    ring
  rcases eq_or_eq_of_cross_eq_zero hX hp hq.1 hc0 with rfl | rfl
  · rcases eq_or_eq_of_cross_eq_zero hX hp hq.2.1 hd0 with rfl | rfl
    · exact absurd rfl hq.2.2.1
    · rfl
  · rcases eq_or_eq_of_cross_eq_zero hX hp hq.2.1 hd0 with rfl | rfl
    · exfalso
      have h5 : (1 + t) • (c - d) = 0 := by
        rw [add_smul, one_smul, ← h]
        abel
      rcases smul_eq_zero.1 h5 with h6 | h6
      · linarith
      · exact hp.2.2.1 (sub_eq_zero.1 h6).symm
    · exact absurd rfl hq.2.2.1
theorem side_eq_of_cross_eq_zero {X : Finset R2d} (hX : InConvexPosition X) {p q : R2d × R2d} (hp : p ∈ ccwSides X)
    (hq : q ∈ ccwSides X) {ξ : R2d} (h1 : 0 < cross ξ (p.2 - p.1)) (h2 : 0 < cross ξ (q.2 - q.1))
    (h : cross (p.2 - p.1) (q.2 - q.1) = 0) : p = q := by
  refine side_eq_of_parallel hX hp hq (div_pos h2 h1) ?_
  have hc := cross_cramer ξ (p.2 - p.1) (q.2 - q.1)
  rw [cross_swap (p.2 - p.1) (q.2 - q.1), h, neg_zero, zero_smul, zero_add] at hc
  rw [div_eq_inv_mul, mul_smul, ← hc, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
theorem adjacent_of_no_side_between {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {a b c d b' : R2d}
    (hp : IsSide X a b) (hr : IsSide X b b') (hq : IsSide X c d) (hpq : 0 < cross (b - a) (d - c)) (hbc : b ≠ c) :
    0 < cross (b - a) (b' - b) ∧ 0 < cross (b' - b) (d - c) := by
  have hb'a : b' ≠ a := by
    rintro rfl
    exact not_isSide_both hX h3 hp hr
  have hpr : 0 < cross (b - a) (b' - b) := by
    refine lt_of_le_of_ne (cross_side_nonneg hp hr.2.1) (fun h => ?_)
    have e : cross (b - a) (b' - a) = cross (b - a) (b' - b) := by
      simp only [cross, PiLp.sub_apply]
      ring
    rcases eq_or_eq_of_cross_eq_zero hX hp hr.2.1 (by rw [e, ← h]) with h | h
    · exact hb'a h
    · exact hr.2.2.1 h.symm
  refine ⟨hpr, ?_⟩
  by_contra hno
  push Not at hno
  have h1 : 0 ≤ cross (b - a) (c - b) := cross_side_nonneg hp hq.1
  have h2 : 0 ≤ cross (b' - b) (c - b) := hr.2.2.2 c hq.1
  have h4 : 0 ≤ cross (d - c) (b - c) := hq.2.2.2 b hp.2.1
  have h5 := cross_cramer_left (c - b) (b - a) (b' - b) (d - c)
  have h6 : 0 ≤ cross (d - c) (b' - b) := by
    rw [cross_swap]
    linarith
  have h7 : 0 ≤ cross (d - c) (c - b) := by
    refine nonneg_of_mul_nonneg_right ?_ hpr
    rw [h5]
    exact add_nonneg (mul_nonneg h6 h1) (mul_nonneg hpq.le h2)
  have h8 : cross (d - c) (b - c) = - cross (d - c) (c - b) := by
    simp only [cross, PiLp.sub_apply]
    ring
  rcases eq_or_eq_of_cross_eq_zero hX hq hp.2.1 (by linarith) with h | h
  · exact hbc h
  · subst h
    have := hp.pred_unique hX hq
    subst this
    rw [cross_self] at hpq
    exact lt_irrefl _ hpq
theorem exists_side_neg {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {ξ : R2d} (hξ : ξ ≠ 0) :
    ∃ p ∈ ccwSides X, cross ξ (p.2 - p.1) < 0 := by
  by_contra hno
  push Not at hno
  have hs : ∑ p ∈ ccwSides X, cross ξ (p.2 - p.1) = 0 := by
    rw [← cross_sum_right ξ _ (fun p : R2d × R2d => p.2 - p.1), sum_ccwSides_sub hX h3]
    simp [cross]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hno).1 hs
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  obtain ⟨b, hab⟩ := exists_isSide hX h3 a ha
  obtain ⟨c, hbc⟩ := exists_isSide hX h3 b hab.2.1
  have h1 : cross ξ (b - a) = 0 := hz (a, b) (mem_ccwSides.2 hab)
  have h2 : cross ξ (c - b) = 0 := hz (b, c) (mem_ccwSides.2 hbc)
  have hn := norm_sq_mul_cross ξ (b - a) (c - a)
  have e : cross ξ (c - a) = 0 := by
    have : c - a = (c - b) + (b - a) := by abel
    rw [this, cross_add_right, h1, h2, add_zero]
  rw [h1, e, mul_zero, mul_zero, sub_zero] at hn
  have hξ2 : ‖ξ‖ ^ 2 ≠ 0 := by positivity
  rcases eq_or_eq_of_cross_eq_zero hX hab hbc.2.1 ((mul_eq_zero.1 hn).resolve_left hξ2) with h | h
  · subst h
    exact not_isSide_both hX h3 hab hbc
  · exact hbc.2.2.1 h.symm
theorem sum_one_sub_sign {ι : Type*} (S : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ S, (1 - ((SignType.sign (g i) : SignType) : ℤ)) =
      2 * ((S.filter (fun i => g i < 0)).card : ℤ) + ((S.filter (fun i => g i = 0)).card : ℤ) := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases lt_trichotomy (g i) 0 with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h, h.ne', h.le]
theorem four_le_count {X : Finset R2d} (hX : InConvexPosition X) (h4 : 4 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) (hdiag : ∀ a b c, IsSide X a b → IsSide X b c → 1 < dist a c)
    {ξ : R2d} (hξ : ξ ≠ 0) :
    4 ≤ 2 * ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) < 0)).card +
      ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) = 0)).card := by
  have h3 : 3 ≤ X.card := by omega
  by_contra hno
  push Not at hno
  obtain ⟨s, hs, hsneg⟩ := exists_side_neg hX h3 hξ
  have hsN : s ∈ (ccwSides X).filter (fun p => cross ξ (p.2 - p.1) < 0) := Finset.mem_filter.2 ⟨hs, hsneg⟩
  have hNpos := Finset.card_pos.2 ⟨s, hsN⟩
  have hN : ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) < 0)).card ≤ 1 := by omega
  have hZ : ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) = 0)).card ≤ 1 := by omega
  set T := (ccwSides X).erase s with hT
  have hTS : ∀ p ∈ T, p ∈ ccwSides X := fun p hp => Finset.mem_of_mem_erase hp
  have hT0 : ∀ p ∈ T, 0 ≤ cross ξ (p.2 - p.1) := by
    intro p hp
    by_contra hneg
    push Not at hneg
    exact (Finset.mem_erase.1 hp).1
      (Finset.card_le_one.1 hN p (Finset.mem_filter.2 ⟨hTS p hp, hneg⟩) s hsN)
  have hnorm : ∀ p ∈ ccwSides X, ‖p.2 - p.1‖ = 1 := by
    intro p hp
    rw [← dist_eq_norm, dist_comm]
    exact hunit _ _ (mem_ccwSides.1 hp)
  obtain ⟨ξ', hξ', hpos⟩ := exists_pos_direction (fun p : R2d × R2d => p.2 - p.1) hξ T hT0
    (fun p hp h => by
      have h1 := hnorm p (hTS p hp)
      rw [h, norm_zero] at h1
      exact zero_ne_one h1)
    (fun p hp q hq h1 h2 => Finset.card_le_one.1 hZ p (Finset.mem_filter.2 ⟨hTS p hp, h1⟩) q
      (Finset.mem_filter.2 ⟨hTS q hq, h2⟩))
  have hmain := (one_lt_norm_sum (fun p : R2d × R2d => p.2 - p.1) hξ' T hpos (fun p hp => hnorm p (hTS p hp))
    (fun p hp q hq hpq h => hpq (side_eq_of_cross_eq_zero hX (hTS p hp) (hTS q hq) (hpos p hp) (hpos q hq) h))
    (by
      rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hpq hbetween
      have hp' : IsSide X a b := mem_ccwSides.1 (hTS _ hp)
      have hq' : IsSide X c d := mem_ccwSides.1 (hTS _ hq)
      change 0 < cross (b - a) (d - c) at hpq
      change 1 < ‖b - a + (d - c)‖
      have hbc : b = c := by
        by_contra hbc
        obtain ⟨b', hr⟩ := exists_isSide hX h3 b hp'.2.1
        obtain ⟨h1, h2⟩ := adjacent_of_no_side_between hX h3 hp' hr hq' hpq hbc
        refine hbetween (b, b') (Finset.mem_erase.2 ⟨?_, mem_ccwSides.2 hr⟩) ⟨h1, h2⟩
        intro hrs
        rw [← hrs] at hsneg
        have h5 := cross_cramer_right ξ (b - a) (d - c) (b' - b)
        have h6 : 0 ≤ cross ξ (b - a) := hT0 (a, b) hp
        have h7 : 0 ≤ cross ξ (d - c) := hT0 (c, d) hq
        have h8 : cross (b - a) (d - c) * cross ξ (b' - b) < 0 := mul_neg_of_pos_of_neg hpq hsneg
        linarith [mul_nonneg h2.le h6, mul_nonneg h1.le h7]
      subst hbc
      have h := hdiag a b d hp' hq'
      rw [dist_comm, dist_eq_norm] at h
      have e : b - a + (d - b) = d - a := by abel
      rw [e]
      exact h)).2 (by
        rw [hT, Finset.card_erase_of_mem hs, card_ccwSides hX h3]
        omega)
  have hsum := Finset.add_sum_erase (ccwSides X) (fun p : R2d × R2d => p.2 - p.1) hs
  rw [sum_ccwSides_sub hX h3] at hsum
  rw [← hT] at hsum
  have h9 := eq_neg_of_add_eq_zero_right hsum
  rw [h9, norm_neg, hnorm s hs] at hmain
  exact lt_irrefl _ hmain
theorem neg_ne_zero_vec {ξ : R2d} (hξ : ξ ≠ 0) : -ξ ≠ 0 := neg_ne_zero.2 hξ
theorem abs_sum_sign_le_of_count {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (m : ℕ)
    (h : ∀ ξ : R2d, ξ ≠ 0 → m ≤ 2 * ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) < 0)).card +
      ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) = 0)).card) {ξ : R2d} (hξ : ξ ≠ 0) :
    |∑ p ∈ ccwSides X, ((SignType.sign (cross ξ (p.2 - p.1)) : SignType) : ℤ)| ≤ (X.card : ℤ) - m := by
  have key : ∀ ζ : R2d, ζ ≠ 0 →
      ∑ p ∈ ccwSides X, ((SignType.sign (cross ζ (p.2 - p.1)) : SignType) : ℤ) ≤ (X.card : ℤ) - m := by
    intro ζ hζ
    have h1 := sum_one_sub_sign (ccwSides X) (fun p => cross ζ (p.2 - p.1))
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_ccwSides hX h3, nsmul_eq_mul, mul_one] at h1
    have h2 := h ζ hζ
    zify at h2
    linarith
  rw [abs_le]
  refine ⟨?_, key ξ hξ⟩
  have h1 := key (-ξ) (neg_ne_zero_vec hξ)
  have h2 : ∑ p ∈ ccwSides X, ((SignType.sign (cross (-ξ) (p.2 - p.1)) : SignType) : ℤ) =
      -∑ p ∈ ccwSides X, ((SignType.sign (cross ξ (p.2 - p.1)) : SignType) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have e : cross (-ξ) (p.2 - p.1) = -cross ξ (p.2 - p.1) := by
      simp only [cross, PiLp.neg_apply]
      ring
    rw [e, Left.sign_neg]
    simp
  rw [h2] at h1
  linarith
theorem abs_sum_sign_le_sub_two {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {ξ : R2d} (hξ : ξ ≠ 0) :
    |∑ p ∈ ccwSides X, ((SignType.sign (cross ξ (p.2 - p.1)) : SignType) : ℤ)| ≤ (X.card : ℤ) - 2 := by
  refine abs_sum_sign_le_of_count hX h3 2 (fun ζ hζ => ?_) hξ
  obtain ⟨s, hs, hsneg⟩ := exists_side_neg hX h3 hζ
  have hsN : s ∈ (ccwSides X).filter (fun p => cross ζ (p.2 - p.1) < 0) := Finset.mem_filter.2 ⟨hs, hsneg⟩
  have := Finset.card_pos.2 ⟨s, hsN⟩
  omega
theorem abs_sum_sign_le_sub_four {X : Finset R2d} (hX : InConvexPosition X) (h4 : 4 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) (hdiag : ∀ a b c, IsSide X a b → IsSide X b c → 1 < dist a c)
    {ξ : R2d} (hξ : ξ ≠ 0) :
    |∑ p ∈ ccwSides X, ((SignType.sign (cross ξ (p.2 - p.1)) : SignType) : ℤ)| ≤ (X.card : ℤ) - 4 :=
  abs_sum_sign_le_of_count hX (by omega) 4 (fun _ hζ => four_le_count hX h4 hunit hdiag hζ) hξ
theorem real_sign_eq (x : ℝ) : Real.sign x = (((SignType.sign x : SignType) : ℤ) : ℝ) := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [Real.sign_of_neg h, h]
  · simp [h]
  · simp [Real.sign_of_pos h, h]
theorem abs_sum_real_sign_le_sub_two {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {ξ : R2d}
    (hξ : ξ ≠ 0) : |∑ p ∈ ccwSides X, Real.sign (cross ξ (p.2 - p.1))| ≤ (X.card : ℝ) - 2 := by
  simp only [real_sign_eq]
  exact_mod_cast abs_sum_sign_le_sub_two hX h3 hξ
theorem abs_sum_real_sign_le_sub_four {X : Finset R2d} (hX : InConvexPosition X) (h4 : 4 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) (hdiag : ∀ a b c, IsSide X a b → IsSide X b c → 1 < dist a c)
    {ξ : R2d} (hξ : ξ ≠ 0) : |∑ p ∈ ccwSides X, Real.sign (cross ξ (p.2 - p.1))| ≤ (X.card : ℝ) - 4 := by
  simp only [real_sign_eq]
  exact_mod_cast abs_sum_sign_le_sub_four hX h4 hunit hdiag hξ
noncomputable def unitSquare : Finset R2d := {!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]}
theorem mem_unitSquare {v : R2d} : v ∈ unitSquare ↔ (v 0 = 0 ∨ v 0 = 1) ∧ (v 1 = 0 ∨ v 1 = 1) := by
  have h : ∀ s t : ℝ, v = !₂[s, t] ↔ v 0 = s ∧ v 1 = t := by
    intro s t
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      exact ext2 h0 h1
  simp only [unitSquare, Finset.mem_insert, Finset.mem_singleton, h]
  tauto
theorem card_unitSquare : unitSquare.card = 4 := by
  have h : ∀ s t s' t' : ℝ, (!₂[s, t] : R2d) = !₂[s', t'] → s = s' ∧ t = t' := fun s t s' t' h =>
    ⟨congrArg (fun v : R2d => v 0) h, congrArg (fun v : R2d => v 1) h⟩
  unfold unitSquare
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · rw [Finset.mem_singleton]
    intro h1
    linarith [(h _ _ _ _ h1).1]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h1)
    · linarith [(h _ _ _ _ h1).2]
    · linarith [(h _ _ _ _ h1).1]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h1 | h1)
    · linarith [(h _ _ _ _ h1).1]
    · linarith [(h _ _ _ _ h1).1]
    · linarith [(h _ _ _ _ h1).2]
theorem inConvexPosition_unitSquare : InConvexPosition unitSquare := by
  have hbox : convexHull ℝ (unitSquare : Set R2d) ⊆ {v : R2d | ∀ i : Fin 2, 0 ≤ v i ∧ v i ≤ 1} := by
    refine convexHull_min ?_ ?_
    · intro v hv
      obtain ⟨h0, h1⟩ := mem_unitSquare.1 (Finset.mem_coe.1 hv)
      intro i
      fin_cases i
      · rcases h0 with h | h <;> simp [h]
      · rcases h1 with h | h <;> simp [h]
    · intro v hv w hw a b ha hb hab i
      obtain ⟨h1, h2⟩ := hv i
      obtain ⟨h3, h4⟩ := hw i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · positivity
      · nlinarith [mul_nonneg ha (sub_nonneg.2 h2), mul_nonneg hb (sub_nonneg.2 h4)]
  have hcoord : ∀ s t r a b : ℝ, 0 < a → 0 < b → a + b = 1 → 0 ≤ s ∧ s ≤ 1 → 0 ≤ t ∧ t ≤ 1 → a * s + b * t = r →
      r = 0 ∨ r = 1 → s = r := by
    rintro s t r a b ha hb hab ⟨h1, h2⟩ ⟨h3, h4⟩ h (rfl | rfl)
    · nlinarith [mul_nonneg ha.le h1, mul_nonneg hb.le h3, (mul_eq_zero.1 (le_antisymm
        (by linarith [mul_nonneg hb.le h3] : a * s ≤ 0) (mul_nonneg ha.le h1))).resolve_left ha.ne']
    · have h5 : a * (1 - s) = 0 := le_antisymm
        (by nlinarith [mul_nonneg hb.le (sub_nonneg.2 h4)]) (mul_nonneg ha.le (sub_nonneg.2 h2))
      linarith [(mul_eq_zero.1 h5).resolve_left ha.ne']
  intro x hx
  obtain ⟨hx0, hx1⟩ := mem_unitSquare.1 hx
  refine mem_extremePoints_iff_left.2 ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 hx), ?_⟩
  rintro y hy z hz ⟨a, b, ha, hb, hab, h⟩
  have h0 : a * y 0 + b * z 0 = x 0 := by
    rw [← h]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : a * y 1 + b * z 1 = x 1 := by
    rw [← h]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ext2 (hcoord _ _ _ a b ha hb hab (hbox hy 0) (hbox hz 0) h0 hx0)
    (hcoord _ _ _ a b ha hb hab (hbox hy 1) (hbox hz 1) h1 hx1)
theorem isSide_unitSquare {a b : R2d} (h : IsSide unitSquare a b) :
    (a 0 = 0 ∧ a 1 = 0 ∧ b 0 = 1 ∧ b 1 = 0) ∨ (a 0 = 1 ∧ a 1 = 0 ∧ b 0 = 1 ∧ b 1 = 1) ∨
    (a 0 = 1 ∧ a 1 = 1 ∧ b 0 = 0 ∧ b 1 = 1) ∨ (a 0 = 0 ∧ a 1 = 1 ∧ b 0 = 0 ∧ b 1 = 0) := by
  obtain ⟨ha, hb, hab, hs⟩ := h
  have h' : ∀ s t : ℝ, (s = 0 ∨ s = 1) → (t = 0 ∨ t = 1) →
      0 ≤ (b 0 - a 0) * (t - a 1) - (b 1 - a 1) * (s - a 0) := fun s t hs' ht' =>
    hs !₂[s, t] (mem_unitSquare.2 ⟨hs', ht'⟩)
  have h00 := h' 0 0 (Or.inl rfl) (Or.inl rfl)
  have h10 := h' 1 0 (Or.inr rfl) (Or.inl rfl)
  have h11 := h' 1 1 (Or.inr rfl) (Or.inr rfl)
  have h01 := h' 0 1 (Or.inl rfl) (Or.inr rfl)
  have hne : ¬ (a 0 = b 0 ∧ a 1 = b 1) := fun h => hab (ext2 h.1 h.2)
  obtain ⟨ha0, ha1⟩ := mem_unitSquare.1 ha
  obtain ⟨hb0, hb1⟩ := mem_unitSquare.1 hb
  rcases ha0 with ha0 | ha0 <;> rcases ha1 with ha1 | ha1 <;> rcases hb0 with hb0 | hb0 <;>
    rcases hb1 with hb1 | hb1 <;> rw [ha0, ha1, hb0, hb1] at h00 h10 h11 h01 hne <;>
    first
      | (exfalso; exact hne ⟨rfl, rfl⟩)
      | (exfalso; linarith)
      | simp [ha0, ha1, hb0, hb1]
theorem unitSquare_hyps : InConvexPosition unitSquare ∧ 4 ≤ unitSquare.card ∧
    (∀ a b, IsSide unitSquare a b → dist a b = 1) ∧
    (∀ a b c, IsSide unitSquare a b → IsSide unitSquare b c → 1 < dist a c) := by
  refine ⟨inConvexPosition_unitSquare, card_unitSquare.ge, fun a b h => ?_, fun a b c h h' => ?_⟩
  · have hd := dist_sq_eq a b
    have : dist a b ^ 2 = 1 := by
      rcases isSide_unitSquare h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        rw [hd, h1, h2, h3, h4] <;> norm_num
    exact (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).1 this
  · have hd := dist_sq_eq a c
    have h2 : (1 : ℝ) ^ 2 < dist a c ^ 2 := by
      rw [hd]
      rcases isSide_unitSquare h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        rcases isSide_unitSquare h' with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ <;>
        first
          | (exfalso; linarith)
          | (rw [h1, h2, k3, k4]; norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg h2
end E99Hoop.SecOne
end

section -- E99Hoop.SecOne.Round
open scoped EuclideanGeometry
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc)
namespace E99Hoop.SecOne
structure NearRound (X : Finset R2d) (o : R2d) (R δ : ℝ) : Prop where
  conv : InConvexPosition X
  three : 3 ≤ X.card
  nonneg : 0 ≤ δ
  small : 100 * δ ≤ R
  pos : 0 < R
  protected inner : Metric.closedBall o (R - δ) ⊆ convexHull ℝ (X : Set R2d)
  outer : ∀ x ∈ X, dist x o ≤ R + δ
noncomputable def sideDir (a b : R2d) : R2d := ‖b - a‖⁻¹ • (b - a)
theorem norm_sideDir {a b : R2d} (h : a ≠ b) : ‖sideDir a b‖ = 1 := by
  unfold sideDir
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm))
theorem dist_smul_sideDir {a b : R2d} (h : a ≠ b) : dist a b • sideDir a b = b - a := by
  unfold sideDir
  rw [dist_comm, dist_eq_norm, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)), one_smul]
theorem inner_neg_J (v u : R2d) : inner ℝ v (-J u) = cross v u := by
  simp only [inner_eq, PiLp.neg_apply, J_zero_coord, J_one_coord, cross]
  ring
theorem norm_sq_split (v : R2d) {u : R2d} (hu : ‖u‖ = 1) :
    ‖v‖ ^ 2 = (inner ℝ v (-J u)) ^ 2 + (inner ℝ v u) ^ 2 := by
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  rw [inner_neg_J, norm_sq_eq, inner_eq, cross]
  linear_combination (-(v 0 ^ 2) - v 1 ^ 2) * h
theorem cross_nonneg_of_mem_hull {X : Finset R2d} {a b p : R2d} (hs : IsSide X a b)
    (hp : p ∈ convexHull ℝ (X : Set R2d)) : 0 ≤ cross (b - a) (p - a) := by
  have hconv : Convex ℝ {q : R2d | 0 ≤ cross (b - a) (q - a)} := by
    intro q hq r hr s t hs' ht hst
    have hq' : 0 ≤ cross (b - a) (q - a) := hq
    have hr' : 0 ≤ cross (b - a) (r - a) := hr
    have : cross (b - a) (s • q + t • r - a) =
        s * cross (b - a) (q - a) + t * cross (b - a) (r - a) := by
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hst
    show 0 ≤ cross (b - a) (s • q + t • r - a)
    rw [this]
    positivity
  exact convexHull_min (fun c hc => hs.2.2.2 c hc) hconv hp
namespace NearRound
variable {X : Finset R2d} {o : R2d} {R δ : ℝ}
theorem sub_pos (h : NearRound X o R δ) : 0 < R - δ := by
  linarith [h.small, h.pos, h.nonneg]
theorem dist_le_of_mem_hull (h : NearRound X o R δ) {x : R2d} (hx : x ∈ convexHull ℝ (X : Set R2d)) :
    dist x o ≤ R + δ :=
  convexHull_min (fun y hy => Metric.mem_closedBall.2 (h.outer y hy)) (convex_closedBall o (R + δ)) hx
theorem segment_subset {a b x : R2d} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    x ∈ convexHull ℝ (X : Set R2d) :=
  (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hs.1) (subset_convexHull ℝ _ hs.2.1) hx
theorem inner_normal_eq {a b x : R2d} (hx : x ∈ segment ℝ a b) :
    inner ℝ (x - o) (-J (sideDir a b)) = inner ℝ (a - o) (-J (sideDir a b)) := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, -, rfl⟩ := hx
  simp only [inner_neg_J, sideDir, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
theorem le_inner_normal (h : NearRound X o R δ) {a b x : R2d} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    R - δ ≤ inner ℝ (x - o) (-J (sideDir a b)) := by
  rw [inner_normal_eq hx]
  have hu := norm_sideDir hs.2.2.1
  have hd : 0 < dist a b := dist_pos.2 hs.2.2.1
  have hp : o + (R - δ) • (-J (sideDir a b)) ∈ convexHull ℝ (X : Set R2d) := by
    apply h.inner
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, norm_J, hu,
      mul_one, Real.norm_eq_abs, abs_of_pos h.sub_pos]
  have hc := cross_nonneg_of_mem_hull hs hp
  rw [← dist_smul_sideDir hs.2.2.1, cross_smul_left] at hc
  have hc' := nonneg_of_mul_nonneg_right hc hd
  have hn : (sideDir a b) 0 ^ 2 + (sideDir a b) 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  have key : cross (sideDir a b) (o + (R - δ) • (-J (sideDir a b)) - a) =
      inner ℝ (a - o) (-J (sideDir a b)) - (R - δ) := by
    simp only [inner_neg_J, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      J_zero_coord, J_one_coord, smul_eq_mul]
    linear_combination (-(R - δ)) * hn
  linarith
theorem le_dist (h : NearRound X o R δ) {a b x : R2d} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    R - δ ≤ dist x o := by
  have h1 := h.le_inner_normal hs hx
  have h2 := real_inner_le_norm (x - o) (-J (sideDir a b))
  rw [norm_neg, norm_J, norm_sideDir hs.2.2.1, mul_one, ← dist_eq_norm] at h2
  linarith
theorem dist_le (h : NearRound X o R δ) {a b x : R2d} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    dist x o ≤ R + δ := h.dist_le_of_mem_hull (segment_subset hs hx)
theorem le_dist_corner (h : NearRound X o R δ) {a : R2d} (ha : a ∈ X) : R - δ ≤ dist a o :=
  h.le_dist (isSide_polySucc h.conv h.three ha) (left_mem_segment ℝ _ _)
theorem dist_corner_pos (h : NearRound X o R δ) {a : R2d} (ha : a ∈ X) : 0 < dist a o :=
  h.sub_pos.trans_le (h.le_dist_corner ha)
theorem norm_sub_normal_le (h : NearRound X o R δ) {a b x : R2d} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    ‖x - o - R • (-J (sideDir a b))‖ ≤ 21 / 10 * √(δ * R) := by
  have h1 := h.le_inner_normal hs hx
  have h2 := h.dist_le hs hx
  have hδ := h.nonneg
  have hR := h.pos
  have hsm := h.small
  have hsq : ‖x - o - R • (-J (sideDir a b))‖ ^ 2 ≤ (21 / 10 * √(δ * R)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq_real, inner_smul_right, norm_smul, norm_neg, norm_J,
      norm_sideDir hs.2.2.1, mul_one, Real.norm_eq_abs, sq_abs, ← dist_eq_norm]
    have h3 : dist x o ^ 2 ≤ (R + δ) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
    have h4 : R * (R - δ) ≤ R * inner ℝ (x - o) (-J (sideDir a b)) := mul_le_mul_of_nonneg_left h1 hR.le
    nlinarith [mul_le_mul_of_nonneg_left hsm hδ, mul_nonneg hδ hR.le]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
theorem abs_inner_dir_le (h : NearRound X o R δ) {a b x : R2d} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    |inner ℝ (x - o) (sideDir a b)| ≤ 2 * √(δ * R) := by
  have h1 := h.le_inner_normal hs hx
  have h2 := h.dist_le hs hx
  have hsp := norm_sq_split (x - o) (norm_sideDir hs.2.2.1)
  rw [← dist_eq_norm] at hsp
  have h3 : dist x o ^ 2 ≤ (R + δ) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  have h4 := pow_le_pow_left₀ h.sub_pos.le h1 2
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg h.nonneg h.pos.le)]
  nlinarith
theorem norm_dir_sub_le (h : NearRound X o R δ) {a b x : R2d} (hs : IsSide X a b) (hx : x ∈ segment ℝ a b) :
    ‖sideDir a b - J (‖x - o‖⁻¹ • (x - o))‖ ≤ 2 * √(δ / R) := by
  have h1 := h.le_inner_normal hs hx
  have h2 := h.dist_le hs hx
  have h0 := h.le_dist hs hx
  have hδ := h.nonneg
  have hR := h.pos
  have hpos : 0 < ‖x - o‖ := by rw [← dist_eq_norm]; exact h.sub_pos.trans_le h0
  rw [dist_eq_norm] at h2
  have hin : inner ℝ (sideDir a b) (J (‖x - o‖⁻¹ • (x - o))) =
      ‖x - o‖⁻¹ * inner ℝ (x - o) (-J (sideDir a b)) := by
    rw [J_smul, inner_smul_right, real_inner_comm, inner_J_left, inner_neg_J]
  have hsq : ‖sideDir a b - J (‖x - o‖⁻¹ • (x - o))‖ ^ 2 ≤ (2 * √(δ / R)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq_real, hin, norm_J, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hpos.ne', norm_sideDir hs.2.2.1]
    have h5 : (R - δ) / (R + δ) ≤ ‖x - o‖⁻¹ * inner ℝ (x - o) (-J (sideDir a b)) := by
      rw [← div_eq_inv_mul]
      exact div_le_div₀ (h.sub_pos.le.trans h1) h1 hpos h2
    have h6 : 1 - 2 * (δ / R) ≤ (R - δ) / (R + δ) := by
      rw [le_div_iff₀ (by positivity)]
      have h7 : δ / R * R = δ := div_mul_cancel₀ _ hR.ne'
      have h8 : 0 ≤ δ / R * δ := by positivity
      nlinarith
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
theorem inner_dir_sub {a b : R2d} (hab : a ≠ b) :
    inner ℝ (b - o) (sideDir a b) - inner ℝ (a - o) (sideDir a b) = dist a b := by
  rw [← inner_sub_left, sub_sub_sub_cancel_right, ← dist_smul_sideDir hab, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_sideDir hab]
  ring
theorem side_length_le (h : NearRound X o R δ) {a b : R2d} (hs : IsSide X a b) :
    dist a b ≤ 4 * √(δ * R) := by
  have h1 := abs_le.1 (h.abs_inner_dir_le hs (left_mem_segment ℝ a b))
  have h2 := abs_le.1 (h.abs_inner_dir_le hs (right_mem_segment ℝ a b))
  have h3 := inner_dir_sub (o := o) hs.2.2.1
  linarith [h1.1, h2.2]
theorem cross_eq {a b : R2d} (hab : a ≠ b) :
    cross (a - o) (b - o) = dist a b * inner ℝ (a - o) (-J (sideDir a b)) := by
  rw [inner_neg_J, ← cross_smul_right, dist_smul_sideDir hab]
  simp only [cross, PiLp.sub_apply]
  ring
theorem le_cross (h : NearRound X o R δ) {a b : R2d} (hs : IsSide X a b) :
    (R - δ) * dist a b ≤ cross (a - o) (b - o) := by
  rw [cross_eq hs.2.2.1, mul_comm]
  exact mul_le_mul_of_nonneg_left (h.le_inner_normal hs (left_mem_segment ℝ a b)) dist_nonneg
theorem cross_pos (h : NearRound X o R δ) {a b : R2d} (hs : IsSide X a b) :
    0 < cross (a - o) (b - o) :=
  (mul_pos h.sub_pos (dist_pos.2 hs.2.2.1)).trans_le (h.le_cross hs)
theorem abs_dist_sub_dist_le (h : NearRound X o R δ) {a b : R2d} (hs : IsSide X a b) :
    |dist b o - dist a o| ≤ 21 / 10 * √(δ / R) * dist a b := by
  have hR := h.pos
  have hδ := h.nonneg
  have ha := h.le_dist hs (left_mem_segment ℝ a b)
  have hb := h.le_dist hs (right_mem_segment ℝ a b)
  have h1 := h.abs_inner_dir_le hs (left_mem_segment ℝ a b)
  have h2 := h.abs_inner_dir_le hs (right_mem_segment ℝ a b)
  have hu := norm_sideDir hs.2.2.1
  have sa := norm_sq_split (a - o) hu
  have sb := norm_sq_split (b - o) hu
  rw [← dist_eq_norm] at sa sb
  rw [inner_normal_eq (right_mem_segment ℝ a b)] at sb
  have h3 := inner_dir_sub (o := o) hs.2.2.1
  set A := inner ℝ (a - o) (sideDir a b)
  set B := inner ℝ (b - o) (sideDir a b)
  have hsum : |B + A| ≤ 4 * √(δ * R) := (abs_add_le _ _).trans (by linarith)
  have hsq : √(δ * R) = √(δ / R) * R := by
    rw [show δ * R = δ / R * R ^ 2 by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
  have hprod : (dist b o - dist a o) * (dist b o + dist a o) = dist a b * (B + A) := by
    rw [← h3]
    linear_combination sb - sa
  have habs : |dist b o - dist a o| * (dist b o + dist a o) ≤ dist a b * (4 * (√(δ / R) * R)) := by
    rw [← hsq, ← abs_of_nonneg (add_nonneg (dist_nonneg (x := b) (y := o)) (dist_nonneg (x := a) (y := o))),
      ← abs_mul, hprod, abs_mul, abs_of_nonneg (dist_nonneg (x := a) (y := b))]
    exact mul_le_mul_of_nonneg_left hsum dist_nonneg
  have hlow : 198 / 100 * R ≤ dist b o + dist a o := by linarith [h.small]
  have h4 : |dist b o - dist a o| * (198 / 100 * R) ≤ dist a b * (4 * (√(δ / R) * R)) :=
    (mul_le_mul_of_nonneg_left hlow (abs_nonneg _)).trans habs
  have h5 : 0 ≤ √(δ / R) * dist a b := by positivity
  have h6 : (|dist b o - dist a o| * (198 / 100)) * R ≤ (4 * (√(δ / R) * dist a b)) * R := by linarith
  have h7 := le_of_mul_le_mul_right h6 hR
  linarith
end NearRound
end E99Hoop.SecOne
end
