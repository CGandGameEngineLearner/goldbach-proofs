import Mathlib
import Conjectures.Erdos.P99.Part015
import Conjectures.Erdos.P99.Part022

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

section -- Reduction.Core02#s1
section Roundness
open scoped Real Topology
open MeasureTheory Set Filter
noncomputable section
namespace Erdos99
theorem volume_le_of_pair_deficit {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {d κ θ₁ θ₂ : ℝ}
    (hd : 0 ≤ d) (hκd : κ ≤ d ^ 2) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < π / 2)
    (hup : ∀ p ∈ A, 0 ≤ p.2)
    (hray : ∀ θ r, (r * Real.cos θ, r * Real.sin θ) ∈ A → 0 < r → r ≤ d)
    (hpair : ∀ θ r s, 0 < r → 0 < s → (r * Real.cos θ, r * Real.sin θ) ∈ A →
      (s * Real.cos (θ + π / 2), s * Real.sin (θ + π / 2)) ∈ A → r ^ 2 + s ^ 2 ≤ d ^ 2)
    (hdef : ∀ θ ∈ Icc θ₁ θ₂, ∀ r s, 0 < r → 0 < s → (r * Real.cos θ, r * Real.sin θ) ∈ A →
      (s * Real.cos (θ + π / 2), s * Real.sin (θ + π / 2)) ∈ A → r ^ 2 + s ^ 2 ≤ d ^ 2 - κ)
    (hdef₁ : ∀ θ ∈ Icc θ₁ θ₂, ∀ r, 0 < r → (r * Real.cos θ, r * Real.sin θ) ∈ A →
      r ^ 2 ≤ d ^ 2 - κ)
    (hdef₂ : ∀ θ ∈ Icc θ₁ θ₂, ∀ s, 0 < s →
      (s * Real.cos (θ + π / 2), s * Real.sin (θ + π / 2)) ∈ A → s ^ 2 ≤ d ^ 2 - κ) :
    volume A ≤ ENNReal.ofReal (π * d ^ 2 / 4 - κ * (θ₂ - θ₁) / 2) := by
  set P : ℝ → ℝ → ℝ × ℝ := fun r θ => (r * Real.cos θ, r * Real.sin θ) with hP
  set F : ℝ → ENNReal := fun θ =>
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * {r | P r θ ∈ A}.indicator 1 r with hF
  have hmeas : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * A.indicator 1 (P q.1 q.2)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact (measurable_one.indicator hA).comp (by fun_prop)
  have hpolar : volume A = ∫⁻ θ in Ioo (-π) π, F θ := by
    classical
    rw [← lintegral_indicator_one hA, ← lintegral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ ?_]
    · rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun θ => lintegral_congr fun r => ?_
        simp only [polarCoord_symm_apply, smul_eq_mul, P, Set.indicator, Set.mem_setOf_eq,
          Pi.one_apply]
      · exact hmeas.aemeasurable.congr
          (Filter.Eventually.of_forall fun q => by
            simp only [Function.uncurry, polarCoord_symm_apply, smul_eq_mul, P])
    · exact hmeas.aemeasurable.congr (Filter.Eventually.of_forall fun q => by
        simp only [polarCoord_symm_apply, smul_eq_mul, P])
  have hneg : ∀ θ ∈ Ioo (-π) 0, F θ = 0 := by
    intro θ hθ
    have hs : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1
    refine setLIntegral_eq_zero_iff' measurableSet_Ioi ?_ |>.2 ?_
    · exact (ENNReal.measurable_ofReal.mul ((measurable_one.indicator hA).comp
        (by fun_prop))).aemeasurable
    · refine Filter.Eventually.of_forall fun r hr => ?_
      have : P r θ ∉ A := fun h => by
        have := hup _ h; simp only [P] at this; nlinarith [mem_Ioi.1 hr]
      simp [Set.indicator, this]
  have hpairG : ∀ θ (e : ℝ), 0 ≤ e →
      (∀ r, 0 < r → P r θ ∈ A → r ≤ e) → (∀ s, 0 < s → P s (θ + π / 2) ∈ A → s ≤ e) →
      (∀ r s, 0 < r → 0 < s → P r θ ∈ A → P s (θ + π / 2) ∈ A → r ^ 2 + s ^ 2 ≤ e ^ 2) →
      F θ + F (θ + π / 2) ≤ ENNReal.ofReal (e ^ 2 / 2) := by
    intro θ e he h1 h2 h12
    set S := {r | P r θ ∈ A} ∩ Ioi 0
    set T := {r | P r (θ + π / 2) ∈ A} ∩ Ioi 0
    obtain ⟨hsum, h0S, h0T⟩ := sSup_sq_add_sSup_sq_le (S := S) (T := T) he
      (fun r hr => ⟨hr.2, h1 r hr.2 hr.1⟩)
      (fun r hr => ⟨hr.2, h2 r hr.2 hr.1⟩) (fun r hr s hs => h12 r s hr.2 hs.2 hr.1 hs.1)
    have b1 : F θ ≤ ENNReal.ofReal (sSup S ^ 2 / 2) := lintegral_ray_le h0S fun r hr hr0 =>
      le_csSup ⟨e, fun x hx => h1 x hx.2 hx.1⟩ ⟨hr, hr0⟩
    have b2 : F (θ + π / 2) ≤ ENNReal.ofReal (sSup T ^ 2 / 2) :=
      lintegral_ray_le h0T fun r hr hr0 =>
        le_csSup ⟨e, fun x hx => h2 x hx.2 hx.1⟩ ⟨hr, hr0⟩
    calc F θ + F (θ + π / 2) ≤ ENNReal.ofReal (sSup S ^ 2 / 2) + ENNReal.ofReal (sSup T ^ 2 / 2) := add_le_add b1 b2
      _ = ENNReal.ofReal (sSup S ^ 2 / 2 + sSup T ^ 2 / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (e ^ 2 / 2) := ENNReal.ofReal_le_ofReal (by linarith)
  have hpair1 : ∀ θ, F θ + F (θ + π / 2) ≤ ENNReal.ofReal (d ^ 2 / 2) := fun θ =>
    hpairG θ d hd (fun r hr h => hray θ r h hr) (fun s hs h => hray _ s h hs)
      (fun r s hr hs h1 h2 => hpair θ r s hr hs h1 h2)
  have he0 : 0 ≤ d ^ 2 - κ := by linarith
  have hpair2 : ∀ θ ∈ Icc θ₁ θ₂, F θ + F (θ + π / 2) ≤ ENNReal.ofReal ((d ^ 2 - κ) / 2) := by
    intro θ hθ
    have := hpairG θ √(d ^ 2 - κ) (Real.sqrt_nonneg _)
      (fun r hr h => Real.le_sqrt_of_sq_le (hdef₁ θ hθ r hr h))
      (fun s hs h => Real.le_sqrt_of_sq_le (hdef₂ θ hθ s hs h))
      (fun r s hr hs h1 h2 => by rw [Real.sq_sqrt he0]; exact hdef θ hθ r s hr hs h1 h2)
    rwa [Real.sq_sqrt he0] at this
  rw [hpolar]
  have hsplit : Ioo (-π) π = Ioo (-π) 0 ∪ (Ico 0 (π / 2) ∪ Ico (π / 2) π) := by
    ext θ; simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : θ < 0
      · left; exact ⟨h1, h⟩
      · right; by_cases h' : θ < π / 2
        · left; exact ⟨le_of_not_gt h, h'⟩
        · right; exact ⟨le_of_not_gt h', h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [Real.pi_pos]
  have hshift : ∫⁻ θ in Ico (π / 2) π, F θ = ∫⁻ θ in Ico 0 (π / 2), F (θ + π / 2) := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self (μ := volume) _ (π / 2)]
    refine lintegral_congr fun θ => ?_
    by_cases h : θ ∈ Ico 0 (π / 2)
    · have h' : θ + π / 2 ∈ Ico (π / 2) π := by
        obtain ⟨h1, h2⟩ := h; constructor <;> linarith
      simp [Set.indicator, h, h']
    · have h' : θ + π / 2 ∉ Ico (π / 2) π := by
        intro ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩
      simp [Set.indicator, h, h']
  set I := Icc θ₁ θ₂ with hI
  have hIsub : I ⊆ Ico 0 (π / 2) := fun θ hθ => ⟨hθ₁.trans hθ.1, hθ.2.trans_lt hθ₂⟩
  have hbound : ∀ θ, F θ + F (θ + π / 2) ≤
      I.indicator (fun _ => ENNReal.ofReal ((d ^ 2 - κ) / 2)) θ +
        Iᶜ.indicator (fun _ => ENNReal.ofReal (d ^ 2 / 2)) θ := by
    intro θ
    by_cases h : θ ∈ I
    · simp only [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), add_zero]
      exact hpair2 θ h
    · simp only [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h), zero_add]
      exact hpair1 θ
  have hvolI : volume (Ico 0 (π / 2) ∩ I) = ENNReal.ofReal (θ₂ - θ₁) := by
    rw [Set.inter_eq_right.2 hIsub, Real.volume_Icc]
  have hvolIc : volume (Ico 0 (π / 2) ∩ Iᶜ) = ENNReal.ofReal (π / 2 - (θ₂ - θ₁)) := by
    rw [← Set.diff_eq, measure_diff hIsub measurableSet_Icc.nullMeasurableSet
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top), Real.volume_Ico, Real.volume_Icc,
      sub_zero, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ θ₂ - θ₁)]
  calc ∫⁻ θ in Ioo (-π) π, F θ
      ≤ (∫⁻ θ in Ioo (-π) 0, F θ) + ((∫⁻ θ in Ico 0 (π / 2), F θ) +
          ∫⁻ θ in Ico (π / 2) π, F θ) := by
        rw [hsplit]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ = (∫⁻ θ in Ico 0 (π / 2), F θ) + ∫⁻ θ in Ico 0 (π / 2), F (θ + π / 2) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo hneg, lintegral_zero, zero_add, hshift]
    _ ≤ ∫⁻ θ in Ico 0 (π / 2), (F θ + F (θ + π / 2)) := le_lintegral_add _ _
    _ ≤ ∫⁻ θ in Ico 0 (π / 2), (I.indicator (fun _ => ENNReal.ofReal ((d ^ 2 - κ) / 2)) θ +
          Iᶜ.indicator (fun _ => ENNReal.ofReal (d ^ 2 / 2)) θ) := lintegral_mono hbound
    _ = ENNReal.ofReal ((d ^ 2 - κ) / 2) * ENNReal.ofReal (θ₂ - θ₁) +
          ENNReal.ofReal (d ^ 2 / 2) * ENNReal.ofReal (π / 2 - (θ₂ - θ₁)) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
          lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Icc.compl,
          setLIntegral_const, setLIntegral_const, Measure.restrict_apply measurableSet_Icc,
          Measure.restrict_apply measurableSet_Icc.compl, Set.inter_comm, hvolI,
          Set.inter_comm, hvolIc]
    _ = ENNReal.ofReal (π * d ^ 2 / 4 - κ * (θ₂ - θ₁) / 2) := by
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith))
            (mul_nonneg (by positivity) (by linarith))]
        congr 1; ring
lemma pair_deficit_alg {R d B s r G cψ sψ cδ sδ sθ : ℝ} (hR : 0 < R) (hG0 : 0 < G)
    (hGdef : 4 * R ^ 2 - d ^ 2 = G) (hd0 : 0 < d) (hBd : B ≤ d)
    (hψ1 : sψ ^ 2 + cψ ^ 2 = 1) (hδ1 : sδ ^ 2 + cδ ^ 2 = 1)
    (hcψ : 0 ≤ cψ) (hψ : cψ ≤ sψ) (hsψ : 1 / 2 ≤ sψ) (hcψ1 : cψ ≤ 1) (hcδ1 : cδ ≤ 1)
    (hδs : sδ ≤ G / (4 * d ^ 2)) (hδc : 1 - cδ ≤ G / (32 * R ^ 2)) (hsδ : 0 ≤ sδ)
    (hs : 0 ≤ s) (hsd : s ≤ d) (hBψ : B = 2 * R * sψ) (hsθdef : sψ * cδ - cψ * sδ = sθ)
    (hr2 : r ^ 2 ≤ 4 * R ^ 2 * sθ ^ 2) (hq1 : s ^ 2 + B ^ 2 - 2 * s * B * sδ ≤ d ^ 2) :
    r ^ 2 + s ^ 2 ≤ d ^ 2 - sδ * G / 8 := by
  set X := 2 * R * cψ with hX
  have hX2 : X ^ 2 = 4 * R ^ 2 - B ^ 2 := by rw [hX, hBψ]; linear_combination 4 * R ^ 2 * hψ1
  have hX0 : 0 ≤ X := by positivity
  have hX2R : X ≤ 2 * R := by rw [hX]; nlinarith only [hcψ1, hR]
  have hsB : 2 * s * B * sδ ≤ G / 2 := by
    have h1 : s * B ≤ d ^ 2 := by nlinarith only [hsd, hBd, hs, hd0]
    have h2 : sδ * (4 * d ^ 2) ≤ G := by rwa [le_div_iff₀ (by positivity)] at hδs
    nlinarith only [h1, h2, hsδ, hd0]
  have hsX : s ^ 2 ≤ X ^ 2 - G / 2 := by linarith only [hsB, hq1, hX2, hGdef]
  have hGR : G ≤ 4 * R ^ 2 := by nlinarith only [hGdef, hd0]
  have hsX' : s ≤ X - G / (8 * R) := by
    have hGX : G / (8 * R) ≤ X := by
      have h1 : G / 2 ≤ X ^ 2 := by nlinarith only [hsX, hs]
      have h2 : (G / (8 * R)) ^ 2 ≤ G / 2 := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        nlinarith only [hGR, hG0, hR]
      nlinarith only [h1, h2, hX0]
    have hY : s ^ 2 ≤ (X - G / (8 * R)) ^ 2 := by
      have e : (X - G / (8 * R)) ^ 2 = X ^ 2 - X * G / (4 * R) + (G / (8 * R)) ^ 2 := by
        field_simp; ring
      have : X * G / (4 * R) ≤ G / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hX2R, hG0, hR]
      nlinarith only [e, this, hsX, sq_nonneg (G / (8 * R))]
    exact (pow_le_pow_iff_left₀ hs (by linarith) two_ne_zero).1 hY
  have hc' : 2 * R * (1 - cδ) ≤ G / (16 * R) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hδc
    nlinarith only [hδc]
  have key : G / (32 * R) ≤ R * (sψ ^ 2 - cψ ^ 2) * sδ + 2 * R * sψ * cψ * cδ - sψ * s := by
    have h1 : 0 ≤ R * (sψ ^ 2 - cψ ^ 2) * sδ := by
      have : 0 ≤ sψ ^ 2 - cψ ^ 2 := by nlinarith only [hψ, hcψ]
      positivity
    have h2 : sψ * (G / (8 * R) - 2 * R * cψ * (1 - cδ)) ≤ 2 * R * sψ * cψ * cδ - sψ * s := by
      have : sψ * (G / (8 * R) - 2 * R * cψ * (1 - cδ)) =
          2 * R * sψ * cψ * cδ - sψ * (X - G / (8 * R)) := by rw [hX]; ring
      rw [this]
      nlinarith only [hsX', hsψ]
    have h3 : G / (16 * R) ≤ G / (8 * R) - 2 * R * cψ * (1 - cδ) := by
      have : 2 * R * cψ * (1 - cδ) ≤ 2 * R * (1 - cδ) := by
        have : 0 ≤ 1 - cδ := by linarith
        have : 0 ≤ 2 * R * (1 - cδ) := by positivity
        nlinarith only [this, hcψ1]
      have e : G / (8 * R) - G / (16 * R) = G / (16 * R) := by field_simp; ring
      linarith
    have h4 : G / (32 * R) ≤ sψ * (G / (16 * R)) := by
      have e : G / (32 * R) = 1 / 2 * (G / (16 * R)) := by field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hsψ (by positivity)
    have h5 : sψ * (G / (16 * R)) ≤ sψ * (G / (8 * R) - 2 * R * cψ * (1 - cδ)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  have hident : 4 * R ^ 2 * sθ ^ 2 - B ^ 2 =
      4 * R * sδ * (R * (cψ ^ 2 - sψ ^ 2) * sδ - 2 * R * sψ * cψ * cδ) := by
    rw [← hsθdef, hBψ]
    linear_combination (4 * R ^ 2 * sψ ^ 2) * hδ1
  have hfinal : r ^ 2 + s ^ 2 ≤ d ^ 2 - 4 * R * sδ * (R * (sψ ^ 2 - cψ ^ 2) * sδ +
      2 * R * sψ * cψ * cδ - sψ * s) := by
    rw [hBψ] at hq1 hident
    linear_combination hr2 + hq1 + hident
  have : 4 * R * sδ * (G / (32 * R)) = sδ * G / 8 := by field_simp; ring
  nlinarith only [mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 4 * R * sδ), hfinal, this]
lemma pair_deficit_geom {R d B ψ δ r s : ℝ} (hR : 0 < R)
    (hG : d ^ 2 < 4 * R ^ 2) (hB : 0 < B) (hcψ : 0 ≤ Real.cos ψ)
    (hψ : Real.cos ψ ≤ Real.sin ψ)
    (hbO : (B * Real.cos ψ) ^ 2 + (B * Real.sin ψ - R) ^ 2 = R ^ 2) (hBd : B ≤ d)
    (hδs : Real.sin δ ≤ (4 * R ^ 2 - d ^ 2) / (4 * d ^ 2))
    (hδc : 1 - Real.cos δ ≤ (4 * R ^ 2 - d ^ 2) / (32 * R ^ 2))
    (hsδ : 0 ≤ Real.sin δ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hsd : s ≤ d)
    (hp : (r * Real.cos (ψ - δ)) ^ 2 + (r * Real.sin (ψ - δ) - R) ^ 2 ≤ R ^ 2)
    (hq : (s * Real.cos (ψ - δ + π / 2) - B * Real.cos ψ) ^ 2 +
      (s * Real.sin (ψ - δ + π / 2) - B * Real.sin ψ) ^ 2 ≤ d ^ 2) :
    r ^ 2 + s ^ 2 ≤ d ^ 2 - Real.sin δ * (4 * R ^ 2 - d ^ 2) / 8 := by
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hq
  rw [Real.cos_sub] at hp hq
  rw [Real.sin_sub] at hp hq
  have hψ1 := Real.sin_sq_add_cos_sq ψ
  have hδ1 := Real.sin_sq_add_cos_sq δ
  generalize Real.cos ψ = cψ at *
  generalize Real.sin ψ = sψ at *
  generalize Real.cos δ = cδ at *
  generalize Real.sin δ = sδ at *
  generalize hGdef : 4 * R ^ 2 - d ^ 2 = G at *
  have hG0 : 0 < G := by linarith
  have hd0 : 0 < d := hB.trans_le hBd
  have e1 : (cψ * cδ + sψ * sδ) ^ 2 + (sψ * cδ - cψ * sδ) ^ 2 = 1 := by
    linear_combination (sδ ^ 2 + cδ ^ 2) * hψ1 + hδ1
  have e2 : sψ * (cψ * cδ + sψ * sδ) - cψ * (sψ * cδ - cψ * sδ) = sδ := by
    linear_combination sδ * hψ1
  have hBψ : B = 2 * R * sψ := by
    have : B * (B - 2 * R * sψ) = 0 := by linear_combination hbO - B ^ 2 * hψ1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hsψ : 1 / 2 ≤ sψ := by
    have h1 : cψ ^ 2 ≤ sψ ^ 2 := by nlinarith only [hψ, hcψ]
    nlinarith only [h1, hψ1, hψ, hcψ]
  have hcψ1 : cψ ≤ 1 := by nlinarith only [hψ1, hcψ]
  have hcδ1 : cδ ≤ 1 := by nlinarith only [hδ1]
  generalize hsθdef : sψ * cδ - cψ * sδ = sθ at *
  have hr1 : r ^ 2 ≤ 2 * R * sθ * r := by linear_combination hp - r ^ 2 * e1
  have hr2 : r ^ 2 ≤ 4 * R ^ 2 * sθ ^ 2 := by
    rcases hr.lt_or_eq with h | h
    · have : r ≤ 2 * R * sθ := le_of_mul_le_mul_right (by linarith only [hr1]) h
      nlinarith only [this, hr]
    · rw [← h]; nlinarith only [sq_nonneg (R * sθ)]
  have hq1 : s ^ 2 + B ^ 2 - 2 * s * B * sδ ≤ d ^ 2 := by
    linear_combination hq - s ^ 2 * e1 - B ^ 2 * hψ1 + 2 * s * B * e2
  have := pair_deficit_alg hR hG0 hGdef hd0 hBd hψ1 hδ1 hcψ hψ hsψ hcψ1 hcδ1 hδs hδc hsδ hs
    hsd hBψ hsθdef hr2 hq1
  linarith only [this]
lemma exists_angle_of_le {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hβ₂ : 0 < β₂) :
    ∃ ψ : ℝ, β₁ = √(β₁ ^ 2 + β₂ ^ 2) * Real.cos ψ ∧ β₂ = √(β₁ ^ 2 + β₂ ^ 2) * Real.sin ψ ∧
      π / 4 ≤ ψ ∧ ψ ≤ π / 2 ∧ 0 ≤ Real.cos ψ ∧ Real.cos ψ ≤ Real.sin ψ := by
  set B := √(β₁ ^ 2 + β₂ ^ 2) with hB
  have hB0 : 0 < B := Real.sqrt_pos.2 (by positivity)
  have hB2 : B ^ 2 = β₁ ^ 2 + β₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hle : β₁ / B ≤ 1 := by
    rw [div_le_one hB0]
    nlinarith [sq_nonneg β₂]
  have hcos : Real.cos (Real.arccos (β₁ / B)) = β₁ / B :=
    Real.cos_arccos (by linarith [div_nonneg hβ₁ hB0.le]) hle
  have hsin : Real.sin (Real.arccos (β₁ / B)) = β₂ / B := by
    rw [Real.sin_arccos]
    have : 1 - (β₁ / B) ^ 2 = (β₂ / B) ^ 2 := by
      field_simp; linarith
    rw [this, Real.sqrt_sq (div_nonneg hβ₂.le hB0.le)]
  refine ⟨Real.arccos (β₁ / B), ?_, ?_, ?_, Real.arccos_le_pi_div_two.2 (div_nonneg hβ₁ hB0.le),
    ?_, ?_⟩
  · rw [hcos]; field_simp
  · rw [hsin]; field_simp
  · by_contra h
    push_neg at h
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (Real.arccos_nonneg _)
      (by linarith [Real.pi_pos]) h
    have h2 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos, Real.arccos_nonneg (β₁ / B)]) (by linarith [Real.pi_pos]) h
    rw [Real.cos_pi_div_four] at h1
    rw [Real.sin_pi_div_four] at h2
    rw [hcos] at h1; rw [hsin] at h2
    have : β₁ / B ≤ β₂ / B := div_le_div_of_nonneg_right hβ hB0.le
    linarith
  · rw [hcos]; positivity
  · rw [hcos, hsin]; exact div_le_div_of_nonneg_right hβ hB0.le
set_option maxHeartbeats 800000 in
theorem volume_le_of_circumradius_normalized {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {d R β₁ β₂ : ℝ}
    (hdist : ∀ p ∈ A, ∀ q ∈ A, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ d ^ 2)
    (hsub : ∀ p ∈ A, p.1 ^ 2 + (p.2 - R) ^ 2 ≤ R ^ 2)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ A) (hb : (β₁, β₂) ∈ A) (hβ₁ : 0 ≤ β₁) (hβ₂ : R ≤ β₂)
    (hbO : β₁ ^ 2 + (β₂ - R) ^ 2 = R ^ 2) (hR : 0 < R) (hRd : R ≤ d)
    (hG : d ^ 2 < 4 * R ^ 2) :
    volume A ≤ ENNReal.ofReal (π * d ^ 2 / 4 -
      Real.sin ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2) / 2) * (4 * R ^ 2 - d ^ 2) *
        ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2)) / 32) := by
  have hd0 : 0 < d := hR.trans_le hRd
  have hβ : β₁ ≤ β₂ := by nlinarith
  obtain ⟨ψ, hb1, hb2, hψ4, hψ2, hcψ, hψ⟩ := exists_angle_of_le hβ₁ hβ (hR.trans_le hβ₂)
  set B := √(β₁ ^ 2 + β₂ ^ 2) with hB
  have hB0 : 0 < B := Real.sqrt_pos.2 (by nlinarith)
  have hBd : B ≤ d := by
    have := hdist _ hb _ h0
    simp only [sub_zero] at this
    exact Real.sqrt_le_iff.2 ⟨hd0.le, this⟩
  have hbO' : (B * Real.cos ψ) ^ 2 + (B * Real.sin ψ - R) ^ 2 = R ^ 2 := by
    rw [← hb1, ← hb2]; exact hbO
  set G := 4 * R ^ 2 - d ^ 2 with hGdef
  set δ₀ := G / (16 * d ^ 2) with hδ₀
  have hG0 : 0 < G := by linarith
  have hR2 : R ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hR.le hRd 2
  have hGup : G ≤ 3 * d ^ 2 := by linarith
  have hδ₀0 : 0 < δ₀ := by positivity
  have hδ₀up : δ₀ ≤ 3 / 16 := by rw [hδ₀, div_le_iff₀ (by positivity)]; linarith
  have hδ₀s : δ₀ ≤ G / (4 * d ^ 2) := by
    rw [hδ₀]; exact div_le_div_of_nonneg_left hG0.le (by positivity) (by linarith)
  have hδ₀c : δ₀ ^ 2 / 2 ≤ G / (32 * R ^ 2) := by
    rw [hδ₀, div_pow, le_div_iff₀ (by positivity)]
    rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : G * R ^ 2 ≤ 3 * d ^ 2 * d ^ 2 := by
      have := mul_le_mul hGup hR2 (by positivity) (by positivity); linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hG0.le]
  set κ := Real.sin (δ₀ / 2) * G / 8 with hκ
  have hsin0 : 0 ≤ Real.sin (δ₀ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
  have hκd : κ ≤ d ^ 2 := by
    have := Real.sin_le_one (δ₀ / 2)
    have : κ ≤ 1 * G / 8 := by rw [hκ]; gcongr
    linarith
  have hP : ∀ r θ : ℝ, (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := fun r θ => by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  have hray : ∀ θ r, (r * Real.cos θ, r * Real.sin θ) ∈ A → 0 ≤ r → r ≤ d := by
    intro θ r h hr
    have := hdist _ h _ h0
    simp only [sub_zero, hP] at this
    exact (pow_le_pow_iff_left₀ hr hd0.le two_ne_zero).1 this
  have hgeom : ∀ θ ∈ Icc (ψ - δ₀) (ψ - δ₀ / 2), ∀ r s, 0 ≤ r → 0 ≤ s →
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ - R) ^ 2 ≤ R ^ 2 →
      (s * Real.cos (θ + π / 2) - β₁) ^ 2 + (s * Real.sin (θ + π / 2) - β₂) ^ 2 ≤ d ^ 2 →
      s ≤ d → r ^ 2 + s ^ 2 ≤ d ^ 2 - κ := by
    intro θ hθ r s hr hs hp hq hsd
    have hδ1 : δ₀ / 2 ≤ ψ - θ := by linarith [hθ.2]
    have hδ2 : ψ - θ ≤ δ₀ := by linarith [hθ.1]
    have hθe : ψ - (ψ - θ) = θ := by ring
    have hsδ0 : 0 ≤ Real.sin (ψ - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hδs : Real.sin (ψ - θ) ≤ G / (4 * d ^ 2) :=
      (Real.sin_le (by linarith)).trans (hδ2.trans hδ₀s)
    have hδc : 1 - Real.cos (ψ - θ) ≤ G / (32 * R ^ 2) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := ψ - θ)
      have h2 : (ψ - θ) ^ 2 ≤ δ₀ ^ 2 := pow_le_pow_left₀ (by linarith) hδ2 2
      linarith
    have hp' : (r * Real.cos (ψ - (ψ - θ))) ^ 2 + (r * Real.sin (ψ - (ψ - θ)) - R) ^ 2 ≤ R ^ 2 := by
      rw [hθe]; exact hp
    have hq' : (s * Real.cos (ψ - (ψ - θ) + π / 2) - B * Real.cos ψ) ^ 2 +
        (s * Real.sin (ψ - (ψ - θ) + π / 2) - B * Real.sin ψ) ^ 2 ≤ d ^ 2 := by
      rw [hθe, ← hb1, ← hb2]; exact hq
    have h := pair_deficit_geom hR hG hB0 hcψ hψ hbO' hBd hδs hδc hsδ0 hr hs hsd hp' hq'
    have hmono : Real.sin (δ₀ / 2) ≤ Real.sin (ψ - θ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_gt_three]) hδ1
    have : Real.sin (δ₀ / 2) * G / 8 ≤ Real.sin (ψ - θ) * G / 8 := by gcongr
    linarith
  have hfinal := volume_le_of_pair_deficit hA (d := d) (κ := κ) (θ₁ := ψ - δ₀)
    (θ₂ := ψ - δ₀ / 2) hd0.le hκd (by linarith [Real.pi_gt_three]) (by linarith)
    (by linarith)
    (fun p hp => by nlinarith [hsub p hp, sq_nonneg p.1])
    (fun θ r h hr => hray θ r h hr.le)
    (fun θ r s hr hs h1 h2 => by
      have := hdist _ h1 _ h2
      rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at this
      linear_combination this - (r ^ 2 + s ^ 2) * Real.sin_sq_add_cos_sq θ)
    (fun θ hθ r s hr hs h1 h2 => hgeom θ hθ r s hr.le hs.le (hsub _ h1) (hdist _ h2 _ hb)
      (hray _ s h2 hs.le))
    (fun θ hθ r hr h1 => by
      have := hgeom θ hθ r 0 hr.le le_rfl (hsub _ h1)
        (by have := hdist _ hb _ h0; simp only [sub_zero] at this; simpa using this) hd0.le
      linarith)
    (fun θ hθ s hs h2 => by
      have := hgeom θ hθ 0 s le_rfl hs.le (by simp) (hdist _ h2 _ hb) (hray _ s h2 hs.le)
      linarith)
  refine hfinal.trans (le_of_eq ?_)
  congr 1
  rw [hκ]; ring
lemma exists_coord_isometry (a O b : Plane) {R : ℝ} (hR : dist a O = R) :
    ∃ Φ : Plane → ℝ × ℝ, MeasurePreserving Φ volume volume ∧ Continuous Φ ∧
      (∀ x y, ((Φ x).1 - (Φ y).1) ^ 2 + ((Φ x).2 - (Φ y).2) ^ 2 = dist x y ^ 2) ∧
      Φ a = (0, 0) ∧ Φ O = (0, R) ∧ 0 ≤ (Φ b).1 := by
  set w : Plane := R • EuclideanSpace.single 1 1 with hw
  have hnorm : ‖O - a‖ = ‖w‖ := by
    rw [hw, norm_smul, PiLp.norm_single, norm_one, mul_one, ← dist_eq_norm, dist_comm,
      hR, Real.norm_eq_abs, abs_of_nonneg (hR ▸ dist_nonneg)]
  set ρ := Submodule.reflection (ℝ ∙ ((O - a) - w))ᗮ with hρ
  have hρv : ρ (O - a) = w := Submodule.reflection_sub hnorm
  set e : Plane → ℝ × ℝ := fun p => (p 0, p 1) with he
  have hepres : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))
  set Ψ : Plane → ℝ × ℝ := fun x => e (ρ (x - a)) with hΨ
  have hΨpres : MeasurePreserving Ψ volume volume :=
    hepres.comp (ρ.measurePreserving.comp (measurePreserving_sub_right volume a))
  have hΨc : Continuous Ψ := by
    have : Continuous e := by fun_prop
    exact this.comp (ρ.continuous.comp (continuous_id.sub continuous_const))
  have hΨd : ∀ x y, ((Ψ x).1 - (Ψ y).1) ^ 2 + ((Ψ x).2 - (Ψ y).2) ^ 2 = dist x y ^ 2 := by
    intro x y
    have h1 := dist_sq_coord (ρ (x - a)) (ρ (y - a))
    rw [LinearIsometryEquiv.dist_map, dist_sub_right] at h1
    rw [h1]
  have hΨa : Ψ a = (0, 0) := by simp [hΨ, he]
  have hΨO : Ψ O = (0, R) := by
    simp only [hΨ, he, hρv, hw]
    simp
  by_cases hb : 0 ≤ (Ψ b).1
  · exact ⟨Ψ, hΨpres, hΨc, hΨd, hΨa, hΨO, hb⟩
  · set σ : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, p.2) with hσ
    have hσpres : MeasurePreserving σ volume volume := by
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (MeasurePreserving.id (volume : Measure ℝ))
    refine ⟨σ ∘ Ψ, hσpres.comp hΨpres, (by fun_prop : Continuous σ).comp hΨc, fun x y => ?_,
      ?_, ?_, ?_⟩
    · simp only [Function.comp, hσ]
      rw [← hΨd x y]; ring
    · simp [hΨa, hσ]
    · simp [hΨO, hσ]
    · simp only [Function.comp, hσ]; linarith
theorem volume_le_of_circumradius {K : Set Plane} (hK : IsCompact K) {d R : ℝ} {O a b : Plane}
    (hdist : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ d) (hsub : ∀ x ∈ K, dist x O ≤ R)
    (ha : a ∈ K) (hb : b ∈ K) (haO : dist a O = R) (hbO : dist b O = R)
    (hab : inner ℝ (b - O) (a - O) ≤ 0) (hRd : R ≤ d) (hG : d ^ 2 < 4 * R ^ 2) :
    volume K ≤ ENNReal.ofReal (π * d ^ 2 / 4 -
      Real.sin ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2) / 2) * (4 * R ^ 2 - d ^ 2) *
        ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2)) / 32) := by
  have hd0 : 0 ≤ d := (dist_self a).symm.le.trans (hdist a ha a ha)
  have hR : 0 < R := by
    rcases (haO ▸ dist_nonneg : 0 ≤ R).lt_or_eq with h | h
    · exact h
    · rw [← h] at hG; nlinarith
  obtain ⟨Φ, hΦpres, hΦc, hΦd, hΦa, hΦO, hΦb⟩ := exists_coord_isometry a O b haO
  have hinj : Function.Injective Φ := by
    intro x y h
    have := hΦd x y
    rw [h, sub_self, sub_self] at this
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg (dist x y)]))
  set A := Φ '' K with hAdef
  have hAc : IsCompact A := hK.image hΦc
  have hvol : volume K = volume A := by
    rw [← hΦpres.measure_preimage hAc.isClosed.measurableSet.nullMeasurableSet, hAdef,
      hinj.preimage_image]
  rw [hvol]
  have hab2 : 2 * R ^ 2 ≤ dist b a ^ 2 := by
    rw [dist_eq_norm, show b - a = (b - O) - (a - O) by abel, norm_sub_sq_real, ← dist_eq_norm,
      ← dist_eq_norm, hbO, haO]
    linarith
  have hβ := hΦd b O
  have hβa := hΦd b a
  rw [hΦO, hbO] at hβ
  rw [hΦa] at hβa
  simp only [sub_zero] at hβ hβa
  refine volume_le_of_circumradius_normalized hAc.isClosed.measurableSet (β₁ := (Φ b).1)
    (β₂ := (Φ b).2) ?_ ?_ (hΦa ▸ mem_image_of_mem Φ ha) (mem_image_of_mem Φ hb) hΦb ?_ hβ hR hRd hG
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hΦd x y]
    exact pow_le_pow_left₀ dist_nonneg (hdist x hx y hy) 2
  · rintro _ ⟨x, hx, rfl⟩
    have := hΦd x O
    rw [hΦO] at this
    simp only [sub_zero] at this
    rw [this]
    exact pow_le_pow_left₀ dist_nonneg (hsub x hx) 2
  · nlinarith
lemma exists_circumcenter {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ O : Plane, ∃ R : ℝ, (∀ x ∈ K, dist x O ≤ R) ∧ (∀ O' : Plane, ∃ x ∈ K, R ≤ dist x O') ∧
      ∃ a ∈ K, ∃ b ∈ K, dist a O = R ∧ dist b O = R ∧ inner ℝ (b - O) (a - O) ≤ 0 := by
  have hmax : ∀ O : Plane, ∃ x ∈ K, ∀ y ∈ K, dist y O ≤ dist x O := fun O =>
    hK.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
  choose g hgK hg using hmax
  set f : Plane → ℝ := fun O => dist (g O) O with hf
  have hlip : LipschitzWith 1 f := LipschitzWith.of_le_add fun O O' => by
    have h1 := hg O' (g O) (hgK O)
    have h2 := dist_triangle (g O) O' O
    simp only [hf]; rw [dist_comm O' O] at h2; linarith
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨O, hO, hOmin⟩ := (isCompact_closedBall x0 (f x0)).exists_isMinOn
    ⟨x0, Metric.mem_closedBall_self (dist_nonneg)⟩ hlip.continuous.continuousOn
  have hglob : ∀ O', f O ≤ f O' := by
    intro O'
    have h3 : f O ≤ f x0 := isMinOn_iff.1 hOmin x0 (Metric.mem_closedBall_self dist_nonneg)
    by_cases h : O' ∈ Metric.closedBall x0 (f x0)
    · exact isMinOn_iff.1 hOmin O' h
    · have h1 : f x0 < dist O' x0 := not_le.1 h
      have h2 : dist x0 O' ≤ f O' := hg O' x0 hx0
      rw [dist_comm] at h1
      linarith
  refine ⟨O, f O, hg O, fun O' => ⟨g O', hgK O', hglob O'⟩, g O, hgK O, ?_⟩
  set u := g O - O with hu
  set x : ℕ → Plane := fun n => g (O + (1 / ((n : ℝ) + 1)) • u) with hx
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := x) (fun n => hgK _)
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have key : ∀ n : ℕ, inner ℝ (x n - O) u ≤ (1 / ((n : ℝ) + 1)) * ‖u‖ ^ 2 / 2 ∧
      f O - (1 / ((n : ℝ) + 1)) * ‖u‖ ≤ dist (x n) O := by
    intro n
    set t : ℝ := 1 / ((n : ℝ) + 1)
    have ht0 : 0 < t := by positivity
    have hR : f O ≤ dist (x n) (O + t • u) := hglob _
    have hxO : dist (x n) O ≤ f O := hg O _ (hgK _)
    constructor
    · have e : dist (x n) (O + t • u) ^ 2 = dist (x n) O ^ 2 - 2 * t * inner ℝ (x n - O) u +
          t ^ 2 * ‖u‖ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, show x n - (O + t • u) = (x n - O) - t • u by abel,
          norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        ring
      have h1 : dist (x n) O ^ 2 ≤ dist (x n) (O + t • u) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg (hxO.trans hR) 2
      have : 2 * t * inner ℝ (x n - O) u ≤ t ^ 2 * ‖u‖ ^ 2 := by linarith
      have : t * (2 * inner ℝ (x n - O) u) ≤ t * (t * ‖u‖ ^ 2) := by linarith
      have := le_of_mul_le_mul_left this ht0
      linarith
    · have h1 := dist_triangle (x n) O (O + t • u)
      have h2 : dist O (O + t • u) = t * ‖u‖ := by
        rw [dist_eq_norm, show O - (O + t • u) = -(t • u) by abel, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht0]
      linarith
  refine ⟨b, hb, rfl, ?_, ?_⟩
  · apply le_antisymm (hg O b hb)
    have hc : Tendsto (fun n => dist ((x ∘ φ) n) O) atTop (𝓝 (dist b O)) :=
      hlim.dist tendsto_const_nhds
    have hr : Tendsto (fun n => f O - (1 / ((φ n : ℝ) + 1)) * ‖u‖) atTop
        (𝓝 (f O - 0 * ‖u‖)) :=
      tendsto_const_nhds.sub (ht.mul tendsto_const_nhds)
    simp only [zero_mul, sub_zero] at hr
    exact le_of_tendsto_of_tendsto' hr hc fun n => (key (φ n)).2
  · have hc : Tendsto (fun n => inner ℝ ((x ∘ φ) n - O) u) atTop (𝓝 (inner ℝ (b - O) u)) :=
      (hlim.sub tendsto_const_nhds).inner tendsto_const_nhds
    have hr : Tendsto (fun n => (1 / ((φ n : ℝ) + 1)) * ‖u‖ ^ 2 / 2) atTop
        (𝓝 (0 * ‖u‖ ^ 2 / 2)) :=
      (ht.mul tendsto_const_nhds).div_const 2
    simp only [zero_mul, zero_div] at hr
    exact le_of_tendsto_of_tendsto' hc hr fun n => (key (φ n)).1
lemma card_mul_le_volume_union {X : Finset Plane} (hX : IsSeparated X) :
    ENNReal.ofReal (X.card * (√3 / 2)) ≤ volume (⋃ p ∈ X, Metric.closedBall p 1) := by
  have hdisj : (X : Set Plane).PairwiseDisjoint (voronoiCell X) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro z hzp hzq
    have a := hzp.2 q hq (Ne.symm hpq)
    have b := hzq.2 p hp hpq
    linarith
  have hsub : (⋃ p ∈ X, voronoiCell X p) ⊆ ⋃ p ∈ X, Metric.closedBall p 1 := by
    refine iUnion₂_mono fun p _ z hz => Metric.mem_closedBall.2 ?_
    have h := hz.1
    have : dist z p < 1 := by nlinarith [dist_nonneg (x := z) (y := p)]
    exact this.le
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj fun p _ => measurableSet_voronoiCell X p] at hvol
  have hcard : X.card • ENNReal.ofReal (√3 / 2) ≤ ∑ p ∈ X, volume (voronoiCell X p) :=
    Finset.card_nsmul_le_sum _ _ _ fun p hp => volume_voronoiCell_ge hX hp
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcard
  exact hcard.trans hvol
lemma deficit_lower_bound {d R η' : ℝ} (hd : 0 < d) (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 2)
    (h2R : d * (1 + η') < 2 * R) (hRd : R ≤ d) :
    Real.sin (η' / 16) * η' ^ 2 / 128 * d ^ 2 ≤
      Real.sin ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2) / 2) * (4 * R ^ 2 - d ^ 2) *
        ((4 * R ^ 2 - d ^ 2) / (16 * d ^ 2)) / 32 := by
  have hG : d ^ 2 * (1 + 2 * η') ≤ 4 * R ^ 2 := by
    nlinarith [mul_self_lt_mul_self (by positivity) h2R, sq_nonneg η', sq_nonneg d]
  have hR2 : R ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by nlinarith) hRd 2
  generalize hGdef : 4 * R ^ 2 - d ^ 2 = G
  have hGlow : 2 * η' * d ^ 2 ≤ G := by rw [← hGdef]; linarith
  have hGup : G ≤ 3 * d ^ 2 := by rw [← hGdef]; linarith
  generalize hδ₀ : G / (16 * d ^ 2) = δ₀
  have hδlow : η' / 8 ≤ δ₀ := by
    rw [← hδ₀, le_div_iff₀ (by positivity)]; linarith
  have hδup : δ₀ ≤ 3 / 16 := by
    rw [← hδ₀, div_le_iff₀ (by positivity)]; linarith
  have hsin0 : 0 < Real.sin (η' / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
  have hsin : Real.sin (η' / 16) ≤ Real.sin (δ₀ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_three]) (by linarith)
  have h2 : Real.sin (η' / 16) * (2 * η' * d ^ 2) ≤ Real.sin (δ₀ / 2) * G :=
    mul_le_mul hsin hGlow (by positivity) (hsin0.le.trans hsin)
  have h3 : Real.sin (η' / 16) * (2 * η' * d ^ 2) * (η' / 8) ≤ Real.sin (δ₀ / 2) * G * δ₀ :=
    mul_le_mul h2 hδlow (by positivity) (mul_nonneg (hsin0.le.trans hsin)
      ((by positivity : (0 : ℝ) ≤ 2 * η' * d ^ 2).trans hGlow))
  linarith only [h3]
end Erdos99
end
end Roundness
end

section -- SkeletonChain.SkeletonRelease
namespace E99.Release
section EstablishedExternalResults
open scoped BigOperators Real
open Set Metric Complex
noncomputable section
open Classical
section Winding
def windSum (x : ℂ) : List ℂ → ℝ
  | u :: v :: l => arg ((v - x) / (u - x)) + windSum x (v :: l)
  | _ => 0
def polyline : List ℂ → Set ℂ
  | u :: v :: l => segment ℝ u v ∪ polyline (v :: l)
  | [u] => {u}
  | [] => ∅
lemma head_mem_polyline (u : ℂ) (l : List ℂ) : u ∈ polyline (u :: l) := by
  cases l with
  | nil => simp [polyline]
  | cons v l => exact Or.inl (left_mem_segment ℝ u v)
def unitDir (x z : ℂ) : ℂ := (z - x) / (‖z - x‖ : ℂ)
lemma exp_windSum (x : ℂ) : ∀ (u : ℂ) (l : List ℂ), x ∉ polyline (u :: l) →
    cexp (windSum x (u :: l) * I) * unitDir x u = unitDir x ((u :: l).getLast (by simp))
  | u, [], _ => by simp [windSum]
  | u, v :: l, h => by
    have hu : u - x ≠ 0 := by
      intro h0; apply h; left; rw [sub_eq_zero.mp h0]; exact left_mem_segment ℝ x v
    have hv : v - x ≠ 0 := by
      intro h0; apply h; left; rw [sub_eq_zero.mp h0]; exact right_mem_segment ℝ u x
    have ih := exp_windSum x v l (fun h' => h (Or.inr h'))
    have key : cexp (arg ((v - x) / (u - x)) * I) * unitDir x u = unitDir x v := by
      have hq := norm_mul_exp_arg_mul_I ((v - x) / (u - x))
      have hn : (‖(v - x) / (u - x)‖ : ℂ) ≠ 0 := by
        rw [ofReal_ne_zero, norm_ne_zero_iff]; exact div_ne_zero hv hu
      have he : cexp (↑(arg ((v - x) / (u - x))) * I) =
          (v - x) / (u - x) / ‖(v - x) / (u - x)‖ := by
        rw [eq_div_iff hn, mul_comm]; exact hq
      rw [he]
      simp only [unitDir, norm_div]
      have h1 : (‖u - x‖ : ℂ) ≠ 0 := by rw [ofReal_ne_zero, norm_ne_zero_iff]; exact hu
      have h2 : (‖v - x‖ : ℂ) ≠ 0 := by rw [ofReal_ne_zero, norm_ne_zero_iff]; exact hv
      push_cast
      field_simp
    rw [List.getLast_cons_cons, ← ih]
    simp only [windSum]
    rw [ofReal_add, add_mul, Complex.exp_add, mul_comm (cexp _) (cexp _), mul_assoc, key]
lemma windSum_mem_int (x u : ℂ) (l : List ℂ) (hx : x ∉ polyline (u :: l))
    (hc : (u :: l).getLast (by simp) = u) : ∃ n : ℤ, windSum x (u :: l) = 2 * π * n := by
  have h := exp_windSum x u l hx
  rw [hc] at h
  have hu : u - x ≠ 0 := by
    intro h0; apply hx; rw [sub_eq_zero.mp h0]; exact head_mem_polyline _ _
  have hd : unitDir x u ≠ 0 := by
    rw [unitDir]; refine div_ne_zero hu ?_
    rw [ofReal_ne_zero, norm_ne_zero_iff]; exact hu
  have h1 : cexp (windSum x (u :: l) * I) = 1 :=
    mul_right_cancel₀ hd (h.trans (one_mul _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨n, ?_⟩
  have : ((windSum x (u :: l) : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) := by
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    apply mul_right_cancel₀ hI
    rw [hn]; push_cast; ring
  exact_mod_cast this
lemma mem_slitPlane_of_not_mem_segment {u v x : ℂ} (h : x ∉ segment ℝ u v) :
    (v - x) / (u - x) ∈ slitPlane := by
  have hu : u - x ≠ 0 := by
    intro h0; apply h; rw [sub_eq_zero.mp h0]; exact left_mem_segment ℝ x v
  by_contra hq
  rw [mem_slitPlane_iff] at hq
  push_neg at hq
  obtain ⟨hre, him⟩ := hq
  set q := (v - x) / (u - x) with hqdef
  have hqr : q = ((q.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
  have hvx : v - x = q * (u - x) := by rw [hqdef]; field_simp
  set s := -q.re with hs
  have hs0 : 0 ≤ s := by linarith
  apply h
  rw [segment_eq_image]
  refine ⟨1 / (1 + s), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · have h1s : (1 + (s:ℂ)) ≠ 0 := by
      have : (0:ℝ) < 1 + s := by linarith
      exact_mod_cast this.ne'
    rw [hqr] at hvx
    have hv : v = x + (-(s:ℂ)) * (u - x) := by
      rw [hs]; push_cast; linear_combination hvx
    simp only [Complex.real_smul]
    rw [hv]
    push_cast
    field_simp
    ring
lemma continuousAt_windSum (x : ℂ) : ∀ (u : ℂ) (l : List ℂ), x ∉ polyline (u :: l) →
    ContinuousAt (fun y => windSum y (u :: l)) x
  | u, [], _ => by simp only [windSum]; exact continuousAt_const
  | u, v :: l, h => by
    have hu : u - x ≠ 0 := by
      intro h0; apply h; left; rw [sub_eq_zero.mp h0]; exact left_mem_segment ℝ x v
    have ih := continuousAt_windSum x v l (fun h' => h (Or.inr h'))
    simp only [windSum]
    refine ContinuousAt.add ?_ ih
    have hnum : ContinuousAt (fun y : ℂ => v - y) x := continuousAt_const.sub continuousAt_id
    have hden : ContinuousAt (fun y : ℂ => u - y) x := continuousAt_const.sub continuousAt_id
    have hf : ContinuousAt (fun y : ℂ => (v - y) / (u - y)) x :=
      (hnum.mul (hden.inv₀ hu)).congr (Filter.Eventually.of_forall fun y => (div_eq_mul_inv (v - y) (u - y)).symm)
    have hg : ContinuousAt arg ((v - x) / (u - x)) :=
      continuousAt_arg (mem_slitPlane_of_not_mem_segment (fun h' => h (Or.inl h')))
    exact ContinuousAt.comp (g := arg) (f := fun y : ℂ => (v - y) / (u - y)) hg hf
lemma windSum_eq_of_isPreconnected {C : Set ℂ} (hC : IsPreconnected C) (u : ℂ) (l : List ℂ)
    (hc : (u :: l).getLast (by simp) = u) (hCp : ∀ y ∈ C, y ∉ polyline (u :: l))
    {y z : ℂ} (hy : y ∈ C) (hz : z ∈ C) : windSum y (u :: l) = windSum z (u :: l) := by
  have hd : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Topology.IsInducing.isDiscrete_range Int.isClosedEmbedding_coe_real.isEmbedding.isInducing
  have hcont : ContinuousOn (fun w => windSum w (u :: l) / (2 * π)) C := by
    intro w hw
    exact ((continuousAt_windSum w u l (hCp w hw)).div_const _).continuousWithinAt
  have hmaps : MapsTo (fun w => windSum w (u :: l) / (2 * π)) C (range ((↑) : ℤ → ℝ)) := by
    intro w hw
    obtain ⟨n, hn⟩ := windSum_mem_int w u l (hCp w hw) hc
    refine ⟨n, ?_⟩
    simp only [hn]
    field_simp
  have := hC.constant_of_mapsTo hd hcont hmaps hy hz
  have hpi : (2 * π) ≠ 0 := by positivity
  field_simp at this
  exact this
end Winding
section Sides
def wc (a b z : ℂ) : ℂ := (z - a) / (b - a)
variable {a b : ℂ}
lemma eq_param (hab : a ≠ b) (z : ℂ) : z = a + (b - a) * wc a b z := by
  have : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [wc]; field_simp; ring
lemma wc_sub (z p : ℂ) : wc a b z - wc a b p = (z - p) / (b - a) := by
  simp only [wc]; ring
lemma norm_wc_sub (hab : a ≠ b) (z p : ℂ) :
    ‖wc a b z - wc a b p‖ * ‖b - a‖ = dist z p := by
  have : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [wc_sub, norm_div, dist_eq_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr this)]
end Sides
section Cutting
variable {a b : ℂ}
lemma div_param_eq (hab : a ≠ b) {w : ℂ} (hw : w ≠ 0) :
    (b - (a + (b - a) * w)) / (a - (a + (b - a) * w)) = (w - 1) / w := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [div_eq_div_iff (by
    intro h; apply hw
    have : (b - a) * w = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left hba) hw]
  ring
end Cutting
end
end EstablishedExternalResults
section PlaneFaces
open scoped BigOperators Real
open Set Metric Complex
noncomputable section
open Classical
section UnitGraph
lemma seg_inter_disjoint {X : Finset ℂ} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    {a b c d : ℂ} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {p : ℂ}
    (hp1 : p ∈ segment ℝ a b) (hp2 : p ∈ segment ℝ c d) : False := by
  have e1 := dist_add_dist_of_mem_segment hp1
  have e2 := dist_add_dist_of_mem_segment hp2
  rw [dist_comm c p] at e2
  have h1 := hX a ha c hc hac
  have h2 := hX a ha d hd had
  have h3 := hX b hb c hc hbc
  have h4 := hX b hb d hd hbd
  have t1 := dist_triangle a p c
  have t2 := dist_triangle a p d
  have t3 := dist_triangle b p c
  have t4 := dist_triangle b p d
  rw [dist_comm b p] at t3 t4
  have s1 : dist a p = 1/2 := by linarith
  have s2 : dist p b = 1/2 := by linarith
  have s3 : dist p c = 1/2 := by linarith
  have hpb : p - a = b - p := by
    have hr : SameRay ℝ (p - a) (b - p) := by
      rw [sameRay_iff_norm_add]
      simp only [sub_add_sub_cancel', ← dist_eq_norm]
      rw [dist_comm p a, dist_comm b p, dist_comm b a]; linarith
    exact hr.eq_of_norm_eq
      (by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm p a, dist_comm b p]; linarith)
  have hpc : p - a = c - p := by
    have hr : SameRay ℝ (p - a) (c - p) := by
      rw [sameRay_iff_norm_add]
      simp only [sub_add_sub_cancel', ← dist_eq_norm]
      rw [dist_comm p a, dist_comm c p, dist_comm c a]; linarith
    exact hr.eq_of_norm_eq
      (by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm p a, dist_comm c p]; linarith)
  exact hbc (by rw [hpb] at hpc; linear_combination hpc)
end UnitGraph
end
end PlaneFaces
section Winding
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
lemma arg_div_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    arg (w / z) = arg w - arg z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h1 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  have h2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  have hzpi : arg z ≠ π := by
    intro h; rw [h, abs_of_pos Real.pi_pos] at h1; linarith [Real.pi_pos]
  rw [div_eq_mul_inv, (arg_mul_eq_add_arg_iff hw0 (inv_ne_zero hz0)).2, arg_inv, if_neg hzpi]
  · ring
  · rw [arg_inv, if_neg hzpi]
    rw [abs_lt] at h1 h2
    constructor <;> linarith
lemma windSum_eq_of_half {x ω : ℂ} : ∀ (u : ℂ) (l : List ℂ),
    (∀ v ∈ u :: l, 0 < ((v - x) * conj ω).re) →
    windSum x (u :: l) = arg (((u :: l).getLast (by simp) - x) * conj ω) - arg ((u - x) * conj ω)
  | u, [], _ => by simp [windSum]
  | u, v :: l, h => by
    have ih := windSum_eq_of_half v l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hu := h u (by simp)
    have hv := h v (by simp)
    have hω : conj ω ≠ 0 := by rintro h0; rw [h0, mul_zero] at hu; simp at hu
    have hq : (v - x) / (u - x) = ((v - x) * conj ω) / ((u - x) * conj ω) := by
      rw [mul_div_mul_right _ _ hω]
    simp only [windSum]
    rw [ih, hq, arg_div_of_re_pos hu hv, List.getLast_cons_cons]
    ring
lemma windSum_eq_zero_of_half {x ω : ℂ} (u : ℂ) (l : List ℂ)
    (hc : (u :: l).getLast (by simp) = u) (h : ∀ v ∈ u :: l, 0 < ((v - x) * conj ω).re) :
    windSum x (u :: l) = 0 := by
  rw [windSum_eq_of_half u l h, hc, sub_self]
lemma re_im_quot (w : ℂ) :
    ((w - 1) / w).re = (w.re ^ 2 - w.re + w.im ^ 2) / normSq w ∧
      ((w - 1) / w).im = w.im / normSq w := by
  rw [div_re, div_im]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero]
  constructor <;> ring
lemma re_im_aux {w : ℂ} (hw : ‖w - 1 / 2‖ < 1 / 2) : w.re ^ 2 - w.re + w.im ^ 2 < 0 := by
  have h := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).2 hw
  rw [← normSq_eq_norm_sq, normSq_apply] at h
  simp only [sub_re, sub_im] at h
  norm_num at h
  nlinarith
lemma normSq_pos_of_half {w : ℂ} (hw : ‖w - 1 / 2‖ < 1 / 2) : 0 < normSq w := by
  rw [normSq_pos]
  rintro rfl
  norm_num at hw
lemma arg_quot_gt {w : ℂ} (hw : ‖w - 1 / 2‖ < 1 / 2) (him : 0 < w.im) :
    π / 2 < arg ((w - 1) / w) := by
  obtain ⟨hre, hi⟩ := re_im_quot w
  have hn := normSq_pos_of_half hw
  have h1 : ((w - 1) / w).re < 0 := by rw [hre]; exact div_neg_of_neg_of_pos (re_im_aux hw) hn
  have h2 : 0 < ((w - 1) / w).im := by rw [hi]; exact div_pos him hn
  have h3 : ¬ |arg ((w - 1) / w)| ≤ π / 2 := by rw [abs_arg_le_pi_div_two_iff]; linarith
  rw [abs_of_nonneg (arg_nonneg_iff.2 h2.le)] at h3
  linarith
lemma arg_quot_lt {w : ℂ} (hw : ‖w - 1 / 2‖ < 1 / 2) (him : w.im < 0) :
    arg ((w - 1) / w) < -(π / 2) := by
  obtain ⟨hre, hi⟩ := re_im_quot w
  have hn := normSq_pos_of_half hw
  have h1 : ((w - 1) / w).re < 0 := by rw [hre]; exact div_neg_of_neg_of_pos (re_im_aux hw) hn
  have h2 : ((w - 1) / w).im < 0 := by rw [hi]; exact div_neg_of_neg_of_pos him hn
  have h3 : ¬ |arg ((w - 1) / w)| ≤ π / 2 := by rw [abs_arg_le_pi_div_two_iff]; linarith
  rw [abs_of_neg (arg_neg_iff.2 h2)] at h3
  linarith
lemma windSum_jump {a b : ℂ} (hab : a ≠ b) (l : List ℂ)
    (hm : (a + b) / 2 ∉ polyline (b :: l)) :
    ∃ r > 0, ∀ x y : ℂ, dist x ((a + b) / 2) < r → dist y ((a + b) / 2) < r →
      0 < (wc a b x).im → (wc a b y).im < 0 → windSum x (a :: b :: l) ≠ windSum y (a :: b :: l) := by
  set m := (a + b) / 2 with hmdef
  have hgc := continuousAt_windSum m b l hm
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hgc (π / 2) (by positivity)
  have hba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hwm : wc a b m = 1 / 2 := by
    have : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    simp only [wc, hmdef]; field_simp; ring
  refine ⟨min δ (‖b - a‖ / 2), lt_min hδ (by positivity), ?_⟩
  have key : ∀ x : ℂ, dist x m < min δ (‖b - a‖ / 2) →
      ‖wc a b x - 1 / 2‖ < 1 / 2 ∧ windSum x (a :: b :: l) =
        arg ((wc a b x - 1) / wc a b x) + windSum x (b :: l) ∧
        |windSum x (b :: l) - windSum m (b :: l)| < π / 2 := by
    intro x hx
    have hx1 := hx.trans_le (min_le_left _ _)
    have hx2 := hx.trans_le (min_le_right _ _)
    have hn := norm_wc_sub hab x m
    rw [hwm] at hn
    have hw : ‖wc a b x - 1 / 2‖ < 1 / 2 := by
      by_contra hc; push_neg at hc
      have : ‖b - a‖ / 2 ≤ dist x m := by rw [← hn]; nlinarith
      linarith
    refine ⟨hw, ?_, ?_⟩
    · have hw0 : wc a b x ≠ 0 := by rintro h0; rw [h0] at hw; norm_num at hw
      simp only [windSum]
      congr 2
      conv_lhs => rw [eq_param hab x]
      exact div_param_eq hab hw0
    · have := hδg hx1
      rwa [Real.dist_eq] at this
  intro x y hx hy hxi hyi heq
  obtain ⟨hwx, ex, gx⟩ := key x hx
  obtain ⟨hwy, ey, gy⟩ := key y hy
  have h1 := arg_quot_gt hwx hxi
  have h2 := arg_quot_lt hwy hyi
  rw [ex, ey] at heq
  rw [abs_lt] at gx gy
  linarith
lemma isPreconnected_polyline : ∀ (u : ℂ) (l : List ℂ), IsPreconnected (polyline (u :: l))
  | u, [] => by simp only [polyline]; exact isPreconnected_singleton
  | u, v :: l => by
    simp only [polyline]
    exact IsPreconnected.union v (right_mem_segment ℝ u v) (head_mem_polyline v l)
      (convex_segment u v).isPreconnected (isPreconnected_polyline v l)
end
end Winding
section Crux
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
def ccr (u v : ℂ) : ℝ := (conj u * v).im
lemma cr_eq (u v : ℂ) : ccr u v = u.re * v.im - u.im * v.re := by
  simp [ccr]; ring
lemma seg_param {x y z : ℂ} (hz : z ∈ segment ℝ x y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = x + (s : ℂ) * (y - x) := by
  rw [segment_eq_image'] at hz
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
  exact ⟨s, hs0, hs1, by simp only [Complex.real_smul]⟩
lemma mem_polyline_of_mem : ∀ (u : ℂ) (l : List ℂ) (z : ℂ), z ∈ u :: l → z ∈ polyline (u :: l)
  | u, [], z, hz => by simp only [List.mem_singleton] at hz; subst hz; simp [polyline]
  | u, v :: l, z, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact head_mem_polyline _ _
    · exact Or.inr (mem_polyline_of_mem v l z hz)
lemma getLast_mem_polyline (u : ℂ) (l : List ℂ) :
    (u :: l).getLast (by simp) ∈ polyline (u :: l) :=
  mem_polyline_of_mem u l _ (List.getLast_mem _)
lemma mem_polyline_of_chain {R : ℂ → ℂ → Prop} : ∀ (u : ℂ) (l : List ℂ), (u :: l).IsChain R →
    ∀ z ∈ polyline (u :: l), (l = [] ∧ z = u) ∨ ∃ x y, R x y ∧ z ∈ segment ℝ x y
  | u, [], _, z, hz => by simp only [polyline, mem_singleton_iff] at hz; exact Or.inl ⟨rfl, hz⟩
  | u, v :: l, hc, z, hz => by
    rw [List.isChain_cons_cons] at hc
    rcases hz with hz | hz
    · exact Or.inr ⟨u, v, hc.1, hz⟩
    · rcases mem_polyline_of_chain v l hc.2 z hz with ⟨rfl, rfl⟩ | h
      · exact Or.inr ⟨u, z, hc.1, right_mem_segment ℝ u z⟩
      · exact Or.inr h
lemma isChain_seg_subset : ∀ (u : ℂ) (l : List ℂ),
    (u :: l).IsChain (fun x y => segment ℝ x y ⊆ polyline (u :: l))
  | u, [] => List.isChain_singleton _
  | u, v :: l => by
    rw [List.isChain_cons_cons]
    refine ⟨fun z hz => Or.inl hz, ?_⟩
    exact (isChain_seg_subset v l).imp fun x y h => h.trans fun z hz => Or.inr hz
lemma isChain_and_mem {α : Type*} {R : α → α → Prop} : ∀ {l : List α}, l.IsChain R →
    l.IsChain (fun x y => R x y ∧ x ∈ l ∧ y ∈ l)
  | [], _ => List.isChain_nil
  | [a], _ => List.isChain_singleton a
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h ⊢
    refine ⟨⟨h.1, by simp, by simp⟩, ?_⟩
    exact (isChain_and_mem h.2).imp fun x y hxy =>
      ⟨hxy.1, List.mem_cons_of_mem _ hxy.2.1, List.mem_cons_of_mem _ hxy.2.2⟩
lemma polyline_cr_nonneg {Y : Finset ℂ} {c g : ℂ} (hY : ∀ y ∈ Y, 0 ≤ ccr c (y - g)) :
    ∀ (u : ℂ) (l : List ℂ), (∀ v ∈ u :: l, v ∈ Y) → ∀ z ∈ polyline (u :: l), 0 ≤ ccr c (z - g)
  | u, [], hv, z, hz => by
    simp only [polyline, mem_singleton_iff] at hz; subst hz; exact hY z (hv z (by simp))
  | u, v :: l, hv, z, hz => by
    rcases hz with hz | hz
    · obtain ⟨s, hs0, hs1, rfl⟩ := seg_param hz
      have h1 := hY u (hv u (by simp))
      have h2 := hY v (hv v (by simp))
      have e : ccr c (u + (s : ℂ) * (v - u) - g) = (1 - s) * ccr c (u - g) + s * ccr c (v - g) := by
        simp only [cr_eq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
        ring
      rw [e]; nlinarith
    · exact polyline_cr_nonneg hY v l (fun w hw => hv w (List.mem_cons_of_mem _ hw)) z hz
lemma polyline_re_nonpos {Y : Finset ℂ} {c g : ℂ} (hY : ∀ y ∈ Y, (conj c * (y - g)).re ≤ 0) :
    ∀ (u : ℂ) (l : List ℂ), (∀ v ∈ u :: l, v ∈ Y) → ∀ z ∈ polyline (u :: l),
      (conj c * (z - g)).re ≤ 0
  | u, [], hv, z, hz => by
    simp only [polyline, mem_singleton_iff] at hz; subst hz; exact hY z (hv z (by simp))
  | u, v :: l, hv, z, hz => by
    rcases hz with hz | hz
    · obtain ⟨s, hs0, hs1, rfl⟩ := seg_param hz
      have h1 := hY u (hv u (by simp))
      have h2 := hY v (hv v (by simp))
      have e : (conj c * (u + (s : ℂ) * (v - u) - g)).re =
          (1 - s) * (conj c * (u - g)).re + s * (conj c * (v - g)).re := by
        simp only [add_re, sub_re, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, add_im, sub_im]
        ring
      rw [e]; nlinarith
    · exact polyline_re_nonpos hY v l (fun w hw => hv w (List.mem_cons_of_mem _ hw)) z hz
lemma wc_im_eq (a b z : ℂ) : (wc a b z).im = ccr (b - a) (z - a) / normSq (b - a) := by
  simp only [wc, div_im, cr_eq, normSq_apply]
  ring
lemma cr_lagrange (e B H : ℂ) :
    normSq e * ccr B H = (conj e * B).re * ccr e H - ccr e B * (conj e * H).re := by
  simp only [cr_eq, normSq_apply, mul_re, conj_re, conj_im]
  ring
lemma ev_lin_pos {c d : ℝ} (hc : 0 < c) : ∀ᶠ ε in nhds (0 : ℝ), 0 < c + ε * d := by
  have hcont : Continuous (fun ε : ℝ => c + ε * d) := by fun_prop
  have := hcont.tendsto 0
  simp only [zero_mul, add_zero] at this
  exact this.eventually (lt_mem_nhds hc)
lemma re_dil (c g o z : ℂ) (ε : ℝ) :
    (conj c * (z + (ε : ℂ) * (z - o) - g)).re =
      (conj c * (z - g)).re + ε * (conj c * (z - o)).re := by
  simp only [add_re, sub_re, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, add_im,
    sub_im]; ring
lemma cr_sub_base (c x y z : ℂ) : ccr c (z - x) = ccr c (z - y) + ccr c (y - x) := by
  simp only [cr_eq, sub_re, sub_im]; ring
lemma cr_self' (c : ℂ) : ccr c c = 0 := by simp only [cr_eq]; ring
lemma cr_smul_right (c z : ℂ) (t : ℝ) : ccr c ((t : ℂ) * z) = t * ccr c z := by
  simp only [cr_eq, mul_re, mul_im, ofReal_re, ofReal_im]; ring
lemma cr_swap (c z : ℂ) : ccr z c = -ccr c z := by simp only [cr_eq]; ring
lemma cr_dil_seg {g g' o z : ℂ} {ε : ℝ}
    (hz : z ∈ segment ℝ (g + (ε : ℂ) * (g - o)) (g' + (ε : ℂ) * (g' - o))) :
    ccr (g' - g) (z - g) = -ε * ccr (g' - g) (o - g) := by
  obtain ⟨s, -, -, rfl⟩ := seg_param hz
  simp only [cr_eq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
lemma re_conj_neg (z w : ℂ) : (z * conj (-w)).re = -(conj w * z).re := by
  simp only [mul_re, conj_re, conj_im, neg_re, neg_im]; ring
lemma re_conj_I (z c : ℂ) : (z * conj (I * c)).re = ccr c z := by
  simp only [cr_eq, mul_re, mul_im, conj_re, conj_im, I_re, I_im]; ring
lemma rad_param1 {a o z : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hz : z ∈ segment ℝ (a + (ε : ℂ) * (a - o)) a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ ε ∧ z = a + (t : ℂ) * (a - o) := by
  obtain ⟨s, hs0, hs1, rfl⟩ := seg_param hz
  refine ⟨(1 - s) * ε, by nlinarith, by nlinarith, ?_⟩
  push_cast; ring
lemma rad_param2 {a o z : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hz : z ∈ segment ℝ a (a + (ε : ℂ) * (a - o))) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ ε ∧ z = a + (t : ℂ) * (a - o) := by
  obtain ⟨s, hs0, hs1, rfl⟩ := seg_param hz
  refine ⟨s * ε, by nlinarith, by nlinarith, ?_⟩
  push_cast; ring
lemma rad_cr_ge {a o g c : ℂ} {t ε : ℝ} (ht0 : 0 ≤ t) (htε : t ≤ ε) :
    ccr c (a - g) + ε * (-|ccr c (a - o)|) ≤ ccr c (a + (t : ℂ) * (a - o) - g) := by
  have e : ccr c (a + (t : ℂ) * (a - o) - g) = ccr c (a - g) + t * ccr c (a - o) := by
    simp only [cr_eq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
  rw [e]
  have h1 := neg_abs_le (ccr c (a - o))
  have h2 := abs_nonneg (ccr c (a - o))
  nlinarith
lemma cr_eq_zero_of_cr_eq_zero {e B H : ℂ} (he : e ≠ 0) (hB : ccr e B = 0) (hH : ccr e H = 0) :
    ccr B H = 0 := by
  have := cr_lagrange e B H
  rw [hB, hH, mul_zero, zero_mul, sub_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (normSq_pos.2 he).ne'
lemma cr_base_change (b h p : ℂ) : ccr (h - b) (p - b) = ccr (b - p) (h - p) := by
  simp only [cr_eq, sub_re, sub_im]; ring
lemma cr_seg_param (c b x g : ℂ) (s : ℝ) :
    ccr c (b + (s : ℂ) * (x - b) - g) = (1 - s) * ccr c (b - g) + s * ccr c (x - g) := by
  simp only [cr_eq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
set_option maxHeartbeats 1000000 in
theorem paths_cross (Y : Finset ℂ) {a1 a2 b b' h o : ℂ} {P' Q' L1' L2' : List ℂ}
    (hPY : ∀ z ∈ a1 :: P', z ∈ Y) (hPl : (a1 :: P').getLast (by simp) = a2)
    (hQY : ∀ z ∈ b :: Q', z ∈ Y) (hQl : (b :: Q').getLast (by simp) = b')
    (hPQ : Disjoint (polyline (a1 :: P')) (polyline (b :: Q')))
    (hAY : ∀ z ∈ (a2 :: L1') ++ (h :: L2'), z ∈ Y)
    (hnd : ((a2 :: L1') ++ (h :: L2')).Nodup)
    (hL1 : (a2 :: L1').getLast (by simp) = b) (hL2 : (h :: L2').getLast (by simp) = a1)
    (hchain : ((a2 :: L1') ++ (h :: L2')).IsChain
      (fun g g' => (∀ y ∈ Y, 0 ≤ ccr (g' - g) (y - g)) ∧ 0 < ccr (g' - g) (o - g)))
    (hstrict : ∀ g ∈ (a2 :: L1') ++ (h :: L2'), g ≠ b → g ≠ h → 0 < ccr (h - b) (g - b))
    {u1 u2 w' : ℂ} (hu1 : ∀ y ∈ Y, y ≠ a1 → (conj u1 * (y - a1)).re < 0)
    (hu2 : ∀ y ∈ Y, y ≠ a2 → (conj u2 * (y - a2)).re < 0)
    (hw' : ∀ y ∈ Y, y ≠ b' → (conj w' * (y - b')).re < 0)
    (ho : o ∈ openSegment ℝ a1 a2) (hb' : b' ∉ (a2 :: L1') ++ (h :: L2')) : False := by
  classical
  set A := (a2 :: L1') ++ (h :: L2') with hA
  have hbA : b ∈ A := by
    rw [hA, ← hL1]; exact List.mem_append_left _ (List.getLast_mem _)
  have hhA : h ∈ A := List.mem_append_right _ (by simp)
  have ha1A : a1 ∈ A := by
    rw [hA, ← hL2]; exact List.mem_append_right _ (List.getLast_mem _)
  have ha2A : a2 ∈ A := by simp [hA]
  have hbY := hAY b hbA
  have hhY := hAY h hhA
  have ha1P : a1 ∈ polyline (a1 :: P') := head_mem_polyline _ _
  have ha2P : a2 ∈ polyline (a1 :: P') := hPl ▸ getLast_mem_polyline _ _
  have hbQ : b ∈ polyline (b :: Q') := head_mem_polyline _ _
  have hb'Q : b' ∈ polyline (b :: Q') := hQl ▸ getLast_mem_polyline _ _
  have hba1 : b ≠ a1 := fun e => hPQ.ne_of_mem ha1P hbQ e.symm
  have hba2 : b ≠ a2 := fun e => hPQ.ne_of_mem ha2P hbQ e.symm
  have hnd' := List.nodup_append.1 hnd
  have hbL2 : b ∉ h :: L2' := fun hb => hnd'.2.2 b (by rw [← hL1]; exact List.getLast_mem _) b hb rfl
  have hhL1 : h ∉ a2 :: L1' := fun hh => hnd'.2.2 h hh h (by simp) rfl
  have ha2h : a2 ≠ h := fun e => hhL1 (e ▸ by simp)
  have hjun : (∀ y ∈ Y, 0 ≤ ccr (h - b) (y - b)) ∧ 0 < ccr (h - b) (o - b) := by
    have hl : (a2 :: L1').getLast? = some b := by
      rw [List.getLast?_eq_some_getLast (by simp), hL1]
    exact (List.isChain_append.1 hchain).2.2 b (by simp [hl]) h (by simp)
  set κ := ccr (h - b) (o - b) with hκ
  have hκ0 : 0 < κ := hjun.2
  have hbh : b ≠ h := by rintro rfl; rw [hκ, sub_self] at hκ0; simp [cr_eq] at hκ0
  set supp : ℂ → ℂ → Prop :=
    fun g g' => (∀ y ∈ Y, 0 ≤ ccr (g' - g) (y - g)) ∧ 0 < ccr (g' - g) (o - g) with hsupp
  have hc1 : (a2 :: L1').IsChain supp := (List.isChain_append.1 hchain).1
  have hc2 : (h :: L2').IsChain supp := (List.isChain_append.1 hchain).2.1
  obtain ⟨α, β, hα, hβ, hαβ, hoe⟩ := ho
  have hoe' : o = (α : ℂ) * a1 + (β : ℂ) * a2 := by rw [← hoe, Complex.real_smul, Complex.real_smul]
  have hαβ' : (α : ℂ) + β = 1 := by exact_mod_cast hαβ
  have ha12 : a1 ≠ a2 := fun e =>
    hnd'.2.2 a2 (by simp) a1 (by rw [← hL2]; exact List.getLast_mem _) e.symm
  have hu1o : 0 < (conj u1 * (a1 - o)).re := by
    have e : a1 - o = (β : ℂ) * (a1 - a2) := by rw [hoe']; linear_combination -a1 * hαβ'
    have := hu1 a2 (hAY a2 ha2A) ha12.symm
    rw [e]
    have e2 : (conj u1 * ((β : ℂ) * (a1 - a2))).re = -β * (conj u1 * (a2 - a1)).re := by
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, sub_re, sub_im]; ring
    rw [e2]; nlinarith
  have hu2o : 0 < (conj u2 * (a2 - o)).re := by
    have e : a2 - o = (α : ℂ) * (a2 - a1) := by rw [hoe']; linear_combination -a2 * hαβ'
    have := hu2 a1 (hAY a1 ha1A) ha12
    rw [e]
    have e2 : (conj u2 * ((α : ℂ) * (a2 - a1))).re = -α * (conj u2 * (a1 - a2)).re := by
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, sub_re, sub_im]; ring
    rw [e2]; nlinarith
  obtain ⟨ε, hε, c1, c2, c3⟩ : ∃ ε : ℝ, 0 < ε ∧
      (∀ g ∈ A, (conj w' * (g - b')).re + ε * (conj w' * (g - o)).re < 0) ∧
      0 < ccr (h - b) (a2 - b) + ε * (-|ccr (h - b) (a2 - o)|) ∧
      (a1 ≠ h → 0 < ccr (h - b) (a1 - b) + ε * (-|ccr (h - b) (a1 - o)|)) := by
    have e1 : ∀ᶠ ε in nhds (0 : ℝ),
        ∀ g ∈ A.toFinset, 0 < -(conj w' * (g - b')).re + ε * (-(conj w' * (g - o)).re) := by
      refine (Filter.eventually_all_finset _).2 fun g hg => ev_lin_pos ?_
      have hgA := List.mem_toFinset.1 hg
      have := hw' g (hAY g hgA) (fun e => hb' (e ▸ hgA))
      linarith
    have e2 := ev_lin_pos (d := -|ccr (h - b) (a2 - o)|)
      (hstrict a2 ha2A hba2.symm ha2h)
    have e3 : ∀ᶠ ε in nhds (0 : ℝ), a1 ≠ h → 0 < ccr (h - b) (a1 - b) + ε * (-|ccr (h - b) (a1 - o)|) := by
      by_cases ha1h : a1 = h
      · exact Filter.Eventually.of_forall fun _ h' => absurd ha1h h'
      · exact (ev_lin_pos (hstrict a1 ha1A hba1.symm ha1h)).mono fun _ hx _ => hx
    have hall := (e1.and (e2.and e3)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨ε, ⟨h1, h2, h3⟩, hε⟩ := (hall.and self_mem_nhdsWithin).exists
    refine ⟨ε, hε, fun g hg => ?_, h2, h3⟩
    have := h1 g (List.mem_toFinset.2 hg)
    linarith
  set dil : ℂ → ℂ := fun z => z + (ε : ℂ) * (z - o) with hdil
  set R : List ℂ := L2'.map dil ++ (a1 :: P') ++ (a2 :: L1').map dil with hR
  have hRne : R ≠ [] := by simp [hR]
  have hΓl : (dil b :: dil h :: R).getLast (by simp) = dil b := by
    rw [List.getLast_cons (by simp), List.getLast_cons hRne]
    simp only [hR]
    rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_map (by simp), hL1]
  set Rel0 : ℂ → ℂ → Prop := fun x y =>
    (∃ g g', supp g g' ∧ ((g ∈ a2 :: L1' ∧ g' ∈ a2 :: L1') ∨ (g ∈ h :: L2' ∧ g' ∈ h :: L2')) ∧
      x = dil g ∧ y = dil g') ∨ (x = dil a1 ∧ y = a1) ∨
    (segment ℝ x y ⊆ polyline (a1 :: P') ∧ x ∈ Y ∧ y ∈ Y) ∨ (x = a2 ∧ y = dil a2) with hRel0
  have hchR : (dil h :: R).IsChain Rel0 := by
    have hA2 : ((h :: L2').map dil).IsChain Rel0 := by
      rw [List.isChain_map]
      exact (isChain_and_mem hc2).imp fun x y hxy =>
        Or.inl ⟨x, y, hxy.1, Or.inr ⟨hxy.2.1, hxy.2.2⟩, rfl, rfl⟩
    have hA1 : ((a2 :: L1').map dil).IsChain Rel0 := by
      rw [List.isChain_map]
      exact (isChain_and_mem hc1).imp fun x y hxy =>
        Or.inl ⟨x, y, hxy.1, Or.inl ⟨hxy.2.1, hxy.2.2⟩, rfl, rfl⟩
    have hPc : (a1 :: P').IsChain Rel0 :=
      (isChain_and_mem (isChain_seg_subset a1 P')).imp fun x y hxy =>
        Or.inr (Or.inr (Or.inl ⟨hxy.1, hPY x hxy.2.1, hPY y hxy.2.2⟩))
    have hl2 : ((h :: L2').map dil).getLast? = some (dil a1) := by
      rw [List.getLast?_map, List.getLast?_eq_some_getLast (by simp), hL2]; rfl
    have hlP : (((h :: L2').map dil) ++ (a1 :: P')).getLast? = some a2 := by
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_eq_some_getLast (by simp), hPl]
    show (((h :: L2').map dil ++ (a1 :: P')) ++ (a2 :: L1').map dil).IsChain Rel0
    rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨hA2, hPc, ?_⟩, hA1, ?_⟩
    · intro x hx y hy
      rw [hl2, Option.mem_some_iff] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      exact Or.inr (Or.inl ⟨hx.symm, hy.symm⟩)
    · intro x hx y hy
      rw [hlP, Option.mem_some_iff] at hx
      simp only [List.map_cons, List.head?_cons, Option.mem_some_iff] at hy
      exact Or.inr (Or.inr (Or.inr ⟨hx.symm, hy.symm⟩))
  have hvert : ∀ v ∈ dil b :: dil h :: R, (∃ g ∈ A, v = dil g) ∨ v ∈ a1 :: P' := by
    intro v hv
    simp only [hR, List.mem_cons, List.mem_append, List.mem_map] at hv
    rcases hv with rfl | rfl | ((⟨g, hg, rfl⟩ | rfl | hv) | ⟨g, hg, rfl⟩)
    · exact Or.inl ⟨b, hbA, rfl⟩
    · exact Or.inl ⟨h, hhA, rfl⟩
    · exact Or.inl ⟨g, by simp [hA, hg], rfl⟩
    · exact Or.inr (by simp)
    · exact Or.inr (List.mem_cons_of_mem _ hv)
    · refine Or.inl ⟨g, ?_, rfl⟩
      rcases hg with rfl | hg
      · exact ha2A
      · simp [hA, hg]
  set ms := (dil b + dil h) / 2 with hms
  have hF2 : ∀ g g' : ℂ, ccr (g' - g) (ms - g) = (1 + ε) * (ccr (g' - g) (b - g) +
      ccr (g' - g) (h - g)) / 2 - ε * ccr (g' - g) (o - g) := by
    intro g g'
    simp only [hms, hdil, cr_eq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re,
      ofReal_im, div_ofNat_re, div_ofNat_im]
    ring
  have hF1 : ccr (h - b) (ms - b) = -ε * κ := by
    rw [hF2, hκ]; simp only [cr_eq, sub_re, sub_im]; ring
  have hκ' : ccr (h - o) (b - o) = -κ := by
    rw [hκ]; simp only [cr_eq, sub_re, sub_im]; ring
  have hF3 : ccr (h - o) (ms - o) = -((1 + ε) * κ / 2) := by
    have e : κ = -ccr (h - o) (b - o) := by linarith [hκ']
    rw [e]
    simp only [hms, hdil, cr_eq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re,
      ofReal_im, div_ofNat_re, div_ofNat_im]
    ring
  have hA3 : ms ∉ polyline (dil h :: R) := by
    intro hm
    rcases mem_polyline_of_chain _ _ hchR ms hm with ⟨hR0, -⟩ | ⟨x, y, hxy, hz⟩
    · exact hRne hR0
    rcases hxy with ⟨g, g', hs, hpart, hx, hy⟩ | ⟨hx, hy⟩ | ⟨hsub, -, -⟩ | ⟨hx, hy⟩ <;>
      try rw [hx, hy] at hz
    ·
      have e1 := cr_dil_seg hz
      rw [hF2] at e1
      have hB := hs.1 b hbY
      have hH := hs.1 h hhY
      have hB0 : ccr (g' - g) (b - g) = 0 := by nlinarith
      have hH0 : ccr (g' - g) (h - g) = 0 := by nlinarith
      have hgg : g' - g ≠ 0 := by
        intro e; have := hs.2; rw [e] at this; simp [cr_eq] at this
      have hgA : g ∈ A ∧ g' ∈ A := by
        rcases hpart with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩
        · exact ⟨List.mem_append_right _ h1, List.mem_append_right _ h2⟩
      have key : ∀ p ∈ A, p ≠ b → p ≠ h → ccr (g' - g) (b - p) = 0 →
          ccr (g' - g) (h - p) = 0 → False := by
        intro p hp hpb hph h1 h2
        have := hstrict p hp hpb hph
        rw [cr_base_change, cr_eq_zero_of_cr_eq_zero hgg h1 h2] at this
        exact lt_irrefl _ this
      by_cases hg : g = b ∨ g = h
      · by_cases hg' : g' = b ∨ g' = h
        · have hne : g ≠ g' := fun e => hgg (by rw [e, sub_self])
          rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
          · exact hne rfl
          · rcases hpart with ⟨-, h2⟩ | ⟨h1, -⟩
            · exact hhL1 h2
            · exact hbL2 h1
          · rcases hpart with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact hhL1 h1
            · exact hbL2 h2
          · exact hne rfl
        · push_neg at hg'
          refine key g' hgA.2 hg'.1 hg'.2 ?_ ?_
          · rw [cr_sub_base _ _ g, hB0]; simp only [cr_eq, sub_re, sub_im]; ring
          · rw [cr_sub_base _ _ g, hH0]; simp only [cr_eq, sub_re, sub_im]; ring
      · push_neg at hg
        exact key g hgA.1 hg.1 hg.2 hB0 hH0
    ·
      obtain ⟨t, ht0, htε, hmz⟩ := rad_param1 hε.le hz
      by_cases ha1h : a1 = h
      · have : ccr (h - o) (ms - o) = 0 := by
          rw [hmz, ha1h]
          simp only [cr_eq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
          ring
        rw [this] at hF3
        nlinarith
      · have h1 := rad_cr_ge (c := h - b) (g := b) (o := o) ht0 htε (a := a1)
        have h2 := c3 ha1h
        rw [← hmz, hF1] at h1
        nlinarith
    ·
      have := polyline_cr_nonneg hjun.1 a1 P' hPY ms (hsub hz)
      rw [hF1] at this
      nlinarith
    ·
      obtain ⟨t, ht0, htε, hmz⟩ := rad_param2 hε.le hz
      have := rad_cr_ge (c := h - b) (g := b) (o := o) ht0 htε (a := a2)
      rw [← hmz, hF1] at this
      nlinarith
  have hcase : ∀ z ∈ polyline (dil b :: dil h :: R),
      (∃ g g', supp g g' ∧ ccr (g' - g) (z - g) = -ε * ccr (g' - g) (o - g)) ∨
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ ε ∧ z = a1 + (t : ℂ) * (a1 - o)) ∨ z ∈ polyline (a1 :: P') ∨
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ ε ∧ z = a2 + (t : ℂ) * (a2 - o)) := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl ⟨b, h, hjun, cr_dil_seg hz⟩
    rcases mem_polyline_of_chain _ _ hchR z hz with ⟨hR0, -⟩ | ⟨x, y, hxy, hz⟩
    · exact absurd hR0 hRne
    rcases hxy with ⟨g, g', hs, -, hx, hy⟩ | ⟨hx, hy⟩ | ⟨hsub, -, -⟩ | ⟨hx, hy⟩
    · rw [hx, hy] at hz; exact Or.inl ⟨g, g', hs, cr_dil_seg hz⟩
    · rw [hx, hy] at hz; exact Or.inr (Or.inl (rad_param1 hε.le hz))
    · exact Or.inr (Or.inr (Or.inl (hsub hz)))
    · rw [hx, hy] at hz; exact Or.inr (Or.inr (Or.inr (rad_param2 hε.le hz)))
  have hcr0 : ∀ c : ℂ, ccr c (b - b) = 0 := fun c => by simp [cr_eq]
  have hdd : dil h - dil b = ((1 + ε : ℝ) : ℂ) * (h - b) := by
    simp only [hdil]; push_cast; ring
  have hdbh : dil b ≠ dil h := by
    intro e
    have h0 : dil h - dil b = 0 := by rw [e, sub_self]
    rw [hdd] at h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · norm_cast at h0; linarith
    · exact hbh (sub_eq_zero.1 h0).symm
  have hdilcr : ∀ x, ccr (dil h - dil b) (x - dil b) = (1 + ε) * (ccr (h - b) (x - b) + ε * κ) := by
    intro x
    rw [hκ]
    simp only [hdil, cr_eq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  have hnsq : 0 < normSq (dil h - dil b) := normSq_pos.2 (sub_ne_zero.2 hdbh.symm)
  obtain ⟨r, hr, hjump⟩ := windSum_jump hdbh R hA3
  set N := ‖b - ms‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  set τ : ℝ := min (1 / 2) (r / (2 * (N + 1))) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 / 2 := min_le_left _ _
  have hτr : τ * N < r := by
    have h1 : τ ≤ r / (2 * (N + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨xin, hxin⟩ : ∃ x : ℂ, x = ms + (τ : ℂ) * (b - ms) := ⟨_, rfl⟩
  obtain ⟨xout, hxout⟩ : ∃ x : ℂ, x = ms + ((-τ : ℝ) : ℂ) * (b - ms) := ⟨_, rfl⟩
  have hxin_cr : ∀ c g, ccr c (xin - g) = (1 - τ) * ccr c (ms - g) + τ * ccr c (b - g) := by
    intro c g; rw [hxin, cr_seg_param]
  have hxout_cr : ∀ c g, ccr c (xout - g) = (1 - -τ) * ccr c (ms - g) + -τ * ccr c (b - g) := by
    intro c g; rw [hxout, cr_seg_param]
  have hxinb : ccr (h - b) (xin - b) = -((1 - τ) * ε * κ) := by
    rw [hxin_cr, hF1, hcr0]; ring
  have hxoutb : ccr (h - b) (xout - b) = -((1 + τ) * ε * κ) := by
    rw [hxout_cr, hF1, hcr0]; ring
  have hdin : dist xin ms < r := by
    rw [dist_eq_norm, hxin, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hτ0.le]
    exact hτr
  have hdout : dist xout ms < r := by
    rw [dist_eq_norm, hxout, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg hτ0.le]
    exact hτr
  have himin : 0 < (wc (dil b) (dil h) xin).im := by
    rw [wc_im_eq, hdilcr, hxinb]
    apply div_pos _ hnsq
    rw [show (1 + ε) * (-((1 - τ) * ε * κ) + ε * κ) = (1 + ε) * (τ * ε * κ) by ring]
    positivity
  have himout : (wc (dil b) (dil h) xout).im < 0 := by
    rw [wc_im_eq, hdilcr, hxoutb]
    apply div_neg_of_neg_of_pos _ hnsq
    rw [show (1 + ε) * (-((1 + τ) * ε * κ) + ε * κ) = -((1 + ε) * (τ * ε * κ)) by ring]
    have : 0 < (1 + ε) * (τ * ε * κ) := by positivity
    linarith
  have hne := hjump xin xout hdin hdout himin himout
  have hW_out : windSum xout (dil b :: dil h :: R) = 0 := by
    refine windSum_eq_zero_of_half (ω := I * (h - b)) _ _ hΓl fun v hv => ?_
    rw [re_conj_I]
    have e : ccr (h - b) (v - xout) = ccr (h - b) (v - b) - ccr (h - b) (xout - b) := by
      simp only [cr_eq, sub_re, sub_im]; ring
    rw [e, hxoutb]
    have hpos : 0 < (1 + τ) * ε * κ := by positivity
    rcases hvert v hv with ⟨g, hg, rfl⟩ | hv
    · have hG := hjun.1 g (hAY g hg)
      have e2 : ccr (h - b) (dil g - b) = (1 + ε) * ccr (h - b) (g - b) - ε * κ := by
        rw [hκ]
        simp only [hdil, cr_eq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re,
          ofReal_im]
        ring
      rw [e2]
      have : 0 ≤ (1 + ε) * ccr (h - b) (g - b) := by positivity
      have : 0 < τ * ε * κ := by positivity
      nlinarith
    · have := hjun.1 v (hPY v hv)
      linarith
  have hW_b' : windSum b' (dil b :: dil h :: R) = 0 := by
    refine windSum_eq_zero_of_half (ω := -w') _ _ hΓl fun v hv => ?_
    rw [re_conj_neg]
    rcases hvert v hv with ⟨g, hg, rfl⟩ | hv
    · have e := re_dil w' b' o g ε
      have := c1 g hg
      simp only [hdil]
      linarith
    · have hvb' : v ≠ b' := fun e => hPQ.ne_of_mem (mem_polyline_of_mem _ _ _ hv) hb'Q e
      have := hw' v (hPY v hv) hvb'
      linarith
  have hA1 : ∀ z ∈ segment ℝ b xin, z ∉ polyline (dil b :: dil h :: R) := by
    intro z hz hzΓ
    obtain ⟨s, hs0, hs1, hzs⟩ := seg_param hz
    have hzb : ∀ c g, ccr c (z - g) = (1 - s) * ccr c (b - g) + s * ccr c (xin - g) := by
      intro c g; rw [hzs, cr_seg_param]
    have hzb' : ccr (h - b) (z - b) = -(s * ((1 - τ) * ε * κ)) := by
      rw [hzb, hxinb, hcr0]; ring
    have hle : ccr (h - b) (z - b) ≤ 0 := by
      rw [hzb']
      have : 0 < (1 - τ) * ε * κ := by
        have : 0 < 1 - τ := by linarith
        positivity
      nlinarith
    rcases hcase z hzΓ with ⟨g, g', hs, he⟩ | ⟨t, ht0, htε, hzt⟩ | hzP | ⟨t, ht0, htε, hzt⟩
    · have hB := hs.1 b hbY
      have hH := hs.1 h hhY
      have hK := hs.2
      rw [hzb, hxin_cr, hF2] at he
      set B := ccr (g' - g) (b - g)
      set H := ccr (g' - g) (h - g)
      set K := ccr (g' - g) (o - g)
      have h1 : 0 ≤ (1 - s) * B := mul_nonneg (by linarith) hB
      have h2 : 0 ≤ s * (1 - τ) * (1 + ε) * (B + H) := by
        have : 0 ≤ 1 - τ := by linarith
        positivity
      have h3 : 0 ≤ s * τ * B := by positivity
      have h4 : 0 < (1 - s * (1 - τ)) * (ε * K) := by
        have : s * (1 - τ) ≤ 1 * (1 - τ) := mul_le_mul_of_nonneg_right hs1 (by linarith)
        have : 0 < 1 - s * (1 - τ) := by linarith
        positivity
      nlinarith
    · by_cases ha1h : a1 = h
      · have e0 : ccr (h - o) (z - o) = 0 := by
          rw [hzt, ha1h]
          simp only [cr_eq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
          ring
        rw [hzb, hxin_cr, hF3, hκ'] at e0
        have q1 : 0 ≤ (1 - s) * (1 - τ) * κ :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hκ0.le
        have q2 : 0 ≤ s * (1 - τ) * (1 + ε) * κ :=
          mul_nonneg (mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)) hκ0.le
        have q3 : 0 < τ * κ := mul_pos hτ0 hκ0
        nlinarith
      · have h1 := rad_cr_ge (c := h - b) (g := b) (o := o) ht0 htε (a := a1)
        have h2 := c3 ha1h
        rw [← hzt] at h1
        linarith
    · have hnn := polyline_cr_nonneg hjun.1 a1 P' hPY z hzP
      have hs0' : s = 0 := by
        have : 0 < (1 - τ) * ε * κ := by
          have : 0 < 1 - τ := by linarith
          positivity
        rw [hzb'] at hnn
        nlinarith
      rw [hzs, hs0'] at hzP
      simp only [ofReal_zero, zero_mul, add_zero] at hzP
      exact hPQ.ne_of_mem hzP hbQ rfl
    · have h1 := rad_cr_ge (c := h - b) (g := b) (o := o) ht0 htε (a := a2)
      rw [← hzt] at h1
      linarith
  have hA2 : ∀ z ∈ polyline (b :: Q'), z ∉ polyline (dil b :: dil h :: R) := by
    intro z hzQ hzΓ
    have hzP : z ∉ polyline (a1 :: P') := fun hzP => hPQ.ne_of_mem hzP hzQ rfl
    have hrad : ∀ (a u : ℂ), a ∈ polyline (a1 :: P') → (∀ y ∈ Y, y ≠ a → (conj u * (y - a)).re < 0) →
        0 < (conj u * (a - o)).re → ∀ t : ℝ, 0 ≤ t → z = a + (t : ℂ) * (a - o) → False := by
      intro a u haP hu huo t ht0 hzt
      have hY : ∀ y ∈ Y, (conj u * (y - a)).re ≤ 0 := by
        intro y hy
        by_cases hya : y = a
        · simp [hya]
        · exact (hu y hy hya).le
      have := polyline_re_nonpos hY b Q' hQY z hzQ
      have e : (conj u * (z - a)).re = t * (conj u * (a - o)).re := by
        rw [hzt]
        simp only [add_re, sub_re, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, add_im, sub_im]
        ring
      rw [e] at this
      have ht : t = 0 := by nlinarith
      rw [hzt, ht] at hzP
      simp only [ofReal_zero, zero_mul, add_zero] at hzP
      exact hzP haP
    rcases hcase z hzΓ with ⟨g, g', hs, he⟩ | ⟨t, ht0, -, hzt⟩ | hzP' | ⟨t, ht0, -, hzt⟩
    · have := polyline_cr_nonneg hs.1 b Q' hQY z hzQ
      have : 0 < ε * ccr (g' - g) (o - g) := mul_pos hε hs.2
      linarith
    · exact hrad a1 u1 ha1P hu1 hu1o t ht0 hzt
    · exact hzP hzP'
    · exact hrad a2 u2 ha2P hu2 hu2o t ht0 hzt
  have hW1 := windSum_eq_of_isPreconnected (convex_segment b xin).isPreconnected _ _ hΓl hA1
    (left_mem_segment ℝ b xin) (right_mem_segment ℝ b xin)
  have hW2 := windSum_eq_of_isPreconnected (isPreconnected_polyline b Q') _ _ hΓl hA2 hbQ hb'Q
  exact hne (by rw [← hW1, hW2, hW_b', hW_out])
end
end Crux
section Arc
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
abbrev IsHV (Y : Finset ℂ) (z : ℂ) : Prop := z ∈ extremePoints ℝ (convexHull ℝ (Y : Set ℂ))
lemma IsHV.mem {Y : Finset ℂ} {z : ℂ} (h : IsHV Y z) : z ∈ Y := by
  have := extremePoints_convexHull_subset h
  exact_mod_cast this
lemma clm_apply_C (f : ℂ →L[ℝ] ℝ) (z : ℂ) : f z = z.re * f 1 + z.im * f I := by
  have e : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
lemma exposed_of_extreme {Y : Finset ℂ} {v : ℂ} (hv : IsHV Y v) :
    ∃ u : ℂ, ∀ y ∈ Y, y ≠ v → (conj u * (y - v)).re < 0 := by
  set t := convexHull ℝ ((Y : Set ℂ) \ {v})
  have hvt : v ∉ t := by
    intro h
    have h1 : v ∈ extremePoints ℝ t :=
      inter_extremePoints_subset_extremePoints_of_subset
        (convexHull_mono diff_subset) ⟨h, hv⟩
    exact (extremePoints_convexHull_subset h1).2 rfl
  obtain ⟨f, u, hfu, hb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Y.finite_toSet.diff).isCompact_convexHull ℝ |>.isClosed) hvt
  refine ⟨-⟨f 1, f I⟩, fun y hy hyv => ?_⟩
  have := hb y (subset_convexHull ℝ _ ⟨hy, hyv⟩)
  rw [clm_apply_C] at this hfu
  simp only [mul_re, conj_re, conj_im, neg_re, neg_im, sub_re, sub_im]
  nlinarith
lemma exists_extreme_cr_neg {Y : Finset ℂ} {c g y : ℂ} (hy : y ∈ Y) (hneg : ccr c (y - g) < 0) :
    ∃ v ∈ Y, IsHV Y v ∧ ccr c (v - g) < 0 := by
  by_contra hcon
  push_neg at hcon
  set K := {z : ℂ | 0 ≤ ccr c (z - g)} with hKdef
  have hKc : IsClosed K := by
    have : Continuous (fun z : ℂ => ccr c (z - g)) := by
      simp only [cr_eq]; fun_prop
    exact isClosed_le continuous_const this
  have hKv : Convex ℝ K := by
    intro x hx z hz a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    simp only [hKdef, mem_setOf_eq, cr_eq, add_re, add_im, sub_re, sub_im, smul_re, smul_im,
      smul_eq_mul] at hx hz ⊢
    have h1 := mul_nonneg ha hx
    have h2 := mul_nonneg hb hz
    nlinarith
  have hsub : extremePoints ℝ (convexHull ℝ (Y : Set ℂ)) ⊆ K := fun v hv =>
    hcon v (IsHV.mem hv) hv
  have hcomp : IsCompact (convexHull ℝ (Y : Set ℂ)) := Y.finite_toSet.isCompact_convexHull ℝ
  have hcl := closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
  have hy' : y ∈ convexHull ℝ (Y : Set ℂ) := subset_convexHull ℝ _ (by exact_mod_cast hy)
  rw [← hcl] at hy'
  have hyK : y ∈ K := (closure_minimal (convexHull_min hsub hKv) hKc) hy'
  exact absurd hyK (not_le.2 hneg)
lemma not_extreme_comb {K : Set ℂ} (hK : Convex ℝ K) {x p q r : ℂ} (hp : p ∈ K) (hq : q ∈ K)
    (hr : r ∈ K) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (hx : x = (a : ℂ) * p + (b : ℂ) * q + (c : ℂ) * r) (hpx : p ≠ x) :
    x ∉ extremePoints ℝ K := by
  intro hxe
  have hbc : 0 < b + c := by linarith
  have hbc' : (b : ℂ) + c ≠ 0 := by exact_mod_cast hbc.ne'
  set w := ((b / (b + c) : ℝ) : ℂ) * q + ((c / (b + c) : ℝ) : ℂ) * r with hw
  have hwK : w ∈ K := by
    have := hK hq hr (div_nonneg hb.le hbc.le) (div_nonneg hc hbc.le)
      (by field_simp)
    simpa only [hw, Complex.real_smul] using this
  have hseg : x ∈ openSegment ℝ p w := by
    refine ⟨a, b + c, ha, hbc, by linarith, ?_⟩
    rw [hx, Complex.real_smul, Complex.real_smul, hw]
    push_cast
    field_simp
    ring
  exact hpx ((mem_extremePoints.1 hxe).2 p hp w hwK hseg).1
lemma cramer (e1 e2 w : ℂ) :
    (ccr e1 e2 : ℂ) * w = (ccr w e2 : ℂ) * e1 + (ccr e1 w : ℂ) * e2 := by
  apply Complex.ext <;> simp [cr_eq] <;> ring
lemma cr_jacobi (e B H : ℂ) :
    (ccr B H : ℂ) * e + (ccr H e : ℂ) * B + (ccr e B : ℂ) * H = 0 := by
  apply Complex.ext <;> simp [cr_eq] <;> ring
lemma support_of_no_between {Y : Finset ℂ} {o g g' : ℂ} (ho : o ∈ convexHull ℝ (Y : Set ℂ))
    (hg : IsHV Y g) (hg' : IsHV Y g') (hgg' : 0 < ccr (g - o) (g' - o))
    (hno : ∀ v ∈ Y, IsHV Y v → ¬ (0 < ccr (g - o) (v - o) ∧ 0 < ccr (v - o) (g' - o))) :
    (∀ y ∈ Y, 0 ≤ ccr (g' - g) (y - g)) ∧ 0 < ccr (g' - g) (o - g) := by
  have hK := convex_convexHull ℝ (Y : Set ℂ)
  have hgK := hg.1
  have hg'K := hg'.1
  have hκ : ccr (g' - g) (o - g) = ccr (g - o) (g' - o) := by
    simp only [cr_eq, sub_re, sub_im]; ring
  have hog' : o ≠ g' := by rintro rfl; rw [sub_self] at hgg'; simp [cr_eq] at hgg'
  have hog : o ≠ g := by rintro rfl; rw [sub_self] at hgg'; simp [cr_eq] at hgg'
  refine ⟨fun y hy => ?_, hκ ▸ hgg'⟩
  by_contra hneg
  push_neg at hneg
  obtain ⟨v, hvY, hv, hvneg⟩ := exists_extreme_cr_neg hy hneg
  have hvK := hv.1
  set c := ccr (g - o) (g' - o) with hc
  set A := ccr (v - o) (g' - o) with hA
  set B := ccr (g - o) (v - o) with hB
  have hsum : ccr (g' - g) (v - g) = c - A - B := by
    rw [hc, hA, hB]; simp only [cr_eq, sub_re, sub_im]; ring
  have hcr := cramer (g - o) (g' - o) (v - o)
  rw [← hc, ← hA, ← hB] at hcr
  by_cases hA0 : A ≤ 0
  · have hB0 : 0 < B := by linarith
    have key : (B : ℂ) * g' = ((B - c + A : ℝ) : ℂ) * o + (c : ℂ) * v + ((-A : ℝ) : ℂ) * g := by
      push_cast; linear_combination -hcr
    have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB0.ne'
    refine not_extreme_comb hK ho hvK hgK (a := (B - c + A) / B) (b := c / B) (c := -A / B)
      (div_pos (by linarith) hB0) (div_pos hgg' hB0) (div_nonneg (by linarith) hB0.le)
      (by field_simp; ring) ?_ ?_ hg'
    · calc g' = (B : ℂ)⁻¹ * ((B : ℂ) * g') := by field_simp
        _ = _ := by rw [key]; push_cast; ring
    · exact hog'
  · push_neg at hA0
    by_cases hB0 : B ≤ 0
    · have key : (A : ℂ) * g = ((A - c + B : ℝ) : ℂ) * o + (c : ℂ) * v + ((-B : ℝ) : ℂ) * g' := by
        push_cast; linear_combination -hcr
      have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
      refine not_extreme_comb hK ho hvK hg'K (a := (A - c + B) / A) (b := c / A) (c := -B / A)
        (div_pos (by linarith) hA0) (div_pos hgg' hA0) (div_nonneg (by linarith) hA0.le)
        (by field_simp; ring) ?_ ?_ hg
      · calc g = (A : ℂ)⁻¹ * ((A : ℂ) * g) := by field_simp
          _ = _ := by rw [key]; push_cast; ring
      · exact hog
    · push_neg at hB0
      exact hno v hvY hv ⟨hB0, hA0⟩
lemma eq_of_collinear_extreme {Y : Finset ℂ} {o b h g : ℂ} (hb : IsHV Y b) (hh : IsHV Y h)
    (hg : IsHV Y g) (hκ : 0 < ccr (h - b) (o - b)) (hz : ccr (h - b) (g - b) = 0) :
    g = b ∨ g = h := by
  by_contra hne
  push_neg at hne
  have hK := convex_convexHull ℝ (Y : Set ℂ)
  set c := ccr (b - o) (h - o) with hc
  have hc' : c = ccr (h - b) (o - b) := by rw [hc]; simp only [cr_eq, sub_re, sub_im]; ring
  have hc0 : 0 < c := hc' ▸ hκ
  set A := ccr (g - o) (h - o) with hA
  set B := ccr (b - o) (g - o) with hB
  have hsum : c - A - B = 0 := by
    rw [← hz, hc, hA, hB]; simp only [cr_eq, sub_re, sub_im]; ring
  have hcr := cramer (b - o) (h - o) (g - o)
  rw [← hc, ← hA, ← hB] at hcr
  by_cases hA0 : 0 < A
  · by_cases hB0 : 0 < B
    · have key : (c : ℂ) * g = (A : ℂ) * b + (B : ℂ) * h := by
        have : (c : ℂ) - A - B = 0 := by exact_mod_cast hsum
        linear_combination hcr + o * this
      have hc'' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      refine not_extreme_comb hK hb.1 hh.1 hh.1 (a := A / c) (b := B / c) (c := 0)
        (div_pos hA0 hc0) (div_pos hB0 hc0) le_rfl (by field_simp; linarith) ?_ hne.1.symm hg
      calc g = (c : ℂ)⁻¹ * ((c : ℂ) * g) := by field_simp
        _ = _ := by rw [key]; push_cast; ring
    · push_neg at hB0
      have hA1 : 0 < A - c := by
        rcases hB0.lt_or_eq with h1 | h1
        · linarith
        · exfalso
          have : (A : ℂ) * (b - g) = 0 := by
            have e1 : (c : ℂ) = A := by exact_mod_cast (by linarith : c = A)
            have e2 : (B : ℂ) = 0 := by exact_mod_cast h1
            linear_combination -hcr + (g - o) * e1 - (h - o) * e2
          rcases mul_eq_zero.1 this with h2 | h2
          · exact hA0.ne' (by exact_mod_cast h2)
          · exact hne.1 (sub_eq_zero.1 h2).symm
      have key : (A : ℂ) * b = (c : ℂ) * g + ((-B : ℝ) : ℂ) * h := by
        have : (c : ℂ) - A - B = 0 := by exact_mod_cast hsum
        push_cast; linear_combination -hcr - o * this
      refine not_extreme_comb hK hg.1 hh.1 hh.1 (a := c / A) (b := -B / A) (c := 0)
        (div_pos hc0 hA0) (div_pos (by linarith) hA0) le_rfl (by field_simp; linarith) ?_
        hne.1 hb
      have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
      calc b = (A : ℂ)⁻¹ * ((A : ℂ) * b) := by field_simp
        _ = _ := by rw [key]; push_cast; ring
  · push_neg at hA0
    have hB0 : 0 < B := by linarith
    have hB1 : 0 < B - c := by
      rcases hA0.lt_or_eq with h1 | h1
      · linarith
      · exfalso
        have : (B : ℂ) * (h - g) = 0 := by
          have e1 : (c : ℂ) = B := by exact_mod_cast (by linarith : c = B)
          have e2 : (A : ℂ) = 0 := by exact_mod_cast h1
          linear_combination -hcr + (g - o) * e1 - (b - o) * e2
        rcases mul_eq_zero.1 this with h2 | h2
        · exact hB0.ne' (by exact_mod_cast h2)
        · exact hne.2 (sub_eq_zero.1 h2).symm
    have key : (B : ℂ) * h = (c : ℂ) * g + ((-A : ℝ) : ℂ) * b := by
      have : (c : ℂ) - A - B = 0 := by exact_mod_cast hsum
      push_cast; linear_combination -hcr - o * this
    refine not_extreme_comb hK hg.1 hb.1 hb.1 (a := c / B) (b := -A / B) (c := 0)
      (div_pos hc0 hB0) (div_pos (by linarith) hB0) le_rfl (by field_simp; linarith) ?_
      hne.2 hh
    have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB0.ne'
    calc h = (B : ℂ)⁻¹ * ((B : ℂ) * h) := by field_simp
      _ = _ := by rw [key]; push_cast; ring
lemma isChain_gap {α : Type*} (f : α → ℝ) : ∀ l : List α, l.Pairwise (fun x y => f x < f y) →
    l.IsChain (fun x y => f x < f y ∧ ∀ v ∈ l, f v ≤ f x ∨ f y ≤ f v)
  | [], _ => List.isChain_nil
  | [a], _ => List.isChain_singleton a
  | x :: y :: l, hp => by
    rw [List.isChain_cons_cons]
    have hp' := List.pairwise_cons.1 hp
    refine ⟨⟨hp'.1 y (by simp), fun v hv => ?_⟩, ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl le_rfl
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr le_rfl
      · exact Or.inr (List.pairwise_cons.1 hp'.2 |>.1 v hv).le
    · refine (isChain_and_mem (isChain_gap f (y :: l) hp'.2)).imp fun a b hab => ⟨hab.1.1, ?_⟩
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl (hp'.1 a hab.2.1).le
      · exact hab.1.2 v hv
lemma cone_pos {e B H W : ℂ} (hB : 0 < ccr e B) (hH : 0 < ccr e H) (hBH : 0 < ccr B H)
    (h1 : 0 < ccr B W) (h2 : 0 < ccr W H) : 0 < ccr e W := by
  have key : ccr B H * ccr e W = ccr W H * ccr e B + ccr B W * ccr e H := by
    simp only [cr_eq]; ring
  have : 0 < ccr B H * ccr e W := by rw [key]; positivity
  exact pos_of_mul_pos_right this hBH.le
lemma phi_lt_iff {e B H : ℂ} (hB : 0 < ccr e B) (hH : 0 < ccr e H) :
    -(conj e * B).re / ccr e B < -(conj e * H).re / ccr e H ↔ 0 < ccr B H := by
  rw [div_lt_div_iff₀ hB hH]
  have hl := cr_lagrange e B H
  have he : 0 < normSq e := by
    rw [normSq_pos]; rintro rfl; simp [cr_eq] at hB
  constructor
  · intro hlt
    have : 0 < normSq e * ccr B H := by rw [hl]; linarith
    exact pos_of_mul_pos_right this he.le
  · intro h
    have : 0 < normSq e * ccr B H := mul_pos he h
    rw [hl] at this
    linarith
lemma eq_of_same_ray_extreme {Y : Finset ℂ} {o e x y : ℂ} (hoH : o ∈ convexHull ℝ (Y : Set ℂ))
    (hxe : IsHV Y x) (hye : IsHV Y y) (hs : 0 < ccr e (x - o)) (ht : 0 < ccr e (y - o))
    (h0 : ccr (x - o) (y - o) = 0) : x = y := by
  have hox : o ≠ x := by rintro rfl; rw [sub_self] at hs; simp [cr_eq] at hs
  have hoy : o ≠ y := by rintro rfl; rw [sub_self] at ht; simp [cr_eq] at ht
  set s := ccr e (x - o)
  set t := ccr e (y - o)
  have hj := cr_jacobi e (x - o) (y - o)
  rw [h0] at hj
  have hj' : (t : ℂ) * (x - o) = (s : ℂ) * (y - o) := by
    have : ccr (y - o) e = -t := by rw [cr_swap]
    rw [this] at hj; push_cast at hj; linear_combination -hj
  have hK := convex_convexHull ℝ (Y : Set ℂ)
  rcases lt_trichotomy s t with hst | hst | hst
  · exfalso
    refine not_extreme_comb hK hoH hye.1 hye.1 (a := 1 - s / t) (b := s / t) (c := 0)
      (by rw [sub_pos, div_lt_one ht]; exact hst) (div_pos hs ht) le_rfl (by ring) ?_ hox hxe
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    calc x = (t : ℂ)⁻¹ * ((t : ℂ) * (x - o)) + o := by field_simp; ring
      _ = _ := by rw [hj']; push_cast; field_simp; ring
  · rw [hst] at hj'
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have := mul_left_cancel₀ ht' hj'
    exact sub_left_injective this
  · exfalso
    refine not_extreme_comb hK hoH hxe.1 hxe.1 (a := 1 - t / s) (b := t / s) (c := 0)
      (by rw [sub_pos, div_lt_one hs]; exact hst) (div_pos ht hs) le_rfl (by ring) ?_ hoy hye
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    calc y = (s : ℂ)⁻¹ * ((s : ℂ) * (y - o)) + o := by field_simp; ring
      _ = _ := by rw [← hj']; push_cast; field_simp; ring
theorem exists_arc (Y : Finset ℂ) {a1 a2 b o : ℂ} (ha1 : IsHV Y a1) (ha2 : IsHV Y a2)
    (hb : IsHV Y b) (ho : o ∈ openSegment ℝ a1 a2) (hbp : 0 < ccr (a2 - o) (b - o)) :
    ∃ h : ℂ, ∃ L1' L2' : List ℂ,
      (∀ z ∈ (a2 :: L1') ++ (h :: L2'), z ∈ Y) ∧ ((a2 :: L1') ++ (h :: L2')).Nodup ∧
      (a2 :: L1').getLast (by simp) = b ∧ (h :: L2').getLast (by simp) = a1 ∧
      ((a2 :: L1') ++ (h :: L2')).IsChain
        (fun g g' => (∀ y ∈ Y, 0 ≤ ccr (g' - g) (y - g)) ∧ 0 < ccr (g' - g) (o - g)) ∧
      (∀ g ∈ (a2 :: L1') ++ (h :: L2'), g ≠ b → g ≠ h → 0 < ccr (h - b) (g - b)) ∧
      (∀ g ∈ (a2 :: L1') ++ (h :: L2'), g = a1 ∨ g = a2 ∨ 0 < ccr (a2 - o) (g - o)) := by
  classical
  have hoH : o ∈ convexHull ℝ (Y : Set ℂ) :=
    (convex_convexHull ℝ _).openSegment_subset ha1.1 ha2.1 ho
  obtain ⟨α, β, hα, hβ, hαβ, hoe⟩ := ho
  have hoe' : o = (α : ℂ) * a1 + (β : ℂ) * a2 := by
    rw [← hoe, Complex.real_smul, Complex.real_smul]
  have hαβ' : (α : ℂ) + β = 1 := by exact_mod_cast hαβ
  set e := a2 - o with he
  have hαe : (α : ℂ) * (a1 - o) = -((β : ℂ) * e) := by
    rw [he, hoe']; linear_combination (-((α : ℂ) * a1 + (β : ℂ) * a2)) * hαβ'
  have hcra1 : ∀ z, α * ccr z (a1 - o) = β * ccr e z := by
    intro z
    rw [← cr_smul_right, hαe]
    simp only [cr_eq, neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
  have hea1 : ccr e (a1 - o) = 0 := by
    have := hcra1 e
    rw [cr_self'] at this
    have h0 : α * ccr e (a1 - o) = 0 := by rw [this, mul_zero]
    exact (mul_eq_zero.1 h0).resolve_left hα.ne'
  have hea2 : ccr e (a2 - o) = 0 := cr_self' e
  have ha12 : a1 ≠ a2 := by
    rintro rfl
    have : e = 0 := by
      have h1 : (α : ℂ) * e = -((β : ℂ) * e) := hαe
      have h2 : ((α : ℂ) + β) * e = 0 := by linear_combination h1
      rwa [hαβ', one_mul] at h2
    rw [this] at hbp; simp [cr_eq] at hbp
  set φ : ℂ → ℝ := fun z => -(conj e * (z - o)).re / ccr e (z - o) with hφ
  set V := Y.filter (fun z => IsHV Y z ∧ 0 < ccr e (z - o)) with hVdef
  have hV : ∀ z, z ∈ V ↔ z ∈ Y ∧ IsHV Y z ∧ 0 < ccr e (z - o) := fun z => by
    rw [hVdef, Finset.mem_filter]
  have hbV : b ∈ V := (hV b).2 ⟨hb.mem, hb, hbp⟩
  have hφlt : ∀ x ∈ V, ∀ y ∈ V, φ x < φ y ↔ 0 < ccr (x - o) (y - o) := fun x hx y hy =>
    phi_lt_iff ((hV x).1 hx).2.2 ((hV y).1 hy).2.2
  have hinj : ∀ x ∈ V, ∀ y ∈ V, ccr (x - o) (y - o) = 0 → x = y := fun x hx y hy h0 =>
    eq_of_same_ray_extreme hoH ((hV x).1 hx).2.1 ((hV y).1 hy).2.1 ((hV x).1 hx).2.2
      ((hV y).1 hy).2.2 h0
  set l := V.toList.mergeSort (fun x y => decide (φ x ≤ φ y)) with hl
  have hlmem : ∀ z, z ∈ l ↔ z ∈ V := fun z => by
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
  have hlnd : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList V)
  have hlsort : l.Pairwise (fun x y => φ x < φ y) := by
    have hp := List.pairwise_mergeSort (le := fun x y => decide (φ x ≤ φ y))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; linarith)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) V.toList
    refine (hp.and hlnd).imp_of_mem fun {x y} hx hy hxy => ?_
    simp only [decide_eq_true_eq] at hxy
    rcases hxy.1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have hx' := (hlmem x).1 hx
      have hy' := (hlmem y).1 hy
      apply hxy.2
      apply hinj x hx' y hy'
      have hl1 := cr_lagrange e (x - o) (y - o)
      have hφx : φ x = -(conj e * (x - o)).re / ccr e (x - o) := rfl
      have hφy : φ y = -(conj e * (y - o)).re / ccr e (y - o) := rfl
      rw [hφx, hφy, div_eq_div_iff ((hV x).1 hx').2.2.ne' ((hV y).1 hy').2.2.ne'] at h1
      have he0 : 0 < normSq e := by
        rw [normSq_pos]; rintro h0; rw [h0] at hbp; simp [cr_eq] at hbp
      have : normSq e * ccr (x - o) (y - o) = 0 := by rw [hl1]; linarith
      exact (mul_eq_zero.1 this).resolve_left he0.ne'
  have hlne : l ≠ [] := fun h0 => by
    have := (hlmem b).2 hbV
    rw [h0] at this; simp at this
  set Rel : ℂ → ℂ → Prop := fun g g' => IsHV Y g ∧ IsHV Y g' ∧ 0 < ccr (g - o) (g' - o) ∧
    ∀ v ∈ Y, IsHV Y v → ¬ (0 < ccr (g - o) (v - o) ∧ 0 < ccr (v - o) (g' - o)) with hRel
  have hVpos : ∀ x ∈ V, 0 < ccr e (x - o) := fun x hx => ((hV x).1 hx).2.2
  have hVhv : ∀ x ∈ V, IsHV Y x := fun x hx => ((hV x).1 hx).2.1
  have hchl : l.IsChain Rel := by
    refine (isChain_and_mem (isChain_gap φ l hlsort)).imp fun x y hxy => ?_
    obtain ⟨⟨hlt, hgap⟩, hx, hy⟩ := hxy
    have hx' := (hlmem x).1 hx
    have hy' := (hlmem y).1 hy
    have hcxy := (hφlt x hx' y hy').1 hlt
    refine ⟨hVhv x hx', hVhv y hy', hcxy, fun v hvY hv ⟨h1, h2⟩ => ?_⟩
    have hvV : v ∈ V := (hV v).2 ⟨hvY, hv, cone_pos (hVpos x hx') (hVpos y hy') hcxy h1 h2⟩
    have := hgap v ((hlmem v).2 hvV)
    have c1 := (hφlt x hx' v hvV).2 h1
    have c2 := (hφlt v hvV y hy').2 h2
    rcases this with h | h <;> linarith
  obtain ⟨hd, t, hlht⟩ := List.exists_cons_of_ne_nil hlne
  have hfirst : Rel a2 hd := by
    have hdl : hd ∈ l := by rw [hlht]; simp
    have hd' := (hlmem hd).1 hdl
    refine ⟨ha2, hVhv hd hd', hVpos hd hd', fun v hvY hv ⟨h1, h2⟩ => ?_⟩
    have hvV : v ∈ V := (hV v).2 ⟨hvY, hv, h1⟩
    have hvl := (hlmem v).2 hvV
    rw [hlht] at hvl
    rcases List.mem_cons.1 hvl with rfl | hvt
    · rw [cr_self'] at h2; exact lt_irrefl _ h2
    · have hs' := hlsort
      rw [hlht] at hs'
      have c1 := (List.pairwise_cons.1 hs').1 v hvt
      have c2 := (hφlt v hvV hd hd').2 h2
      linarith
  have hpos1 : ∀ z, 0 < ccr e (z - o) ↔ 0 < ccr (z - o) (a1 - o) := by
    intro z
    have hz := hcra1 (z - o)
    constructor
    · intro h
      have : 0 < α * ccr (z - o) (a1 - o) := by rw [hz]; positivity
      exact pos_of_mul_pos_right this hα.le
    · intro h
      have : 0 < β * ccr e (z - o) := by rw [← hz]; positivity
      exact pos_of_mul_pos_right this hβ.le
  have hlast : Rel (l.getLast hlne) a1 := by
    have hltl : l.getLast hlne ∈ l := List.getLast_mem hlne
    have hlt' := (hlmem _).1 hltl
    refine ⟨hVhv _ hlt', ha1, (hpos1 _).1 (hVpos _ hlt'), fun v hvY hv ⟨h1, h2⟩ => ?_⟩
    have hvV : v ∈ V := (hV v).2 ⟨hvY, hv, (hpos1 v).2 h2⟩
    have hvl := (hlmem v).2 hvV
    have hsplit := List.dropLast_append_getLast hlne
    have hs' := hlsort
    rw [← hsplit] at hvl hs'
    rcases List.mem_append.1 hvl with hvd | hvd
    · have c1 := (List.pairwise_append.1 hs').2.2 v hvd (l.getLast hlne) (by simp)
      have c2 := (hφlt _ hlt' v hvV).2 h1
      linarith
    · simp only [List.mem_singleton] at hvd
      rw [hvd, cr_self'] at h1; exact lt_irrefl _ h1
  have hchA : (a2 :: (l ++ [a1])).IsChain Rel := by
    rw [← List.cons_append, List.isChain_append]
    refine ⟨?_, List.isChain_singleton _, ?_⟩
    · rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, hchl⟩
      rw [hlht] at hy
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      exact hy ▸ hfirst
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast_cons hlne,
        Option.mem_some_iff] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      rw [← hx, ← hy]; exact hlast
  have hA0mem : ∀ g ∈ a2 :: (l ++ [a1]), g = a1 ∨ g = a2 ∨ g ∈ V := by
    intro g hg
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg | hg
    · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr ((hlmem g).1 hg))
    · exact Or.inl hg
  have hndA : (a2 :: (l ++ [a1])).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, hlnd, List.nodup_singleton _, ?_⟩
    · intro hm
      rcases List.mem_append.1 hm with hm | hm
      · have := hVpos a2 ((hlmem a2).1 hm); rw [hea2] at this; exact lt_irrefl _ this
      · simp only [List.mem_singleton] at hm; exact ha12 hm.symm
    · intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      rw [hxy, hy] at hx
      have := hVpos a1 ((hlmem a1).1 hx); rw [hea1] at this; exact lt_irrefl _ this
  obtain ⟨s, t', hst⟩ := List.append_of_mem ((hlmem b).2 hbV)
  have hne' : t' ++ [a1] ≠ [] := by simp
  obtain ⟨h, L2', hL2⟩ := List.exists_cons_of_ne_nil hne'
  have hA0 : (a2 :: (s ++ [b])) ++ (h :: L2') = a2 :: (l ++ [a1]) := by
    rw [← hL2, hst]; simp
  have hbh : Rel b h := by
    have := hchA
    rw [← hA0, List.isChain_append] at this
    refine this.2.2 b ?_ h (by simp)
    rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]; simp
  have hsbh := support_of_no_between hoH hbh.1 hbh.2.1 hbh.2.2.1 hbh.2.2.2
  refine ⟨h, s ++ [b], L2', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA0]
    intro z hz
    rcases hA0mem z hz with rfl | rfl | hz
    exacts [ha1.mem, ha2.mem, ((hV z).1 hz).1]
  · rw [hA0]; exact hndA
  · simp
  · have h1 : (h :: L2').getLast? = some a1 := by rw [← hL2]; simp
    rw [List.getLast?_eq_some_getLast (by simp)] at h1
    exact Option.some_injective _ h1
  · rw [hA0]
    exact hchA.imp fun {g g'} hr => support_of_no_between hoH hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  · intro g hg hgb hgh
    rw [hA0] at hg
    have hgHV : IsHV Y g := by
      rcases hA0mem g hg with rfl | rfl | hg
      exacts [ha1, ha2, hVhv g hg]
    rcases (hsbh.1 g hgHV.mem).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      rcases eq_of_collinear_extreme hbh.1 hbh.2.1 hgHV hsbh.2 h1.symm with h2 | h2
      exacts [hgb h2, hgh h2]
  · rw [hA0]
    intro g hg
    rcases hA0mem g hg with rfl | rfl | hg
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (hVpos g hg))]
lemma cr_chord {a1 a2 o : ℂ} (ho : o ∈ openSegment ℝ a1 a2) : ccr (a2 - o) (a1 - o) = 0 := by
  obtain ⟨α, β, -, -, hαβ, hoe⟩ := ho
  rw [← hoe, Complex.real_smul, Complex.real_smul]
  have hb : β = 1 - α := by linarith
  subst hb
  simp only [cr_eq, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  ring
theorem unit_paths_meet (Y : Finset ℂ) (hsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 1 ≤ dist x y)
    {a1 a2 b b' o : ℂ} (ha1 : IsHV Y a1) (ha2 : IsHV Y a2) (hb : IsHV Y b) (hb'h : IsHV Y b')
    (ho : o ∈ openSegment ℝ a1 a2)
    (hbp : 0 < ccr (a2 - o) (b - o)) (hb'n : ccr (a2 - o) (b' - o) < 0)
    {P' Q' : List ℂ} (hPY : ∀ z ∈ a1 :: P', z ∈ Y) (hPl : (a1 :: P').getLast (by simp) = a2)
    (hQY : ∀ z ∈ b :: Q', z ∈ Y) (hQl : (b :: Q').getLast (by simp) = b')
    (hPc : (a1 :: P').IsChain (fun x y => dist x y = 1))
    (hQc : (b :: Q').IsChain (fun x y => dist x y = 1))
    (hdisj : ∀ x ∈ a1 :: P', ∀ y ∈ b :: Q', x ≠ y) : False := by
  obtain ⟨h, L1', L2', hAY, hnd, hL1, hL2, hchain, hstrict, hside⟩ :=
    exists_arc Y ha1 ha2 hb ho hbp
  obtain ⟨u1, hu1⟩ := exposed_of_extreme ha1
  obtain ⟨u2, hu2⟩ := exposed_of_extreme ha2
  obtain ⟨w', hw'⟩ := exposed_of_extreme hb'h
  have hchord := cr_chord ho
  refine paths_cross Y hPY hPl hQY hQl ?_ hAY hnd hL1 hL2 hchain hstrict hu1 hu2 hw' ho ?_
  · have hP' : P' ≠ [] := by
      rintro rfl
      simp only [List.getLast_singleton] at hPl
      subst hPl
      rw [openSegment_same, mem_singleton_iff] at ho
      subst ho
      rw [sub_self] at hbp; simp [cr_eq] at hbp
    have hQ' : Q' ≠ [] := by
      rintro rfl
      simp only [List.getLast_singleton] at hQl
      subst hQl
      linarith
    rw [Set.disjoint_left]
    intro z hzP hzQ
    rcases mem_polyline_of_chain _ _ (isChain_and_mem hPc) z hzP with
      ⟨hn, -⟩ | ⟨x, y, ⟨hxy, hx, hy⟩, hz1⟩
    · exact hP' hn
    rcases mem_polyline_of_chain _ _ (isChain_and_mem hQc) z hzQ with
      ⟨hn, -⟩ | ⟨x', y', ⟨hxy', hx', hy'⟩, hz2⟩
    · exact hQ' hn
    exact seg_inter_disjoint hsep (hPY x hx) (hPY y hy) (hQY x' hx') (hQY y' hy') hxy hxy'
      (hdisj x hx x' hx') (hdisj x hx y' hy') (hdisj y hy x' hx') (hdisj y hy y' hy') hz1 hz2
  · intro hm
    rcases hside b' hm with h1 | h1 | h1
    · rw [h1, hchord] at hb'n; exact lt_irrefl _ hb'n
    · rw [h1, cr_self'] at hb'n; exact lt_irrefl _ hb'n
    · linarith
end
end Arc
section ContactRelease
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
lemma not_extreme_comb' {K : Set ℂ} (hK : Convex ℝ K) {x p q r : ℂ} (hp : p ∈ K) (hq : q ∈ K)
    (hr : r ∈ K) {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : 0 < b + c)
    (habc : a + b + c = 1) (hx : x = (a : ℂ) * p + (b : ℂ) * q + (c : ℂ) * r) (hpx : p ≠ x) :
    x ∉ extremePoints ℝ K := by
  rcases hb.lt_or_eq with hb | hb
  · exact not_extreme_comb hK hp hq hr ha hb hc habc hx hpx
  · subst hb
    refine not_extreme_comb hK hp hr hq ha (by linarith) le_rfl (by linarith) ?_ hpx
    rw [hx]; push_cast; ring
theorem exists_release_C (Y : Finset ℂ) (hsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 1 ≤ dist x y)
    (R : ℂ → ℂ → Prop) (hRr : ∀ x, R x x) (hRs : ∀ x y, R x y → R y x)
    (hRt : ∀ x y z, R x y → R y z → R x z)
    (hpath : ∀ x ∈ Y, ∀ y ∈ Y, R x y → ∃ P' : List ℂ, (∀ z ∈ x :: P', z ∈ Y ∧ R x z) ∧
      (x :: P').getLast (by simp) = y ∧ (x :: P').IsChain (fun a b => dist a b = 1))
    (hdis : ∃ x ∈ Y, ∃ y ∈ Y, ¬ R x y) :
    ∃ S : Finset ℂ, S ⊆ Y ∧ (∀ p ∈ S, ∀ q ∈ Y, R p q → q ∈ S) ∧ S.Nonempty ∧
      (∃ q ∈ Y, q ∉ S) ∧ ∃ c : ℂ, c ≠ 0 ∧
        ∀ p ∈ S, ∀ q ∈ Y, q ∉ S → IsHV Y p → IsHV Y q → (conj (p - q) * c).re < 0 := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hdis
  by_cases hI : ∃ x0 ∈ Y, ∀ p ∈ Y, ∀ p' ∈ Y, R x0 p → R x0 p' → IsHV Y p → IsHV Y p' → p = p'
  ·
    obtain ⟨x0, hx0, huniq⟩ := hI
    have hmiss : ∃ q ∈ Y, ¬ R x0 q := by
      by_cases h1 : R x0 x
      · exact ⟨y, hy, fun h2 => hxy (hRt _ _ _ (hRs _ _ h1) h2)⟩
      · exact ⟨x, hx, h1⟩
    obtain ⟨q0, hq0, hq0n⟩ := hmiss
    have hS : ∀ z, z ∈ Y.filter (R x0) ↔ z ∈ Y ∧ R x0 z := fun z => Finset.mem_filter
    refine ⟨Y.filter (R x0), Finset.filter_subset _ _, fun p hp q hq hpq =>
      (hS q).2 ⟨hq, hRt _ _ _ ((hS p).1 hp).2 hpq⟩, ⟨x0, (hS x0).2 ⟨hx0, hRr x0⟩⟩,
      ⟨q0, hq0, fun h => hq0n ((hS q0).1 h).2⟩, ?_⟩
    by_cases hT : ∃ t ∈ Y.filter (R x0), IsHV Y t
    · obtain ⟨t, htS, htH⟩ := hT
      obtain ⟨u, hu⟩ := exposed_of_extreme htH
      have hq0t : q0 ≠ t := fun h => hq0n (h ▸ ((hS t).1 htS).2)
      refine ⟨-u, fun hu0 => ?_, fun p hp q hq hqS hpH hqH => ?_⟩
      · rw [neg_eq_zero] at hu0
        have := hu q0 hq0 hq0t
        rw [hu0] at this; simp at this
      · have hpt : p = t := huniq p ((hS p).1 hp).1 t ((hS t).1 htS).1 ((hS p).1 hp).2
          ((hS t).1 htS).2 hpH htH
        subst hpt
        have := hu q hq (fun h => hqS (h ▸ hp))
        have e : (conj (p - q) * -u).re = (conj u * (q - p)).re := by
          simp only [mul_re, conj_re, conj_im, neg_re, neg_im, sub_re, sub_im]; ring
        rw [e]; exact this
    · push_neg at hT
      exact ⟨1, one_ne_zero, fun p hp q hq hqS hpH hqH => absurd hpH (hT p hp)⟩
  push_neg at hI
  obtain ⟨t, htY, -, -, hyt, -, htH, -, -⟩ := hI y hy
  have hxt : ¬ R x t := fun h => hxy (hRt _ _ _ h (hRs _ _ hyt))
  obtain ⟨u, hu⟩ := exposed_of_extreme htH
  set e := I * u with he
  have hepos : ∀ z ∈ Y, z ≠ t → 0 < ccr e (z - t) := by
    intro z hz hzt
    have := hu z hz hzt
    have e1 : ccr e (z - t) = -(conj u * (z - t)).re := by
      rw [he]; simp only [cr_eq, mul_re, mul_im, I_re, I_im, conj_re, conj_im, sub_re, sub_im]
      ring
    rw [e1]; linarith
  set ψ : ℂ → ℝ := fun z => -(conj e * (z - t)).re / ccr e (z - t) with hψdef
  set K := Y.filter (fun z => R x z ∧ IsHV Y z) with hKdef
  have hK : ∀ z, z ∈ K ↔ z ∈ Y ∧ R x z ∧ IsHV Y z := fun z => by rw [hKdef, Finset.mem_filter]
  have hKt : ∀ z ∈ K, z ≠ t := fun z hz h => hxt (h ▸ ((hK z).1 hz).2.1)
  have hKpos : ∀ z ∈ K, 0 < ccr e (z - t) := fun z hz => hepos z ((hK z).1 hz).1 (hKt z hz)
  obtain ⟨p1, hp1Y, p2, hp2Y, hxp1, hxp2, hp1H, hp2H, hp12⟩ := hI x hx
  have hp1K : p1 ∈ K := (hK p1).2 ⟨hp1Y, hxp1, hp1H⟩
  have hp2K : p2 ∈ K := (hK p2).2 ⟨hp2Y, hxp2, hp2H⟩
  obtain ⟨a1, ha1K, hmax⟩ := K.exists_max_image ψ ⟨p1, hp1K⟩
  obtain ⟨a2, ha2K, hmin⟩ := K.exists_min_image ψ ⟨p1, hp1K⟩
  have hψ : ∀ z ∈ K, ∀ w ∈ K, ψ z < ψ w ↔ 0 < ccr (z - t) (w - t) := fun z hz w hw =>
    phi_lt_iff (hKpos z hz) (hKpos w hw)
  have htH' : t ∈ convexHull ℝ (Y : Set ℂ) := htH.1
  obtain ⟨ha1Y, ha1R, ha1H⟩ := (hK a1).1 ha1K
  obtain ⟨ha2Y, ha2R, ha2H⟩ := (hK a2).1 ha2K
  have hc0 : 0 < ccr (a2 - t) (a1 - t) := by
    rcases (hmin a1 ha1K).lt_or_eq with h | h
    · exact (hψ a2 ha2K a1 ha1K).1 h
    · exfalso
      have e1 : ψ p1 = ψ p2 := by
        have := hmax p1 hp1K; have := hmin p1 hp1K
        have := hmax p2 hp2K; have := hmin p2 hp2K
        linarith
      have h1 : ¬ 0 < ccr (p1 - t) (p2 - t) := fun h' => by
        have := (hψ p1 hp1K p2 hp2K).2 h'; linarith
      have h2 : ¬ 0 < ccr (p2 - t) (p1 - t) := fun h' => by
        have := (hψ p2 hp2K p1 hp1K).2 h'; linarith
      rw [cr_swap] at h2
      have h0 : ccr (p1 - t) (p2 - t) = 0 := by linarith [not_lt.1 h1, not_lt.1 h2]
      exact hp12 (eq_of_same_ray_extreme htH' hp1H hp2H (hKpos p1 hp1K) (hKpos p2 hp2K) h0)
  have ha12 : a1 ≠ a2 := by
    rintro h; rw [h, cr_swap] at hc0
    have : ccr (a2 - t) (a2 - t) = 0 := cr_self' _
    linarith
  set σ : ℂ → ℝ := fun z => ccr (a1 - a2) (z - a2) with hσdef
  have hσt : σ t = ccr (a2 - t) (a1 - t) := by
    rw [hσdef]; simp only [cr_eq, sub_re, sub_im]; ring
  have hfar : ∀ z ∈ K, σ z ≤ 0 := by
    intro z hz
    by_contra hpos
    push_neg at hpos
    obtain ⟨hzY, -, hzH⟩ := (hK z).1 hz
    set c0 := ccr (a2 - t) (a1 - t) with hc0def
    set A := ccr (z - t) (a1 - t) with hA
    set B := ccr (a2 - t) (z - t) with hB
    have hA0 : 0 ≤ A := by
      by_contra h; push_neg at h
      have : 0 < ccr (a1 - t) (z - t) := by rw [cr_swap]; linarith
      have := (hψ a1 ha1K z hz).2 this
      linarith [hmax z hz]
    have hB0 : 0 ≤ B := by
      by_contra h; push_neg at h
      have : 0 < ccr (z - t) (a2 - t) := by rw [cr_swap]; linarith
      have := (hψ z hz a2 ha2K).2 this
      linarith [hmin z hz]
    have hσz : σ z = c0 - A - B := by
      rw [hσdef, hc0def, hA, hB]; simp only [cr_eq, sub_re, sub_im]; ring
    have hcr := cramer (a2 - t) (a1 - t) (z - t)
    rw [← hc0def, ← hA, ← hB] at hcr
    have hAB : 0 < A + B := by
      rcases (add_nonneg hA0 hB0).lt_or_eq with h | h
      · exact h
      · exfalso
        have hA' : A = 0 := by linarith
        have hB' : B = 0 := by linarith
        rw [hA', hB'] at hcr
        push_cast at hcr
        have : (c0 : ℂ) * (z - t) = 0 := by rw [hcr]; ring
        rcases mul_eq_zero.1 this with h1 | h1
        · exact hc0.ne' (by exact_mod_cast h1)
        · exact hKt z hz (sub_eq_zero.1 h1)
    have hc0' : (c0 : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    refine not_extreme_comb' (convex_convexHull ℝ (Y : Set ℂ)) htH' ha2H.1 ha1H.1
      (a := 1 - (A + B) / c0) (b := A / c0) (c := B / c0)
      (by rw [sub_pos, div_lt_one hc0]; linarith) (div_nonneg hA0 hc0.le)
      (div_nonneg hB0 hc0.le) (by rw [← add_div]; exact div_pos hAB hc0) (by ring) ?_
      (fun h => hKt z hz h.symm) hzH
    calc z = (c0 : ℂ)⁻¹ * ((c0 : ℂ) * (z - t)) + t := by field_simp; ring
      _ = _ := by rw [hcr]; push_cast; field_simp; ring
  set o := (a1 + a2) / 2 with ho
  have hoseg : o ∈ openSegment ℝ a2 a1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      rw [ho, Complex.real_smul, Complex.real_smul]; push_cast; ring⟩
  have hside : ∀ z, ccr (a1 - o) (z - o) = σ z / 2 := by
    intro z; rw [ho, hσdef]
    simp only [cr_eq, sub_re, sub_im, add_re, add_im, div_ofNat_re, div_ofNat_im]; ring
  have hnotS : ∀ w ∈ Y, IsHV Y w → 0 < σ w → ¬ R x w := fun w hwY hwH hwσ hRw => by
    have := hfar w ((hK w).2 ⟨hwY, hRw, hwH⟩); linarith
  set S := Y.filter (fun z => ∃ w ∈ Y, IsHV Y w ∧ 0 < σ w ∧ R w z) with hSdef
  have hS : ∀ z, z ∈ S ↔ z ∈ Y ∧ ∃ w ∈ Y, IsHV Y w ∧ 0 < σ w ∧ R w z := fun z => by
    rw [hSdef, Finset.mem_filter]
  refine ⟨S, Finset.filter_subset _ _, fun p hp q hq hpq => ?_, ⟨t, (hS t).2 ⟨htY, t, htY, htH,
    hσt ▸ hc0, hRr t⟩⟩, ⟨a1, ha1Y, fun h => ?_⟩, -(I * (a1 - a2)), ?_, ?_⟩
  · obtain ⟨-, w, hwY, hwH, hwσ, hRw⟩ := (hS p).1 hp
    exact (hS q).2 ⟨hq, w, hwY, hwH, hwσ, hRt _ _ _ hRw hpq⟩
  · obtain ⟨-, w, hwY, hwH, hwσ, hRw⟩ := (hS a1).1 h
    exact hnotS w hwY hwH hwσ (hRt _ _ _ ha1R (hRs _ _ hRw))
  · intro h0
    rw [neg_eq_zero, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact I_ne_zero h0
    · exact ha12 (sub_eq_zero.1 h0)
  · intro p hp q hq hqS hpH hqH
    have hσq : σ q ≤ 0 := by
      by_contra h; push_neg at h
      exact hqS ((hS q).2 ⟨hq, q, hq, hqH, h, hRr q⟩)
    obtain ⟨hpY, w, hwY, hwH, hwσ, hRwp⟩ := (hS p).1 hp
    have hσp : 0 < σ p := by
      by_contra hle
      push_neg at hle
      rcases hle.lt_or_eq with hlt | heq
      · obtain ⟨P', hPmem, hPl, hPc⟩ := hpath a2 ha2Y a1 ha1Y (hRt _ _ _ (hRs _ _ ha2R) ha1R)
        obtain ⟨Q', hQmem, hQl, hQc⟩ := hpath w hwY p hpY hRwp
        refine unit_paths_meet Y hsep ha2H ha1H hwH hpH hoseg (by rw [hside]; linarith)
          (by rw [hside]; linarith) (fun z hz => (hPmem z hz).1) hPl
          (fun z hz => (hQmem z hz).1) hQl hPc hQc ?_
        intro z hz z' hz' hzz
        apply hnotS w hwY hwH hwσ
        have h1 := (hPmem z hz).2
        have h2 := (hQmem z' hz').2
        rw [← hzz] at h2
        exact hRt _ _ _ ha2R (hRt _ _ _ h1 (hRs _ _ h2))
      · have hκ : 0 < ccr (a1 - a2) (t - a2) := by
          have := hc0; rw [← hσt] at this; exact this
        rcases eq_of_collinear_extreme ha2H ha1H hpH hκ heq with h | h
        · exact hnotS w hwY hwH hwσ (hRt _ _ _ ha2R (h ▸ hRs _ _ hRwp))
        · exact hnotS w hwY hwH hwσ (hRt _ _ _ ha1R (h ▸ hRs _ _ hRwp))
    have e1 : (conj (p - q) * -(I * (a1 - a2))).re = -(σ p - σ q) := by
      rw [hσdef]
      simp only [cr_eq, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re, conj_im, sub_re,
        sub_im]
      ring
    rw [e1]; linarith
end
end ContactRelease
end E99.Release
end
