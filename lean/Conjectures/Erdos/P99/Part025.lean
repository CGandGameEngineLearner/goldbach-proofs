import Mathlib
import Conjectures.Erdos.P99.Part023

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

section -- Reduction.Core03#s0
section Crux
open scoped Real ComplexConjugate
open Complex Set Metric EstablishedExternalResults
noncomputable section
namespace Erdos99
def ccr (u v : ℂ) : ℝ := (conj u * v).im
lemma cr_eq (u v : ℂ) : ccr u v = u.re * v.im - u.im * v.re := by
  simp [ccr]; ring
lemma wc_im_eq (a b z : ℂ) : (wc a b z).im = ccr (b - a) (z - a) / normSq (b - a) := by
  simp only [wc, div_im, cr_eq, normSq_apply]
  ring
end Erdos99
end
end Crux
section Arc
open scoped Real ComplexConjugate
open Complex Set Metric EstablishedExternalResults
noncomputable section
namespace Erdos99
abbrev IsHV (Y : Finset ℂ) (z : ℂ) : Prop := z ∈ extremePoints ℝ (convexHull ℝ (Y : Set ℂ))
end Erdos99
end
end Arc
section RotationRelease
open scoped BigOperators Real
noncomputable section
open Classical
namespace Erdos99
lemma rot_sub (x y : Plane) : rot (x - y) = rot x - rot y := by
  rw [plane_ext_iff]; simp [rot]; ring
end Erdos99
end
end RotationRelease
section Connected
open scoped Real ComplexConjugate
open Complex Set Metric EstablishedExternalResults
noncomputable section
open Classical
namespace Erdos99
lemma isHV_toC {X : Finset Plane} {x : Plane} (hx : x ∈ hullVertices X) :
    IsHV (X.image toC) (toC x) := by
  have hxe := (Finset.mem_filter.1 hx).2
  have h1 : toC x ∈ toC '' extremePoints ℝ (convexHull ℝ (X : Set Plane)) := ⟨x, hxe, rfl⟩
  have e : toC '' convexHull ℝ (X : Set Plane) = convexHull ℝ (toC '' (X : Set Plane)) :=
    LinearMap.image_convexHull toC.toLinearEquiv.toLinearMap _
  rw [image_extremePoints, e] at h1
  rw [IsHV, Finset.coe_image]; exact h1
theorem contactGraph_connected_of_optimal {n : ℕ} (hn : 2 ≤ n) (hfm : numOptimalClasses n < ⊤)
    {X : Finset Plane} (hX : IsOptimal n X) : (contactGraph X).Connected :=
  hX.2.1.connected
end Erdos99
end
end Connected
section DirectCountAlgebra
open scoped Real
section
namespace Erdos99
namespace DirectCount
noncomputable def eR (fhi σhi ρ v d : ℝ) : ℝ := (σhi + 2 * fhi + ρ + 2 * v + |d|) / 2
noncomputable def eCharge (κG κK eFlag eCap eHCap Bf : ℝ) : ℝ :=
  κG + κK + eFlag + eCap + eHCap + 4 * Bf
end DirectCount
end Erdos99
end
end DirectCountAlgebra
section FiniteCutoff
open Filter
section
namespace Erdos99
theorem shell_disjoint {a : ℕ → ℝ} (ha : Antitone a) {D x : ℝ} (hD : 0 ≤ D) {i j : ℕ}
    (hij : i < j) (hi : a (i + 1) * D ≤ x) (hj : x < a j * D) : False := by
  have : a j * D ≤ a (i + 1) * D := mul_le_mul_of_nonneg_right (ha hij) hD
  linarith
theorem exists_sparse_shell {ι : Type*} (T : Finset ι) (len : ι → ℝ) {D δ Cs : ℝ} {J : ℕ}
    {a : ℕ → ℝ} (ha : Antitone a) (hD : 0 < D) (hcard : (T.card : ℝ) ≤ Cs * D)
    (hJ : Cs < J * δ) :
    ∃ i < J, ((T.filter fun t => a (i + 1) * D ≤ len t ∧ len t < a i * D).card : ℝ) ≤ δ * D := by
  classical
  by_contra hcon
  push_neg at hcon
  set S : ℕ → Finset ι := fun i => T.filter fun t => a (i + 1) * D ≤ len t ∧ len t < a i * D
  have hdisj : (↑(Finset.range J) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hne
    refine Finset.disjoint_left.2 fun t hti htj => ?_
    obtain ⟨-, hi1, hi2⟩ := Finset.mem_filter.1 hti
    obtain ⟨-, hj1, hj2⟩ := Finset.mem_filter.1 htj
    rcases lt_or_gt_of_ne hne with h | h
    · exact shell_disjoint ha hD.le h hi1 hj2
    · exact shell_disjoint ha hD.le h hj1 hi2
  have hsub : (Finset.range J).biUnion S ⊆ T :=
    Finset.biUnion_subset.2 fun i _ => Finset.filter_subset _ _
  have hle : ∑ i ∈ Finset.range J, (S i).card ≤ T.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hlt : ∑ i ∈ Finset.range J, δ * D < ∑ i ∈ Finset.range J, ((S i).card : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty
    · refine ⟨0, Finset.mem_range.2 ?_⟩
      rcases Nat.eq_zero_or_pos J with h | h
      · subst h
        have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
        have : Cs * D < 0 := by
          have := mul_lt_mul_of_pos_right (show Cs < 0 by simpa using hJ) hD
          simpa using this
        linarith
      · exact h
    · exact fun i hi => hcon i (Finset.mem_range.1 hi)
  have hle' : (∑ i ∈ Finset.range J, ((S i).card : ℝ)) ≤ T.card := by exact_mod_cast hle
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have : Cs * D < J * δ * D := mul_lt_mul_of_pos_right hJ hD
  linarith
theorem eventually_mul_rpow_le (C : ℝ) {α δ : ℝ} (hα : α < 1) (hδ : 0 < δ) :
    ∀ᶠ D : ℝ in atTop, C * D ^ α ≤ δ * D := by
  have h := (tendsto_rpow_neg_atTop (y := 1 - α) (by linarith)).const_mul (C / δ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0] with D hD hD0
  have h1 : D ^ α = D ^ (-(1 - α)) * D := by
    rw [← Real.rpow_add_one hD0.ne']; ring_nf
  have h2 : C / δ * D ^ (-(1 - α)) * δ = C * D ^ (-(1 - α)) := by field_simp
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_right hD (le_of_lt (mul_pos hδ hD0))]
end Erdos99
end
end FiniteCutoff
section QuadraticResponseAlgebra
open Filter Polynomial ComplexConjugate
section
namespace Erdos99
namespace QuadraticResponse
lemma mul_conj_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
lemma ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  rintro rfl; simp at hz
lemma conj_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right (mul_conj_eq_one hz)
lemma norm_sq_eq_mul_conj (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
lemma conj_response {ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℝ) (Z : ℂ) :
    conj ((k : ℂ) * ζ + Z) = (k : ℂ) / ζ + conj Z := by
  rw [map_add, map_mul, Complex.conj_ofReal, conj_eq_inv hζ, div_eq_mul_inv]
theorem two_circle_eq {z a : ℂ} (hz : ‖z‖ = 1) (hza : ‖z - a‖ = 1) :
    conj a * z ^ 2 - a * conj a * z + a = 0 := by
  have h0 := mul_conj_eq_one hz
  have h1 := mul_conj_eq_one hza
  rw [map_sub] at h1
  linear_combination -z * h1 + z * h0 - a * h0
theorem two_circle_eq_zeta {ζ Z z : ℂ} (k : ℝ) (hζ : ‖ζ‖ = 1) (hz : ‖z‖ = 1)
    (hza : ‖z - ((k : ℂ) * ζ + Z)‖ = 1) :
    ((k : ℂ) / ζ + conj Z) * z ^ 2 - ((k : ℂ) * ζ + Z) * ((k : ℂ) / ζ + conj Z) * z +
      ((k : ℂ) * ζ + Z) = 0 := by
  have := two_circle_eq hz hza
  rwa [conj_response hζ] at this
theorem two_circle_eq_poly {ζ Z z : ℂ} (k : ℝ) (hζ : ‖ζ‖ = 1) (hz : ‖z‖ = 1)
    (hza : ‖z - ((k : ℂ) * ζ + Z)‖ = 1) :
    ((k : ℂ) + ζ * conj Z) * z ^ 2 - ((k : ℂ) * ζ + Z) * ((k : ℂ) + ζ * conj Z) * z +
      ζ * ((k : ℂ) * ζ + Z) = 0 := by
  have h := two_circle_eq_zeta k hζ hz hza
  have hζ0 := ne_zero_of_norm_eq_one hζ
  have hinv : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination ζ * h + ((k : ℂ) * z * Z - (k : ℂ) * z ^ 2 + (k : ℂ) ^ 2 * ζ * z) * hinv
theorem response_factor {R : Type*} [CommRing R] {a aS z : R}
    (h : aS * z ^ 2 - a * aS * z + a = 0) : (z - a) * (aS * z - 1) = -z := by
  linear_combination h
theorem response_asymptotics {k : ℝ} (hk : 0 < k) {Z : ℂ} (hZ : Z ≠ 0) {z : ℝ → ℂ}
    (hz : ∀ᶠ T : ℝ in atTop, ((k : ℂ) / T + conj Z) * z T ^ 2 -
      ((k : ℂ) * T + Z) * ((k : ℂ) / T + conj Z) * z T + ((k : ℂ) * T + Z) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ‖z T / T - k‖ < ε ∨ ‖z T - (conj Z)⁻¹‖ < ε := by
  set c := ‖Z‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 hZ
  set M := 4 / c with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [hz, eventually_gt_atTop 0, eventually_gt_atTop (2 * k / c),
    eventually_gt_atTop ((c + M + 4 * M / (ε * c)) / k),
    eventually_gt_atTop (4 * k * M / (ε * c)), eventually_gt_atTop ((4 / c + c) / ε)]
    with T hq hT0 hT1 hT2 hT3 hT4
  set aS : ℂ := (k : ℂ) / T + conj Z with haS
  set a : ℂ := (k : ℂ) * T + Z with ha
  have hfac : (z T - a) * (aS * z T - 1) = -z T := response_factor hq
  have hnorm : ‖z T - a‖ * ‖aS * z T - 1‖ = ‖z T‖ := by rw [← norm_mul, hfac, norm_neg]
  have hkT : ‖(k : ℂ) / T‖ = k / T := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk.le,
      Real.norm_of_nonneg hT0.le]
  have hkT' : ‖(k : ℂ) * T‖ = k * T := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk.le,
      Real.norm_of_nonneg hT0.le]
  have hcZ : ‖conj Z‖ = c := Complex.norm_conj Z
  have hcZ0 : conj Z ≠ 0 := by rwa [map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective]
  by_cases hzM : ‖z T‖ ≤ M
  · right
    have ha1 : k * T - c ≤ ‖a‖ := by
      have : (k : ℂ) * T = a - Z := by rw [ha]; ring
      have h := norm_sub_le a Z
      rw [← this, hkT'] at h
      linarith
    have hza : k * T - c - M ≤ ‖z T - a‖ := by
      have h := norm_sub_le (a - z T) (-z T)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_sub_rev] at h
      linarith
    have hkT2 : c + M + 4 * M / (ε * c) < k * T := by
      have h := hT2
      rw [div_lt_iff₀ hk] at h
      linarith
    have hY : 4 * M / (ε * c) ≤ ‖z T - a‖ := by linarith
    have hY0 : 0 < 4 * M / (ε * c) := by positivity
    have h1 : ‖aS * z T - 1‖ ≤ ε * c / 4 := by
      have hx := norm_nonneg (aS * z T - 1)
      have h2 : ‖aS * z T - 1‖ * (4 * M / (ε * c)) ≤ M := by
        calc _ ≤ ‖aS * z T - 1‖ * ‖z T - a‖ := mul_le_mul_of_nonneg_left hY hx
          _ = ‖z T‖ := by rw [mul_comm, hnorm]
          _ ≤ M := hzM
      have h3 : ‖aS * z T - 1‖ * (4 * M / (ε * c)) = (‖aS * z T - 1‖ / (ε * c / 4)) * M := by
        field_simp
      rw [h3] at h2
      have h4 : ‖aS * z T - 1‖ / (ε * c / 4) ≤ 1 := by
        by_contra hcon
        push_neg at hcon
        nlinarith
      rwa [div_le_one (by positivity)] at h4
    have h2 : ‖(k : ℂ) / T * z T‖ < ε * c / 4 := by
      rw [norm_mul, hkT]
      have : k / T * ‖z T‖ ≤ k / T * M := mul_le_mul_of_nonneg_left hzM (by positivity)
      have h5 : k / T * M < ε * c / 4 := by
        rw [div_lt_iff₀ (by positivity)] at hT3
        rw [div_mul_eq_mul_div, div_lt_iff₀ hT0]
        linarith
      linarith
    have h3 : conj Z * z T - 1 = (aS * z T - 1) - (k : ℂ) / T * z T := by rw [haS]; ring
    have h4 : ‖conj Z * z T - 1‖ < ε * c / 2 := by
      rw [h3]
      have := norm_sub_le (aS * z T - 1) ((k : ℂ) / T * z T)
      linarith
    have h5 : z T - (conj Z)⁻¹ = (conj Z * z T - 1) / conj Z := by field_simp
    rw [h5, norm_div, hcZ, div_lt_iff₀ hc0]
    nlinarith
  · left
    push_neg at hzM
    have hz0 : 0 < ‖z T‖ := hM0.trans hzM
    have hkc : k / T < c / 2 := by
      rw [div_lt_iff₀ hc0] at hT1
      rw [div_lt_iff₀ hT0]
      linarith
    have haS1 : c / 2 ≤ ‖aS‖ := by
      have : conj Z = aS - (k : ℂ) / T := by rw [haS]; ring
      have h := norm_sub_le aS ((k : ℂ) / T)
      rw [← this, hcZ, hkT] at h
      linarith
    have h1 : c / 4 * ‖z T‖ ≤ ‖aS * z T - 1‖ := by
      have h := norm_sub_le (aS * z T - 1) (-1)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one, norm_mul] at h
      have h6 : c / 2 * ‖z T‖ ≤ ‖aS‖ * ‖z T‖ := mul_le_mul_of_nonneg_right haS1 hz0.le
      have h7 : 1 ≤ c / 4 * ‖z T‖ := by
        rw [hM, div_lt_iff₀ hc0] at hzM
        linarith
      linarith
    have hza : ‖z T - a‖ ≤ 4 / c := by
      have h2 : ‖z T - a‖ * (c / 4 * ‖z T‖) ≤ ‖z T‖ := by
        calc _ ≤ ‖z T - a‖ * ‖aS * z T - 1‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = ‖z T‖ := hnorm
      have h3 : ‖z T - a‖ * (c / 4) ≤ 1 := by
        have : ‖z T - a‖ * (c / 4) * ‖z T‖ ≤ 1 * ‖z T‖ := by linarith
        exact le_of_mul_le_mul_right this hz0
      rw [le_div_iff₀ hc0]
      linarith
    have h5 : z T / T - k = (z T - a + Z) / T := by
      have : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
      rw [ha]; field_simp; ring
    rw [h5, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_lt_iff₀ hT0]
    have h6 := norm_add_le (z T - a) Z
    rw [div_lt_iff₀ hε] at hT4
    linarith
theorem response_zero_Z {k T : ℝ} (hk : k ≠ 0) (hT : T ≠ 0) (z : ℂ) :
    ((k : ℂ) / T) * z ^ 2 - ((k : ℂ) * T) * ((k : ℂ) / T) * z + (k : ℂ) * T = 0 ↔
      (z / T) ^ 2 - k * (z / T) + 1 = 0 := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have key : ((k : ℂ) / T) * z ^ 2 - ((k : ℂ) * T) * ((k : ℂ) / T) * z + (k : ℂ) * T =
      ((k : ℂ) * T) * ((z / T) ^ 2 - k * (z / T) + 1) := by
    field_simp
  rw [key, mul_eq_zero, or_iff_right (mul_ne_zero hk' hT')]
theorem re_eq_of_root {k : ℝ} (hk : k ^ 2 ≤ 4) {d : ℂ} (hd : d ^ 2 - k * d + 1 = 0) :
    d.re = k / 2 := by
  have hre := congrArg Complex.re hd
  have him := congrArg Complex.im hd
  simp [pow_two] at hre him
  have him' : d.im * (2 * d.re - k) = 0 := by linarith
  rcases mul_eq_zero.1 him' with h | h
  · rw [h] at hre
    nlinarith [sq_nonneg (2 * d.re - k)]
  · linarith
theorem response_leading_re_nonneg {k : ℝ} (hk : k = 1 ∨ k = 2) {Z : ℂ} {z : ℝ → ℂ}
    (hz : ∀ᶠ T : ℝ in atTop, ((k : ℂ) / T + conj Z) * z T ^ 2 -
      ((k : ℂ) * T + Z) * ((k : ℂ) / T + conj Z) * z T + ((k : ℂ) * T + Z) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∃ ξ : ℂ, (ξ = 0 ∨ ξ = k ∨ ξ ^ 2 - k * ξ + 1 = 0) ∧ 0 ≤ ξ.re ∧
      ‖z T / T - ξ‖ < ε := by
  have hk0 : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  have hk4 : k ^ 2 ≤ 4 := by rcases hk with rfl | rfl <;> norm_num
  by_cases hZ : Z = 0
  · subst hZ
    filter_upwards [hz, eventually_gt_atTop 0] with T hq hT
    refine ⟨z T / T, Or.inr (Or.inr ?_), ?_, by simpa using hε⟩
    · refine (response_zero_Z hk0.ne' hT.ne' (z T)).1 ?_
      simpa using hq
    · have hd : (z T / T) ^ 2 - k * (z T / T) + 1 = 0 :=
        (response_zero_Z hk0.ne' hT.ne' (z T)).1 (by simpa using hq)
      rw [re_eq_of_root hk4 hd]; positivity
  · have hc0 : 0 < ‖Z‖ := norm_pos_iff.2 hZ
    filter_upwards [response_asymptotics hk0 hZ hz (ε := min ε ‖Z‖⁻¹) (by positivity),
      eventually_gt_atTop (2 / (ε * ‖Z‖))] with T h hT
    have hT0 : 0 < T := lt_of_le_of_lt (by positivity) hT
    rcases h with h | h
    · exact ⟨k, Or.inr (Or.inl rfl), by simp [hk0.le], lt_of_lt_of_le h (min_le_left _ _)⟩
    · refine ⟨0, Or.inl rfl, le_rfl, ?_⟩
      have hb : ‖z T‖ < 2 * ‖Z‖⁻¹ := by
        have h1 := norm_le_insert' (z T) (conj Z)⁻¹
        have h2 : ‖(conj Z)⁻¹‖ = ‖Z‖⁻¹ := by rw [norm_inv, Complex.norm_conj]
        have h3 : min ε ‖Z‖⁻¹ ≤ ‖Z‖⁻¹ := min_le_right _ _
        rw [h2] at h1
        linarith
      rw [sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_lt_iff₀ hT0]
      rw [div_lt_iff₀ (by positivity)] at hT
      have : 2 * ‖Z‖⁻¹ * ‖Z‖ = 2 := by field_simp
      nlinarith
theorem hh_identity_ring {R : Type*} [CommRing R] {a a' b b' u u' : R}
    (h0 : u * u' = 1) (h1 : u * a' + u' * a + a * a' = 0) (h2 : u * b' + u' * b - b * b' = 0) :
    a * a' * (b * b') * ((a + b) * (a' + b')) + (a * b' - a' * b) ^ 2 = 0 := by
  linear_combination (-(a' * b - a * b') ^ 2) * h0 +
    (a' * b' * (a + b) * b - u * (a' * b - a * b') * b') * h1 +
    (-(a' * b' * (a + b) * a) + u * (a' * b - a * b') * a') * h2
theorem hh_identity {w a b : ℂ} (hw : ‖w‖ = 1) (ha : ‖w + a‖ = 1) (hb : ‖w - b‖ = 1) :
    a * conj a * (b * conj b) * ((a + b) * (conj a + conj b)) + (a * conj b - conj a * b) ^ 2 =
      0 := by
  have h0 := mul_conj_eq_one hw
  have h1 := mul_conj_eq_one ha
  have h2 := mul_conj_eq_one hb
  rw [map_add] at h1
  rw [map_sub] at h2
  exact hh_identity_ring h0 (by linear_combination h1 - h0) (by linear_combination h0 - h2)
noncomputable def capPoly (k : ℝ) (v Z : ℂ) : ℂ[X] :=
  (C (k : ℂ) * X + C (conj v) * X ^ 2 + C Z) * (C (k : ℂ) * X + C v + C (conj Z) * X ^ 2) - X ^ 2
theorem capPoly_eval {ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℝ) (v Z : ℂ) :
    (capPoly k v Z).eval ζ = ζ ^ 2 * (((‖(k : ℂ) * ζ + ζ ^ 2 * conj v + Z‖ ^ 2 - 1 : ℝ)) : ℂ) := by
  have hζ0 := ne_zero_of_norm_eq_one hζ
  push_cast
  rw [← Complex.ofReal_pow, norm_sq_eq_mul_conj]
  simp only [capPoly, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_pow, map_add, map_mul,
    map_pow, Complex.conj_ofReal, Complex.conj_conj, conj_eq_inv hζ]
  field_simp
theorem capPoly_coeff_two (k : ℝ) (v Z : ℂ) :
    (capPoly k v Z).coeff 2 = (k : ℂ) ^ 2 + v * conj v + Z * conj Z - 1 := by
  have : capPoly k v Z = C (conj v * conj Z) * X ^ 4 + C ((k : ℂ) * conj Z + (k : ℂ) * conj v) * X ^ 3 +
      C ((k : ℂ) ^ 2 + v * conj v + Z * conj Z - 1) * X ^ 2 + C ((k : ℂ) * v + (k : ℂ) * Z) * X +
      C (Z * v) := by
    simp only [capPoly, map_add, map_mul, map_sub, map_pow, map_one]
    ring
  rw [this]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
end QuadraticResponse
end Erdos99
end
end QuadraticResponseAlgebra
section Overview
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
namespace Erdos99
lemma locking_count :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      2 * n ≤ (unitEdges X).card + (diamPairs X).card + 2 := by
  refine Filter.Eventually.of_forall fun n _ X hX => ?_
  have h := hX.2.1.rowCount
  rwa [hX.1.1] at h
lemma hullVertices_card_le {n : ℕ} {X : Finset Plane} (hX : IsOptimal n X) (hn : 2 ≤ n) :
    ((hullVertices X).card : ℝ) ≤ π * diam X :=
  hullVertices_card_le_pi_mul_diam hX.1.2 (by rw [hX.1.1]; exact hn)
lemma cDensity_mul_le {n : ℕ} {X : Finset Plane} (hX : IsOptimal n X) (hn : 1 ≤ n) :
    cDensity * diam X ^ 2 ≤ n + deficitK * diam X := by
  have h := minDiam_sq_le n hn
  rw [← hX.diam_eq] at h
  have h3 : (0:ℝ) < √3 := by positivity
  unfold cDensity
  unfold aStar at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ Real.pi_pos] at h
  nlinarith
lemma rhombi_card_ge :
    ∃ C : ℝ, ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ¬ HasUnitTriangle X →
        (unitEdges X).card + 2 ≤ 2 * n ∧ (n : ℝ) - C * diam X ≤ (rhombi X).card := by
  refine ⟨6 * π, ?_⟩
  filter_upwards [locking_count, tendsto_minDiam.eventually_ge_atTop 1, eventually_ge_atTop 2]
    with n hlock hD hn hfm X hX htri
  have hcard : X.card = n := hX.1.1
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨c1, c2⟩ := unitEdges_rhombi_counts hX.1.2 htri hne
  rw [hcard] at c1 c2
  refine ⟨c1, ?_⟩
  rw [← hX.diam_eq] at hD
  have hl := hlock hfm X hX
  have ht := diamPairs_card_le_hullVertices X
  have hb := hullVertices_card_le hX hn
  have hm : 2 * n ≤ (unitEdges X).card + (hullVertices X).card + 2 := by omega
  have hm' : (2 * n : ℝ) ≤ (unitEdges X).card + (hullVertices X).card + 2 := by
    exact_mod_cast hm
  have c2' : (3 * (unitEdges X).card + 5 : ℝ) ≤ 5 * n + (rhombi X).card := by exact_mod_cast c2
  have hπD : 3 ≤ π * diam X := by
    have h1 := mul_le_mul_of_nonneg_left hD Real.pi_pos.le
    linarith [Real.pi_gt_three]
  linarith
lemma rhombi_card_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ¬ HasUnitTriangle X → (cDensity - ε) * diam X ^ 2 ≤ (rhombi X).card := by
  obtain ⟨C, hC⟩ := rhombi_card_ge
  filter_upwards [hC, tendsto_minDiam.eventually_ge_atTop ((|C| + deficitK) / ε + 1),
    eventually_ge_atTop 2] with n h1 h2 hn hfm X hX htri
  have hq := (h1 hfm X hX htri).2
  have hc := cDensity_mul_le hX (by omega)
  rw [← hX.diam_eq] at h2
  have hD : 0 < diam X := hX.diam_pos hn
  have h4 : |C| + deficitK ≤ ε * diam X := by
    have := (div_le_iff₀ hε).1 (by linarith : (|C| + deficitK) / ε ≤ diam X); linarith
  have h5 : (C + deficitK) * diam X ≤ ε * diam X ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h4) hD.le,
      mul_nonneg (sub_nonneg.2 (le_abs_self C)) hD.le]
  linarith
lemma tracks_cross_at_most_once :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
      ∀ T ∈ tracks X, ∀ T' ∈ tracks X, T ≠ T' →
        ((rhombi X).filter (fun R => Crosses T R ∧ Crosses T' R)).card ≤ 1 :=
  Eventually.of_forall fun _ _ _ hX htri _ hT _ hT' hne =>
    tracks_cross_at_most_once_of_separated hX.1.2 htri hT hT' hne
lemma tracks_card_le :
    ∃ C : ℝ, ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ¬ HasUnitTriangle X → ((tracks X).card : ℝ) ≤ C * diam X := by
  obtain ⟨C, hC⟩ := rhombi_card_ge
  refine ⟨2 * C, ?_⟩
  filter_upwards [hC] with n h hfm X hX htri
  obtain ⟨hm, hq⟩ := h hfm X hX htri
  have hs := card_tracks_add_two_mul_card_rhombi_le hX.1.2 htri
  have hm' : ((unitEdges X).card : ℝ) + 2 ≤ 2 * n := by exact_mod_cast hm
  have hs' : ((tracks X).card : ℝ) + 2 * (rhombi X).card ≤ (unitEdges X).card := by
    exact_mod_cast hs
  linarith
lemma exists_sparse_track_shell :
    ∃ Cs : ℝ, ∀ δ : ℝ, 0 < δ → ∀ J : ℕ, Cs < J * δ → ∀ a : ℕ → ℝ, Antitone a →
      ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
        ∃ i < J, ((longTracks X (a (i + 1) * diam X) \ longTracks X (a i * diam X)).card : ℝ) ≤
          δ * diam X := by
  obtain ⟨C, hC⟩ := tracks_card_le
  refine ⟨C, fun δ _ J hJ a ha => ?_⟩
  filter_upwards [hC, eventually_ge_atTop 2] with n h hn hfm X hX htri
  obtain ⟨i, hi, hle⟩ := exists_sparse_shell (tracks X) (fun T => (trackLength X T : ℝ)) ha
    (hX.diam_pos hn) (h hfm X hX htri) hJ
  refine ⟨i, hi, le_trans ?_ hle⟩
  have hsub : longTracks X (a (i + 1) * diam X) \ longTracks X (a i * diam X) ⊆
      (tracks X).filter (fun T => a (i + 1) * diam X ≤ (trackLength X T : ℝ) ∧
        (trackLength X T : ℝ) < a i * diam X) := by
    intro T hT
    simp only [longTracks, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hT ⊢
    exact ⟨hT.1.1, hT.1.2, hT.2 hT.1.1⟩
  exact_mod_cast Finset.card_le_card hsub
lemma mantel {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by
  have h1 : G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 := by
    simpa only [SimpleGraph.turanNumber_two] using hG.card_edgeFinset_le (r := 2)
  have h2 : 4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by omega
  have h3 : (4 * G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast h2
  linarith
lemma rhombi_inside_card_le :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
      ∀ S ⊆ tracks X,
        (((rhombi X).filter (fun R => ∀ T ∈ tracks X, Crosses T R → T ∈ S)).card : ℝ) ≤
          (S.card : ℝ) ^ 2 / 4 := by
  filter_upwards [tracks_cross_at_most_once] with n hcross hfm X hX htri S hS
  let G : SimpleGraph {T // T ∈ S} :=
    (crossingGraph X).comap (Function.Embedding.subtype (· ∈ S))
  have hG : G.CliqueFree 3 := SimpleGraph.CliqueFree.comap
    (SimpleGraph.Embedding.comap _ _).isContained
    (crossingGraph_cliqueFree_of_separated hX.1.2 htri)
  have hM := mantel G hG
  rw [Fintype.card_coe] at hM
  refine le_trans ?_ hM
  norm_cast
  refine Finset.card_le_card_of_forall_subsingleton
    (fun R (p : Sym2 {T // T ∈ S}) => ∀ T ∈ p, Crosses T.1 R) ?_ ?_
  · intro R hR
    obtain ⟨hR, hin⟩ := Finset.mem_filter.1 hR
    obtain ⟨T, hT, T', hT', hne, hiff⟩ := rhombus_two_tracks_of_separated hX.1.2 htri hR
    have c1 := (hiff T hT).2 (Or.inl rfl)
    have c2 := (hiff T' hT').2 (Or.inr rfl)
    refine ⟨s(⟨T, hin T hT c1⟩, ⟨T', hin T' hT' c2⟩), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hne, hT, hT', R, hR, c1, c2⟩
    · intro U hU
      rcases Sym2.mem_iff.1 hU with rfl | rfl
      · exact c1
      · exact c2
  · intro p hp R1 hR1 R2 hR2
    induction p using Sym2.ind with
    | h A B =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hp
      obtain ⟨hne, hA, hB, -⟩ := hp
      have hsub := hcross hfm X hX htri A.1 hA B.1 hB hne
      have m1 : R1 ∈ (rhombi X).filter (fun R => Crosses A.1 R ∧ Crosses B.1 R) :=
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hR1.1).1, hR1.2 A (Sym2.mem_mk_left _ _),
          hR1.2 B (Sym2.mem_mk_right _ _)⟩
      have m2 : R2 ∈ (rhombi X).filter (fun R => Crosses A.1 R ∧ Crosses B.1 R) :=
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hR2.1).1, hR2.2 A (Sym2.mem_mk_left _ _),
          hR2.2 B (Sym2.mem_mk_right _ _)⟩
      exact Finset.card_le_one.1 hsub _ m1 _ m2
structure CountingWitness (X : Finset Plane) (ε : ℝ) where
  f : ℕ
  β : ℕ
  c₂ : ℕ
  C₁ : ℕ
  A : ℕ
  long : Finset (Finset (Sym2 Plane))
  sel : Finset (Finset (Sym2 Plane))
  long_subset : long ⊆ tracks X
  sel_subset : sel ⊆ long
  abs_R_sub : |(long.card : ℝ) - ((f : ℝ) - β)| ≤ ε * diam X
  f_add_c₂_le : (f : ℝ) + c₂ ≤ π * diam X + ε * diam X
  two_fifths : 2 / 5 * (f : ℝ) + A - ε * diam X ≤ β + 2 / 5 * (sel.card : ℝ) + 2 / 5 * c₂ + 1 / 5 * C₁
  C₁_le_c₂ : C₁ ≤ c₂
  short_loss : (((rhombi X).filter
      (fun R => ∃ T ∈ tracks X, T ∉ long ∧ Crosses T R)).card : ℝ) ≤ ε * diam X ^ 2
  annular_linear : (((rhombi X).filter (fun R => ∃ T ∈ sel, Crosses T R)).card : ℝ) ≤
      diam X * sel.card / 2 + ε * diam X ^ 2
  annular_quadratic : (((rhombi X).filter (fun R => ∃ T ∈ sel, Crosses T R)).card : ℝ) ≤
      cDensity / 4 * diam X ^ 2 + ε * diam X ^ 2
lemma rhombi_short_card_le (X : Finset Plane) {L : ℝ} (hL : 0 ≤ L) :
    (((rhombi X).filter (fun R => ∃ T ∈ tracks X, T ∉ longTracks X L ∧ Crosses T R)).card : ℝ) ≤
      (tracks X).card * L := by
  set Sh := (tracks X).filter (fun T => T ∉ longTracks X L)
  have hsub : (rhombi X).filter (fun R => ∃ T ∈ tracks X, T ∉ longTracks X L ∧ Crosses T R) ⊆
      Sh.biUnion (fun T => (rhombi X).filter (Crosses T)) := by
    intro R hR
    obtain ⟨hR, T, hT, hl, hc⟩ := Finset.mem_filter.1 hR
    exact Finset.mem_biUnion.2 ⟨T, Finset.mem_filter.2 ⟨hT, hl⟩, Finset.mem_filter.2 ⟨hR, hc⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ T ∈ Sh, (((rhombi X).filter (Crosses T)).card : ℝ) ≤ L := by
    intro T hT
    obtain ⟨hT, hl⟩ := Finset.mem_filter.1 hT
    have : ¬ L ≤ (trackLength X T : ℝ) := fun h => hl (Finset.mem_filter.2 ⟨hT, h⟩)
    unfold trackLength at this
    linarith
  calc _ ≤ ((∑ T ∈ Sh, ((rhombi X).filter (Crosses T)).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∑ T ∈ Sh, (((rhombi X).filter (Crosses T)).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ T ∈ Sh, L := Finset.sum_le_sum h2
    _ = Sh.card * L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (tracks X).card * L := by
        gcongr
        exact Finset.filter_subset _ _
lemma exists_countingWitness_of_centre (C : ℝ → Finset Plane → Plane → Prop)
    (hC : ∀ η ρ : ℝ, 0 < η → 0 < ρ → ∀ᶠ n in atTop, ∀ X, IsOptimal n X →
      ∃ O : Plane, (∀ x ∈ X, dist x O ≤ diam X / 2 + η * diam X) ∧ C ρ X O)
    (htc : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
        ∀ O : Plane, (∀ x ∈ X, dist x O ≤ diam X / 2 + η * diam X) → C ρ X O →
        ∃ L : ℝ, 0 ≤ L ∧ L ≤ ε * diam X ∧ ∃ sel ⊆ longTracks X L,
          (∀ T ∈ sel, IsSelectedTrack O (diam X) η T) ∧
          ((longTracks X L).card : ℝ) - sel.card ≤ 3 / 5 * (π * diam X - sel.card) + ε * diam X)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X → ¬ HasUnitTriangle X →
      Nonempty (CountingWitness X ε) := by
  obtain ⟨Ct, hCt⟩ := tracks_card_le
  set C' := max Ct 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := by linarith
  set η := min (1 / 8) (ε / (40 * C')) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hηε : η * (40 * C') ≤ ε := by
    have := min_le_right (1 / 8) (ε / (40 * C'))
    rw [← hηdef] at this
    rwa [le_div_iff₀ (by positivity)] at this
  set ε' := min (ε / 2) (ε / C') with hε'def
  have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε'2 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'C : ε' * C' ≤ ε := by
    have := min_le_right (ε / 2) (ε / C')
    rw [← hε'def] at this
    rwa [le_div_iff₀ hC'0] at this
  obtain ⟨ρ, hρ, htcρ⟩ := htc ε' η hε' hη
  filter_upwards [hCt, hC η ρ hη hρ, htcρ,
    tendsto_minDiam.eventually_ge_atTop (3 / η + 2 / ε), eventually_ge_atTop 2]
    with n hCn hround hcount hDbig hn hfm X hX htri
  rw [← hX.diam_eq] at hDbig
  set D := diam X with hDdef
  have hD : 0 < D := hX.diam_pos hn
  have hs : ((tracks X).card : ℝ) ≤ C' * D :=
    (hCn hfm X hX htri).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le)
  have hDη : 3 ≤ η * D := by
    have : 3 / η ≤ D := by linarith [div_pos (by norm_num : (0:ℝ) < 2) hε]
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hDε : 2 ≤ ε * D := by
    have : 2 / ε ≤ D := by linarith [div_pos (by norm_num : (0:ℝ) < 3) hη]
    rwa [div_le_iff₀ hε, mul_comm] at this
  obtain ⟨O, hO, hCO⟩ := hround X hX
  obtain ⟨L, hL0, hLε, sel, hsel, hselT, hK⟩ := hcount hfm X hX htri O hO hCO
  rw [← hDdef] at hO hLε hK hselT
  have hlongT : longTracks X L ⊆ tracks X := Finset.filter_subset _ _
  have h40 : 40 * η ≤ ε := by
    have : 40 * η * 1 ≤ 40 * η * C' := mul_le_mul_of_nonneg_left hC'1 (by positivity)
    linarith
  obtain ⟨hQ1, hQ2⟩ := selected_rhombi_bounds hX.1.2 htri hD hη.le hη8 hDη
    (by intro x hx; have := hO x hx; linarith) (hsel.trans hlongT) hselT
  set R := (longTracks X L).card
  set P := sel.card
  have hPR : (P : ℝ) ≤ R := by exact_mod_cast Finset.card_le_card hsel
  have hPs : (P : ℝ) ≤ C' * D :=
    le_trans (by exact_mod_cast Finset.card_le_card (hsel.trans hlongT)) hs
  set f := max R ⌊π * D⌋₊ with hfdef
  have hRf : R ≤ f := le_max_left _ _
  have hfl : (⌊π * D⌋₊ : ℝ) ≤ f := by exact_mod_cast le_max_right R ⌊π * D⌋₊
  have hfloor := Nat.lt_floor_add_one (π * D)
  have hfloor' := Nat.floor_le (by positivity : 0 ≤ π * D)
  have hε'D : ε' * D ≤ ε / 2 * D := mul_le_mul_of_nonneg_right hε'2 hD.le
  have hεD0 : 0 ≤ ε * D := by positivity
  have hRle : (R : ℝ) ≤ π * D + ε * D := by linarith
  have hfle : (f : ℝ) ≤ π * D + ε * D := by
    rcases max_choice R ⌊π * D⌋₊ with h | h
    · rw [hfdef, h]; exact hRle
    · rw [hfdef, h]; linarith
  have hcast : ((f - R : ℕ) : ℝ) = f - R := Nat.cast_sub hRf
  refine ⟨⟨f, f - R, 0, 0, 0, longTracks X L, sel, hlongT, hsel, ?_, ?_, ?_, le_refl 0, ?_, ?_,
    ?_⟩⟩
  · rw [hcast, sub_sub_cancel, sub_self, abs_zero]; positivity
  · simpa using hfle
  · rw [hcast]; push_cast; linarith
  · have h := rhombi_short_card_le X hL0
    have h2 : ((tracks X).card : ℝ) * L ≤ C' * D * (ε' * D) :=
      mul_le_mul hs hLε hL0 (by positivity)
    have h3 : C' * D * (ε' * D) ≤ ε * D ^ 2 := by
      have := mul_le_mul_of_nonneg_right hε'C (by positivity : 0 ≤ D ^ 2)
      calc C' * D * (ε' * D) = ε' * C' * D ^ 2 := by ring
        _ ≤ ε * D ^ 2 := this
    linarith
  · have h1 : 20 * η * D * P ≤ ε * D ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left hPs (by positivity : 0 ≤ 20 * η * D)
      have h4 : 20 * η * C' ≤ ε := by nlinarith
      have h6 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ D ^ 2)
      calc 20 * η * D * P ≤ 20 * η * D * (C' * D) := h5
        _ = 20 * η * C' * D ^ 2 := by ring
        _ ≤ ε * D ^ 2 := h6
    calc _ ≤ (1 / 2 + 20 * η) * D * P := hQ1
      _ = D * P / 2 + 20 * η * D * P := by ring
      _ ≤ D * P / 2 + ε * D ^ 2 := by linarith
  · have := mul_le_mul_of_nonneg_right h40 (by positivity : 0 ≤ D ^ 2)
    calc _ ≤ (cDensity / 4 + 40 * η) * D ^ 2 := hQ2
      _ = cDensity / 4 * D ^ 2 + 40 * η * D ^ 2 := by ring
      _ ≤ cDensity / 4 * D ^ 2 + ε * D ^ 2 := by linarith
def finalA : ℝ := π - 5 / 3 * Real.sqrt (3 * cDensity)
lemma sqrt3_bounds : 1.732 < √3 ∧ √3 < 1.7321 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma cDensity_bounds : 0.9068 < cDensity ∧ cDensity < 0.907 := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold cDensity
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
lemma eq14 {D ε R P f β c₂ C₁ A : ℝ}
    (hR : R ≤ f - β + ε * D) (hfc : f + c₂ ≤ π * D + ε * D)
    (h25 : 2 / 5 * f + A - ε * D ≤ β + 2 / 5 * P + 2 / 5 * c₂ + 1 / 5 * C₁)
    (hC : C₁ ≤ c₂) (hA : 0 ≤ A) :
    R - P ≤ 3 / 5 * (π * D - P) + 13 / 5 * ε * D := by
  linarith
lemma final_contradiction : ∃ ε > 0, ∀ D q R P QP f β c₂ C₁ A : ℝ, 0 < D →
    (cDensity - ε) * D ^ 2 ≤ q →
    R ≤ f - β + ε * D →
    f + c₂ ≤ π * D + ε * D →
    2 / 5 * f + A - ε * D ≤ β + 2 / 5 * P + 2 / 5 * c₂ + 1 / 5 * C₁ →
    C₁ ≤ c₂ → 0 ≤ A → 0 ≤ P → P ≤ R →
    QP ≤ D * P / 2 + ε * D ^ 2 →
    QP ≤ cDensity / 4 * D ^ 2 + ε * D ^ 2 →
    q - QP - ε * D ^ 2 ≤ (R - P) ^ 2 / 4 → False := by
  refine ⟨1 / 1000, by norm_num, ?_⟩
  intro D q R P QP f β c₂ C₁ A hD hq hR hfc h25 hC hA hP0 hPR hQ1 hQ2 hM
  have h14 := eq14 hR hfc h25 hC hA
  set Y := 3 / 5 * (π * D - P) + 13 / 5 * (1 / 1000) * D with hY
  have hY0 : 0 ≤ R - P := by linarith
  have hsq : (R - P) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hY0 h14 2
  obtain ⟨c1, c2⟩ := cDensity_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hD2 : 0 < D ^ 2 := by positivity
  have f1 : π ^ 2 * D ^ 2 ≤ 9.8697 * D ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hD2.le; nlinarith
  have f6 : 3.1415 * D ^ 2 ≤ π * D ^ 2 := mul_le_mul_of_nonneg_right p1.le hD2.le
  have f5 : 0.9068 * D ^ 2 ≤ cDensity * D ^ 2 := mul_le_mul_of_nonneg_right c1.le hD2.le
  by_cases hs : P ≤ 9 / 20 * D
  ·
    have f2 : π * D ^ 2 ≤ 3.1416 * D ^ 2 := mul_le_mul_of_nonneg_right p2.le hD2.le
    have f3 : 0 ≤ P * D := mul_nonneg hP0 hD.le
    have f3' : 3 * (P * D) ≤ π * (P * D) := mul_le_mul_of_nonneg_right (by linarith) f3
    have f4 : 0 ≤ P * (9 / 20 * D - P) := mul_nonneg hP0 (by linarith)
    nlinarith
  ·
    push_neg at hs
    have hY1 : Y ≤ 3 / 5 * (π - 9 / 20) * D + 13 / 5 * (1 / 1000) * D := by
      rw [hY]; nlinarith
    have hYY : Y ^ 2 ≤ (3 / 5 * (π - 9 / 20) * D + 13 / 5 * (1 / 1000) * D) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hY1 2
    have e : (3 / 5 * (π - 9 / 20) * D + 13 / 5 * (1 / 1000) * D) ^ 2 =
        9 / 25 * (π ^ 2 * D ^ 2) + (2 * (3 / 5) * (13 / 5 / 1000 - 27 / 100)) * (π * D ^ 2) +
          (13 / 5 / 1000 - 27 / 100) ^ 2 * D ^ 2 := by ring
    rw [e] at hYY
    linarith
end Erdos99
end
end Overview
section InnerRound
open scoped BigOperators Real
open Filter MeasureTheory Set
noncomputable section
open Classical
namespace Erdos99
lemma frame_coords {O ν y : Plane} {p q : ℝ} (hν : ‖ν‖ = 1) (hy : y = O + p • ν + q • rot ν) :
    inner ℝ (y - O) ν = p ∧ ‖y - O‖ ^ 2 = p ^ 2 + q ^ 2 := by
  have h := norm_sq_coord ν
  rw [hν] at h
  subst hy
  rw [inner_coord, norm_sq_coord]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot]
  simp
  constructor
  · linear_combination (-p) * h
  · linear_combination (-(p ^ 2 + q ^ 2)) * h
lemma inner_le_of_dist_le {O ν x y : Plane} (hν : ‖ν‖ = 1) (hxy : dist y x ≤ 1) :
    inner ℝ (y - O) ν ≤ inner ℝ (x - O) ν + 1 := by
  have : inner ℝ (y - O) ν = inner ℝ (x - O) ν + inner ℝ (y - x) ν := by
    rw [← inner_add_left]; congr 1; abel
  rw [this]
  have := real_inner_le_norm (y - x) ν
  rw [hν, mul_one, ← dist_eq_norm] at this
  linarith
end Erdos99
end
end InnerRound
section ConvexFaces
open scoped BigOperators Real
open EstablishedExternalResults Set Filter
noncomputable section
open Classical
namespace Erdos99
lemma mem_ccwHullSides {X : Finset Plane} {p : Plane × Plane} :
    p ∈ ccwHullSides X ↔ IsCcwHullSide X p.1 p.2 := by
  unfold ccwHullSides
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨mem_of_mem_hullVertices h.1, mem_of_mem_hullVertices h.2.1⟩, h⟩⟩
lemma convexHull_hullVertices (X : Finset Plane) :
    convexHull ℝ ((hullVertices X : Finset Plane) : Set Plane) = convexHull ℝ (X : Set Plane) := by
  have e : ((hullVertices X : Finset Plane) : Set Plane) =
      extremePoints ℝ (convexHull ℝ (X : Set Plane)) := by
    ext x
    simp only [hullVertices, Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨extremePoints_convexHull_subset h, h⟩⟩
  rw [e]
  have hc := (X.finite_toSet).isCompact_convexHull ℝ
  have h := closure_convexHull_extremePoints hc (convex_convexHull ℝ _)
  refine le_antisymm (convexHull_min (extremePoints_subset) (convex_convexHull ℝ _)) ?_
  calc convexHull ℝ (X : Set Plane) = _ := h.symm
    _ ⊆ _ := closure_minimal subset_rfl ?_
  exact ((X.finite_toSet.subset extremePoints_convexHull_subset)).isClosed_convexHull ℝ
lemma det2_nonneg_of_hullVertices {X : Finset Plane} {d v : Plane}
    (h : ∀ x ∈ hullVertices X, 0 ≤ det2 d (x - v)) : ∀ y ∈ X, 0 ≤ det2 d (y - v) := by
  intro y hy
  have hyc : y ∈ convexHull ℝ ((hullVertices X : Finset Plane) : Set Plane) := by
    rw [convexHull_hullVertices]; exact subset_convexHull ℝ _ hy
  have hconv : Convex ℝ {z : Plane | 0 ≤ det2 d (z - v)} := by
    have : {z : Plane | 0 ≤ det2 d (z - v)} = {z : Plane | det2 d v ≤ det2 d z} := by
      ext z; simp only [Set.mem_setOf_eq, det2_sub_right]; constructor <;> intro <;> linarith
    rw [this]
    refine convex_halfSpace_ge ?_ _
    refine ⟨fun a b => ?_, fun c a => ?_⟩ <;> simp [det2] <;> ring
  exact convexHull_min (fun x hx => h x hx) hconv hyc
lemma card_ccwHullSides {X : Finset Plane} (hb : 3 ≤ (hullVertices X).card) :
    (ccwHullSides X).card = (hullVertices X).card := by
  refine Finset.card_bij (fun p _ => p.1) (fun p hp => (mem_ccwHullSides.1 hp).1) ?_ ?_
  · intro p hp q hq h
    have hq' := mem_ccwHullSides.1 hq
    rw [← h] at hq'
    exact Prod.ext h ((mem_ccwHullSides.1 hp).succ_unique hq')
  · intro v hv
    have h2 := two_le_card_hullPairs_fst hv hb
    by_contra hno
    push_neg at hno
    have hright : ∀ p ∈ (hullPairs X).filter (fun p => p.1 = v),
        IsCcwHullSide X p.2 v := by
      intro p hp
      obtain ⟨hp1, rfl⟩ := Finset.mem_filter.1 hp
      obtain ⟨hoff, hside⟩ := Finset.mem_filter.1 hp1
      obtain ⟨h1, h2', hne⟩ := Finset.mem_offDiag.1 hoff
      rcases hside with hl | hr
      · exfalso
        refine hno p ?_ rfl
        exact mem_ccwHullSides.2 ⟨h1, h2', hne, det2_nonneg_of_hullVertices hl⟩
      · refine ⟨h2', h1, Ne.symm hne, det2_nonneg_of_hullVertices fun x hx => ?_⟩
        have := hr x hx
        have e : det2 (p.1 - p.2) (x - p.2) = -det2 (p.2 - p.1) (x - p.1) := by
          unfold det2; simp; ring
        linarith
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < ((hullPairs X).filter
      (fun p => p.1 = v)).card)
    have e1 := (Finset.mem_filter.1 hp).2
    have e2 := (Finset.mem_filter.1 hq).2
    have := (hright p hp).pred_unique (hright q hq)
    exact hpq (Prod.ext (e1.trans e2.symm) this)
lemma three_le_card_hullVertices {X : Finset Plane} (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    3 ≤ (hullVertices X).card := by
  by_contra hlt
  push_neg at hlt
  apply hcol
  have hsub : (X : Set Plane) ⊆ convexHull ℝ ((hullVertices X : Finset Plane) : Set Plane) := by
    rw [convexHull_hullVertices]; exact subset_convexHull ℝ _
  have hc : Collinear ℝ ((hullVertices X : Finset Plane) : Set Plane) := by
    interval_cases h : (hullVertices X).card
    · rw [Finset.card_eq_zero] at h; simp [h, collinear_empty]
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h; simp [ha, collinear_singleton]
    · obtain ⟨a, b, -, ha⟩ := Finset.card_eq_two.1 h; simp [ha, collinear_pair]
  have hA : Collinear ℝ (affineSpan ℝ ((hullVertices X : Finset Plane) : Set Plane) :
      Set Plane) := by
    show Module.rank ℝ (affineSpan ℝ _).direction ≤ 1
    rw [direction_affineSpan]; exact hc
  exact hA.subset (hsub.trans (convexHull_subset_affineSpan _))
lemma mem_segment_toC {a b : Plane} {z : ℂ} :
    z ∈ segment ℝ (toC a) (toC b) ↔ toC.symm z ∈ segment ℝ a b := by
  have h := image_segment ℝ (toC.toLinearEquiv.toLinearMap.toAffineMap) a b
  simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv] at h
  rw [← h]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h'; exact ⟨_, h', by simp⟩
lemma convex_det2_halfplane (d v : Plane) : Convex ℝ {z : Plane | 0 ≤ det2 d (z - v)} := by
  have : {z : Plane | 0 ≤ det2 d (z - v)} = {z : Plane | det2 d v ≤ det2 d z} := by
    ext z; simp only [Set.mem_setOf_eq, det2_sub_right]; constructor <;> intro <;> linarith
  rw [this]
  refine convex_halfSpace_ge ?_ _
  refine ⟨fun a b => ?_, fun c a => ?_⟩ <;> simp [det2] <;> ring
lemma hull_subset_halfplane {X : Finset Plane} {v w : Plane} (hs : IsCcwHullSide X v w) :
    convexHull ℝ (X : Set Plane) ⊆ {z : Plane | 0 ≤ det2 (w - v) (z - v)} :=
  convexHull_min (fun y hy => hs.2.2.2 y hy) (convex_det2_halfplane _ _)
lemma det2_segment_zero {v w z : Plane} (hz : z ∈ segment ℝ v w) : det2 (w - v) (z - v) = 0 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hz
  have : a • v + b • w - v = b • (w - v) := by
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
  rw [this, det2_smul_right]; unfold det2; ring
lemma segment_subset_frontier {X : Finset Plane} {v w : Plane} (hs : IsCcwHullSide X v w) :
    segment ℝ v w ⊆ frontier (convexHull ℝ (X : Set Plane)) := by
  intro z hz
  have hvX := mem_of_mem_hullVertices hs.1
  have hwX := mem_of_mem_hullVertices hs.2.1
  have hzK : z ∈ convexHull ℝ (X : Set Plane) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hvX)
      (subset_convexHull ℝ _ hwX) hz
  refine ⟨subset_closure hzK, fun hint => ?_⟩
  have h0 := det2_segment_zero hz
  set d := w - v
  have hd : d ≠ 0 := sub_ne_zero.2 hs.2.2.1.symm
  have hc : Continuous fun ε : ℝ => z - ε • rot d := by fun_prop
  have hint' : z - (0 : ℝ) • rot d ∈ interior (convexHull ℝ (X : Set Plane)) := by
    rw [zero_smul, sub_zero]; exact hint
  have hev := (hc.tendsto 0).eventually (mem_interior_iff_mem_nhds.1 hint')
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem := hball (y := δ / 2) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have := hmem
  have h1 := hull_subset_halfplane hs this
  simp only [Set.mem_setOf_eq] at h1
  have e : det2 d (z - (δ / 2) • rot d - v) = det2 d (z - v) - (δ / 2) * ‖d‖ ^ 2 := by
    rw [show z - (δ / 2) • rot d - v = (z - v) - (δ / 2) • rot d by abel, det2_sub_right,
      det2_smul_right, det2_rot, real_inner_self_eq_norm_sq]
  rw [e, h0] at h1
  have : 0 < ‖d‖ := norm_pos_iff.2 hd
  have := mul_pos (half_pos hδ) (pow_pos this 2)
  linarith
lemma seg_touch {d v a b z : Plane} (ha : 0 ≤ det2 d (a - v)) (hb : 0 ≤ det2 d (b - v))
    (hz : z ∈ openSegment ℝ a b) (h0 : det2 d (z - v) = 0) :
    det2 d (a - v) = 0 ∧ det2 d (b - v) = 0 := by
  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hz
  have hv : v = s • v + r • v := by rw [← add_smul, hsr, one_smul]
  have e : s • a + r • b - v = s • (a - v) + r • (b - v) := by
    conv_lhs => rw [hv]
    rw [smul_sub, smul_sub]; abel
  rw [e, show det2 d (s • (a - v) + r • (b - v)) = s * det2 d (a - v) + r * det2 d (b - v) by
    simp [det2]; ring] at h0
  constructor <;> nlinarith [mul_nonneg hs.le ha, mul_nonneg hr.le hb]
lemma mem_segment_of_det2_zero {X : Finset Plane} {v w : Plane} (hs : IsCcwHullSide X v w)
    {y : Plane} (hy : y ∈ X) (h0 : det2 (w - v) (y - v) = 0) : y ∈ segment ℝ v w := by
  have hd : w - v ≠ 0 := sub_ne_zero.2 hs.2.2.1.symm
  obtain ⟨s, hs'⟩ := eq_smul_of_det2_eq_zero hd h0
  have hvX := mem_of_mem_hullVertices hs.1
  have hwX := mem_of_mem_hullVertices hs.2.1
  have hy' : y = v + s • (w - v) := by rw [← hs']; abel
  rcases lt_or_ge s 0 with hneg | hnn
  ·
    exfalso
    have hyv : y ≠ v := by
      intro h
      rw [h, sub_self] at hs'
      rcases smul_eq_zero.1 hs'.symm with h' | h'
      · linarith
      · exact hd h'
    have h1 : (1 - s) ≠ 0 := by linarith
    refine not_mem_openSegment_of_hull hs.1 hy hwX hyv ⟨1 / (1 - s), -s / (1 - s),
      by apply div_pos <;> linarith, by apply div_pos <;> linarith, by field_simp; ring, ?_⟩
    rw [hy']
    match_scalars <;> field_simp <;> ring
  rcases le_or_gt s 1 with hle | hgt
  · rw [segment_eq_image']
    exact ⟨s, ⟨hnn, hle⟩, hy'.symm⟩
  ·
    exfalso
    refine not_mem_openSegment_of_hull hs.2.1 hvX hy hs.2.2.1 ?_
    refine ⟨1 - 1 / s, 1 / s, by
      rw [sub_pos, div_lt_one (by linarith)]; exact hgt, by positivity, by ring, ?_⟩
    rw [hy']
    have hs0 : s ≠ 0 := by linarith
    match_scalars <;> field_simp <;> ring
lemma no_point_on_side {X : Finset Plane}
    (hB : ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → x ∈ hullVertices X)
    {v w : Plane} (hs : IsCcwHullSide X v w) {x : Plane} (hx : x ∈ X)
    (hxs : x ∈ segment ℝ v w) : x = v ∨ x = w := by
  by_contra h
  push_neg at h
  have hhv := hB x hx (segment_subset_frontier hs hxs)
  have hopen : x ∈ openSegment ℝ v w := by
    rw [← insert_endpoints_openSegment] at hxs
    rcases hxs with h1 | h1 | h1
    · exact absurd h1 h.1
    · exact absurd h1 h.2
    · exact h1
  exact not_mem_openSegment_of_hull hhv (mem_of_mem_hullVertices hs.1)
    (mem_of_mem_hullVertices hs.2.1) h.1.symm hopen
lemma mem_openSegment_of_ne {a b z : Plane} (hz : z ∈ segment ℝ a b) (ha : z ≠ a) (hb : z ≠ b) :
    z ∈ openSegment ℝ a b := by
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with h1 | h1 | h1
  · exact absurd h1 ha
  · exact absurd h1 hb
  · exact h1
lemma seg_inter_hull_side {X : Finset Plane}
    (hB : ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → x ∈ hullVertices X)
    {v w : Plane} (hs : IsCcwHullSide X v w) {a b : Plane} (ha : a ∈ X) (hb : b ∈ X)
    (hne : s(a, b) ≠ s(v, w)) {z : Plane} (hza : z ∈ segment ℝ a b)
    (hzs : z ∈ segment ℝ v w) : (z = a ∨ z = b) ∧ (z = v ∨ z = w) := by
  have h1 : z = a ∨ z = b := by
    by_contra hab'
    push_neg at hab'
    have hzo := mem_openSegment_of_ne hza hab'.1 hab'.2
    have hK := hull_subset_halfplane hs
    obtain ⟨da, db⟩ := seg_touch (hK (subset_convexHull ℝ _ ha)) (hK (subset_convexHull ℝ _ hb))
      hzo (det2_segment_zero hzs)
    have ha' := no_point_on_side hB hs ha (mem_segment_of_det2_zero hs ha da)
    have hb' := no_point_on_side hB hs hb (mem_segment_of_det2_zero hs hb db)
    have hab : a ≠ b := by
      rintro rfl
      rw [segment_same] at hza
      exact hab'.1 hza
    apply hne
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab
  refine ⟨h1, ?_⟩
  rcases h1 with rfl | rfl
  · exact no_point_on_side hB hs ha hzs
  · exact no_point_on_side hB hs hb hzs
lemma cUnitEdges_cases {X : Finset Plane} {e : Sym2 ℂ} (he : e ∈ cUnitEdges X) :
    ∃ a ∈ X, ∃ b ∈ X, dist a b = 1 ∧ e = s(toC a, toC b) := by
  induction e using Sym2.ind with
  | _ z w =>
  obtain ⟨hz, hw, hzw⟩ := mem_unitPairs.1 he
  refine ⟨toC.symm z, mem_cVerts.1 hz, toC.symm w, mem_cVerts.1 hw, ?_, by simp⟩
  rw [LinearIsometryEquiv.dist_map]; exact hzw
lemma hullSideEdges_cases {X : Finset Plane} {e : Sym2 ℂ} (he : e ∈ hullSideEdges X) :
    ∃ v w : Plane, IsCcwHullSide X v w ∧ e = s(toC v, toC w) := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
  exact ⟨p.1, p.2, mem_ccwHullSides.1 hp, rfl⟩
lemma mem_edgeSeg_toC {a b : Plane} {z : ℂ} :
    z ∈ edgeSeg s(toC a, toC b) ↔ toC.symm z ∈ segment ℝ a b := by
  rw [edgeSeg_mk, mem_segment_toC]
lemma mem_sym2_toC {a b : Plane} {z : ℂ} (h : toC.symm z = a ∨ toC.symm z = b) :
    z ∈ s(toC a, toC b) := by
  rcases h with h | h
  · rw [← h]; simp
  · rw [← h]; simp
theorem augEdges_isPlaneGraph_of {X : Finset Plane} (hX : IsSeparated X)
    (hB : ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → x ∈ hullVertices X) :
    IsPlaneGraph (cVerts X) (augEdges X) := by
  have hP0 := cUnitEdges_isPlaneGraph hX
  have hcases : ∀ e ∈ augEdges X, e ∈ cUnitEdges X ∨ e ∈ hullSideEdges X := fun e he =>
    Finset.mem_union.1 he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he v hv
    rcases hcases e he with h | h
    · exact hP0.mem_V e h v hv
    · obtain ⟨a, b, hs, rfl⟩ := hullSideEdges_cases h
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_image_of_mem _ (mem_of_mem_hullVertices hs.1)
      · exact Finset.mem_image_of_mem _ (mem_of_mem_hullVertices hs.2.1)
  · intro e he
    rcases hcases e he with h | h
    · exact hP0.not_diag e h
    · obtain ⟨a, b, hs, rfl⟩ := hullSideEdges_cases h
      rw [Sym2.mk_isDiag_iff]
      exact fun h' => hs.2.2.1 (toC.injective h')
  · intro e he z hz hze
    rcases hcases e he with h | h
    · exact hP0.vertex_mem e h z hz hze
    · obtain ⟨a, b, hs, rfl⟩ := hullSideEdges_cases h
      exact mem_sym2_toC (no_point_on_side hB hs (mem_cVerts.1 hz) (mem_edgeSeg_toC.1 hze))
  · intro e he e' he' hne z hze hze'
    rcases hcases e he with h | h <;> rcases hcases e' he' with h' | h'
    · exact hP0.inter e h e' h' hne z hze hze'
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := cUnitEdges_cases h
      obtain ⟨v, w, hs, rfl⟩ := hullSideEdges_cases h'
      have hne' : s(a, b) ≠ s(v, w) := fun h2 => hne (by
        rw [show s(toC a, toC b) = Sym2.map toC s(a, b) from rfl, h2]; rfl)
      exact mem_sym2_toC (seg_inter_hull_side hB hs ha hb hne' (mem_edgeSeg_toC.1 hze)
        (mem_edgeSeg_toC.1 hze')).1
    · obtain ⟨v, w, hs, rfl⟩ := hullSideEdges_cases h
      obtain ⟨a, ha, b, hb, -, rfl⟩ := cUnitEdges_cases h'
      have hne' : s(a, b) ≠ s(v, w) := fun h2 => hne (by
        rw [show s(toC a, toC b) = Sym2.map toC s(a, b) from rfl, h2]; rfl)
      exact mem_sym2_toC (seg_inter_hull_side hB hs ha hb hne' (mem_edgeSeg_toC.1 hze')
        (mem_edgeSeg_toC.1 hze)).2
    · obtain ⟨v, w, hs, rfl⟩ := hullSideEdges_cases h
      obtain ⟨v', w', hs', rfl⟩ := hullSideEdges_cases h'
      have hne' : s(v', w') ≠ s(v, w) := fun h2 => hne (by
        rw [show s(toC v', toC w') = Sym2.map toC s(v', w') from rfl, h2]; rfl)
      exact mem_sym2_toC (seg_inter_hull_side hB hs (mem_of_mem_hullVertices hs'.1)
        (mem_of_mem_hullVertices hs'.2.1) hne' (mem_edgeSeg_toC.1 hze')
        (mem_edgeSeg_toC.1 hze)).2
lemma boundary_hullVertex_eventually :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → x ∈ hullVertices X := by
  filter_upwards [eventually_not_collinear] with n hcol hfm X hX x hx hfr
  by_contra hxH
  obtain ⟨ν, hν0, hν⟩ := exists_support_vector (hcol X hX) hfr
  obtain ⟨y, hy, -, hpos⟩ := hX.2.1.fan x hx hxH ν hν0
  have h1 := hν y hy
  have e1 : inner ℝ ν y = inner ℝ y ν := real_inner_comm _ _
  have e2 : inner ℝ ν x = inner ℝ x ν := real_inner_comm _ _
  rw [inner_sub_left] at hpos
  linarith
theorem augEdges_isPlaneGraph :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      IsPlaneGraph (cVerts X) (augEdges X) := by
  filter_upwards [boundary_hullVertex_eventually] with n hB hfm X hX
  exact augEdges_isPlaneGraph_of hX.1.2 (hB hfm X hX)
lemma cUnitEdges_connected_of_optimal {n : ℕ} (hn : 2 ≤ n) (hfm : numOptimalClasses n < ⊤)
    {X : Finset Plane} (hX : IsOptimal n X) : GraphConnected (cVerts X) (cUnitEdges X) := by
  have hconn := contactGraph_connected_of_optimal hn hfm hX
  have hXne : X.Nonempty := by rw [← Finset.card_pos, hX.1.1]; omega
  refine ⟨hXne.image _, ?_⟩
  intro z hz w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩)
  have key : ∀ a b : X, (contactGraph X).Adj a b → s(toC a.1, toC b.1) ∈ cUnitEdges X := by
    intro a b hab
    have hab' : dist (a : Plane) b = 1 := hab
    unfold cUnitEdges cVerts
    rw [mem_unitPairs]
    exact ⟨Finset.mem_image_of_mem _ a.2, Finset.mem_image_of_mem _ b.2, by rw [dist_toC]; exact hab'⟩
  have h2 : Relation.ReflTransGen (fun z w => s(z, w) ∈ cUnitEdges X)
      (toC (⟨x, hx⟩ : X).1) (toC (⟨y, hy⟩ : X).1) :=
    Relation.ReflTransGen.lift (fun v : X => toC v.1) key _ _ hr
  exact h2
theorem cUnitEdges_connected :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      GraphConnected (cVerts X) (cUnitEdges X) := by
  filter_upwards [eventually_ge_atTop 2] with n hn hfm X hX
  exact cUnitEdges_connected_of_optimal hn hfm hX
end Erdos99
end
end ConvexFaces
section HullSpread
open scoped BigOperators Real ComplexConjugate
open Filter MeasureTheory
noncomputable section
open Classical
namespace Erdos99
def omega3 : ℂ := ⟨-1 / 2, √3 / 2⟩
def sixRoots : Finset ℂ := {1, omega3, omega3 ^ 2, -1, -omega3, -omega3 ^ 2}
lemma card_sixRoots_le : sixRoots.card ≤ 6 := Finset.card_le_six
lemma omega3_sq : omega3 ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega3, pow_two] <;> nlinarith
lemma omega3_rel : omega3 ^ 2 + omega3 + 1 = 0 := by
  rw [omega3_sq]; apply Complex.ext <;> simp [omega3]
lemma omega3_cube : omega3 ^ 3 = 1 := by
  have h := omega3_rel
  linear_combination (omega3 - 1) * h
lemma norm_one_sub_omega3 : ‖1 - omega3‖ = √3 := by
  rw [Complex.norm_def]; congr 1
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [Complex.normSq_apply, omega3]; nlinarith
lemma norm_one_sub_omega3_sq : ‖1 - omega3 ^ 2‖ = √3 := by
  rw [Complex.norm_def, omega3_sq]; congr 1
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [Complex.normSq_apply]; nlinarith
lemma norm_omega3 : ‖omega3‖ = 1 := by
  rw [Complex.norm_def]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have : Complex.normSq omega3 = 1 := by simp [Complex.normSq_apply, omega3]; nlinarith
  rw [this, Real.sqrt_one]
lemma norm_of_mem_sixRoots {ζ : ℂ} (h : ζ ∈ sixRoots) : ‖ζ‖ = 1 := by
  simp only [sixRoots, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [norm_omega3, norm_pow]
lemma cube_root_near {z u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : r ≤ 1 / 2)
    (h : ‖z ^ 3 - u ^ 3‖ ≤ r) :
    ‖z - u‖ ≤ 2 * r ∨ ‖z - omega3 * u‖ ≤ 2 * r ∨ ‖z - omega3 ^ 2 * u‖ ≤ 2 * r := by
  have hfac : z ^ 3 - u ^ 3 = (z - u) * (z - omega3 * u) * (z - omega3 ^ 2 * u) := by
    have h1 := omega3_rel
    have h2 := omega3_cube
    linear_combination (z ^ 2 * u - z * u ^ 2 * omega3) * h1 + u ^ 3 * h2
  rw [hfac, norm_mul, norm_mul] at h
  set d0 := ‖z - u‖
  set d1 := ‖z - omega3 * u‖
  set d2 := ‖z - omega3 ^ 2 * u‖
  have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s3p : 0 < √3 := by positivity
  have s3l : 1.7 < √3 := by nlinarith
  have t01 : √3 ≤ d0 + d1 := by
    have := norm_sub_le (z - omega3 * u) (z - u)
    rw [show z - omega3 * u - (z - u) = (1 - omega3) * u by ring, norm_mul, hu,
      norm_one_sub_omega3, mul_one] at this
    linarith
  have t02 : √3 ≤ d0 + d2 := by
    have := norm_sub_le (z - omega3 ^ 2 * u) (z - u)
    rw [show z - omega3 ^ 2 * u - (z - u) = (1 - omega3 ^ 2) * u by ring, norm_mul, hu,
      norm_one_sub_omega3_sq, mul_one] at this
    linarith
  have t12 : √3 ≤ d1 + d2 := by
    have := norm_sub_le (z - omega3 ^ 2 * u) (z - omega3 * u)
    rw [show z - omega3 ^ 2 * u - (z - omega3 * u) = omega3 * (1 - omega3) * u by ring,
      norm_mul, norm_mul, hu, norm_one_sub_omega3, norm_omega3, mul_one, one_mul] at this
    linarith
  have n0 : 0 ≤ d0 := norm_nonneg _
  have n1 : 0 ≤ d1 := norm_nonneg _
  have n2 : 0 ≤ d2 := norm_nonneg _
  by_cases c0 : d0 ≤ √3 / 2
  · left
    have h1 : √3 / 2 ≤ d1 := by linarith
    have h2 : √3 / 2 ≤ d2 := by linarith
    have : d0 * (3 / 4) ≤ d0 * d1 * d2 := by
      have : 3 / 4 ≤ d1 * d2 := by nlinarith
      nlinarith
    linarith
  by_cases c1 : d1 ≤ √3 / 2
  · right; left
    have h2 : √3 / 2 ≤ d2 := by linarith
    have : d1 * (3 / 4) ≤ d0 * d1 * d2 := by
      have : 3 / 4 ≤ d0 * d2 := by nlinarith
      nlinarith
    linarith
  by_cases c2 : d2 ≤ √3 / 2
  · right; right
    have : d2 * (3 / 4) ≤ d0 * d1 * d2 := by
      have : 3 / 4 ≤ d0 * d1 := by nlinarith
      nlinarith
    linarith
  exfalso
  push_neg at c0 c1 c2
  have : (√3 / 2) * (√3 / 2) * (√3 / 2) ≤ d0 * d1 * d2 := by
    have := mul_le_mul c0.le c1.le (by positivity) n0
    exact mul_le_mul this c2.le (by positivity) (by positivity)
  nlinarith
lemma sixth_root_near {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {r : ℝ} (hr : r ≤ 1 / 2)
    (h : ‖z ^ 6 - w ^ 6‖ ≤ r) : ∃ ζ ∈ sixRoots, ‖z - ζ * w‖ ≤ 2 * r := by
  have hfac : z ^ 6 - w ^ 6 = (z ^ 3 - w ^ 3) * (z ^ 3 + w ^ 3) := by ring
  rw [hfac, norm_mul] at h
  have hz3 : ‖z ^ 3‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hw3 : ‖w ^ 3‖ = 1 := by rw [norm_pow, hw, one_pow]
  have htri : 2 ≤ ‖z ^ 3 - w ^ 3‖ + ‖z ^ 3 + w ^ 3‖ := by
    have := norm_sub_le (z ^ 3 + w ^ 3) (z ^ 3 - w ^ 3)
    rw [show z ^ 3 + w ^ 3 - (z ^ 3 - w ^ 3) = 2 * w ^ 3 by ring, norm_mul, hw3] at this
    norm_num at this; linarith
  have n1 := norm_nonneg (z ^ 3 - w ^ 3)
  have n2 := norm_nonneg (z ^ 3 + w ^ 3)
  have hmem : ∀ ζ : ℂ, ζ = 1 ∨ ζ = omega3 ∨ ζ = omega3 ^ 2 ∨ ζ = -1 ∨ ζ = -omega3 ∨
      ζ = -omega3 ^ 2 → ζ ∈ sixRoots := by
    intro ζ hζ
    simp only [sixRoots, Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases le_total ‖z ^ 3 - w ^ 3‖ ‖z ^ 3 + w ^ 3‖ with hle | hle
  · have hA : ‖z ^ 3 - w ^ 3‖ ≤ r := by nlinarith
    rcases cube_root_near hw hr hA with h1 | h1 | h1
    · exact ⟨1, hmem _ (by tauto), by rwa [one_mul]⟩
    · exact ⟨omega3, hmem _ (by tauto), h1⟩
    · exact ⟨omega3 ^ 2, hmem _ (by tauto), h1⟩
  · have hB : ‖z ^ 3 - (-w) ^ 3‖ ≤ r := by
      rw [show z ^ 3 - (-w) ^ 3 = z ^ 3 + w ^ 3 by ring]; nlinarith
    have hw' : ‖-w‖ = 1 := by rw [norm_neg, hw]
    rcases cube_root_near hw' hr hB with h1 | h1 | h1
    · exact ⟨-1, hmem _ (by tauto), by rwa [neg_one_mul]⟩
    · exact ⟨-omega3, hmem _ (by tauto), by rwa [neg_mul, ← mul_neg]⟩
    · exact ⟨-omega3 ^ 2, hmem _ (by tauto), by rwa [neg_mul, ← mul_neg]⟩
lemma sum_abs_inner_subset_le {X : Finset Plane} {S : Finset (Plane × Plane)}
    (hS : S ⊆ hullPairs X) {n : Plane} (hn : ‖n‖ = 1) {a0 b0 : ℝ} (hle : a0 ≤ b0)
    (hab : ∀ p ∈ S, (a0 ≤ inner ℝ p.1 n ∧ inner ℝ p.1 n ≤ b0) ∧
      (a0 ≤ inner ℝ p.2 n ∧ inner ℝ p.2 n ≤ b0)) :
    ∑ p ∈ S, |inner ℝ (p.2 - p.1) n| ≤ 4 * (b0 - a0) := by
  set a : Plane × Plane → ℝ := fun p => min (inner ℝ p.1 n) (inner ℝ p.2 n)
  set b : Plane × Plane → ℝ := fun p => max (inner ℝ p.1 n) (inner ℝ p.2 n)
  have habs : ∀ p : Plane × Plane, |inner ℝ (p.2 - p.1) n| =
      ∫ t, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t := by
    intro p
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le
      (min_le_max), smul_eq_mul, mul_one, inner_sub_left, max_sub_min_eq_abs]
  simp_rw [habs]
  rw [← integral_finsetSum _ (fun p _ => integrable_indicator_one_Ioo _ _)]
  have hpt : ∀ t, ∑ p ∈ S, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t ≤
      (Set.Icc a0 b0).indicator (fun _ => (4:ℝ)) t := by
    intro t
    have hsum : ∑ p ∈ S, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t =
        ((S.filter (CrossesLvl n t)).card : ℝ) := by
      simp only [Set.indicator_apply]
      rw [Finset.sum_boole]
      congr 2
      ext p
      simp only [Finset.mem_filter, a, b, mem_Ioo_min_max_iff, CrossesLvl]
    rw [hsum]
    by_cases ht : t ∈ Set.Icc a0 b0
    · rw [Set.indicator_of_mem ht]
      have := (Finset.card_le_card (Finset.filter_subset_filter (CrossesLvl n t) hS)).trans
        (card_crossing_le (X := X) hn t)
      exact_mod_cast this
    · rw [Set.indicator_of_notMem ht]
      have : S.filter (CrossesLvl n t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hc
        unfold CrossesLvl at hc
        rw [← mem_Ioo_min_max_iff] at hc
        apply ht
        obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩⟩ := hab p hp
        exact ⟨le_trans (le_min l1 l2) hc.1.le, le_trans hc.2.le (max_le u1 u2)⟩
      rw [this]; simp
  refine (integral_mono (integrable_finsetSum _ fun p _ => integrable_indicator_one_Ioo _ _)
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) hpt).trans ?_
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hle,
    smul_eq_mul]
  linarith
lemma round_core {n : ℕ} {X : Finset Plane} (hX : IsOptimal n X) (hn : 2 ≤ n) {η' : ℝ}
    (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 2)
    (hD2 : π + √3 / 2 * deficitK ≤ Real.sin (η' / 16) * η' ^ 2 / 128 * diam X) :
    ∃ O : Plane, ∀ x ∈ X, dist x O ≤ (diam X + 2) * (1 + η') / 2 := by
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, c = Real.sin (η' / 16) * η' ^ 2 / 128 ∧ 0 < c :=
    ⟨_, rfl, by
      have := Real.sin_pos_of_pos_of_lt_pi (x := η' / 16) (by positivity)
        (by linarith [Real.pi_gt_three])
      positivity⟩
  rw [← hc] at hD2
  have hDpos : 0 < diam X := hX.diam_pos hn
  have hlat : π * diam X ^ 2 / 4 ≤ (n + deficitK * diam X) * (√3 / 2) := by
    have h := minDiam_sq_le n (by omega)
    rw [← hX.diam_eq] at h
    unfold aStar at h
    rw [le_div_iff₀ Real.pi_pos] at h
    linarith
  have hK0 : (0 : ℝ) ≤ √3 / 2 * deficitK := by unfold deficitK; positivity
  have hn0 : (0 : ℝ) < n * (√3 / 2) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hcard := card_mul_le_volume_union hX.1.2
  rw [hX.1.1] at hcard
  obtain ⟨p0, hp0⟩ : X.Nonempty := by
    rw [← Finset.card_pos, hX.1.1]; omega
  generalize hDdef : diam X = D at *
  generalize hK : (⋃ p ∈ X, Metric.closedBall p (1 : ℝ)) = K at hcard
  have hKc : IsCompact K := hK ▸ X.finite_toSet.isCompact_biUnion fun p _ => isCompact_closedBall p 1
  have hXK : ∀ x ∈ X, x ∈ K := fun x hx =>
    hK ▸ Set.mem_biUnion hx (Metric.mem_closedBall_self zero_le_one)
  have hKd : ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ D + 2 := by
    intro a ha b hb
    rw [← hK] at ha hb
    obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.1 ha
    obtain ⟨q, hq, hbq⟩ := Set.mem_iUnion₂.1 hb
    have h1 := Metric.mem_closedBall.1 hap
    have h2 := Metric.mem_closedBall.1 hbq
    have h3 := hDdef ▸ dist_le_diam hp hq
    have := dist_triangle4 a p q b
    rw [dist_comm q b] at this
    linarith
  obtain ⟨O, R, hsub, hmin, a, ha, b, hb, haO, hbO, hab⟩ :=
    exists_circumcenter hKc ⟨p0, hXK p0 hp0⟩
  by_cases hR : R ≤ (D + 2) * (1 + η') / 2
  · exact ⟨O, fun x hx => (hsub x (hXK x hx)).trans hR⟩
  exfalso
  push_neg at hR
  have hRd : R ≤ D + 2 := by
    obtain ⟨x, hx, hxR⟩ := hmin p0
    exact hxR.trans (hKd x hx p0 (hXK p0 hp0))
  have hdpos : 0 < D + 2 := by linarith
  have h2R : (D + 2) * (1 + η') < 2 * R := by linarith
  have hG' : (D + 2) ^ 2 < 4 * R ^ 2 := by
    nlinarith [mul_self_lt_mul_self (by positivity) h2R, sq_nonneg η']
  have hvol := volume_le_of_circumradius hKc hKd hsub ha hb haO hbO hab hRd hG'
  have hκ := deficit_lower_bound hdpos hη'0 hη'1 h2R hRd
  rw [← hc] at hκ
  have hfin := (ENNReal.ofReal_le_ofReal_iff').1 (hcard.trans hvol)
  have hfin' := hfin.resolve_right (not_le.2 hn0)
  have hcd : c * (D + 2) ^ 2 < (π + √3 / 2 * deficitK) * (D + 2) := by
    nlinarith only [hκ, hfin', hlat, Real.pi_pos, hK0]
  have hcd' : c * (D + 2) < π + √3 / 2 * deficitK :=
    lt_of_mul_lt_mul_right (by nlinarith only [hcd]) hdpos.le
  nlinarith only [hD2, hcd', hc0]
theorem round_center_rate : ∀ᶠ n in atTop, ∀ X, IsOptimal n X →
    ∃ O : Plane, ∀ x ∈ X, dist x O ≤ diam X / 2 + 40 * diam X ^ (-(1 / 3 : ℝ)) * diam X := by
  filter_upwards [eventually_ge_atTop 2, tendsto_minDiam.eventually_ge_atTop (80 ^ 3)]
    with n hn hD X hX
  rw [← hX.diam_eq] at hD
  set D := diam X with hDdef
  have hD0 : 0 < D := by linarith
  set s := D ^ (1 / 3 : ℝ) with hs
  have hs3 : s ^ 3 = D := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hs0 : 0 < s := by positivity
  have hs44 : 80 ≤ s := by
    by_contra h; push_neg at h
    have : s ^ 3 < 80 ^ 3 := by gcongr
    linarith
  have hneg : D ^ (-(1 / 3 : ℝ)) = s⁻¹ := by rw [Real.rpow_neg hD0.le]
  rw [hneg]
  set η' := 40 * s⁻¹ with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'1 : η' ≤ 1 / 2 := by
    rw [hη', ← div_eq_mul_inv, div_le_iff₀ hs0]; linarith
  have hsin : η' / (8 * π) ≤ Real.sin (η' / 16) := by
    have := Real.mul_le_sin (x := η' / 16) (by positivity) (by linarith [Real.pi_gt_three])
    calc η' / (8 * π) = 2 / π * (η' / 16) := by field_simp; ring
      _ ≤ _ := this
  have hη'D : η' ^ 3 * D = 40 ^ 3 := by
    rw [hη', ← hs3]; field_simp
  have hpi2 : (π + √3 / 2 * deficitK) * (1024 * π) ≤ 40 ^ 3 := by
    have hπ1 := Real.pi_lt_d2
    have hπ0 := Real.pi_pos
    have h3lt : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h30 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hππ : π * π ≤ 3.15 * 3.15 := mul_le_mul hπ1.le hπ1.le hπ0.le (by norm_num)
    have h3π : √3 * π ≤ 1.7321 * 3.15 := mul_le_mul h3lt.le hπ1.le hπ0.le (by norm_num)
    unfold deficitK
    nlinarith [hππ, h3π]
  have hcD : π + √3 / 2 * deficitK ≤ Real.sin (η' / 16) * η' ^ 2 / 128 * D := by
    have h1 : η' / (8 * π) * η' ^ 2 / 128 * D ≤ Real.sin (η' / 16) * η' ^ 2 / 128 * D := by
      gcongr
    refine le_trans ?_ h1
    have e : η' / (8 * π) * η' ^ 2 / 128 * D = 40 ^ 3 / (1024 * π) := by
      rw [← hη'D]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    exact hpi2
  obtain ⟨O, hO⟩ := round_core hX hn hη'0 hη'1 hcD
  refine ⟨O, fun x hx => (hO x hx).trans ?_⟩
  have h3 : 3 ≤ η' * D := by
    rw [hη', ← hs3]
    have : 40 * s⁻¹ * s ^ 3 = 40 * s ^ 2 := by field_simp
    rw [this]; nlinarith
  nlinarith
theorem exists_support_ge_sharp {X : Finset Plane} (hX : IsSeparated X) {O ν : Plane}
    {D η δ E : ℝ} (hν : ‖ν‖ = 1) (hD : 0 < D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hη : η ≤ δ * √δ / 25) (hηD : 1 ≤ η * D) (hE : E ≤ η * D ^ 2)
    (hlat : π * D ^ 2 / 4 ≤ X.card * (√3 / 2) + E)
    (hball : ∀ x ∈ X, dist x O ≤ D / 2 + η * D) :
    ∃ x ∈ X, D / 2 - δ * D ≤ inner ℝ (x - O) ν := by
  by_contra hcon
  push_neg at hcon
  have hη0 : 0 < η := by
    by_contra h; push_neg at h; nlinarith
  have hsδ : √δ * √δ = δ := Real.mul_self_sqrt hδ0.le
  have hsδ0 : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hsδ1 : √δ ≤ 1 := by nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = D / 2 + η * D + 1 := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ, h' = D / 2 - δ * D + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ * D / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = D * √δ / 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Set Plane, K = ⋃ p ∈ X, Metric.closedBall p (1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Set Plane,
      P = paraOpen (O + h' • ν - w • rot ν) (c • ν) ((2 * w) • rot ν) := ⟨_, rfl⟩
  have hcr : cr (c • ν) ((2 * w) • rot ν) = 2 * c * w := by
    have h := norm_sq_coord ν
    rw [hν] at h
    simp only [cr, PiLp.smul_apply, smul_eq_mul, rot]
    simp
    linear_combination (-2 * c * w) * h
  have hc0 : 0 < c := by rw [hc]; positivity
  have hw0 : 0 < w := by rw [hw]; positivity
  have hcr0 : cr (c • ν) ((2 * w) • rot ν) ≠ 0 := by rw [hcr]; positivity
  have hPpt : ∀ y ∈ P, h' < inner ℝ (y - O) ν ∧ ‖y - O‖ ≤ ρ := by
    rw [hP]
    rintro y ⟨α, β, hα0, hα1, hβ0, hβ1, rfl⟩
    have e : O + h' • ν - w • rot ν + α • (c • ν) + β • ((2 * w) • rot ν) =
        O + (h' + α * c) • ν + ((2 * β - 1) * w) • rot ν := by
      simp only [smul_smul, add_smul]; module
    obtain ⟨e1, e2⟩ := frame_coords hν e
    rw [e] at e1 e2 ⊢
    refine ⟨by rw [e1]; nlinarith only [hα0, hc0], ?_⟩
    have hh0 : 0 < h' := by rw [hh']; nlinarith only [hδ1, hD]
    have hq : ((2 * β - 1) * w) ^ 2 ≤ w ^ 2 := by
      have : (2 * β - 1) ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
      rw [mul_pow]; nlinarith only [this, sq_nonneg w]
    have hp : (h' + α * c) ^ 2 ≤ (h' + c) ^ 2 := by
      have : h' + α * c ≤ h' + c := by nlinarith only [hα1, hc0]
      exact pow_le_pow_left₀ (add_nonneg hh0.le (mul_nonneg hα0.le hc0.le)) this 2
    have hfin : (h' + c) ^ 2 + w ^ 2 ≤ ρ ^ 2 := by
      have e3 : (h' + c) ^ 2 + w ^ 2 = (D / 2 + 1) ^ 2 -
          δ * D * (D / 2 + 1 - δ * D / 4 - D / 4) := by
        subst hh' hc hw; ring_nf; rw [Real.sq_sqrt hδ0.le]; ring
      have e4 : 0 ≤ δ * D * (D / 2 + 1 - δ * D / 4 - D / 4) := by
        apply mul_nonneg (by positivity); nlinarith only [hδ1, hD, hδ0]
      have e5 : (D / 2 + 1) ^ 2 ≤ ρ ^ 2 := by
        subst hρ; nlinarith only [mul_pos hη0 hD, hD]
      linarith only [e3, e4, e5]
    have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
    have h6 : ‖O + (h' + α * c) • ν + ((2 * β - 1) * w) • rot ν - O‖ ^ 2 ≤ ρ ^ 2 := by
      linarith only [e2, hp, hq, hfin]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ0 two_ne_zero).1 h6
  have hKpt : ∀ y ∈ K, inner ℝ (y - O) ν ≤ h' ∧ dist y O ≤ ρ := by
    intro y hy
    rw [hK] at hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 hy
    have hyx' := Metric.mem_closedBall.1 hyx
    refine ⟨?_, ?_⟩
    · have := inner_le_of_dist_le (O := O) hν hyx'
      have := hcon x hx
      rw [hh']; linarith
    · have := dist_triangle y x O
      have := hball x hx
      rw [hρ]; linarith
  have hdisj : Disjoint K P := by
    rw [Set.disjoint_left]
    intro y hyK hyP
    linarith [(hKpt y hyK).1, (hPpt y hyP).1]
  have hsub : K ∪ P ⊆ Metric.closedBall O ρ := by
    rintro y (hy | hy)
    · exact Metric.mem_closedBall.2 (hKpt y hy).2
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact (hPpt y hy).2
  have hPm : MeasurableSet P := hP ▸ (isOpen_paraOpen hcr0).measurableSet
  have hvol : volume K + volume P ≤ volume (Metric.closedBall O ρ) := by
    rw [← measure_union hdisj hPm]; exact measure_mono hsub
  rw [hP, volume_paraOpen, hcr, EuclideanSpace.volume_closedBall_fin_two] at hvol
  have hcard := card_mul_le_volume_union hX
  rw [← hK] at hcard
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have h2 : ENNReal.ofReal (X.card * (√3 / 2)) + ENNReal.ofReal |2 * c * w| ≤
      ENNReal.ofReal (ρ ^ 2 * π) := by
    have e : ENNReal.ofReal (ρ ^ 2 * π) = ENNReal.ofReal ρ ^ 2 * ENNReal.ofReal π := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hρ0]
    rw [e]
    exact (add_le_add hcard le_rfl).trans hvol
  rw [← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity), abs_of_pos (by positivity)] at h2
  have hηD0 : 0 < η * D := by positivity
  have hD1 : D ≤ η * D ^ 2 := by nlinarith only [hηD, hD]
  have hηs : η ≤ 1 / 25 := by
    have : δ * √δ ≤ 1 := by nlinarith
    linarith
  have hηD2 : (η * D + 1) ^ 2 ≤ 4 * η * (η * D ^ 2) := by nlinarith only [hηD, hηD0]
  have hηD3 : 4 * η * (η * D ^ 2) ≤ η * D ^ 2 := by
    have : 0 ≤ η * D ^ 2 := by positivity
    nlinarith only [this, hηs]
  have hexp : ρ ^ 2 * π = π * D ^ 2 / 4 + π * (η * D ^ 2 + D + (η * D + 1) ^ 2) := by
    rw [hρ]; ring
  have hbig : π * (η * D ^ 2 + D + (η * D + 1) ^ 2) ≤ π * (3 * η * D ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    linarith only [hD1, hηD2, hηD3]
  have h3 : 2 * c * w ≤ π * (3 * η * D ^ 2) + E := by linarith only [h2, hlat, hexp, hbig]
  have h4 : π * (3 * η * D ^ 2) + E ≤ 11 * (δ * √δ / 25) * D ^ 2 := by
    have hπ1 := Real.pi_lt_d2
    have hDsq : 0 ≤ D ^ 2 := by positivity
    have hηDsq : 0 ≤ η * D ^ 2 := by positivity
    have h7 : π * (3 * η * D ^ 2) ≤ 3.15 * (3 * η * D ^ 2) :=
      mul_le_mul_of_nonneg_right hπ1.le (by positivity)
    have h8 : η * D ^ 2 ≤ δ * √δ / 25 * D ^ 2 := mul_le_mul_of_nonneg_right hη hDsq
    nlinarith only [h7, h8, hE, hηDsq]
  have h5 : 2 * c * w = δ * √δ * D ^ 2 / 2 := by rw [hc, hw]; ring
  have h6 : 0 < δ * √δ * D ^ 2 := by positivity
  linarith only [h3, h4, h5, h6]
def sideDir (p : Plane × Plane) : Plane := ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)
structure RoundData (X : Finset Plane) (O : Plane) (D η δ : ℝ) : Prop where
  ball : ∀ x ∈ X, dist x O ≤ D / 2 + η * D
  support : ∀ ν : Plane, ‖ν‖ = 1 → ∃ x ∈ X, D / 2 - δ * D ≤ inner ℝ (x - O) ν
  η_le : η ≤ δ
  η_nonneg : 0 ≤ η
  δ_le : δ ≤ 1
  D_pos : 0 < D
lemma norm_sideDir {p : Plane × Plane} (h : p.1 ≠ p.2) : ‖sideDir p‖ = 1 := by
  have h0 : ‖p.2 - p.1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm h))
  rw [sideDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
lemma det2_smul_left (c : ℝ) (d z : Plane) : det2 (c • d) z = c * det2 d z := by
  unfold det2; simp; ring
lemma inner_sideNormal_nonpos {X : Finset Plane} {p : Plane × Plane} (hp : IsCcwHullSide X p.1 p.2)
    {y : Plane} (hy : y ∈ X) : inner ℝ (y - p.1) (-rot (sideDir p)) ≤ 0 := by
  rw [inner_neg_right, inner_rot_eq_det2, sideDir, det2_smul_left, neg_nonpos]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hp.2.2.2 y hy)
lemma inner_sideNormal_side (p : Plane × Plane) :
    inner ℝ (p.2 - p.1) (-rot (sideDir p)) = 0 := by
  rw [inner_neg_right, inner_rot_eq_det2, sideDir, det2_smul_left, neg_eq_zero]
  unfold det2; ring
lemma side_endpoint_proj {X : Finset Plane} {O : Plane} {D η δ : ℝ} (hR : RoundData X O D η δ)
    {p : Plane × Plane} (hp : IsCcwHullSide X p.1 p.2) {n : Plane} (hn : ‖n‖ = 1) {ε : ℝ}
    (hε : ‖sideDir p - n‖ ≤ ε) {x : Plane} (hx : x = p.1 ∨ x = p.2) :
    |inner ℝ (x - O) n| ≤ D * √(3 * δ) + D * ε / 2 := by
  set u := sideDir p with hu
  have hu1 : ‖u‖ = 1 := norm_sideDir hp.2.2.1
  set ν := -rot u with hν
  have hν1 : ‖ν‖ = 1 := by rw [hν, norm_neg, norm_rot, hu1]
  have hxX : x ∈ X := by
    rcases hx with rfl | rfl
    · exact mem_of_mem_hullVertices hp.1
    · exact mem_of_mem_hullVertices hp.2.1
  have hsupp : ∀ y ∈ X, inner ℝ (y - x) ν ≤ 0 := by
    intro y hy
    rcases hx with rfl | rfl
    · exact inner_sideNormal_nonpos hp hy
    · have e : y - p.2 = (y - p.1) - (p.2 - p.1) := by abel
      rw [e, inner_sub_left, inner_sideNormal_side, sub_zero]
      exact inner_sideNormal_nonpos hp hy
  obtain ⟨y, hyX, hy⟩ := hR.support ν hν1
  have hxν : D / 2 - δ * D ≤ inner ℝ (x - O) ν := by
    have e : x - O = (y - O) - (y - x) := by abel
    rw [e, inner_sub_left]
    linarith [hsupp y hyX]
  have hxO : ‖x - O‖ ≤ D / 2 + η * D := by rw [← dist_eq_norm]; exact hR.ball x hxX
  have hD := hR.D_pos
  set e := x - O - (D / 2) • ν with he
  have he2 : ‖e‖ ^ 2 ≤ 3 * δ * D ^ 2 := by
    have : ‖e‖ ^ 2 = ‖x - O‖ ^ 2 - D * inner ℝ (x - O) ν + D ^ 2 / 4 := by
      rw [he, norm_sub_sq_real, norm_smul, real_inner_smul_right, hν1, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < D / 2)]
      ring
    rw [this]
    have h1 : ‖x - O‖ ^ 2 ≤ (D / 2 + η * D) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hxO 2
    have hη := hR.η_le
    have hη0 := hR.η_nonneg
    have hδ := hR.δ_le
    have k1 : D * (D / 2 - δ * D) ≤ D * inner ℝ (x - O) ν := mul_le_mul_of_nonneg_left hxν hD.le
    have k2 : η + η ^ 2 ≤ 2 * δ := by nlinarith
    have k3 : (D / 2 + η * D) ^ 2 - D * (D / 2 - δ * D) + D ^ 2 / 4 =
        D ^ 2 * (η + η ^ 2 + δ) := by ring
    have k4 : D ^ 2 * (η + η ^ 2 + δ) ≤ D ^ 2 * (3 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg D)
    nlinarith
  have hen : ‖e‖ ≤ D * √(3 * δ) := by
    have h3 : 0 ≤ 3 * δ := by have := hR.η_nonneg; have := hR.η_le; linarith
    rw [← Real.sqrt_sq (norm_nonneg e), show D * √(3 * δ) = √(3 * δ * D ^ 2) by
      rw [Real.sqrt_mul h3, Real.sqrt_sq hD.le, mul_comm]]
    exact Real.sqrt_le_sqrt he2
  have hνn : |inner ℝ ν n| ≤ ε := by
    have e1 : inner ℝ ν n = -inner ℝ n (rot (u - n)) := by
      rw [hν, rot_sub, inner_neg_left, inner_sub_right, real_inner_comm, inner_rot_self]; ring
    rw [e1, abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn, norm_rot, one_mul]; exact hε
  have hsplit : inner ℝ (x - O) n = inner ℝ e n + D / 2 * inner ℝ ν n := by
    rw [he, inner_sub_left (x - O) ((D / 2) • ν) n, real_inner_smul_left]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h1 : |inner ℝ e n| ≤ ‖e‖ := by
    have := abs_real_inner_le_norm e n; rwa [hn, mul_one] at this
  have h2 : |D / 2 * inner ℝ ν n| ≤ D * ε / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < D / 2)]
    nlinarith
  linarith
lemma side_proj_ge {X : Finset Plane} (hX : IsSeparated X) {p : Plane × Plane}
    (hp : IsCcwHullSide X p.1 p.2) {n : Plane} (hn : ‖n‖ = 1) {ε : ℝ} (hε1 : ε ≤ 3 / 4)
    (hε : ‖sideDir p - n‖ ≤ ε) : 1 / 2 ≤ |inner ℝ (p.2 - p.1) n| := by
  have hu1 : ‖sideDir p‖ = 1 := norm_sideDir hp.2.2.1
  have hL : 1 ≤ ‖p.2 - p.1‖ := by
    rw [← dist_eq_norm]
    exact hX _ (mem_of_mem_hullVertices hp.2.1) _ (mem_of_mem_hullVertices hp.1)
      (Ne.symm hp.2.2.1)
  have hun : 23 / 32 ≤ inner ℝ (sideDir p) n := by
    have h := norm_sub_sq_real (sideDir p) n
    rw [hu1, hn] at h
    have : ‖sideDir p - n‖ ^ 2 ≤ 9 / 16 := by
      have h0 := norm_nonneg (sideDir p - n)
      nlinarith
    linarith
  have e : inner ℝ (p.2 - p.1) n = ‖p.2 - p.1‖ * inner ℝ (sideDir p) n := by
    have h0 : ‖p.2 - p.1‖ ≠ 0 := by linarith
    rw [sideDir, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  rw [e]
  refine le_trans ?_ (le_abs_self _)
  nlinarith
lemma ccwHullSides_subset_hullPairs (X : Finset Plane) : ccwHullSides X ⊆ hullPairs X := by
  intro p hp
  have h := mem_ccwHullSides.1 hp
  unfold hullPairs
  exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h.1, h.2.1, h.2.2.1⟩,
    Or.inl fun x hx => h.2.2.2 x (mem_of_mem_hullVertices hx)⟩
lemma card_sides_near_dir {X : Finset Plane} (hX : IsSeparated X) {O : Plane} {D η δ : ℝ}
    (hR : RoundData X O D η δ) {n : Plane} (hn : ‖n‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 3 / 4) :
    (((ccwHullSides X).filter (fun p => ‖sideDir p - n‖ ≤ ε)).card : ℝ) ≤
      16 * (D * √(3 * δ) + D * ε / 2) := by
  set S := (ccwHullSides X).filter (fun p => ‖sideDir p - n‖ ≤ ε) with hS
  set h := D * √(3 * δ) + D * ε / 2 with hh
  have hD := hR.D_pos
  have hh0 : 0 ≤ h := by positivity
  have hmem : ∀ p ∈ S, IsCcwHullSide X p.1 p.2 ∧ ‖sideDir p - n‖ ≤ ε := fun p hp =>
    ⟨mem_ccwHullSides.1 (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩
  have hsum := sum_abs_inner_subset_le (X := X) (S := S)
    ((Finset.filter_subset _ _).trans (ccwHullSides_subset_hullPairs X)) hn
    (a0 := inner ℝ O n - h) (b0 := inner ℝ O n + h) (by linarith) (by
      intro p hp
      obtain ⟨hps, hpε⟩ := hmem p hp
      have k : ∀ x, x = p.1 ∨ x = p.2 → inner ℝ O n - h ≤ inner ℝ x n ∧
          inner ℝ x n ≤ inner ℝ O n + h := by
        intro x hx
        have := side_endpoint_proj hR hps hn hpε hx
        rw [inner_sub_left] at this
        constructor <;> linarith [abs_le.1 this]
      exact ⟨k _ (Or.inl rfl), k _ (Or.inr rfl)⟩)
  have hlow : (S.card : ℝ) * (1 / 2) ≤ ∑ p ∈ S, |inner ℝ (p.2 - p.1) n| := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp =>
      side_proj_ge hX (hmem p hp).1 hn hε1 (hmem p hp).2
  linarith
lemma dir6_eq_pow_sideDir (p : Plane × Plane) : dir6 (p.2 - p.1) = (toC (sideDir p)) ^ 6 := by
  unfold dir6 sideDir
  rw [map_smul, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
lemma card_ccwHullSides_le (X : Finset Plane) :
    (ccwHullSides X).card ≤ (hullVertices X).card := by
  refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => (mem_ccwHullSides.1 hp).1) ?_
  intro p hp q hq h
  simp only at h
  have hq' := mem_ccwHullSides.1 hq
  rw [← h] at hq'
  exact Prod.ext h ((mem_ccwHullSides.1 hp).succ_unique hq')
lemma norm_toC_sub_eq (a : Plane) (b : ℂ) : ‖toC a - b‖ = ‖a - toC.symm b‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, ← toC.symm.dist_map, LinearIsometryEquiv.symm_apply_apply]
lemma card_sides_near_dir6 {X : Finset Plane} (hX : IsSeparated X) (h2 : 2 ≤ X.card) {O : Plane}
    {η δ : ℝ} (hR : RoundData X O (diam X) η δ) (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (((ccwHullSides X).filter (fun p => ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)).card : ℝ) ≤
      192 * diam X * (√δ + ρ) := by
  set D := diam X with hDdef
  have hD := hR.D_pos
  have hsδ := Real.sqrt_nonneg δ
  set F := (ccwHullSides X).filter (fun p => ‖dir6 (p.2 - p.1) - c‖ ≤ ρ) with hF
  by_cases hbig : 3 / 16 < ρ
  · have h1 : (F.card : ℝ) ≤ (hullVertices X).card := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (card_ccwHullSides_le X)
    have h3 := hullVertices_card_le_pi_mul_diam hX h2
    have hpi := Real.pi_lt_d2
    nlinarith
  push_neg at hbig
  rcases F.eq_empty_or_nonempty with hF0 | ⟨q, hq⟩
  · rw [hF0, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨hqS, hqc⟩ := Finset.mem_filter.1 hq
  have hqs := mem_ccwHullSides.1 hqS
  set w := toC (sideDir q) with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_toC, norm_sideDir hqs.2.2.1]
  have hcover : F ⊆ sixRoots.biUnion (fun ζ => (ccwHullSides X).filter
      (fun p => ‖sideDir p - toC.symm (ζ * w)‖ ≤ 4 * ρ)) := by
    intro p hp
    obtain ⟨hpS, hpc⟩ := Finset.mem_filter.1 hp
    have hps := mem_ccwHullSides.1 hpS
    have hz1 : ‖toC (sideDir p)‖ = 1 := by rw [norm_toC, norm_sideDir hps.2.2.1]
    have h6 : ‖toC (sideDir p) ^ 6 - w ^ 6‖ ≤ 2 * ρ := by
      rw [hw, ← dir6_eq_pow_sideDir, ← dir6_eq_pow_sideDir,
        show dir6 (p.2 - p.1) - dir6 (q.2 - q.1) =
          (dir6 (p.2 - p.1) - c) - (dir6 (q.2 - q.1) - c) by ring]
      refine (norm_sub_le _ _).trans ?_
      linarith
    obtain ⟨ζ, hζ, hnear⟩ := sixth_root_near hz1 hw1 (by linarith) h6
    refine Finset.mem_biUnion.2 ⟨ζ, hζ, Finset.mem_filter.2 ⟨hpS, ?_⟩⟩
    rw [← norm_toC_sub_eq]; linarith
  have hpiece : ∀ ζ ∈ sixRoots, ((((ccwHullSides X).filter
      (fun p => ‖sideDir p - toC.symm (ζ * w)‖ ≤ 4 * ρ)).card : ℕ) : ℝ) ≤
        16 * (D * √(3 * δ) + D * (4 * ρ) / 2) := by
    intro ζ hζ
    have hn : ‖toC.symm (ζ * w)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_mul, norm_of_mem_sixRoots hζ, hw1, one_mul]
    exact card_sides_near_dir hX hR hn (by positivity) (by linarith)
  have hcard : (F.card : ℝ) ≤ 6 * (16 * (D * √(3 * δ) + D * (4 * ρ) / 2)) := by
    have h1 : (F.card : ℝ) ≤ ∑ ζ ∈ sixRoots, ((((ccwHullSides X).filter
        (fun p => ‖sideDir p - toC.symm (ζ * w)‖ ≤ 4 * ρ)).card : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h2 := Finset.sum_le_sum hpiece
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (sixRoots.card : ℝ) ≤ 6 := by exact_mod_cast card_sixRoots_le
    have h4 : 0 ≤ 16 * (D * √(3 * δ) + D * (4 * ρ) / 2) := by positivity
    nlinarith
  have hs3 : √(3 * δ) ≤ 2 * √δ := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this hsδ
  have : D * √(3 * δ) ≤ D * (2 * √δ) := mul_le_mul_of_nonneg_left hs3 hD.le
  nlinarith
theorem hull_direction_spread_of_round {X : Finset Plane} (hX : IsSeparated X)
    (h2 : 2 ≤ X.card) {O : Plane} {η δ : ℝ} (hR : RoundData X O (diam X) η δ)
    (Cs : Finset ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (((ccwHullSides X).filter (fun p => ∃ c ∈ Cs, ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)).card : ℝ) ≤
      192 * diam X * Cs.card * (√δ + ρ) := by
  have hsub : (ccwHullSides X).filter (fun p => ∃ c ∈ Cs, ‖dir6 (p.2 - p.1) - c‖ ≤ ρ) ⊆
      Cs.biUnion (fun c => (ccwHullSides X).filter (fun p => ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)) := by
    intro p hp
    obtain ⟨hpS, c, hc, hpc⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨hpS, hpc⟩⟩
  have h1 : (((ccwHullSides X).filter (fun p => ∃ c ∈ Cs, ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)).card : ℝ)
      ≤ ∑ c ∈ Cs, ((((ccwHullSides X).filter
        (fun p => ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)).card : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2' := Finset.sum_le_sum fun c (_ : c ∈ Cs) => card_sides_near_dir6 hX h2 hR c hρ
  rw [Finset.sum_const, nsmul_eq_mul] at h2'
  linarith
theorem hull_direction_spread_rate : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ X, IsOptimal n X →
    ∀ (Cs : Finset ℂ) (ρ : ℝ), 0 ≤ ρ →
      (((ccwHullSides X).filter (fun p => ∃ c ∈ Cs, ‖dir6 (p.2 - p.1) - c‖ ≤ ρ)).card : ℝ) ≤
        C * diam X * Cs.card * (ρ + diam X ^ (-(1 / 9 : ℝ))) := by
  refine ⟨1920, ?_⟩
  filter_upwards [eventually_ge_atTop 2, round_center_rate,
    tendsto_minDiam.eventually_ge_atTop (20 ^ 9)] with n hn hrc hD X hX Cs ρ hρ
  rw [← hX.diam_eq] at hD
  obtain ⟨O, hO⟩ := hrc X hX
  set D := diam X with hDdef
  have hD0 : 0 < D := by linarith
  set s := D ^ (1 / 9 : ℝ) with hs
  have hs9 : s ^ 9 = D := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hs0 : 0 < s := by positivity
  have hs20 : 20 ≤ s := by
    by_contra h; push_neg at h
    have : s ^ 9 < 20 ^ 9 := by gcongr
    linarith
  have h3 : D ^ (-(1 / 3 : ℝ)) = (s ^ 3)⁻¹ := by
    have : s ^ 3 = D ^ (1 / 3 : ℝ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
    rw [Real.rpow_neg hD0.le, this]
  have h9 : D ^ (-(1 / 9 : ℝ)) = s⁻¹ := by rw [Real.rpow_neg hD0.le]
  rw [h3] at hO
  rw [h9]
  set η := 40 * (s ^ 3)⁻¹ with hη
  set δ := 100 * (s ^ 2)⁻¹ with hδ
  have hsqδ : √δ = 10 * s⁻¹ := by
    rw [hδ, show (100 : ℝ) * (s ^ 2)⁻¹ = (10 * s⁻¹) ^ 2 by field_simp; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hη0 : 0 ≤ η := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
  have hηδ : η ≤ δ := by
    rw [hη, hδ, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [pow_pos hs0 2]
  have hηδ' : η ≤ δ * √δ / 25 := by
    rw [hsqδ, hη, hδ]
    have : 100 * (s ^ 2)⁻¹ * (10 * s⁻¹) / 25 = 40 * (s ^ 3)⁻¹ := by field_simp; ring
    exact this.ge
  have hηD40 : 40 ≤ η * D := by
    rw [hη, ← hs9]
    have : 40 * (s ^ 3)⁻¹ * s ^ 9 = 40 * s ^ 6 := by field_simp
    rw [this]
    have : 1 ≤ s ^ 6 := one_le_pow₀ (by linarith)
    linarith
  have hηD : 1 ≤ η * D := by linarith
  have hE : √3 / 2 * (deficitK * D) ≤ η * D ^ 2 := by
    have h3lt : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    unfold deficitK
    nlinarith [mul_le_mul_of_nonneg_right hηD40 hD0.le,
      mul_nonneg (sub_nonneg.2 h3lt.le) hD0.le]
  have hlat : π * D ^ 2 / 4 ≤ X.card * (√3 / 2) + √3 / 2 * (deficitK * D) := by
    have h := minDiam_sq_le n (by omega)
    rw [← hX.diam_eq] at h
    unfold aStar at h
    rw [le_div_iff₀ Real.pi_pos] at h
    rw [hX.1.1]
    linarith
  have hR : RoundData X O D η δ :=
    { ball := hO
      support := fun ν hν => exists_support_ge_sharp hX.1.2 hν hD0 hδ0 hδ1 hηδ' hηD hE hlat hO
      η_le := hηδ
      η_nonneg := hη0
      δ_le := by linarith
      D_pos := hD0 }
  have key := hull_direction_spread_of_round hX.1.2 (by rw [hX.1.1]; exact hn) hR Cs hρ
  rw [hsqδ] at key
  refine key.trans (le_of_eq_of_le rfl ?_)
  have : 0 ≤ D * Cs.card := by positivity
  have hsi : 0 ≤ s⁻¹ := by positivity
  nlinarith
end Erdos99
end
end HullSpread
section PropagationLedger
open scoped BigOperators Real
open Filter Topology
noncomputable section
namespace Erdos99
namespace Propagation
def markedCap (k : ℕ) : ℝ :=
  if k ≤ 6 then 2 else if k ≤ 8 then 3 else ((k : ℝ) - 4) - ((k : ℝ) - 8) / 4
def netAbsorbed (k a : ℕ) : ℝ :=
  (a : ℝ) - (if k = 5 ∧ 2 ≤ a then 1 else 0) - (if k = 7 ∧ 3 ≤ a then 1 else 0)
def emitted (k a : ℕ) : ℕ := if (k = 5 ∧ 2 ≤ a) ∨ (k = 7 ∧ 3 ≤ a) then 1 else 0
def faceNetCap (k : ℕ) : ℝ :=
  ((k : ℝ) - 4) - (if k = 7 then 1 else 0) - (if k = 8 then 1 else 0) - ((k - 8 : ℕ) : ℝ) / 4
lemma faceNetCap_five : faceNetCap 5 = 1 := by norm_num [faceNetCap]
lemma faceNetCap_six : faceNetCap 6 = 2 := by norm_num [faceNetCap]
lemma faceNetCap_seven : faceNetCap 7 = 2 := by norm_num [faceNetCap]
lemma faceNetCap_eight : faceNetCap 8 = 3 := by norm_num [faceNetCap]
lemma faceNetCap_of_nine_le {k : ℕ} (hk : 9 ≤ k) :
    faceNetCap k = ((k : ℝ) - 4) - ((k : ℝ) - 8) / 4 := by
  unfold faceNetCap
  rw [if_neg (by omega), if_neg (by omega), Nat.cast_sub (by omega)]
  push_cast; ring
lemma netAbsorbed_add_emitted (k a : ℕ) : netAbsorbed k a + emitted k a = a := by
  unfold netAbsorbed emitted
  by_cases h5 : k = 5 ∧ 2 ≤ a
  · have h7 : ¬ (k = 7 ∧ 3 ≤ a) := by omega
    simp [h5]
  · by_cases h7 : k = 7 ∧ 3 ≤ a
    · simp [h7]
    · simp [h5, h7]
lemma emitted_eq_zero {k a : ℕ} (hk : k ≠ 5 ∧ k ≠ 7) : emitted k a = 0 := by
  unfold emitted; rw [if_neg (by omega)]
theorem netAbsorbed_le_faceNetCap {k a : ℕ} (hk : 5 ≤ k) (ha : (a : ℝ) ≤ markedCap k) :
    netAbsorbed k a ≤ faceNetCap k := by
  unfold markedCap at ha
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ 9 ≤ k by omega) with rfl | rfl | rfl | rfl | h9
  · norm_num at ha
    have : a ≤ 2 := by exact_mod_cast ha
    rw [faceNetCap_five]; unfold netAbsorbed
    interval_cases a <;> norm_num
  · norm_num at ha
    rw [faceNetCap_six]; unfold netAbsorbed; norm_num; exact ha
  · norm_num at ha
    have : a ≤ 3 := by exact_mod_cast ha
    rw [faceNetCap_seven]; unfold netAbsorbed
    interval_cases a <;> norm_num
  · norm_num at ha
    rw [faceNetCap_eight]; unfold netAbsorbed; norm_num; exact ha
  · rw [if_neg (by omega), if_neg (by omega)] at ha
    rw [faceNetCap_of_nine_le h9]; unfold netAbsorbed
    rw [if_neg (by omega), if_neg (by omega)]; linarith
theorem sum_faceNetCap {ι : Type*} (s : Finset ι) (size : ι → ℕ) (hs : ∀ i ∈ s, 5 ≤ size i) :
    ∑ i ∈ s, faceNetCap (size i) =
      (∑ i ∈ s, ((size i - 4 : ℕ) : ℝ)) - (s.filter (fun i => size i = 7)).card
        - (s.filter (fun i => size i = 8)).card - (∑ i ∈ s, ((size i - 8 : ℕ) : ℝ)) / 4 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_div]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have := hs i hi
  unfold faceNetCap
  rw [Nat.cast_sub (by omega : 4 ≤ size i)]
  push_cast
  split_ifs <;> ring
lemma le_highIncidence {k : ℕ} (hk : 7 ≤ k) :
    (k : ℝ) ≤ 7 * (if k = 7 then 1 else 0) + 8 * (if k = 8 then 1 else 0) + 9 * ((k - 8 : ℕ) : ℝ) := by
  rcases (show k = 7 ∨ k = 8 ∨ 9 ≤ k by omega) with rfl | rfl | h9
  · norm_num
  · norm_num
  · rw [if_neg (by omega), if_neg (by omega), Nat.cast_sub (by omega)]
    have : (9 : ℝ) ≤ k := by exact_mod_cast h9
    push_cast; linarith
theorem sum_highIncidence_le {ι : Type*} (s : Finset ι) (size : ι → ℕ) :
    ∑ i ∈ s.filter (fun i => 7 ≤ size i), (size i : ℝ) ≤
      7 * (s.filter (fun i => size i = 7)).card + 8 * (s.filter (fun i => size i = 8)).card
        + 9 * ∑ i ∈ s, ((size i - 8 : ℕ) : ℝ) := by
  have h7 : (s.filter (fun i => size i = 7)) = (s.filter (fun i => 7 ≤ size i)).filter
      (fun i => size i = 7) := by
    rw [Finset.filter_filter]; congr 1; ext i; omega
  have h8 : (s.filter (fun i => size i = 8)) = (s.filter (fun i => 7 ≤ size i)).filter
      (fun i => size i = 8) := by
    rw [Finset.filter_filter]; congr 1; ext i; omega
  have hQ : ∑ i ∈ s.filter (fun i => 7 ≤ size i), ((size i - 8 : ℕ) : ℝ) ≤
      ∑ i ∈ s, ((size i - 8 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  rw [h7, h8, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  have key : ∑ i ∈ s.filter (fun i => 7 ≤ size i), (size i : ℝ) ≤
      ∑ i ∈ s.filter (fun i => 7 ≤ size i), (7 * (if size i = 7 then (1 : ℝ) else 0) +
        8 * (if size i = 8 then 1 else 0) + 9 * ((size i - 8 : ℕ) : ℝ)) :=
    Finset.sum_le_sum (fun i hi => le_highIncidence (Finset.mem_filter.1 hi).2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at key
  have hQ' : ∑ i ∈ s.filter (fun i => 7 ≤ size i), 9 * ((size i - 8 : ℕ) : ℝ) ≤
      9 * ∑ i ∈ s, ((size i - 8 : ℕ) : ℝ) := by rw [← Finset.mul_sum]; linarith
  linarith
theorem frontier_ge_of_ledger {u σ ρ Δ f₇ f₈ Q₉ Aface Acap Lost F Bsrc B₁ B₂ B₃ : ℝ}
    (hΔ : Δ = u - σ - ρ) (hcons : u - Bsrc ≤ Aface + Acap + Lost + F)
    (hface : Aface ≤ σ - f₇ - f₈ - Q₉ / 4 + B₁) (hcap : Acap ≤ 2 * ρ / 3 + B₂)
    (hlost : Lost ≤ B₃) :
    (Δ + ρ / 3 + f₇ + f₈ + Q₉ / 4) - (Bsrc + B₁ + B₂ + B₃) ≤ F := by
  subst hΔ; linarith
theorem conservation_S1 (K : ℕ) (F : ℕ → ℝ) {S B N : ℝ}
    (hF : ∀ j ∈ Finset.Icc 1 K, S - B ≤ F j) (hsum : ∑ j ∈ Finset.Icc 1 K, F j ≤ N) :
    K * S ≤ N + K * B := by
  have h := Finset.card_nsmul_le_sum (Finset.Icc 1 K) F (S - B) hF
  rw [Nat.card_Icc, nsmul_eq_mul] at h
  simp only [add_tsub_cancel_right] at h
  nlinarith
theorem stability_of_S1 {K : ℕ} (hK : 0 < K) {Δ ρ f₇ f₈ Q₉ N B D : ℝ}
    (hΔ : 0 ≤ Δ) (hρ : 0 ≤ ρ) (h7 : 0 ≤ f₇) (h8 : 0 ≤ f₈) (hQ : 0 ≤ Q₉)
    (hS1 : K * (Δ + ρ / 3 + f₇ + f₈ + Q₉ / 4) ≤ N + K * B) (hN : N ≤ π * D) :
    Δ ≤ π * D / K + B ∧ ρ / 3 ≤ π * D / K + B ∧ f₇ ≤ π * D / K + B ∧ f₈ ≤ π * D / K + B ∧
      Q₉ / 4 ≤ π * D / K + B := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hS : Δ + ρ / 3 + f₇ + f₈ + Q₉ / 4 ≤ π * D / K + B := by
    rw [div_add' _ _ _ hK'.ne', le_div_iff₀ hK']; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
theorem stability_eventually {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 8 * π / η < K) {B : ℝ → ℝ}
    (hB : Tendsto (fun D => B D / D) atTop (𝓝 0)) :
    ∀ᶠ D in atTop, π * D / K + B D ≤ η / 4 * D := by
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hev : ∀ᶠ D in atTop, B D / D < η / 8 := (tendsto_order.1 hB).2 _ (by positivity)
  filter_upwards [hev, eventually_gt_atTop 0] with D hD hD0
  rw [div_lt_iff₀ hD0] at hD
  have h1 : π / K < η / 8 := by
    rw [div_lt_iff₀ hK0]
    rw [div_lt_iff₀ hη] at hK
    nlinarith
  have h2 : π * D / K = π / K * D := by ring
  rw [h2]
  nlinarith
def scaleExp (j : ℕ) : ℝ := 1 / (20 * 4 ^ j)
lemma scaleExp_pos (j : ℕ) : 0 < scaleExp j := by unfold scaleExp; positivity
lemma scaleExp_le (j : ℕ) : scaleExp j ≤ 1 / 20 := by
  unfold scaleExp
  apply one_div_le_one_div_of_le (by norm_num)
  have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  linarith
lemma scaleExp_succ (j : ℕ) : scaleExp j = 4 * scaleExp (j + 1) := by
  unfold scaleExp; rw [pow_succ]; field_simp
lemma scaleExp_anti {i j : ℕ} (h : i ≤ j) : scaleExp j ≤ scaleExp i := by
  unfold scaleExp
  apply one_div_le_one_div_of_le (by positivity)
  have : (4 : ℝ) ^ i ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) h
  linarith
def triDet (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)
lemma triDet_move_first (p p' q r : ℝ × ℝ) :
    |triDet p q r - triDet p' q r| ≤ (|p.1 - p'.1| + |p.2 - p'.2|) * (|q.1 - r.1| + |q.2 - r.2|) := by
  have e : triDet p q r - triDet p' q r = (p.1 - p'.1) * (q.2 - r.2) - (p.2 - p'.2) * (q.1 - r.1) := by
    unfold triDet; ring
  rw [e]
  calc |(p.1 - p'.1) * (q.2 - r.2) - (p.2 - p'.2) * (q.1 - r.1)|
      ≤ |p.1 - p'.1| * |q.2 - r.2| + |p.2 - p'.2| * |q.1 - r.1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ _ := by
        have := abs_nonneg (p.1 - p'.1); have := abs_nonneg (p.2 - p'.2)
        have := abs_nonneg (q.1 - r.1); have := abs_nonneg (q.2 - r.2)
        nlinarith
lemma triDet_cycle (p q r : ℝ × ℝ) : triDet p q r = triDet q r p := by unfold triDet; ring
theorem triArea_perturb {p q r p' q' r' : ℝ × ℝ} {δ R : ℝ}
    (hp : |p.1 - p'.1| ≤ δ ∧ |p.2 - p'.2| ≤ δ) (hq : |q.1 - q'.1| ≤ δ ∧ |q.2 - q'.2| ≤ δ)
    (hr : |r.1 - r'.1| ≤ δ ∧ |r.2 - r'.2| ≤ δ)
    (hb : ∀ z ∈ ({p, q, r, p', q', r'} : Set (ℝ × ℝ)), |z.1| ≤ R ∧ |z.2| ≤ R) :
    |triDet p q r - triDet p' q' r'| ≤ 3 * (2 * δ) * (4 * R) := by
  have bd : ∀ z ∈ ({p, q, r, p', q', r'} : Set (ℝ × ℝ)), ∀ w ∈ ({p, q, r, p', q', r'} : Set (ℝ × ℝ)),
      |z.1 - w.1| + |z.2 - w.2| ≤ 4 * R := by
    intro z hz w hw
    obtain ⟨a1, a2⟩ := hb z hz; obtain ⟨b1, b2⟩ := hb w hw
    have := abs_sub z.1 w.1; have := abs_sub z.2 w.2
    linarith
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hp.1
  have m1 := triDet_move_first p p' q r
  have m2 := triDet_move_first q q' r p'
  have m3 := triDet_move_first r r' p' q'
  have b1 := bd q (by simp) r (by simp)
  have b2 := bd r (by simp) p' (by simp)
  have b3 := bd p' (by simp) q' (by simp)
  have e2 : triDet p' q r = triDet q r p' := triDet_cycle _ _ _
  have e2' : triDet p' q' r = triDet q' r p' := triDet_cycle _ _ _
  have e3 : triDet p' q' r = triDet r p' q' := by unfold triDet; ring
  have e3' : triDet p' q' r' = triDet r' p' q' := by unfold triDet; ring
  have c1 : |triDet p q r - triDet p' q r| ≤ (2 * δ) * (4 * R) :=
    m1.trans (mul_le_mul (by linarith [hp.1, hp.2]) b1 (by positivity) (by linarith))
  have c2 : |triDet p' q r - triDet p' q' r| ≤ (2 * δ) * (4 * R) := by
    rw [e2, e2']
    exact m2.trans (mul_le_mul (by linarith [hq.1, hq.2]) b2 (by positivity) (by linarith))
  have c3 : |triDet p' q' r - triDet p' q' r'| ≤ (2 * δ) * (4 * R) := by
    rw [e3, e3']
    exact m3.trans (mul_le_mul (by linarith [hr.1, hr.2]) b3 (by positivity) (by linarith))
  calc |triDet p q r - triDet p' q' r'|
      = |(triDet p q r - triDet p' q r) + (triDet p' q r - triDet p' q' r) +
          (triDet p' q' r - triDet p' q' r')| := by ring_nf
    _ ≤ |triDet p q r - triDet p' q r| + |triDet p' q r - triDet p' q' r| +
          |triDet p' q' r - triDet p' q' r'| := abs_add_three _ _ _
    _ ≤ _ := by linarith
theorem inscribed_sides_sq (x1 y1 x2 y2 x3 y3 R : ℝ) (h1 : x1^2 + y1^2 = R^2)
    (h2 : x2^2 + y2^2 = R^2) (h3 : x3^2 + y3^2 = R^2) :
    ((x1-x2)^2+(y1-y2)^2)*((x2-x3)^2+(y2-y3)^2)*((x3-x1)^2+(y3-y1)^2) =
      4*R^2*((x2-x1)*(y3-y1)-(x3-x1)*(y2-y1))^2 := by
  linear_combination (-3*R^2*x2^2 + 6*R^2*x2*x3 - 3*R^2*x3^2 + R^2*y2^2 - 2*R^2*y2*y3 + R^2*y3^2 + x1^2*x2^2 - 2*x1^2*x2*x3 + x1^2*x3^2 + x1^2*y2^2 - 2*x1^2*y2*y3 + x1^2*y3^2 - 2*x1*x2^3 + 2*x1*x2^2*x3 + 2*x1*x2*x3^2 - 2*x1*x2*y2^2 + 4*x1*x2*y2*y3 - 2*x1*x2*y3^2 - 2*x1*x3^3 - 2*x1*x3*y2^2 + 4*x1*x3*y2*y3 - 2*x1*x3*y3^2 + x2^4 - 2*x2^3*x3 + 2*x2^2*x3^2 + x2^2*y1^2 - 2*x2^2*y1*y2 - 2*x2^2*y1*y3 + 2*x2^2*y2^2 + 2*x2^2*y2*y3 + 2*x2^2*y3^2 - 2*x2*x3^3 - 2*x2*x3*y1^2 + 4*x2*x3*y1*y2 + 4*x2*x3*y1*y3 - 2*x2*x3*y2^2 - 8*x2*x3*y2*y3 - 2*x2*x3*y3^2 + x3^4 + x3^2*y1^2 - 2*x3^2*y1*y2 - 2*x3^2*y1*y3 + 2*x3^2*y2^2 + 2*x3^2*y2*y3 + 2*x3^2*y3^2 + y1^2*y2^2 - 2*y1^2*y2*y3 + y1^2*y3^2 - 2*y1*y2^3 + 2*y1*y2^2*y3 + 2*y1*y2*y3^2 - 2*y1*y3^3 + y2^4 + 2*y2^3*y3 - 6*y2^2*y3^2 + 2*y2*y3^3 + y3^4) * h1 + (2*R^4 - 4*R^2*x1^2 - 2*R^2*x1*x2 + 4*R^2*x1*x3 + R^2*x2^2 - 2*R^2*x2*x3 - R^2*x3^2 - 2*R^2*y1*y2 + R^2*y2^2 + 2*R^2*y2*y3 - 5*R^2*y3^2 + 4*x1^2*x2*x3 - 4*x1^2*y2*y3 + 8*x1^2*y3^2 - 2*x1*x2^2*x3 + 2*x1*x2*x3^2 + 4*x1*x2*y1*y3 - 2*x1*x2*y3^2 - 2*x1*x3^3 + 4*x1*x3*y1*y2 - 8*x1*x3*y1*y3 - 2*x1*x3*y2^2 + 4*x1*x3*y2*y3 - 2*x1*x3*y3^2 + x2^2*x3^2 - 2*x2^2*y1*y3 + x2^2*y3^2 - 2*x2*x3^3 + 4*x2*x3*y1*y3 - 2*x2*x3*y3^2 + x3^4 - 2*x3^2*y1*y2 + 2*x3^2*y1*y3 + x3^2*y2^2 - 2*x3^2*y2*y3 + 2*x3^2*y3^2 - 2*y1*y2^2*y3 + 2*y1*y2*y3^2 + 2*y1*y3^3 + y2^2*y3^2 - 2*y2*y3^3 + y3^4) * h2 + (-2*R^4 + 4*R^2*x1^2 + 2*R^2*x1*x2 - 4*R^2*x1*x3 + 4*R^2*x2^2 - 4*R^2*x2*x3 + 2*R^2*x3^2 + 2*R^2*y1*y2 + 2*R^2*y3^2 - 8*x1^2*x2^2 + 4*x1^2*x2*x3 - 4*x1^2*y2*y3 + 4*x1*x2^2*x3 - 2*x1*x2*x3^2 - 8*x1*x2*y1*y2 + 4*x1*x2*y1*y3 + 4*x1*x2*y2*y3 - 2*x1*x2*y3^2 + 4*x1*x3*y1*y2 - 4*x2^2*y1*y3 + 4*x2*x3*y1*y2 - 2*x3^2*y1*y2 - 2*y1*y2*y3^2) * h3
theorem triDet_inscribed_ge {p q r : ℝ × ℝ} {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (hp : p.1 ^ 2 + p.2 ^ 2 = R ^ 2) (hq : q.1 ^ 2 + q.2 ^ 2 = R ^ 2)
    (hr : r.1 ^ 2 + r.2 ^ 2 = R ^ 2)
    (hpq : s ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
    (hqr : s ^ 2 ≤ (q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2)
    (hrp : s ^ 2 ≤ (r.1 - p.1) ^ 2 + (r.2 - p.2) ^ 2) :
    s ^ 3 / (2 * R) ≤ |triDet p q r| := by
  have hid := inscribed_sides_sq p.1 p.2 q.1 q.2 r.1 r.2 R hp hq hr
  have h6 : (s ^ 3) ^ 2 ≤ (2 * R * |triDet p q r|) ^ 2 := by
    have e : (2 * R * |triDet p q r|) ^ 2 = 4 * R ^ 2 * triDet p q r ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [e]
    unfold triDet
    rw [← hid]
    have a1 : s ^ 2 * s ^ 2 ≤ ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2) :=
      mul_le_mul hpq hqr (by positivity) (by positivity)
    have a2 := mul_le_mul a1 hrp (by positivity) (by positivity)
    calc (s ^ 3) ^ 2 = s ^ 2 * s ^ 2 * s ^ 2 := by ring
      _ ≤ _ := a2
  have h3 : s ^ 3 ≤ 2 * R * |triDet p q r| :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h6
  rw [div_le_iff₀ (by positivity)]; linarith
end Propagation
end Erdos99
end
end PropagationLedger
end
