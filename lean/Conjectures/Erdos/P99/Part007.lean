import Mathlib
import Conjectures.Erdos.P99.Part003
import Conjectures.Erdos.P99.Part006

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

section -- SkeletonChain.SkeletonSecondOrderB#s1
namespace E99.SecondOrder
section FacetLinksProof
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι : Type*}
lemma perp_two_smul (a e d : Space3) (ha : inner ℝ a d = 0) (he : inner ℝ e d = 0) :
    ‖cross3 a e‖ ^ 2 • d = inner ℝ (cross3 a e) d • cross3 a e := by
  rw [norm_cross3_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [inner_eq_coords] at ha he
  ext k
  simp only [PiLp.smul_apply, smul_eq_mul, inner_eq_coords]
  fin_cases k
  · simp only [Fin.zero_eta, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination ((e 0 * e 0 + e 1 * e 1 + e 2 * e 2) * a 0 -
      (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * e 0) * ha +
      ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * e 0 - (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * a 0) * he
  · simp only [Fin.mk_one, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination ((e 0 * e 0 + e 1 * e 1 + e 2 * e 2) * a 1 -
      (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * e 1) * ha +
      ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * e 1 - (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * a 1) * he
  · simp only [Fin.reduceFinMk, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination ((e 0 * e 0 + e 1 * e 1 + e 2 * e 2) * a 2 -
      (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * e 2) * ha +
      ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * e 2 - (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * a 2) * he
lemma gram_edge_identity {ui uj ub y : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) :
    (1 - inner ℝ ui uj ^ 2) * (inner ℝ ub y - inner ℝ ui ub * inner ℝ ui y) -
      (inner ℝ uj ub - inner ℝ ui uj * inner ℝ ui ub) * (inner ℝ uj y - inner ℝ ui uj * inner ℝ ui y) =
      vol3 ui uj ub * vol3 y ui uj := by
  have hA : inner ℝ ui ui = 1 := by rw [real_inner_self_eq_norm_sq, hui]; norm_num
  have hB : inner ℝ uj uj = 1 := by rw [real_inner_self_eq_norm_sq, huj]; norm_num
  rw [inner_eq_coords] at hA hB
  simp only [inner_eq_coords, vol3]
  linear_combination (-((uj 0 * uj 0 + uj 1 * uj 1 + uj 2 * uj 2) *
      (ub 0 * y 0 + ub 1 * y 1 + ub 2 * y 2) -
      (uj 0 * y 0 + uj 1 * y 1 + uj 2 * y 2) * (ub 0 * uj 0 + ub 1 * uj 1 + ub 2 * uj 2))) * hA +
    (-((ub 0 * y 0 + ub 1 * y 1 + ub 2 * y 2) -
      (ui 0 * y 0 + ui 1 * y 1 + ui 2 * y 2) * (ub 0 * ui 0 + ub 1 * ui 1 + ub 2 * ui 2))) * hB
lemma edge_half_right {ui uj ub y : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) {θ : ℝ}
    (hs : Real.sin θ ≠ 0) (hnd : inner ℝ ui uj ^ 2 < 1) (hnd' : inner ℝ ui ub ^ 2 < 1)
    (hsin : Real.sin θ * (√(1 - inner ℝ ui uj ^ 2) * √(1 - inner ℝ ui ub ^ 2)) = vol3 ui uj ub)
    (hcos : Real.cos θ * (√(1 - inner ℝ ui uj ^ 2) * √(1 - inner ℝ ui ub ^ 2)) =
      inner ℝ uj ub - inner ℝ ui uj * inner ℝ ui ub) :
    ((inner ℝ ub y - inner ℝ ui ub * inner ℝ ui y) / √(1 - inner ℝ ui ub ^ 2) -
      (inner ℝ uj y - inner ℝ ui uj * inner ℝ ui y) / √(1 - inner ℝ ui uj ^ 2) * Real.cos θ) /
        Real.sin θ = vol3 y ui uj / √(1 - inner ℝ ui uj ^ 2) := by
  set sj := √(1 - inner ℝ ui uj ^ 2) with hsj_def
  set sb := √(1 - inner ℝ ui ub ^ 2) with hsb_def
  have hsj : 0 < sj := Real.sqrt_pos.2 (by linarith)
  have hsb : 0 < sb := Real.sqrt_pos.2 (by linarith)
  have hsj2 : sj ^ 2 = 1 - inner ℝ ui uj ^ 2 := Real.sq_sqrt (by linarith)
  have hV : vol3 ui uj ub ≠ 0 := by
    rw [← hsin]; exact mul_ne_zero hs (mul_ne_zero hsj.ne' hsb.ne')
  have hsθ : Real.sin θ = vol3 ui uj ub / (sj * sb) := by
    rw [eq_div_iff (mul_ne_zero hsj.ne' hsb.ne')]; exact hsin
  have hcθ : Real.cos θ = (inner ℝ uj ub - inner ℝ ui uj * inner ℝ ui ub) / (sj * sb) := by
    rw [eq_div_iff (mul_ne_zero hsj.ne' hsb.ne')]; exact hcos
  have key := gram_edge_identity (ub := ub) (y := y) hui huj
  rw [← hsj2] at key
  rw [hsθ, hcθ]
  field_simp
  linear_combination key
lemma edge_half_left {ui uj ua y : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) {θ : ℝ}
    (hs : Real.sin θ ≠ 0) (hnd : inner ℝ ui uj ^ 2 < 1) (hnd' : inner ℝ ui ua ^ 2 < 1)
    (hsin : Real.sin θ * (√(1 - inner ℝ ui ua ^ 2) * √(1 - inner ℝ ui uj ^ 2)) = vol3 ui ua uj)
    (hcos : Real.cos θ * (√(1 - inner ℝ ui ua ^ 2) * √(1 - inner ℝ ui uj ^ 2)) =
      inner ℝ ua uj - inner ℝ ui ua * inner ℝ ui uj) :
    ((inner ℝ ua y - inner ℝ ui ua * inner ℝ ui y) / √(1 - inner ℝ ui ua ^ 2) -
      (inner ℝ uj y - inner ℝ ui uj * inner ℝ ui y) / √(1 - inner ℝ ui uj ^ 2) * Real.cos θ) /
        Real.sin θ = -vol3 y ui uj / √(1 - inner ℝ ui uj ^ 2) := by
  set sj := √(1 - inner ℝ ui uj ^ 2) with hsj_def
  set sa := √(1 - inner ℝ ui ua ^ 2) with hsa_def
  have hsj : 0 < sj := Real.sqrt_pos.2 (by linarith)
  have hsa : 0 < sa := Real.sqrt_pos.2 (by linarith)
  have hsj2 : sj ^ 2 = 1 - inner ℝ ui uj ^ 2 := Real.sq_sqrt (by linarith)
  have hV : vol3 ui ua uj ≠ 0 := by
    rw [← hsin]; exact mul_ne_zero hs (mul_ne_zero hsa.ne' hsj.ne')
  have hsθ : Real.sin θ = vol3 ui ua uj / (sa * sj) := by
    rw [eq_div_iff (mul_ne_zero hsa.ne' hsj.ne')]; exact hsin
  have hcθ : Real.cos θ = (inner ℝ ua uj - inner ℝ ui ua * inner ℝ ui uj) / (sa * sj) := by
    rw [eq_div_iff (mul_ne_zero hsa.ne' hsj.ne')]; exact hcos
  have key := gram_edge_identity (ub := ua) (y := y) hui huj
  rw [← hsj2, real_inner_comm ua uj] at key
  have hswap : vol3 ui uj ua = -vol3 ui ua uj := by unfold vol3; ring
  rw [hswap] at key
  rw [hsθ, hcθ]
  field_simp
  linear_combination key
lemma facet_inter_diam {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} (hu : ∀ i ∈ S, ‖u i‖ = 1)
    {i j a b : ι} (hi : i ∈ S) (hj : j ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hnd : inner ℝ (u i) (u j) ^ 2 < 1) {xm xp : Space3}
    (hxm : xm ∈ polyK S u h) (hxmi : inner ℝ (u i) xm = h i) (hxmj : inner ℝ (u j) xm = h j)
    (hxma : inner ℝ (u a) xm = h a)
    (hxp : xp ∈ polyK S u h) (hxpi : inner ℝ (u i) xp = h i) (hxpj : inner ℝ (u j) xp = h j)
    (hxpb : inner ℝ (u b) xp = h b)
    (hva : 0 < vol3 (u i) (u a) (u j)) (hvb : 0 < vol3 (u i) (u j) (u b)) :
    Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) =
        vol3 (xp - xm) (u i) (u j) / √(1 - inner ℝ (u i) (u j) ^ 2) ∧
      0 ≤ vol3 (xp - xm) (u i) (u j) ∧
      xp - xm = (vol3 (xp - xm) (u i) (u j) / (1 - inner ℝ (u i) (u j) ^ 2)) •
        cross3 (u i) (u j) := by
  set A := cross3 (u i) (u j) with hA_def
  set s2 := 1 - inner ℝ (u i) (u j) ^ 2 with hs2_def
  have hs2pos : 0 < s2 := by linarith
  have hA2 : ‖A‖ ^ 2 = s2 := by rw [hA_def, norm_cross3_sq, hu i hi, hu j hj]; ring
  have hperp : ∀ d, inner ℝ (u i) d = 0 → inner ℝ (u j) d = 0 → d = (inner ℝ A d / s2) • A := by
    intro d h1 h2
    have := perp_two_smul (u i) (u j) d h1 h2
    rw [← hA_def, hA2] at this
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hs2pos.ne', one_smul]
  have hvolA : ∀ x, vol3 x (u i) (u j) = inner ℝ A x := by
    intro x; rw [hA_def, inner_cross3]; exact (vol3_cyc x (u i) (u j)).symm
  have hAb : inner ℝ (u b) A = vol3 (u i) (u j) (u b) := by
    rw [real_inner_comm, hA_def, inner_cross3]
  have hAa : inner ℝ (u a) A = -vol3 (u i) (u a) (u j) := by
    rw [real_inner_comm, hA_def, inner_cross3]; unfold vol3; ring
  set W := vol3 (xp - xm) (u i) (u j) with hW_def
  have hd0 : xp - xm = (W / s2) • A := by
    rw [hW_def, hvolA]
    exact hperp _ (by rw [inner_sub_right, hxpi, hxmi, sub_self])
      (by rw [inner_sub_right, hxpj, hxmj, sub_self])
  have hWnn : 0 ≤ W := by
    have h1 : 0 ≤ inner ℝ (u b) (xp - xm) := by
      rw [inner_sub_right, hxpb]; linarith [hxm b hb]
    rw [hd0, inner_smul_right, hAb] at h1
    have := nonneg_of_mul_nonneg_left h1 hvb
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => by linarith [h.2])
  have hseg : polyFacet S u h i ∩ polyFacet S u h j = segment ℝ xm xp := by
    rw [segment_eq_image']
    ext y
    constructor
    · rintro ⟨⟨hyK, hyi⟩, ⟨-, hyj⟩⟩
      set μ := inner ℝ A (y - xm) / s2 with hμ
      have hy : y - xm = μ • A := hperp _ (by rw [inner_sub_right, hyi, hxmi, sub_self])
        (by rw [inner_sub_right, hyj, hxmj, sub_self])
      have hμ0 : 0 ≤ μ := by
        have h1 : inner ℝ (u a) (y - xm) ≤ 0 := by
          rw [inner_sub_right, hxma]; linarith [hyK a ha]
        rw [hy, inner_smul_right, hAa] at h1
        nlinarith
      have hμ1 : μ ≤ W / s2 := by
        have h1 : inner ℝ (u b) (y - xp) ≤ 0 := by
          rw [inner_sub_right, hxpb]; linarith [hyK b hb]
        have : y - xp = (μ - W / s2) • A := by
          rw [sub_smul, ← hy, ← hd0]; abel
        rw [this, inner_smul_right, hAb] at h1
        nlinarith
      by_cases hW0 : W = 0
      · refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
        have : μ = 0 := by rw [hW0, zero_div] at hμ1; linarith
        rw [this, zero_smul, sub_eq_zero] at hy
        simp [hy]
      · have hWpos : 0 < W / s2 := div_pos (lt_of_le_of_ne hWnn (Ne.symm hW0)) hs2pos
        refine ⟨μ / (W / s2), ⟨div_nonneg hμ0 hWpos.le, (div_le_one hWpos).2 hμ1⟩, ?_⟩
        simp only
        rw [hd0, smul_smul, div_mul_cancel₀ _ hWpos.ne', ← hy]
        abel
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hlin : ∀ k, inner ℝ (u k) (xm + t • (xp - xm)) =
          (1 - t) * inner ℝ (u k) xm + t * inner ℝ (u k) xp := by
        intro k; rw [inner_add_right, inner_smul_right, inner_sub_right]; ring
      have hK : xm + t • (xp - xm) ∈ polyK S u h := by
        intro k hk
        rw [hlin]
        have := hxm k hk; have := hxp k hk
        nlinarith
      refine ⟨⟨hK, ?_⟩, ⟨hK, ?_⟩⟩
      · rw [hlin, hxmi, hxpi]; ring
      · rw [hlin, hxmj, hxpj]; ring
  refine ⟨?_, hWnn, hd0⟩
  rw [hseg, ← convexHull_pair, convexHull_diam, Metric.diam_pair, dist_comm, dist_eq_norm, hd0,
    norm_smul, Real.norm_of_nonneg (div_nonneg hWnn hs2pos.le)]
  have hAn : ‖A‖ = √s2 := by rw [← hA2, Real.sqrt_sq (norm_nonneg _)]
  rw [hAn]
  have hsq : √s2 ^ 2 = s2 := Real.sq_sqrt hs2pos.le
  have hsqpos : 0 < √s2 := Real.sqrt_pos.2 hs2pos
  rw [eq_div_iff hsqpos.ne', mul_assoc, ← sq, hsq, div_mul_cancel₀ _ hs2pos.ne']
lemma not_present_comb {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hfac : FacetsPresent S u h) (hu : ∀ i ∈ S, ‖u i‖ = 1) {k a b : ι} (hk : k ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hka : k ≠ a) (hkb : k ≠ b) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcomb : u k = α • u a + β • u b) {y : Space3} (hyk : inner ℝ (u k) y = h k)
    (hya : inner ℝ (u a) y = h a) (hyb : inner ℝ (u b) y = h b) : False := by
  obtain ⟨x, hxk, hxo⟩ := hfac k hk
  have hxa := hxo a ha (Ne.symm hka)
  have hxb := hxo b hb (Ne.symm hkb)
  have e1 : inner ℝ (u k) x = α * inner ℝ (u a) x + β * inner ℝ (u b) x := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e2 : h k = α * h a + β * h b := by
    rw [← hyk, ← hya, ← hyb, hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hc
    push_neg at hc
    have := hu k hk
    rw [hcomb, hc.1, hc.2, zero_smul, zero_smul, add_zero, norm_zero] at this
    exact zero_ne_one this
  rcases hne with h1 | h1
  · have : 0 < α := lt_of_le_of_ne hα (Ne.symm h1)
    nlinarith
  · have : 0 < β := lt_of_le_of_ne hβ (Ne.symm h1)
    nlinarith
lemma facet_inter_subsingleton {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hfac : FacetsPresent S u h) {i j a b : ι} (hi : i ∈ S)
    (hj : j ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hji : j ≠ i) (hja : j ≠ a) (hjb : j ≠ b)
    (hai : a ≠ i) (hbi : b ≠ i) (hV : vol3 (u i) (u a) (u b) ≠ 0) {x : Space3}
    (hx : x ∈ polyK S u h) (hxi : inner ℝ (u i) x = h i) (hxa : inner ℝ (u a) x = h a)
    (hxb : inner ℝ (u b) x = h b) {γ α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcomb : u j = γ • u i + α • u a + β • u b) :
    (polyFacet S u h i ∩ polyFacet S u h j).Subsingleton := by
  have hlin : ∀ y, inner ℝ (u j) y =
      γ * inner ℝ (u i) y + α * inner ℝ (u a) y + β * inner ℝ (u b) y := by
    intro y
    rw [hcomb, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  have key : ∀ y ∈ polyFacet S u h i ∩ polyFacet S u h j,
      α * (h a - inner ℝ (u a) y) = 0 ∧ β * (h b - inner ℝ (u b) y) = 0 := by
    rintro y ⟨⟨hyK, hyi⟩, ⟨-, hyj⟩⟩
    have h1 := hlin y
    have h2 := hlin x
    have h3 := hx j hj
    have h4 : 0 ≤ α * (h a - inner ℝ (u a) y) := mul_nonneg hα (by linarith [hyK a ha])
    have h5 : 0 ≤ β * (h b - inner ℝ (u b) y) := mul_nonneg hβ (by linarith [hyK b hb])
    rw [hyj, hyi] at h1
    rw [hxi, hxa, hxb] at h2
    constructor <;> nlinarith
  rintro y1 hy1 y2 hy2
  obtain ⟨⟨hy1K, hy1i⟩, ⟨-, hy1j⟩⟩ := hy1
  obtain ⟨⟨hy2K, hy2i⟩, ⟨-, hy2j⟩⟩ := hy2
  have k1 := key y1 ⟨⟨hy1K, hy1i⟩, ⟨hy1K, hy1j⟩⟩
  have k2 := key y2 ⟨⟨hy2K, hy2i⟩, ⟨hy2K, hy2j⟩⟩
  by_cases hα0 : α = 0 <;> by_cases hβ0 : β = 0
  ·
    exfalso
    rw [hα0, hβ0, zero_smul, zero_smul, add_zero, add_zero] at hcomb
    by_cases hγ : 0 ≤ γ
    · exact not_present_comb hfac hu hj hi hi hji hji hγ (le_refl 0)
        (by rw [hcomb, zero_smul, add_zero]) hy1j hy1i hy1i
    · push_neg at hγ
      obtain ⟨w, hwi, hwo⟩ := hfac i hi
      have hw := hwo j hj hji
      rw [hcomb, real_inner_smul_left, hwi] at hw
      rw [hcomb, real_inner_smul_left, hy1i] at hy1j
      linarith
  ·
    exfalso
    have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hy1b : inner ℝ (u b) y1 = h b := by
      have := k1.2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hβ0
      · linarith
    rw [hα0, zero_smul, add_zero] at hcomb
    by_cases hγ : 0 ≤ γ
    · exact not_present_comb hfac hu hj hi hb hji hjb hγ hβ hcomb hy1j hy1i hy1b
    · push_neg at hγ
      refine not_present_comb hfac hu hb hj hi (Ne.symm hjb) hbi (α := 1 / β) (β := -γ / β)
        (by positivity) (div_nonneg (by linarith) hβ) ?_ hy1b hy1j hy1i
      rw [hcomb, smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ hβ0, one_smul, add_comm, ← add_assoc, ← add_smul]
      have : -γ / β + β⁻¹ * γ = 0 := by field_simp; ring
      rw [this, zero_smul, zero_add]
  ·
    exfalso
    have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hy1a : inner ℝ (u a) y1 = h a := by
      have := k1.1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hα0
      · linarith
    rw [hβ0, zero_smul, add_zero] at hcomb
    by_cases hγ : 0 ≤ γ
    · exact not_present_comb hfac hu hj hi ha hji hja hγ hα hcomb hy1j hy1i hy1a
    · push_neg at hγ
      refine not_present_comb hfac hu ha hj hi (Ne.symm hja) hai (α := 1 / α) (β := -γ / α)
        (by positivity) (div_nonneg (by linarith) hα) ?_ hy1a hy1j hy1i
      rw [hcomb, smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ hα0, one_smul, add_comm, ← add_assoc, ← add_smul]
      have : -γ / α + α⁻¹ * γ = 0 := by field_simp; ring
      rw [this, zero_smul, zero_add]
  ·
    have ha1 : inner ℝ (u a) y1 = h a := by
      rcases mul_eq_zero.1 k1.1 with h | h
      · exact absurd h hα0
      · linarith
    have ha2 : inner ℝ (u a) y2 = h a := by
      rcases mul_eq_zero.1 k2.1 with h | h
      · exact absurd h hα0
      · linarith
    have hb1 : inner ℝ (u b) y1 = h b := by
      rcases mul_eq_zero.1 k1.2 with h | h
      · exact absurd h hβ0
      · linarith
    have hb2 : inner ℝ (u b) y2 = h b := by
      rcases mul_eq_zero.1 k2.2 with h | h
      · exact absurd h hβ0
      · linarith
    set d := y2 - y1 with hd
    have hdi : inner ℝ (u i) d = 0 := by rw [hd, inner_sub_right, hy1i, hy2i, sub_self]
    have hda : inner ℝ (u a) d = 0 := by rw [hd, inner_sub_right, ha1, ha2, sub_self]
    have hdb : inner ℝ (u b) d = 0 := by rw [hd, inner_sub_right, hb1, hb2, sub_self]
    have hp := perp_two_smul (u i) (u a) d hdi hda
    have hAb : inner ℝ (u b) (cross3 (u i) (u a)) = vol3 (u i) (u a) (u b) := by
      rw [real_inner_comm, inner_cross3]
    have h1 := congrArg (fun v => inner ℝ (u b) v) hp
    simp only [inner_smul_right, hdb, mul_zero, hAb] at h1
    have h2 : inner ℝ (cross3 (u i) (u a)) d = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h hV
    rw [h2, zero_smul] at hp
    have hA : cross3 (u i) (u a) ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hAb; exact hV hAb.symm
    have hA2 : ‖cross3 (u i) (u a)‖ ^ 2 ≠ 0 := by positivity
    have := (smul_eq_zero.1 hp).resolve_left hA2
    rw [hd, sub_eq_zero] at this
    exact this.symm
lemma inner_cross3_cross3 (a b v : Space3) :
    inner ℝ (cross3 a b) (cross3 a v) =
      inner ℝ a a * inner ℝ b v - inner ℝ a v * inner ℝ a b := by
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
lemma mod_pred_succ {k m : ℕ} (hm : m < k) : ((m + 1) % k + k - 1) % k = m := by
  rcases Nat.lt_or_ge (m + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h, show m + 1 + k - 1 = m + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hm]
  · have : m + 1 = k := by omega
    rw [this, Nat.mod_self, show 0 + k - 1 = m by omega, Nat.mod_eq_of_lt hm]
lemma succ_mod_pred {k m : ℕ} (hm : m < k) : ((m + k - 1) % k + 1) % k = m := by
  have hk : 0 < k := by omega
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    rw [show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (show k - 1 < k by omega),
      Nat.sub_add_cancel hk, Nat.mod_self]
  · rw [show m + k - 1 = (m - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : m - 1 < k), Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hm]
lemma sum_range_pred_mod (k : ℕ) (G : ℕ → ℝ) :
    ∑ m ∈ range k, G ((m + k - 1) % k) = ∑ m ∈ range k, G m := by
  rw [← sum_range_succ_mod k (fun m => G ((m + k - 1) % k))]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mod_pred_succ (Finset.mem_range.1 hm)]
lemma polyForm_eq_polyBilin (k : ℕ) (θ p : ℕ → ℝ) : polyForm k θ p = polyBilin k θ p p := by
  unfold polyForm polyBilin
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold edgeForm edgeBilin
  ring
lemma facet_area_pos {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hfac : FacetsPresent S u h) {i : ι} (hi : i ∈ S) (c0 : Space3) {k : ℕ}
    {nbr : ι → ℕ → ι} {θ : ℕ → ℝ} (hk : 0 < k) (x : ℕ → Space3)
    (hxi : ∀ m < k, inner ℝ (u i) (x m) = h i)
    (hxj : ∀ m < k, inner ℝ (u (nbr i m)) (x m) = h (nbr i m))
    (hxb : ∀ m < k, inner ℝ (u (nbr i ((m + 1) % k))) (x m) = h (nbr i ((m + 1) % k)))
    (hmem : ∀ m < k, nbr i m ∈ S.erase i)
    (hnd : ∀ m < k, inner ℝ (u i) (u (nbr i m)) ^ 2 < 1)
    (hlen : ∀ m < k, edgeLen k θ (linkSupport u nbr i (fun l => h l - inner ℝ (u l) c0)) m =
      vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)) /
        √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2))
    (hW : ∀ m < k, 0 ≤ vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)))
    (hdir : ∀ m < k, x m - x ((m + k - 1) % k) =
      (vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)) /
        (1 - inner ℝ (u i) (u (nbr i m)) ^ 2)) • cross3 (u i) (u (nbr i m)))
    (hsec : ∀ d : Space3, ∃ m < k, ∃ γ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      d = γ • u i + α • u (nbr i m) + β • u (nbr i ((m + 1) % k))) :
    0 < polyForm k θ (linkSupport u nbr i (fun l => h l - inner ℝ (u l) c0)) := by
  set h' : ι → ℝ := fun l => h l - inner ℝ (u l) c0 with hh'
  set p := linkSupport u nbr i h' with hp
  have haa : inner ℝ (u i) (u i) = 1 := by rw [real_inner_self_eq_norm_sq, hu i hi]; norm_num
  obtain ⟨w, hwi, hwo⟩ := hfac i hi
  set v := w - c0 with hv
  set z := cross3 (u i) v with hz
  set c : ℕ → ℝ := fun m => inner ℝ (u i) (u (nbr i m)) with hc
  set W : ℕ → ℝ := fun m => vol3 (x m - x ((m + k - 1) % k)) (u i) (u (nbr i m)) with hWdef
  set lam : ℕ → ℝ := fun m => W m / (1 - c m ^ 2) with hlam
  have hs2 : ∀ m < k, 0 < 1 - c m ^ 2 := fun m hm => by simp only [hc]; linarith [hnd m hm]
  have hjS : ∀ m < k, nbr i m ∈ S := fun m hm => (Finset.mem_erase.1 (hmem m hm)).2
  have hji : ∀ m < k, nbr i m ≠ i := fun m hm => (Finset.mem_erase.1 (hmem m hm)).1
  have hgap : ∀ m < k, 0 < h (nbr i m) - inner ℝ (u (nbr i m)) w := fun m hm => by
    have := hwo (nbr i m) (hjS m hm) (hji m hm); linarith
  have hterm : ∀ m < k, edgeLen k θ p m * p m =
      lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) +
        inner ℝ (x m - x ((m + k - 1) % k)) z := by
    intro m hm
    have hsq : √(1 - c m ^ 2) ^ 2 = 1 - c m ^ 2 := Real.sq_sqrt (hs2 m hm).le
    have hspos : 0 < √(1 - c m ^ 2) := Real.sqrt_pos.2 (hs2 m hm)
    have hz' : inner ℝ (x m - x ((m + k - 1) % k)) z =
        lam m * (inner ℝ (u (nbr i m)) v - c m * inner ℝ (u i) v) := by
      rw [hdir m hm, real_inner_smul_left, hz, inner_cross3_cross3, haa]
      simp only [hlam, hWdef, hc]
      ring
    rw [hlen m hm, hz']
    have e2 : lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) +
        lam m * (inner ℝ (u (nbr i m)) v - c m * inner ℝ (u i) v) =
        lam m * (h' (nbr i m) - c m * h' i) := by
      simp only [hh', hv, inner_sub_right, hwi]; ring
    rw [e2]
    show W m / √(1 - c m ^ 2) * ((h' (nbr i m) - c m * h' i) / √(1 - c m ^ 2)) =
      lam m * (h' (nbr i m) - c m * h' i)
    rw [div_mul_div_comm, ← sq, hsq]
    simp only [hlam]
    ring
  have hsumz : ∑ m ∈ range k, inner ℝ (x m - x ((m + k - 1) % k)) z = 0 := by
    simp only [inner_sub_left, Finset.sum_sub_distrib]
    rw [sum_range_pred_mod k (fun m => inner ℝ (x m) z), sub_self]
  have hpf : polyForm k θ p =
      ∑ m ∈ range k, lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) := by
    rw [polyForm_eq_polyBilin, polyBilin_eq_sum_edgeLen,
      Finset.sum_congr rfl fun m hm => hterm m (Finset.mem_range.1 hm), Finset.sum_add_distrib,
      hsumz, add_zero]
  have hlam0 : ∀ m < k, 0 ≤ lam m := fun m hm => div_nonneg (hW m hm) (hs2 m hm).le
  rw [hpf]
  by_contra hcon
  push_neg at hcon
  have hzero : ∀ m < k, lam m = 0 := by
    intro m hm
    have hle := Finset.sum_eq_zero_iff_of_nonneg
      (s := range k) (f := fun m => lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w))
      (fun m hm => mul_nonneg (hlam0 m (Finset.mem_range.1 hm)) (hgap m (Finset.mem_range.1 hm)).le)
    have hsum0 : ∑ m ∈ range k, lam m * (h (nbr i m) - inner ℝ (u (nbr i m)) w) = 0 :=
      le_antisymm hcon (Finset.sum_nonneg fun m hm =>
        mul_nonneg (hlam0 m (Finset.mem_range.1 hm)) (hgap m (Finset.mem_range.1 hm)).le)
    have := hle.1 hsum0 m (Finset.mem_range.2 hm)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (hgap m hm).ne'
  have hstep : ∀ m < k, x m = x ((m + k - 1) % k) := by
    intro m hm
    have := hdir m hm
    have h0 : W m / (1 - c m ^ 2) = 0 := hzero m hm
    simp only [hWdef, hc] at h0
    rw [h0, zero_smul, sub_eq_zero] at this
    exact this
  have hall : ∀ m < k, x m = x 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [hstep (n + 1) hn, show n + 1 + k - 1 = n + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : n < k)]
      exact ih (by omega)
  obtain ⟨m, hm, γ, α, β, hα, hβ, hd⟩ := hsec (w - x 0)
  have hm1 : (m + 1) % k < k := Nat.mod_lt _ hk
  have hda : inner ℝ (u (nbr i m)) (w - x 0) < 0 := by
    rw [inner_sub_right, ← hall m hm, hxj m hm]; linarith [hgap m hm]
  have hdb : inner ℝ (u (nbr i ((m + 1) % k))) (w - x 0) < 0 := by
    rw [inner_sub_right, ← hall m hm, hxb m hm]; linarith [hgap _ hm1]
  have hdi : inner ℝ (u i) (w - x 0) = 0 := by
    rw [inner_sub_right, hwi, hxi 0 hk, sub_self]
  have hnorm : ‖w - x 0‖ ^ 2 = α * inner ℝ (u (nbr i m)) (w - x 0) +
      β * inner ℝ (u (nbr i ((m + 1) % k))) (w - x 0) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [hd]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hdi]
    ring
  have h1 : ‖w - x 0‖ ^ 2 ≤ 0 := by
    rw [hnorm]
    have := mul_nonpos_of_nonneg_of_nonpos hα hda.le
    have := mul_nonpos_of_nonneg_of_nonpos hβ hdb.le
    linarith
  have h2 : w - x 0 = 0 := by
    have := sq_nonneg ‖w - x 0‖
    exact norm_eq_zero.1 (by nlinarith)
  rw [h2, inner_zero_right] at hda
  exact lt_irrefl _ hda
lemma vol3_sub_left (a b c d : Space3) : vol3 (a - b) c d = vol3 a c d - vol3 b c d := by
  simp only [vol3, PiLp.sub_apply]; ring
theorem polytope_facetLinks_proof {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ h' : ι → ℝ, (∀ i ∈ S, 0 < h' i) ∧
      ∃ (k : ι → ℕ) (nbr : ι → ℕ → ι) (θ : ι → ℕ → ℝ) (T : Finset (ι × ι × ι)),
        (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧ LinkData S u k nbr θ T ∧
        (∀ i ∈ S, ∀ m < k i, nbr i m ∈ S.erase i) ∧
        (∀ i ∈ S, ∀ m < k i, ∀ m' < k i, nbr i m = nbr i m' → m = m') ∧
        (∀ i ∈ S, ∀ m < k i, edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m))) ∧
        (∀ i ∈ S, ∀ j ∈ S.erase i, (∀ m < k i, nbr i m ≠ j) →
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) = 0) ∧
        (∀ i ∈ S, 0 < polyForm (k i) (θ i) (linkSupport u nbr i h')) := by
  obtain ⟨c0, T, hc0, hfan, hused, hvert⟩ := polytope_refined_fan hu hbdd hfac
  choose! vx hvxK hvx using hvert
  obtain ⟨k, nbr, θ, T', hval, hL, hmem, hinj, hcone, hpos, hsec⟩ := hfan.exists_links hu hused
  set h' : ι → ℝ := fun l => h l - inner ℝ (u l) c0 with hh'
  set X : ι → ℕ → Space3 := fun i m => vx {i, nbr i m, nbr i ((m + 1) % k i)} with hX
  have hkpos : ∀ i ∈ S, 0 < k i := fun i hi => by have := (hval i hi).three_le; omega
  have hm1 : ∀ i ∈ S, ∀ m < k i, (m + 1) % k i < k i := fun i hi m _ =>
    Nat.mod_lt _ (hkpos i hi)
  have hXK : ∀ i ∈ S, ∀ m < k i, X i m ∈ polyK S u h := fun i hi m hm =>
    hvxK _ (hcone i hi m hm)
  have hXi : ∀ i ∈ S, ∀ m < k i, inner ℝ (u i) (X i m) = h i := fun i hi m hm =>
    hvx _ (hcone i hi m hm) i (by simp)
  have hXj : ∀ i ∈ S, ∀ m < k i, inner ℝ (u (nbr i m)) (X i m) = h (nbr i m) := fun i hi m hm =>
    hvx _ (hcone i hi m hm) _ (by simp)
  have hXb : ∀ i ∈ S, ∀ m < k i, inner ℝ (u (nbr i ((m + 1) % k i))) (X i m) =
      h (nbr i ((m + 1) % k i)) := fun i hi m hm => hvx _ (hcone i hi m hm) _ (by simp)
  have hnS : ∀ i ∈ S, ∀ m < k i, nbr i m ∈ S := fun i hi m hm =>
    (Finset.mem_erase.1 (hmem i hi m hm)).2
  have hlink : ∀ i ∈ S, ∀ l (y : Space3), inner ℝ (u i) y = h i → inner ℝ (u (nbr i l)) y =
      h (nbr i l) → linkSupport u nbr i h' l =
        (inner ℝ (u (nbr i l)) (y - c0) - inner ℝ (u i) (u (nbr i l)) * inner ℝ (u i) (y - c0)) /
          √(1 - inner ℝ (u i) (u (nbr i l)) ^ 2) := by
    intro i hi l y hyi hyl
    simp only [linkSupport, hh', inner_sub_right, hyi, hyl]
  have hE : ∀ i ∈ S, ∀ m < k i,
      edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
        vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) /
          √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) ∧
      Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m)) =
        vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) /
          √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) ∧
      0 ≤ vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) ∧
      X i m - X i ((m + k i - 1) % k i) =
        (vol3 (X i m - X i ((m + k i - 1) % k i)) (u i) (u (nbr i m)) /
          (1 - inner ℝ (u i) (u (nbr i m)) ^ 2)) • cross3 (u i) (u (nbr i m)) := by
    intro i hi m hm
    set mp := (m + k i - 1) % k i with hmp_def
    have hmp : mp < k i := Nat.mod_lt _ (hkpos i hi)
    have hmpm : (mp + 1) % k i = m := succ_mod_pred hm
    have hva : 0 < vol3 (u i) (u (nbr i mp)) (u (nbr i m)) := by
      have := hpos i hi mp hmp; rwa [hmpm] at this
    have hvb := hpos i hi m hm
    have hXmpj : inner ℝ (u (nbr i m)) (X i mp) = h (nbr i m) := by
      have := hXb i hi mp hmp; rwa [hmpm] at this
    obtain ⟨hdiam, hW, hdir⟩ := facet_inter_diam hu hi (hnS i hi m hm) (hnS i hi mp hmp)
      (hnS i hi _ (hm1 i hi m hm)) (hL.nondeg i hi m hm) (hXK i hi mp hmp) (hXi i hi mp hmp)
      hXmpj (hXj i hi mp hmp) (hXK i hi m hm) (hXi i hi m hm) (hXj i hi m hm) (hXb i hi m hm)
      hva hvb
    refine ⟨?_, hdiam, hW, hdir⟩
    have t2 : (linkSupport u nbr i h' ((m + 1) % k i) -
        linkSupport u nbr i h' m * Real.cos (θ i m)) / Real.sin (θ i m) =
        vol3 (X i m - c0) (u i) (u (nbr i m)) / √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) := by
      rw [hlink i hi _ (X i m) (hXi i hi m hm) (hXb i hi m hm),
        hlink i hi m (X i m) (hXi i hi m hm) (hXj i hi m hm)]
      exact edge_half_right (hu i hi) (hu _ (hnS i hi m hm)) (hL.sin_ne i hi m hm)
        (hL.nondeg i hi m hm) (hL.nondeg i hi _ (hm1 i hi m hm)) (hL.sin_eq i hi m hm)
        (hL.cos_eq i hi m hm)
    have t1 : (linkSupport u nbr i h' mp - linkSupport u nbr i h' m * Real.cos (θ i mp)) /
        Real.sin (θ i mp) =
        -vol3 (X i mp - c0) (u i) (u (nbr i m)) / √(1 - inner ℝ (u i) (u (nbr i m)) ^ 2) := by
      rw [hlink i hi mp (X i mp) (hXi i hi mp hmp) (hXj i hi mp hmp),
        hlink i hi m (X i mp) (hXi i hi mp hmp) hXmpj]
      have hs := hL.sin_eq i hi mp hmp
      have hc := hL.cos_eq i hi mp hmp
      rw [hmpm] at hs hc
      exact edge_half_left (hu i hi) (hu _ (hnS i hi m hm)) (hL.sin_ne i hi mp hmp)
        (hL.nondeg i hi m hm) (hL.nondeg i hi mp hmp) hs hc
    unfold edgeLen
    rw [← hmp_def, t1, t2, vol3_sub_left (X i m) (X i mp)]
    rw [vol3_sub_left (X i m) c0, vol3_sub_left (X i mp) c0]
    ring
  refine ⟨h', fun i hi => by simp only [hh']; linarith [hc0 i hi], k, nbr, θ, T', hval, hL, hmem,
    hinj, fun i hi m hm => (hE i hi m hm).1.trans (hE i hi m hm).2.1.symm, ?_, ?_⟩
  · intro i hi j hj hnot
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.1 hj
    obtain ⟨m, hm, γ, α, β, hα, hβ, hcomb⟩ := hsec i hi (u j)
    have hb := hm1 i hi m hm
    apply Metric.diam_subsingleton
    exact facet_inter_subsingleton hu hfac hi hjS (hnS i hi m hm) (hnS i hi _ hb) hji
      (Ne.symm (hnot m hm)) (Ne.symm (hnot _ hb)) (Finset.mem_erase.1 (hmem i hi m hm)).1
      (Finset.mem_erase.1 (hmem i hi _ hb)).1 (hpos i hi m hm).ne' (hXK i hi m hm)
      (hXi i hi m hm) (hXj i hi m hm) (hXb i hi m hm) hα hβ hcomb
  · intro i hi
    exact facet_area_pos hu hfac hi c0 (hkpos i hi) (X i) (hXi i hi) (hXj i hi) (hXb i hi)
      (hmem i hi) (hL.nondeg i hi) (fun m hm => (hE i hi m hm).1)
      (fun m hm => (hE i hi m hm).2.2.1) (fun m hm => (hE i hi m hm).2.2.2) (hsec i hi)
end
end FacetLinksProof
section FanTheorem
open scoped BigOperators
noncomputable section
open Classical
variable {ι : Type*}
theorem noNegativePlane_of_approx {S : Finset ι} {W : ι → ι → ℝ}
    (happrox : ∀ ε > 0, ∃ M : ι → ι → ℝ, NoNegativePlane S M ∧
      ∀ i ∈ S, ∀ j ∈ S, |M i j - W i j| < ε) :
    NoNegativePlane S W := by
  intro f g hneg
  obtain ⟨hA, hD⟩ := gram_of_negPlane hneg
  choose M hM hMW using fun n : ℕ => happrox (1 / ((n : ℝ) + 1)) (by positivity)
  have hconv : ∀ i ∈ S, ∀ j ∈ S,
      Filter.Tendsto (fun n => M n i j) Filter.atTop (nhds (W i j)) := by
    intro i hi j hj
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc |M n i j - W i j| < 1 / ((n : ℝ) + 1) := hMW n i hi j hj
      _ ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
      _ < ε := hN
  have hbil : ∀ p q : ι → ℝ, Filter.Tendsto (fun n => bilinForm S (M n) p q) Filter.atTop
      (nhds (bilinForm S W p q)) := by
    intro p q
    unfold bilinForm
    refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
    exact ((hconv i hi j hj).mul tendsto_const_nhds).mul tendsto_const_nhds
  have hAt := hbil f f
  have hCt := hbil g g
  have hBt := (hbil f g).add (hbil g f)
  have hDt := ((tendsto_const_nhds (x := (4 : ℝ))).mul hAt |>.mul hCt).sub (hBt.pow 2)
  have e1 := hAt.eventually (gt_mem_nhds hA)
  have e2 := hDt.eventually (lt_mem_nhds hD)
  obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
  apply hM n f g
  intro a b hab
  rw [quadForm_comb]
  have := binary_neg_of_disc hn1 hn2 a b hab
  linarith
theorem noNegativePlane_of_diag_congr {S : Finset ι} {W : ι → ι → ℝ} (r : ι → ℝ)
    (hr : ∀ i ∈ S, r i ≠ 0) (h : NoNegativePlane S (fun i j => r i * W i j * r j)) :
    NoNegativePlane S W := by
  intro f g hneg
  apply h (fun i => f i / r i) (fun i => g i / r i)
  intro a b hab
  have := hneg a b hab
  convert this using 1
  unfold quadForm
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hri := hr i hi
  have hrj := hr j hj
  field_simp
theorem polytopeHessian_connected {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ polytopeHessian S u h i j < 0 :=
  polytopeHessian_connected_aux hu hbdd hfac
theorem polytope_facetLinks {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ h' : ι → ℝ, (∀ i ∈ S, 0 < h' i) ∧
      ∃ (k : ι → ℕ) (nbr : ι → ℕ → ι) (θ : ι → ℕ → ℝ) (T : Finset (ι × ι × ι)),
        (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧ LinkData S u k nbr θ T ∧
        (∀ i ∈ S, ∀ m < k i, nbr i m ∈ S.erase i) ∧
        (∀ i ∈ S, ∀ m < k i, ∀ m' < k i, nbr i m = nbr i m' → m = m') ∧
        (∀ i ∈ S, ∀ m < k i, edgeLen (k i) (θ i) (linkSupport u nbr i h') m =
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h (nbr i m))) ∧
        (∀ i ∈ S, ∀ j ∈ S.erase i, (∀ m < k i, nbr i m ≠ j) →
          Metric.diam (polyFacet S u h i ∩ polyFacet S u h j) = 0) ∧
        (∀ i ∈ S, 0 < polyForm (k i) (θ i) (linkSupport u nbr i h')) :=
  polytope_facetLinks_proof hu hbdd hfac
theorem polytope_facetForms {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    ∃ h' : ι → ℝ, (∀ i ∈ S, 0 < h' i) ∧
      ∃ (k : ι → ℕ) (θ : ι → ℕ → ℝ) (G : ι → (ι → ℝ) → ℕ → ℝ),
        (∀ i ∈ S, ValidGaps (k i) (θ i)) ∧
        (∀ f : ι → ℝ, ∀ i ∈ S, -∑ j ∈ S, polytopeHessian S u h i j * f j =
          polyBilin (k i) (θ i) (G i h') (G i f)) ∧
        (∀ f : ι → ℝ, -quadForm S (polytopeHessian S u h) f =
          ∑ i ∈ S, h' i * polyForm (k i) (θ i) (G i f)) ∧
        (∀ i ∈ S, 0 < polyForm (k i) (θ i) (G i h')) := by
  obtain ⟨h', hh', k, nbr, θ, T, hθ, hL, hmem, hinj, hlen, hzero, harea⟩ :=
    polytope_facetLinks hu hbdd hfac
  have hrow : ∀ f : ι → ℝ, ∀ i ∈ S, -∑ j ∈ S, polytopeHessian S u h i j * f j =
      polyBilin (k i) (θ i) (linkSupport u nbr i h') (linkSupport u nbr i f) :=
    fun f i hi => facetRow_of_edges h' hi (hmem i hi) (hinj i hi) (hlen i hi) (hzero i hi) f
  exact ⟨h', hh', k, θ, fun i f => linkSupport u nbr i f, hθ, hrow,
    facetForms_sym_of_row hL _ h' hrow, harea⟩
theorem polytopeHessian_noNegativePlane {S : Finset ι} {u : ι → Space3} {h : ι → ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polyK S u h))
    (hfac : FacetsPresent S u h) :
    NoNegativePlane S (polytopeHessian S u h) := by
  obtain ⟨h', hh', k, θ, G, hθ, hrow, hsym, harea⟩ := polytope_facetForms hu hbdd hfac
  exact noNegativePlane_of_facetForms (polytopeHessian_symm S u h)
    (fun i _ j _ hij => polytopeHessian_offdiag_nonpos S u h hij)
    (polytopeHessian_connected hu hbdd hfac) h' hh' k θ hθ G hrow hsym harea
theorem fan_support_exists {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    ∃ (g : Finset ι → Space3) (h : ι → ℝ), FanSupport S u T W g h := by
  obtain ⟨g, hg⟩ := fan_gradient_exists hfan hused hWs hsupp hker
  obtain ⟨h, hs⟩ := hg.fanSupport hfan hu hused hneg
  exact ⟨g, h, hs⟩
theorem fan_matrix_approx {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    ∀ ε > 0, ∃ h : ι → ℝ, Bornology.IsBounded (polyK S u h) ∧ FacetsPresent S u h ∧
      ∀ i ∈ S, ∀ j ∈ S, |polytopeHessian S u h i j - W i j| < ε := by
  obtain ⟨g, h, hs⟩ := fan_support_exists hfan hu hused hWs hneg hsupp hker
  exact hfan.matrix_approx_of_support hu hinj hused hsupp hker hs
theorem fan_theorem_unit {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0) :
    NoNegativePlane S W := by
  apply noNegativePlane_of_approx
  intro ε hε
  obtain ⟨h, hbdd, hfac, hclose⟩ := fan_matrix_approx hfan hu hinj hused hWs hneg hsupp hker ε hε
  exact ⟨_, polytopeHessian_noNegativePlane hu hbdd hfac, hclose⟩
theorem fan_theorem {S : Finset ι} {v : ι → Space3} {T : Finset (Finset ι)}
    (hfan : IsSimplicialFan S v T) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) (hv : ∀ i ∈ S, v i ≠ 0)
    (hray : ∀ i ∈ S, ∀ j ∈ S, ∀ c : ℝ, 0 < c → v i = c • v j → i = j)
    {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • v j = 0) :
    NoNegativePlane S W := by
  set r : ι → ℝ := fun i => ‖v i‖
  have hr : ∀ i ∈ S, 0 < r i := fun i hi => norm_pos_iff.2 (hv i hi)
  apply noNegativePlane_of_diag_congr r fun i hi => (hr i hi).ne'
  set u : ι → Space3 := fun i => (r i)⁻¹ • v i
  have hfan' : IsSimplicialFan S u T := hfan.smul _ fun i hi => inv_pos.2 (hr i hi)
  have hu : ∀ i ∈ S, ‖u i‖ = 1 := by
    intro i hi
    simp only [u, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hr i hi)]
    exact inv_mul_cancel₀ (hr i hi).ne'
  refine fan_theorem_unit hfan' hu ?_ hused ?_ ?_ ?_ ?_
  · intro i hi j hj hij
    apply hray i hi j hj (r i / r j) (div_pos (hr i hi) (hr j hj))
    have := congrArg (fun w => r i • w) hij
    simp only [u, smul_smul, mul_inv_cancel₀ (hr i hi).ne', one_smul] at this
    rw [this, div_eq_mul_inv]
  · intro i j
    simp only [hWs i j]
    ring
  · intro i hi j hj hij
    have := hneg i hi j hj hij
    have := (hr i hi).le
    have := (hr j hj).le
    have : 0 ≤ r i * r j := by positivity
    nlinarith
  · intro i hi j hj hij hW
    apply hsupp i hi j hj hij
    intro h0
    apply hW
    simp [h0]
  · intro i hi
    have := hker i hi
    calc ∑ j ∈ S, (r i * W i j * r j) • u j = r i • ∑ j ∈ S, W i j • v j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [u, smul_smul]
          congr 1
          field_simp [(hr j hj).ne']
      _ = 0 := by rw [this, smul_zero]
end
end FanTheorem
section LiftedFan
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
def liftedForm (X : Finset Plane) (lam mu : Plane → Plane → ℝ) (s t : Plane → ℝ) : ℝ :=
  (1 / 2) * ∑ x ∈ X, ∑ y ∈ X, lam x y * ((s x - s y) ^ 2 + (t x - t y) ^ 2) -
    ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x + t y) ^ 2
def liftPt (x : Plane) : Space3 := !₂[x 0, x 1, 1]
def liftVec : Plane ⊕ Plane → Space3
  | Sum.inl x => liftPt x
  | Sum.inr x => -liftPt x
def liftedMatrix (X : Finset Plane) (lam mu : Plane → Plane → ℝ) :
    Plane ⊕ Plane → Plane ⊕ Plane → ℝ
  | Sum.inl x, Sum.inl y => (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y
  | Sum.inr x, Sum.inr y => (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y
  | Sum.inl x, Sum.inr y => -mu x y
  | Sum.inr x, Sum.inl y => -mu x y
lemma sum_sum_antisymm (X : Finset Plane) (g : Plane → Plane → ℝ)
    (hg : ∀ x y, g x y = -g y x) : ∑ x ∈ X, ∑ y ∈ X, g x y = 0 := by
  have h : ∑ x ∈ X, ∑ y ∈ X, g x y = -∑ x ∈ X, ∑ y ∈ X, g x y := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hg x y
  linarith
lemma sum_ite_mul_eq (X : Finset Plane) {x : Plane} (hx : x ∈ X) (c a : ℝ) (b : Plane → ℝ) :
    ∑ y ∈ X, (if x = y then c else 0) * a * b y = c * a * b x := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [Ne.symm hyx]
  · intro h; exact absurd hx h
theorem liftedForm_eq_quadForm (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x) (s t : Plane → ℝ) :
    liftedForm X lam mu s t = quadForm (X.disjSum X) (liftedMatrix X lam mu) (Sum.elim s t) := by
  unfold quadForm
  rw [Finset.sum_disjSum]
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, liftedMatrix]
  have hrow : ∀ x ∈ X, ∀ f : Plane → ℝ,
      ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * f x * f y =
        ∑ y ∈ X, ((lam x y - mu x y) * f x * f x - lam x y * f x * f y) := by
    intro x hx f
    simp only [sub_mul, Finset.sum_sub_distrib, sum_ite_mul_eq X hx, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← sub_eq_zero]
  unfold liftedForm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have : ∀ x ∈ X,
      ((1 / 2) * ∑ y ∈ X, lam x y * ((s x - s y) ^ 2 + (t x - t y) ^ 2) -
        ∑ y ∈ X, mu x y * (s x + t y) ^ 2) -
      ((∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * s x * s y +
          ∑ y ∈ X, -mu x y * s x * t y) +
        (∑ y ∈ X, -mu x y * t x * s y +
          ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * t x * t y)) =
      ∑ y ∈ X, ((1 / 2) * lam x y * (s y ^ 2 - s x ^ 2 + t y ^ 2 - t x ^ 2) +
        (mu x y * t x ^ 2 - mu x y * t y ^ 2) + (mu x y * t x * s y - mu x y * s x * t y)) := by
    intro x hx
    rw [hrow x hx s, hrow x hx t, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [Finset.sum_congr rfl this]
  apply sum_sum_antisymm
  intro x y
  rw [hlams y x, hmus y x]
  ring
@[simp] lemma liftPt_apply_zero (x : Plane) : liftPt x 0 = x 0 := rfl
@[simp] lemma liftPt_apply_one (x : Plane) : liftPt x 1 = x 1 := rfl
@[simp] lemma liftPt_apply_two (x : Plane) : liftPt x 2 = 1 := rfl
lemma liftPt_ne_zero (x : Plane) : liftPt x ≠ 0 := by
  intro h
  have := congrArg (fun w : Space3 => w 2) h
  simp at this
lemma liftVec_ne_zero (i : Plane ⊕ Plane) : liftVec i ≠ 0 := by
  cases i with
  | inl x => exact liftPt_ne_zero x
  | inr x => simpa [liftVec] using liftPt_ne_zero x
lemma liftPt_eq_iff (x y : Plane) : liftPt x = liftPt y ↔ x = y := by
  constructor
  · intro h
    have h0 := congrArg (fun w : Space3 => w 0) h
    have h1 := congrArg (fun w : Space3 => w 1) h
    simp only [liftPt_apply_zero, liftPt_apply_one] at h0 h1
    ext k; fin_cases k <;> simp [h0, h1]
  · rintro rfl; rfl
lemma liftVec_ray (i j : Plane ⊕ Plane) (c : ℝ) (hc : 0 < c) (h : liftVec i = c • liftVec j) :
    i = j := by
  have h2 := congrArg (fun w : Space3 => w 2) h
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      simp [liftVec] at h2
      subst h2
      simp only [liftVec, one_smul, liftPt_eq_iff] at h
      rw [h]
    | inr y =>
      simp [liftVec] at h2
      linarith
  | inr x =>
    cases j with
    | inl y =>
      simp [liftVec] at h2
      linarith
    | inr y =>
      simp [liftVec] at h2
      subst h2
      simp only [liftVec, one_smul, neg_inj, liftPt_eq_iff] at h
      rw [h]
lemma liftedMatrix_symm (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x) (i j : Plane ⊕ Plane) :
    liftedMatrix X lam mu i j = liftedMatrix X lam mu j i := by
  cases i <;> cases j <;> simp only [liftedMatrix] <;>
    first
    | (rw [hmus])
    | (split_ifs with h1 h2 h2 <;> subst_vars <;> simp_all)
lemma liftedMatrix_offdiag_nonpos (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y) (i j : Plane ⊕ Plane) (hij : i ≠ j) :
    liftedMatrix X lam mu i j ≤ 0 := by
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      simp [liftedMatrix, hxy, hlam0 x y]
    | inr y => simp [liftedMatrix, hmu0 x y]
  | inr x =>
    cases j with
    | inl y => simp [liftedMatrix, hmu0 x y]
    | inr y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      simp [liftedMatrix, hxy, hlam0 x y]
lemma liftedMatrix_support (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (i j : Plane ⊕ Plane) (hij : i ≠ j) (hW : liftedMatrix X lam mu i j ≠ 0) :
    (∃ x y, dist x y = 1 ∧
      ((i = Sum.inl x ∧ j = Sum.inl y) ∨ (i = Sum.inr x ∧ j = Sum.inr y))) ∨
    (∃ x y, dist x y = diam X ∧
      ((i = Sum.inl x ∧ j = Sum.inr y) ∨ (i = Sum.inr x ∧ j = Sum.inl y))) := by
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      refine Or.inl ⟨x, y, ?_, Or.inl ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hxy, hlam1 x y h])
    | inr y =>
      refine Or.inr ⟨x, y, ?_, Or.inl ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hmuD x y h])
  | inr x =>
    cases j with
    | inl y =>
      refine Or.inr ⟨x, y, ?_, Or.inr ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hmuD x y h])
    | inr y =>
      have hxy : x ≠ y := fun h => hij (by rw [h])
      refine Or.inl ⟨x, y, ?_, Or.inr ⟨rfl, rfl⟩⟩
      by_contra h
      exact hW (by simp [liftedMatrix, hxy, hlam1 x y h])
theorem liftedMatrix_ker (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (i : Plane ⊕ Plane) (hi : i ∈ X.disjSum X) :
    ∑ j ∈ X.disjSum X, liftedMatrix X lam mu i j • liftVec j = 0 := by
  have key : ∀ x ∈ X, ∀ F : Plane → ℝ,
      ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * F y +
        ∑ y ∈ X, -mu x y * -F y =
      ∑ y ∈ X, lam x y * (F x - F y) - ∑ y ∈ X, mu x y * (F x - F y) := by
    intro x hx F
    have h1 : ∑ y ∈ X, (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) * F y =
        (∑ z ∈ X, (lam x z - mu x z)) * F x := by
      have := sum_ite_mul_eq X hx (∑ z ∈ X, (lam x z - mu x z)) 1 F
      simpa using this
    have e : ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) * F y =
        ∑ y ∈ X, (if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) * F y -
          ∑ y ∈ X, lam x y * F y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e, h1]
    simp only [neg_mul_neg, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  have hcoord : ∀ x ∈ X, ∀ k : Fin 2,
      ∑ y ∈ X, lam x y * (x k - y k) = ∑ y ∈ X, mu x y * (x k - y k) := by
    intro x hx k
    have := congrArg (fun w : Plane => w k) (heq x hx)
    simpa using this
  have hF : ∀ x ∈ X, ∀ k : Fin 3,
      ∑ y ∈ X, lam x y * (liftPt x k - liftPt y k) =
        ∑ y ∈ X, mu x y * (liftPt x k - liftPt y k) := by
    intro x hx k
    fin_cases k
    · simpa using hcoord x hx 0
    · simpa using hcoord x hx 1
    · simp
  rcases i with x | x
  · have hx : x ∈ X := by simpa using hi
    ext k
    rw [Finset.sum_disjSum]
    have := key x hx (fun y => liftPt y k)
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_neg,
      WithLp.ofLp_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul, liftedMatrix, liftVec]
    linarith [hF x hx k]
  · have hx : x ∈ X := by simpa using hi
    ext k
    rw [Finset.sum_disjSum]
    have := key x hx (fun y => liftPt y k)
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_neg,
      WithLp.ofLp_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul, liftedMatrix, liftVec]
    have h2 : ∑ y ∈ X, -mu x y * liftPt y k +
        ∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) *
          -liftPt y k =
        -(∑ y ∈ X, ((if x = y then ∑ z ∈ X, (lam x z - mu x z) else 0) - lam x y) *
            liftPt y k + ∑ y ∈ X, -mu x y * -liftPt y k) := by
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
      ring
    linarith [hF x hx k]
lemma dist_sq_coords (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
lemma diam_pair_inner_le {X : Finset Plane} {x y z : Plane} (hy : y ∈ X) (hz : z ∈ X)
    (hxy : dist x y = diam X) :
    (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) ≤ diam X ^ 2 ∧
      ((x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) = diam X ^ 2 → z = x) := by
  have ha : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = diam X ^ 2 := by
    rw [← dist_sq_coords, hxy]
  have hb : (z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2 ≤ diam X ^ 2 := by
    rw [← dist_sq_coords]
    have h1 := dist_le_diam hz hy
    have h0 := dist_nonneg (x := z) (y := y)
    nlinarith
  refine ⟨by nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)], fun heq => ?_⟩
  have h0 : (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)]
  have e0 : z 0 = x 0 := by nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)]
  have e1 : z 1 = x 1 := by nlinarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)]
  ext k; fin_cases k
  · exact e0
  · exact e1
lemma inner_liftPt (a : Space3) (z : Plane) :
    inner ℝ a (liftPt z) = a 0 * z 0 + a 1 * z 1 + a 2 := by
  rw [inner_eq_coords]; simp
lemma inner_liftVec_inl (a : Space3) (z : Plane) :
    inner ℝ a (liftVec (Sum.inl z)) = a 0 * z 0 + a 1 * z 1 + a 2 := inner_liftPt a z
lemma inner_liftVec_inr (a : Space3) (z : Plane) :
    inner ℝ a (liftVec (Sum.inr z)) = -(a 0 * z 0 + a 1 * z 1 + a 2) := by
  simp only [liftVec, inner_neg_right, inner_liftPt]
lemma liftVec_posSpan {X : Finset Plane} (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    RegularFan.PosSpan (X.disjSum X) liftVec := by
  intro d hd
  by_contra h
  push_neg at h
  have hz : ∀ x ∈ X, d 0 * x 0 + d 1 * x 1 + d 2 = 0 := by
    intro x hx
    have h1 := h (Sum.inl x) (by simpa using hx)
    have h2 := h (Sum.inr x) (by simpa using hx)
    rw [inner_liftVec_inl] at h1
    rw [inner_liftVec_inr] at h2
    linarith
  apply hcol
  rcases X.eq_empty_or_nonempty with hX | ⟨p0, hp0⟩
  · rw [hX, Finset.coe_empty]; exact collinear_empty ℝ _
  by_cases h01 : d 0 = 0 ∧ d 1 = 0
  · exfalso
    have h2 : d 2 = 0 := by have := hz p0 hp0; rw [h01.1, h01.2] at this; linarith
    apply hd
    ext i; fin_cases i
    · exact h01.1
    · exact h01.2
    · exact h2
  have hn : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    rcases not_and_or.1 h01 with h0 | h0
    · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (d 1)]
    · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (d 0)]
  rw [collinear_iff_of_mem (Finset.mem_coe.2 hp0)]
  refine ⟨!₂[-d 1, d 0], fun p hp => ?_⟩
  have hp' := hz p (Finset.mem_coe.1 hp)
  have hp0' := hz p0 hp0
  refine ⟨(d 0 * (p 1 - p0 1) - d 1 * (p 0 - p0 0)) / (d 0 ^ 2 + d 1 ^ 2), ?_⟩
  ext i; fin_cases i
  · simp only [vadd_eq_add]
    simp
    field_simp
    linear_combination (d 0) * (hp' - hp0')
  · simp only [vadd_eq_add]
    simp
    field_simp
    linear_combination (d 1) * (hp' - hp0')
def liftHt (ε : ℝ) : Plane ⊕ Plane → ℝ :=
  Sum.elim (fun x => 1 + ε * (x 0 ^ 2 + x 1 ^ 2)) (fun x => 1 + ε * (x 0 ^ 2 + x 1 ^ 2))
lemma strictWit_swap {X : Finset Plane} {ε : ℝ} {B : Finset (Plane ⊕ Plane)} {a : Space3}
    (h : RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) B a) :
    RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) (B.image Sum.swap) (-a) := by
  intro m hm
  have hm' : m.swap ∈ X.disjSum X := by cases m <;> simpa using hm
  obtain ⟨h1, h2⟩ := h m.swap hm'
  have hinner : inner ℝ (-a) (liftVec m) = inner ℝ a (liftVec m.swap) := by
    cases m <;> simp [liftVec, inner_neg_left, inner_neg_right]
  have hht : liftHt ε m = liftHt ε m.swap := by cases m <;> rfl
  have hmem : m ∈ B.image Sum.swap ↔ m.swap ∈ B := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩; simpa using hb
    · intro hb; exact ⟨_, hb, Sum.swap_swap _⟩
  rw [hinner, hht, hmem]
  exact ⟨h1, h2⟩
lemma circle_wit {X : Finset Plane} {ε : ℝ} (hε : 0 < ε) (c : Plane) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hc : ε * (c 0 ^ 2 + c 1 ^ 2) < 1) (B : Finset (Plane ⊕ Plane))
    (hB : ∀ z ∈ X, (Sum.inl z ∈ B → (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2 = ρ) ∧
      (Sum.inl z ∉ B → ρ < (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2))
    (hBr : ∀ z, Sum.inr z ∉ B) :
    RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) B
      !₂[2 * ε * c 0, 2 * ε * c 1, 1 - ε * (c 0 ^ 2 + c 1 ^ 2) + ε * ρ] := by
  rintro (z | z) hz
  · have hz' : z ∈ X := by simpa using hz
    rw [inner_liftVec_inl]
    simp only [liftHt, Sum.elim_inl]
    obtain ⟨h1, h2⟩ := hB z hz'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h1 h
      simp
      linear_combination (-ε) * this
    · have := h2 h
      simp
      nlinarith
  · refine ⟨fun h => absurd h (hBr z), fun _ => ?_⟩
    rw [inner_liftVec_inr]
    simp only [liftHt, Sum.elim_inr]
    simp
    nlinarith [mul_nonneg hε.le (sq_nonneg (z 0 + c 0)), mul_nonneg hε.le (sq_nonneg (z 1 + c 1)),
      mul_nonneg hε.le hρ]
lemma coords_eq_of_sq_eq_zero {x y : Plane} (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 0) :
    x = y := by
  have h0 : x 0 = y 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have h1 : x 1 = y 1 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  ext i; fin_cases i
  · exact h0
  · exact h1
lemma liftPt_dual {x y : Plane} (hxy : x ≠ y) :
    ∃ d : Space3, inner ℝ d (liftPt x) = 1 ∧ inner ℝ d (liftPt y) = 0 := by
  set n := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
  have hn : n ≠ 0 := fun h => hxy (coords_eq_of_sq_eq_zero h)
  refine ⟨!₂[(x 0 - y 0) / n, (x 1 - y 1) / n, -((x 0 - y 0) * y 0 + (x 1 - y 1) * y 1) / n],
    ?_, ?_⟩
  · rw [inner_liftPt]; simp; field_simp; ring
  · rw [inner_liftPt]; simp; field_simp; ring
lemma liftVec_dual_single (i : Plane ⊕ Plane) : ∃ d : Space3, inner ℝ d (liftVec i) = 1 := by
  rcases i with z | z
  · exact ⟨!₂[0, 0, 1], by rw [inner_liftVec_inl]; simp⟩
  · exact ⟨!₂[0, 0, -1], by rw [inner_liftVec_inr]; simp⟩
lemma liftVec_dual (i j : Plane ⊕ Plane) (h : Sum.elim id id i ≠ Sum.elim id id j) :
    ∃ d : Space3, inner ℝ d (liftVec i) = 1 ∧ inner ℝ d (liftVec j) = 0 := by
  rcases i with x | x <;> rcases j with y | y <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at h
  · exact liftPt_dual h
  · obtain ⟨d, h1, h2⟩ := liftPt_dual h
    exact ⟨d, h1, by simp [liftVec, inner_neg_right, h2]⟩
  · obtain ⟨d, h1, h2⟩ := liftPt_dual h
    exact ⟨-d, by simp [liftVec, inner_neg_right, h1], by simp [liftVec, h2]⟩
  · obtain ⟨d, h1, h2⟩ := liftPt_dual h
    exact ⟨-d, by simp [liftVec, inner_neg_right, h1], by simp [liftVec, inner_neg_right, h2]⟩
lemma lifted_hasDual_pair {i j : Plane ⊕ Plane} (h : Sum.elim id id i ≠ Sum.elim id id j) :
    RegularFan.HasDual liftVec {i, j} := by
  convert RegularFan.hasDual_pair (liftVec_dual i j h) (liftVec_dual j i (Ne.symm h))
lemma diam_wit_eventually {X : Finset Plane} {x y : Plane} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : dist x y = diam X) (hD : 0 < diam X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε)
      {Sum.inl x, Sum.inr y} a := by
  set D := diam X
  have hD2 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = D ^ 2 := by rw [← dist_sq_coords, hxy]
  have hDne : D ^ 2 ≠ 0 := by positivity
  set sx := x 0 ^ 2 + x 1 ^ 2
  set sy := y 0 ^ 2 + y 1 ^ 2
  set q : Plane → ℝ := fun z =>
    (x 0 - y 0) * (z 0 - (x 0 + y 0) / 2) + (x 1 - y 1) * (z 1 - (x 1 + y 1) / 2)
  set A : Plane → ℝ := fun z => 2 / D ^ 2 * q z
  set Bc : Plane → ℝ := fun z => (sx + sy) / D ^ 2 * q z + (sx - sy) / 2
  set a : ℝ → Space3 := fun ε =>
    !₂[(2 / D ^ 2 + ε * (sx + sy) / D ^ 2) * (x 0 - y 0),
      (2 / D ^ 2 + ε * (sx + sy) / D ^ 2) * (x 1 - y 1),
      ε * (sx - sy) / 2 - (2 / D ^ 2 + ε * (sx + sy) / D ^ 2) *
        ((x 0 - y 0) * (x 0 + y 0) / 2 + (x 1 - y 1) * (x 1 + y 1) / 2)]
  have hval : ∀ ε z, inner ℝ (a ε) (liftPt z) = A z + ε * Bc z := by
    intro ε z
    rw [inner_liftPt]
    simp [a, A, Bc, q]
    field_simp
    ring
  have hqx : q x = D ^ 2 / 2 := by simp only [q]; linear_combination hD2 / 2
  have hqy : q y = -(D ^ 2 / 2) := by simp only [q]; linear_combination -hD2 / 2
  have hlim : ∀ {p r s w : ℝ}, p < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε * s < r + ε * w := by
    intro p r s w hpr
    have h1 : Tendsto (fun ε : ℝ => p + ε * s) (𝓝[>] 0) (𝓝 p) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun ε : ℝ => p + ε * s) := by fun_prop
      simpa using this.tendsto 0
    have h2 : Tendsto (fun ε : ℝ => r + ε * w) (𝓝[>] 0) (𝓝 r) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun ε : ℝ => r + ε * w) := by fun_prop
      simpa using this.tendsto 0
    exact h1.eventually_lt h2 hpr
  have key : ∀ z ∈ X, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (z ≠ x → A z + ε * Bc z < 1 + ε * (z 0 ^ 2 + z 1 ^ 2)) ∧
      (z ≠ y → -1 + ε * (-(z 0 ^ 2 + z 1 ^ 2)) < A z + ε * Bc z) := by
    intro z hz
    refine Filter.Eventually.and ?_ ?_
    · by_cases hzx : z = x
      · exact Filter.Eventually.of_forall fun _ h => absurd hzx h
      · obtain ⟨hle, heq⟩ := diam_pair_inner_le hy hz hxy
        have hlt : (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) < D ^ 2 :=
          lt_of_le_of_ne hle fun h => hzx (heq h)
        have : A z < 1 := by
          simp only [A, q]
          rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
          nlinarith
        filter_upwards [hlim (s := Bc z) (w := z 0 ^ 2 + z 1 ^ 2) this] with ε hε _
        exact hε
    · by_cases hzy : z = y
      · exact Filter.Eventually.of_forall fun _ h => absurd hzy h
      · obtain ⟨hle, heq⟩ := diam_pair_inner_le hx hz (by rw [dist_comm]; exact hxy)
        have hlt : (y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1) < D ^ 2 :=
          lt_of_le_of_ne hle fun h => hzy (heq h)
        have : -1 < A z := by
          simp only [A, q]
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
          nlinarith
        filter_upwards [hlim (s := -(z 0 ^ 2 + z 1 ^ 2)) (w := Bc z) this] with ε hε _
        exact hε
  rw [← Filter.eventually_all_finset] at key
  filter_upwards [key] with ε hε
  refine ⟨a ε, ?_⟩
  rintro (z | z) hz
  · have hz' : z ∈ X := by simpa using hz
    rw [inner_liftVec_inl, ← inner_liftPt, hval]
    simp only [liftHt, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false]
    refine ⟨fun h => ?_, fun h => (hε z hz').1 h⟩
    subst h
    simp only [A, Bc, hqx]
    field_simp
    ring
  · have hz' : z ∈ X := by simpa using hz
    rw [inner_liftVec_inr, ← inner_liftPt, hval]
    simp only [liftHt, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
      reduceCtorEq, false_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      simp only [A, Bc, hqy]
      field_simp
      ring
    · have := (hε z hz').2 h
      linarith
lemma diam_pos_of_not_collinear {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) : 0 < diam X := by
  obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ X, ∃ q ∈ X, p ≠ q := by
    by_contra h
    push_neg at h
    apply hcol
    rcases X.eq_empty_or_nonempty with hX | ⟨p, hp⟩
    · rw [hX, Finset.coe_empty]; exact collinear_empty ℝ _
    · refine (collinear_singleton (k := ℝ) p).subset fun q hq => ?_
      exact (h q hq p hp).symm ▸ rfl
  have h1 := hsep p hp q hq hpq
  have h2 := dist_le_diam hp hq
  linarith
lemma lifted_base_witnesses {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    ∃ ε > 0,
      (∀ x ∈ X, ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x} a) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
        ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x, Sum.inl y} a) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
        ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x, Sum.inr y} a) := by
  set Mx := ∑ x ∈ X, (x 0 ^ 2 + x 1 ^ 2)
  have hMx : ∀ x ∈ X, x 0 ^ 2 + x 1 ^ 2 ≤ Mx := fun x hx =>
    Finset.single_le_sum (f := fun x : Plane => x 0 ^ 2 + x 1 ^ 2)
      (fun _ _ => by positivity) hx
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε * (1 + Mx) < 1 := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    have h : Tendsto (fun ε : ℝ => ε * (1 + Mx)) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun ε : ℝ => ε * (1 + Mx)) := by fun_prop
      simpa using this.tendsto 0
    exact h.eventually_lt_const one_pos
  have hD := diam_pos_of_not_collinear hsep hcol
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
      ∃ a, RegularFan.StrictWit (X.disjSum X) liftVec (liftHt ε) {Sum.inl x, Sum.inr y} a := by
    rw [Filter.eventually_all_finset]
    intro x hx
    rw [Filter.eventually_all_finset]
    intro y hy
    by_cases h : dist x y = diam X
    · filter_upwards [diam_wit_eventually hx hy h hD] with ε hε _
      exact hε
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨ε, ⟨hε, hεM⟩, hdiam⟩ := (hev1.and hev2).exists
  have hMx0 : 0 ≤ Mx := Finset.sum_nonneg fun _ _ => by positivity
  have hsmall : ∀ c : Plane, c 0 ^ 2 + c 1 ^ 2 ≤ Mx → ε * (c 0 ^ 2 + c 1 ^ 2) < 1 := by
    intro c hc
    nlinarith
  refine ⟨ε, hε, fun x hx => ?_, fun x hx y hy hxy => ?_, hdiam⟩
  · refine ⟨_, circle_wit hε x 0 le_rfl (hsmall x (hMx x hx)) {Sum.inl x} (fun z hz => ?_)
      (by simp)⟩
    simp only [Finset.mem_singleton, Sum.inl.injEq]
    refine ⟨fun h => by subst h; ring, fun h => ?_⟩
    by_contra hle
    push_neg at hle
    exact h (coords_eq_of_sq_eq_zero (le_antisymm hle (by positivity)))
  · have hxy' : x ≠ y := by
      intro h; rw [h, dist_self] at hxy; exact zero_ne_one hxy
    have hd2 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by rw [← dist_sq_coords, hxy]; norm_num
    set c : Plane := !₂[(x 0 + y 0) / 2, (x 1 + y 1) / 2]
    have hc0 : c 0 = (x 0 + y 0) / 2 := by simp [c]
    have hc1 : c 1 = (x 1 + y 1) / 2 := by simp [c]
    have hcM : c 0 ^ 2 + c 1 ^ 2 ≤ Mx := by
      rw [hc0, hc1]
      nlinarith [hMx x hx, hMx y hy, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    refine ⟨_, circle_wit hε c (1 / 4) (by norm_num) (hsmall c hcM) {Sum.inl x, Sum.inl y}
      (fun z hz => ?_) (by simp)⟩
    rw [hc0, hc1]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with rfl | rfl
      · linear_combination hd2 / 4
      · linear_combination hd2 / 4
    · push_neg at h
      have h1 := hsep z hz x hx h.1
      have h2 := hsep z hz y hy h.2
      have e1 := dist_sq_coords z x
      have e2 := dist_sq_coords z y
      have : 1 ≤ dist z x ^ 2 := by nlinarith
      have : 1 ≤ dist z y ^ 2 := by nlinarith
      nlinarith
theorem lifted_fan_exists {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) :
    ∃ T : Finset (Finset (Plane ⊕ Plane)), IsSimplicialFan (X.disjSum X) liftVec T ∧
      (∀ i ∈ X.disjSum X, ∃ τ ∈ T, i ∈ τ) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
        FanEdge T (Sum.inl x) (Sum.inl y) ∧ FanEdge T (Sum.inr x) (Sum.inr y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
        FanEdge T (Sum.inl x) (Sum.inr y) ∧ FanEdge T (Sum.inr x) (Sum.inl y)) := by
  set S := X.disjSum X with hS
  obtain ⟨ε, hε, hray, hunit, hdiam⟩ := lifted_base_witnesses hsep hcol
  obtain ⟨k, hk, hkinj⟩ : ∃ k : Plane ⊕ Plane → ℕ, (∀ m, 1 ≤ k m) ∧ Set.InjOn k (S : Set _) := by
    refine ⟨fun m => if h : m ∈ S then (S.equivFin ⟨m, h⟩ : ℕ) + 1 else 1,
      fun m => by dsimp only; split_ifs <;> omega, ?_⟩
    intro m hm m' hm' h
    simp only [Finset.mem_coe] at hm hm'
    simp only [hm, hm', dif_pos, add_left_inj] at h
    have := S.equivFin.injective (Fin.ext h)
    simpa using this
  set Good : ℝ → Finset (Plane ⊕ Plane) → Prop := fun t B =>
    ∃ a, RegularFan.Feas S liftVec (fun m => liftHt ε m + t ^ k m) a ∧
      ∀ m ∈ B, m ∈ S → inner ℝ a (liftVec m) = liftHt ε m + t ^ k m with hGood
  have hperturb : ∀ {B : Finset (Plane ⊕ Plane)} {a0 : Space3},
      RegularFan.StrictWit S liftVec (liftHt ε) B a0 → RegularFan.HasDual liftVec B →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Good t B := fun hw hd => RegularFan.eventually_wit_perturb hk hw hd
  have hne : ∀ {x y : Plane}, x ≠ y → ∀ (i j : Plane ⊕ Plane),
      (i = Sum.inl x ∨ i = Sum.inr x) → (j = Sum.inl y ∨ j = Sum.inr y) →
      Sum.elim id id i ≠ Sum.elim id id j := by
    intro x y hxy i j hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simpa using hxy
  have hev_ray : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, Good t {Sum.inl x} ∧ Good t {Sum.inr x} := by
    rw [Filter.eventually_all_finset]
    intro x hx
    obtain ⟨a, ha⟩ := hray x hx
    refine (hperturb ha (RegularFan.hasDual_single (liftVec_dual_single _))).and ?_
    have hsw := strictWit_swap ha
    simp only [Finset.image_singleton, Sum.swap_inl] at hsw
    exact hperturb hsw (RegularFan.hasDual_single (liftVec_dual_single _))
  have hev_unit : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
      Good t {Sum.inl x, Sum.inl y} ∧ Good t {Sum.inr x, Sum.inr y} := by
    rw [Filter.eventually_all_finset]; intro x hx
    rw [Filter.eventually_all_finset]; intro y hy
    by_cases hxy : dist x y = 1
    · have hxy' : x ≠ y := by intro h; rw [h, dist_self] at hxy; exact zero_ne_one hxy
      obtain ⟨a, ha⟩ := hunit x hx y hy hxy
      have h1 := hperturb ha (lifted_hasDual_pair (hne hxy' _ _ (Or.inl rfl) (Or.inl rfl)))
      have hsw := strictWit_swap ha
      simp only [Finset.image_insert, Finset.image_singleton, Sum.swap_inl] at hsw
      have h2 := hperturb hsw (lifted_hasDual_pair (hne hxy' _ _ (Or.inr rfl) (Or.inr rfl)))
      filter_upwards [h1, h2] with t ht1 ht2 _
      exact ⟨ht1, ht2⟩
    · exact Filter.Eventually.of_forall fun _ h => absurd h hxy
  have hD := diam_pos_of_not_collinear hsep hcol
  have hev_diam : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
      Good t {Sum.inl x, Sum.inr y} := by
    rw [Filter.eventually_all_finset]; intro x hx
    rw [Filter.eventually_all_finset]; intro y hy
    by_cases hxy : dist x y = diam X
    · have hxy' : x ≠ y := by intro h; rw [h, dist_self] at hxy; linarith
      obtain ⟨a, ha⟩ := hdiam x hx y hy hxy
      filter_upwards [hperturb ha (lifted_hasDual_pair (hne hxy' _ _ (Or.inl rfl) (Or.inr rfl)))]
        with t ht _
      exact ht
    · exact Filter.Eventually.of_forall fun _ h => absurd h hxy
  obtain ⟨t, ht, hgen, hr, hu, hd⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and ((RegularFan.eventually_generic (S := S) (v := liftVec) (u := liftHt ε)
      hk hkinj).and (hev_ray.and (hev_unit.and hev_diam)))).exists
  have ht0 : (0 : ℝ) < t := ht
  set u : Plane ⊕ Plane → ℝ := fun m => liftHt ε m + t ^ k m
  have hspan := liftVec_posSpan hcol
  have hu0 : ∀ m ∈ S, 0 ≤ u m := by
    intro m _
    have : 0 ≤ liftHt ε m := by
      rcases m with z | z <;> simp only [liftHt, Sum.elim_inl, Sum.elim_inr] <;> positivity
    have : 0 ≤ t ^ k m := by positivity
    simp only [u]; linarith
  have hcone : ∀ {B : Finset (Plane ⊕ Plane)}, B ⊆ S → Good t B →
      ∃ τ ∈ RegularFan.cones S liftVec u, B ⊆ τ :=
    fun hBS hB => RegularFan.exists_cone_of_active hgen hspan hBS hB
  have hedge : ∀ {i j : Plane ⊕ Plane}, i ∈ S → j ∈ S → i ≠ j → Good t {i, j} →
      FanEdge (RegularFan.cones S liftVec u) i j := by
    intro i j hi hj hij hB
    obtain ⟨τ, hτ, hBτ⟩ := hcone (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)) hB
    exact ⟨hij, τ, hτ, hBτ (by simp), hBτ (by simp)⟩
  refine ⟨RegularFan.cones S liftVec u, RegularFan.isSimplicialFan hgen hspan hu0, ?_, ?_, ?_⟩
  · intro i hi
    have hB : Good t {i} := by
      rcases i with x | x
      · exact (hr x (by simpa [hS] using hi)).1
      · exact (hr x (by simpa [hS] using hi)).2
    obtain ⟨τ, hτ, hiτ⟩ := hcone (Finset.singleton_subset_iff.2 hi) hB
    exact ⟨τ, hτ, hiτ (Finset.mem_singleton_self i)⟩
  · intro x hx y hy hxy
    have hxy' : x ≠ y := by intro h; rw [h, dist_self] at hxy; exact zero_ne_one hxy
    obtain ⟨h1, h2⟩ := hu x hx y hy hxy
    exact ⟨hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using hxy') h1,
      hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using hxy') h2⟩
  · intro x hx y hy hxy
    refine ⟨hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (hd x hx y hy hxy),
      ?_⟩
    have h2 := hd y hy x hx (by rw [dist_comm]; exact hxy)
    have : ({Sum.inr x, Sum.inl y} : Finset (Plane ⊕ Plane)) = {Sum.inl y, Sum.inr x} :=
      Finset.pair_comm _ _
    exact hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (this ▸ h2)
theorem lifted_form_no_negative_plane_of_fan {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane))
    (lam mu : Plane → Plane → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (s₁ t₁ s₂ t₂ : Plane → ℝ) :
    ¬ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      liftedForm X lam mu (fun x => a * s₁ x + b * s₂ x) (fun x => a * t₁ x + b * t₂ x) < 0 := by
  obtain ⟨T, hfan, hused, hunit, hdiam⟩ := lifted_fan_exists hsep hcol
  have hnp : NoNegativePlane (X.disjSum X) (liftedMatrix X lam mu) := by
    refine fan_theorem hfan hused (fun i _ => liftVec_ne_zero i)
      (fun i _ j _ c hc h => liftVec_ray i j c hc h) (liftedMatrix_symm X lam mu hlams hmus)
      (fun i _ j _ hij => liftedMatrix_offdiag_nonpos X lam mu hlam0 hmu0 i j hij) ?_
      (fun i hi => liftedMatrix_ker X lam mu heq i hi)
    intro i hi j hj hij hW
    rcases liftedMatrix_support X lam mu hlam1 hmuD i j hij hW with
      ⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hunit x (by simpa using hi) y (by simpa using hj) hxy).1
    · exact (hunit x (by simpa using hi) y (by simpa using hj) hxy).2
    · exact (hdiam x (by simpa using hi) y (by simpa using hj) hxy).1
    · exact (hdiam x (by simpa using hi) y (by simpa using hj) hxy).2
  intro hneg
  apply hnp (Sum.elim s₁ t₁) (Sum.elim s₂ t₂)
  intro a b hab
  have := hneg a b hab
  rw [liftedForm_eq_quadForm X lam mu hlams hmus] at this
  convert this using 2
  ext i
  cases i <;> rfl
end
end LiftedFan
section StressSign
open scoped BigOperators Real
noncomputable section
open Classical
theorem lifted_form_no_negative_plane {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane))
    (lam mu : Plane → Plane → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (s₁ t₁ s₂ t₂ : Plane → ℝ) :
    ¬ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      liftedForm X lam mu (fun x => a * s₁ x + b * s₂ x) (fun x => a * t₁ x + b * t₂ x) < 0 :=
  lifted_form_no_negative_plane_of_fan hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq
    s₁ t₁ s₂ t₂
lemma liftedForm_one_anti (X : Finset Plane) (lam mu : Plane → Plane → ℝ)
    (hmus : ∀ x y, mu x y = mu y x) (s : Plane → ℝ) (a b : ℝ) :
    liftedForm X lam mu (fun x => a * 1 + b * s x) (fun x => a * 1 + b * (-s x)) =
      b ^ 2 * (∑ x ∈ X, ∑ y ∈ X, lam x y * (s x - s y) ^ 2 -
        ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) ^ 2) -
      4 * a ^ 2 * ∑ x ∈ X, ∑ y ∈ X, mu x y := by
  have hanti : ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) = 0 := by
    have h : ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) =
        -∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) := by
      conv_rhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hmus]; ring
    linarith
  have e1 : ∀ x y, (a * 1 + b * s x - (a * 1 + b * s y)) ^ 2 +
      (a * 1 + b * -s x - (a * 1 + b * -s y)) ^ 2 = 2 * (b ^ 2 * (s x - s y) ^ 2) := by
    intro x y; ring
  have e2 : ∀ x y, (a * 1 + b * s x + (a * 1 + b * -s y)) ^ 2 =
      4 * a ^ 2 + 4 * a * b * (s x - s y) + b ^ 2 * (s x - s y) ^ 2 := by
    intro x y; ring
  have key : liftedForm X lam mu (fun x => a * 1 + b * s x) (fun x => a * 1 + b * (-s x)) =
      ∑ x ∈ X, ∑ y ∈ X, (b ^ 2 * (lam x y * (s x - s y) ^ 2 - mu x y * (s x - s y) ^ 2) -
        4 * a ^ 2 * mu x y - 4 * a * b * (mu x y * (s x - s y))) := by
    unfold liftedForm
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [e1, e2]; ring
  rw [key]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hanti, mul_zero, sub_zero]
theorem stress_sign {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane))
    (lam mu : Plane → Plane → ℝ) (hlam0 : ∀ x y, 0 ≤ lam x y) (hmu0 : ∀ x y, 0 ≤ mu x y)
    (hlams : ∀ x y, lam x y = lam y x) (hmus : ∀ x y, mu x y = mu y x)
    (hlam1 : ∀ x y, dist x y ≠ 1 → lam x y = 0) (hmuD : ∀ x y, dist x y ≠ diam X → mu x y = 0)
    (heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y))
    (z : Plane → Plane) :
    ∑ x ∈ X, ∑ y ∈ X, mu x y * ‖z x - z y‖ ^ 2 ≤ ∑ x ∈ X, ∑ y ∈ X, lam x y * ‖z x - z y‖ ^ 2 := by
  have hnorm : ∀ x y : Plane, ‖z x - z y‖ ^ 2 = (z x 0 - z y 0) ^ 2 + (z x 1 - z y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp [sq_abs]
  have hcoord : ∀ k : Fin 2,
      ∑ x ∈ X, ∑ y ∈ X, mu x y * (z x k - z y k) ^ 2 ≤
        ∑ x ∈ X, ∑ y ∈ X, lam x y * (z x k - z y k) ^ 2 := by
    intro k
    set s : Plane → ℝ := fun x => z x k
    by_contra hlt
    push_neg at hlt
    set M := ∑ x ∈ X, ∑ y ∈ X, mu x y
    have hM : 0 < M := by
      rcases (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hmu0 x y :
          0 ≤ M).eq_or_lt with h0 | h0
      · exfalso
        have hz : ∀ x ∈ X, ∀ y ∈ X, mu x y = 0 := by
          intro x hx y hy
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
            Finset.sum_nonneg fun y _ => hmu0 x y).1 h0.symm x hx
          exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hmu0 x y).1 h1 y hy
        have : ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x - s y) ^ 2 = 0 :=
          Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by rw [hz x hx y hy]; ring
        have hl : 0 ≤ ∑ x ∈ X, ∑ y ∈ X, lam x y * (s x - s y) ^ 2 :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
            mul_nonneg (hlam0 x y) (sq_nonneg _)
        simp only [s] at this hl
        linarith
      · exact h0
    apply lifted_form_no_negative_plane hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq
      (fun _ => 1) (fun _ => 1) s (fun x => -s x)
    intro a b hab
    rw [liftedForm_one_anti X lam mu hmus s a b]
    rcases hab with ha | hb
    · by_cases hb : b = 0
      · subst hb
        have : 0 < a ^ 2 := by positivity
        nlinarith
      · have : 0 < b ^ 2 := by positivity
        have : 0 ≤ a ^ 2 := sq_nonneg a
        nlinarith
    · have : 0 < b ^ 2 := by positivity
      have : 0 ≤ a ^ 2 := sq_nonneg a
      nlinarith
  have h0 := hcoord 0
  have h1 := hcoord 1
  simp only [hnorm, mul_add, Finset.sum_add_distrib]
  linarith
end
end StressSign
section FirstOrderLocking
open scoped BigOperators Real
noncomputable section
open Classical
open Locking
def HasSecondOrderExtension (X : Finset Plane) (v : Plane → Plane) : Prop :=
  ∃ M δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ∃ z : Plane → Plane,
    (∀ x ∈ X, ‖z x - t • v x‖ ≤ M * t ^ 2) ∧
    (∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → 1 ≤ dist (x + z x) (y + z y)) ∧
    (∀ x ∈ X, ∀ y ∈ X, dist x y = diam X → dist (x + z x) (y + z y) ≤ diam X)
namespace Locking
section ActiveRows
variable {X : Finset Plane}
def rowLin (c : ℝ) (x y : X) : (X → Plane) →ₗ[ℝ] ℝ where
  toFun u := c * inner ℝ ((x : Plane) - y) (u x - u y)
  map_add' u u' := by simp only [Pi.add_apply]; rw [add_sub_add_comm, inner_add_right]; ring
  map_smul' r u := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← smul_sub, inner_smul_right]; ring
lemma rowLin_apply (c : ℝ) (x y : X) (u : X → Plane) :
    rowLin c x y u = c * inner ℝ ((x : Plane) - y) (u x - u y) := rfl
def rowBil (c : ℝ) (x y : X) : (X → Plane) →L[ℝ] (X → Plane) →L[ℝ] ℝ :=
  c • (innerSL ℝ (E := Plane)).bilinearComp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Plane) x -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Plane) y)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Plane) x -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Plane) y)
lemma rowBil_apply (c : ℝ) (x y : X) (u u' : X → Plane) :
    rowBil c x y u u' = c * inner ℝ (u x - u y) (u' x - u' y) := by
  simp [rowBil, inner_sub_left]
def actA (X : Finset Plane) : (X × X) ⊕ (X × X) → (X → Plane) →ₗ[ℝ] ℝ
  | Sum.inl p => rowLin (if dist (p.1 : Plane) p.2 = 1 then 2 else 0) p.1 p.2
  | Sum.inr p => rowLin (if dist (p.1 : Plane) p.2 = diam X then -2 else 0) p.1 p.2
def actB (X : Finset Plane) : (X × X) ⊕ (X × X) → (X → Plane) →L[ℝ] (X → Plane) →L[ℝ] ℝ
  | Sum.inl p => rowBil (if dist (p.1 : Plane) p.2 = 1 then 1 else 0) p.1 p.2
  | Sum.inr p => rowBil (if dist (p.1 : Plane) p.2 = diam X then -1 else 0) p.1 p.2
lemma dist_sq_expand (x y a b : Plane) :
    dist (x + a) (y + b) ^ 2 = dist x y ^ 2 + 2 * inner ℝ (x - y) (a - b) + ‖a - b‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, show x + a - (y + b) = (x - y) + (a - b) by abel,
    norm_add_sq_real]
lemma actA_add_actB_inl (p : X × X) (u : X → Plane) :
    actA X (Sum.inl p) u + actB X (Sum.inl p) u u =
      (if dist (p.1 : Plane) p.2 = 1 then 1 else 0) *
        (dist ((p.1 : Plane) + u p.1) (p.2 + u p.2) ^ 2 - dist (p.1 : Plane) p.2 ^ 2) := by
  simp only [actA, actB, rowLin_apply, rowBil_apply, dist_sq_expand, real_inner_self_eq_norm_sq]
  split_ifs <;> ring
lemma actA_add_actB_inr (p : X × X) (u : X → Plane) :
    actA X (Sum.inr p) u + actB X (Sum.inr p) u u =
      (if dist (p.1 : Plane) p.2 = diam X then 1 else 0) *
        (dist (p.1 : Plane) p.2 ^ 2 - dist ((p.1 : Plane) + u p.1) (p.2 + u p.2) ^ 2) := by
  simp only [actA, actB, rowLin_apply, rowBil_apply, dist_sq_expand, real_inner_self_eq_norm_sq]
  split_ifs <;> ring
def ext2 (f : X × X → ℝ) : Plane → Plane → ℝ :=
  fun p q => if h : p ∈ X ∧ q ∈ X then f (⟨p, h.1⟩, ⟨q, h.2⟩) else 0
lemma ext2_coe (f : X × X → ℝ) (i : X × X) : ext2 f i.1 i.2 = f i := by
  simp [ext2]
lemma sum_pairs {M : Type*} [AddCommMonoid M] (H : Plane → Plane → M) :
    ∑ i : X × X, H i.1 i.2 = ∑ p ∈ X, ∑ q ∈ X, H p q := by
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort X]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_coe_sort X (H p)
lemma sum_pairs_inner (c : Plane → Plane → ℝ) {x0 : Plane} (hx0 : x0 ∈ X) (w : Plane) :
    ∑ p ∈ X, ∑ q ∈ X, c p q * inner ℝ (p - q) ((if p = x0 then w else 0) - if q = x0 then w else 0)
      = inner ℝ (∑ q ∈ X, (c x0 q + c q x0) • (x0 - q)) w := by
  simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ p ∈ X, ∑ q ∈ X, c p q * inner ℝ (p - q) (if p = x0 then w else 0) =
      ∑ q ∈ X, c x0 q * inner ℝ (x0 - q) w := by
    rw [Finset.sum_eq_single x0 (fun p _ hp => by simp [hp]) (fun h => absurd hx0 h)]
    simp
  have h2 : ∑ p ∈ X, ∑ q ∈ X, c p q * inner ℝ (p - q) (if q = x0 then w else 0) =
      ∑ q ∈ X, c q x0 * inner ℝ (q - x0) w := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single x0 (fun q _ hq => by simp [hq]) (fun h => absurd hx0 h)]
    simp
  rw [h1, h2, sum_inner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_smul_left, show q - x0 = -(x0 - q) by abel, inner_neg_left]
  simp; ring
end ActiveRows
lemma act_stress {X : Finset Plane} (hsep : IsSeparated X) (hcol : ¬ Collinear ℝ (X : Set Plane))
    (η : (X × X) ⊕ (X × X) → ℝ) (hη : ∀ i, 0 ≤ η i) (h0 : ∑ i, η i • actA X i = 0)
    (z : X → Plane) : 0 ≤ ∑ i, η i * actB X i z z := by
  set c1 : Plane → Plane → ℝ := fun p q =>
    if dist p q = 1 then ext2 (fun i : X × X => η (Sum.inl i)) p q else 0
  set c2 : Plane → Plane → ℝ := fun p q =>
    if dist p q = diam X then ext2 (fun i : X × X => η (Sum.inr i)) p q else 0
  have hc1 : ∀ i : X × X, c1 i.1 i.2 =
      if dist (i.1 : Plane) i.2 = 1 then η (Sum.inl i) else 0 := fun i => by
    simp only [c1, ext2_coe]
  have hc2 : ∀ i : X × X, c2 i.1 i.2 =
      if dist (i.1 : Plane) i.2 = diam X then η (Sum.inr i) else 0 := fun i => by
    simp only [c2, ext2_coe]
  have hc1n : ∀ p q, 0 ≤ c1 p q := fun p q => by
    simp only [c1, ext2]; split_ifs <;> simp [hη]
  have hc2n : ∀ p q, 0 ≤ c2 p q := fun p q => by
    simp only [c2, ext2]; split_ifs <;> simp [hη]
  set lam : Plane → Plane → ℝ := fun p q => c1 p q + c1 q p
  set mu : Plane → Plane → ℝ := fun p q => c2 p q + c2 q p
  have heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y) := by
    intro x0 hx0
    refine ext_inner_right ℝ fun w => ?_
    set u : X → Plane := fun x => if (x : Plane) = x0 then w else 0
    have hu : ∑ i, η i * actA X i u = 0 := by
      have := congrArg (fun f : (X → Plane) →ₗ[ℝ] ℝ => f u) h0
      simpa [LinearMap.sum_apply] using this
    rw [Fintype.sum_sum_type] at hu
    simp only [actA, rowLin_apply] at hu
    have k1 : ∑ i : X × X, η (Sum.inl i) * ((if dist (i.1 : Plane) i.2 = 1 then 2 else 0) *
        inner ℝ ((i.1 : Plane) - i.2) (u i.1 - u i.2)) =
        2 * inner ℝ (∑ y ∈ X, lam x0 y • (x0 - y)) w := by
      have hp := sum_pairs (X := X) (fun p q => (2 * c1 p q) *
            inner ℝ (p - q) ((if p = x0 then w else 0) - if q = x0 then w else 0))
      beta_reduce at hp
      calc _ = ∑ i : X × X, (2 * c1 i.1 i.2) *
            inner ℝ ((i.1 : Plane) - i.2)
              ((if (i.1 : Plane) = x0 then w else 0) - if (i.2 : Plane) = x0 then w else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hc1, u]; split_ifs <;> ring
        _ = _ := by
            rw [hp, sum_pairs_inner _ hx0, ← real_inner_smul_left, Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [smul_smul]; congr 1; simp only [lam]; ring
    have k2 : ∑ i : X × X, η (Sum.inr i) *
        ((if dist (i.1 : Plane) i.2 = diam X then -2 else 0) *
        inner ℝ ((i.1 : Plane) - i.2) (u i.1 - u i.2)) =
        -2 * inner ℝ (∑ y ∈ X, mu x0 y • (x0 - y)) w := by
      have hp := sum_pairs (X := X) (fun p q => (-2 * c2 p q) *
            inner ℝ (p - q) ((if p = x0 then w else 0) - if q = x0 then w else 0))
      beta_reduce at hp
      calc _ = ∑ i : X × X, (-2 * c2 i.1 i.2) *
            inner ℝ ((i.1 : Plane) - i.2)
              ((if (i.1 : Plane) = x0 then w else 0) - if (i.2 : Plane) = x0 then w else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hc2, u]; split_ifs <;> ring
        _ = _ := by
            rw [hp, sum_pairs_inner _ hx0, ← real_inner_smul_left, Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [smul_smul]; congr 1; simp only [mu]; ring
    rw [k1, k2] at hu
    linarith
  set z' := extV X z
  have hz' : ∀ i : X, z' i = z i := fun i => extV_mem X z i.2
  have hS := stress_sign hsep hcol lam mu (fun p q => add_nonneg (hc1n p q) (hc1n q p))
    (fun p q => add_nonneg (hc2n p q) (hc2n q p)) (fun p q => add_comm _ _)
    (fun p q => add_comm _ _)
    (fun p q h => by simp only [lam, c1, dist_comm q p, if_neg h, add_zero])
    (fun p q h => by simp only [mu, c2, dist_comm q p, if_neg h, add_zero]) heq z'
  set N : Plane → Plane → ℝ := fun p q => ‖z' p - z' q‖ ^ 2
  have hNs : ∀ p q, N p q = N q p := fun p q => by simp only [N]; rw [norm_sub_rev]
  have hsym : ∀ c : Plane → Plane → ℝ, ∑ p ∈ X, ∑ q ∈ X, (c p q + c q p) * N p q =
      2 * ∑ p ∈ X, ∑ q ∈ X, c p q * N p q := by
    intro c
    simp only [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun p q => c q p * N p q)]
    simp only [hNs]; ring
  have hB : ∑ i, η i * actB X i z z =
      ∑ p ∈ X, ∑ q ∈ X, c1 p q * N p q - ∑ p ∈ X, ∑ q ∈ X, c2 p q * N p q := by
    simp only [Fintype.sum_sum_type, actB, rowBil_apply, real_inner_self_eq_norm_sq]
    rw [sub_eq_add_neg, ← sum_pairs (fun p q => c1 p q * N p q),
      ← sum_pairs (fun p q => c2 p q * N p q), ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc1, N, hz']; split_ifs <;> ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc2, N, hz']; split_ifs <;> ring
  have h1 := hsym c1
  have h2 := hsym c2
  simp only [lam, mu] at hS
  rw [hB]
  change ∑ p ∈ X, ∑ q ∈ X, (c2 p q + c2 q p) * N p q ≤
    ∑ p ∈ X, ∑ q ∈ X, (c1 p q + c1 q p) * N p q at hS
  linarith
end Locking
theorem secondOrder_extension {X : Finset Plane} (hsep : IsSeparated X)
    (hcol : ¬ Collinear ℝ (X : Set Plane)) (v : Plane → Plane)
    (hU : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → 0 ≤ inner ℝ (x - y) (v x - v y))
    (hT : ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X → inner ℝ (x - y) (v x - v y) ≤ 0) :
    HasSecondOrderExtension X v := by
  set v' : X → Plane := fun x => v x
  have hv : ∀ i, 0 ≤ actA X i v' := by
    rintro (⟨x, y⟩ | ⟨x, y⟩)
    · simp only [actA, rowLin_apply, v']
      split_ifs with h
      · have := hU x x.2 y y.2 h; linarith
      · simp
    · simp only [actA, rowLin_apply, v']
      split_ifs with h
      · have := hT x x.2 y y.2 h; linarith
      · simp
  obtain ⟨M, δ, hδ, hsol⟩ := exists_secondOrder_solution (actA X) (actB X)
    (fun η hη h0 z => act_stress hsep hcol η hη h0 z) v' hv
  refine ⟨M, δ, hδ, fun t ht => ?_⟩
  obtain ⟨z, hz, hfeas⟩ := hsol t ht
  refine ⟨extV X z, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · rw [extV_mem X z hx]
    calc ‖z ⟨x, hx⟩ - t • v x‖ = ‖(z - t • v') ⟨x, hx⟩‖ := rfl
      _ ≤ ‖z - t • v'‖ := norm_le_pi_norm _ _
      _ ≤ M * t ^ 2 := hz
  · have h := hfeas (Sum.inl (⟨x, hx⟩, ⟨y, hy⟩))
    rw [actA_add_actB_inl] at h
    simp only [hxy, if_true, one_mul, one_pow] at h
    rw [extV_mem X z hx, extV_mem X z hy]
    nlinarith [dist_nonneg (x := x + z ⟨x, hx⟩) (y := y + z ⟨y, hy⟩)]
  · have h := hfeas (Sum.inr (⟨x, hx⟩, ⟨y, hy⟩))
    rw [actA_add_actB_inr] at h
    simp only [hxy, if_true, one_mul] at h
    rw [extV_mem X z hx, extV_mem X z hy]
    have hD : 0 ≤ diam X := by rw [← hxy]; exact dist_nonneg
    nlinarith [dist_nonneg (x := x + z ⟨x, hx⟩) (y := y + z ⟨y, hy⟩)]
end
end FirstOrderLocking
end E99.SecondOrder
end

section -- E99Hoop.Cert.ECells
open Real
namespace E99Hoop.PairCert.Tab
structure Iv where
  lo : ℤ
  hi : ℤ
set_option maxRecDepth 10000 in
def Dn : ℤ := 1048576
set_option maxRecDepth 10000 in
def ce (p q : ℤ) : ℤ := -((-p) / q)
set_option maxRecDepth 10000 in
theorem fl_le {p q : ℤ} (hq : 0 < q) : ((p / q : ℤ) : ℝ) ≤ (p : ℝ) / q := by
  rw [le_div_iff₀ (by exact_mod_cast hq)]
  exact_mod_cast Int.ediv_mul_le p hq.ne'
set_option maxRecDepth 10000 in
theorem le_ce {p q : ℤ} (hq : 0 < q) : (p : ℝ) / q ≤ (ce p q : ℝ) := by
  have := fl_le (p := -p) hq
  unfold ce; push_cast at this ⊢
  rw [neg_div] at this; linarith
namespace Iv
set_option maxRecDepth 10000 in
def Has (I : Iv) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x * 1048576 ∧ x * 1048576 ≤ I.hi
set_option maxRecDepth 10000 in
def mul (x y : Iv) : Iv :=
  ⟨min (min (x.lo * y.lo) (x.lo * y.hi)) (min (x.hi * y.lo) (x.hi * y.hi)) / Dn, ce (max (max (x.lo * y.lo) (x.lo * y.hi)) (max (x.hi * y.lo) (x.hi * y.hi))) Dn⟩
set_option maxRecDepth 10000 in
def add (x y : Iv) : Iv := ⟨x.lo + y.lo, x.hi + y.hi⟩
set_option maxRecDepth 10000 in
def neg4 (x : Iv) : Iv := ⟨-4 * x.hi, -4 * x.lo⟩
set_option maxRecDepth 10000 in
def dbl (x : Iv) : Iv := ⟨2 * x.lo, 2 * x.hi⟩
set_option maxRecDepth 10000 in
def cos2 (x : Iv) : Iv := ⟨Dn - 2 * x.hi, Dn - 2 * x.lo⟩
set_option maxRecDepth 10000 in
def clamp (x : Iv) : Iv := ⟨max x.lo (-Dn), min x.hi Dn⟩
set_option maxRecDepth 10000 in
def mag (x : Iv) : ℤ := max (-x.lo) x.hi
set_option maxRecDepth 10000 in
theorem mul_corner {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧ x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  constructor
  · rcases le_total 0 y with hy | hy
    · have e1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right h1 hy
      refine le_trans (le_trans (min_le_left _ _) ?_) e1
      rcases le_total 0 a with ha | ha
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 ha)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 ha)
    · have e1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right h2 hy
      refine le_trans (le_trans (min_le_right _ _) ?_) e1
      rcases le_total 0 b with ha | ha
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 ha)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 ha)
  · rcases le_total 0 y with hy | hy
    · have e1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right h2 hy
      refine e1.trans (le_trans ?_ (le_max_right _ _))
      rcases le_total 0 b with ha | ha
      · exact (mul_le_mul_of_nonneg_left h4 ha).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left h3 ha).trans (le_max_left _ _)
    · have e1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right h1 hy
      refine e1.trans (le_trans ?_ (le_max_left _ _))
      rcases le_total 0 a with ha | ha
      · exact (mul_le_mul_of_nonneg_left h4 ha).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left h3 ha).trans (le_max_left _ _)
set_option maxRecDepth 10000 in
theorem Has.mul {I J : Iv} {x y : ℝ} (h : I.Has x) (h' : J.Has y) : (I.mul J).Has (x * y) := by
  obtain ⟨l, r⟩ := mul_corner h.1 h.2 h'.1 h'.2
  have hD : (0 : ℤ) < Dn := by norm_num [Dn]
  constructor
  · refine le_trans (fl_le hD) ?_
    rw [div_le_iff₀ (by exact_mod_cast hD)]
    simp only [Dn]; push_cast
    refine l.trans (le_of_eq (by ring))
  · refine le_trans ?_ (le_ce hD)
    rw [le_div_iff₀ (by exact_mod_cast hD)]
    simp only [Dn]; push_cast
    refine le_trans (le_of_eq (by ring)) r
set_option maxRecDepth 10000 in
theorem Has.add {I J : Iv} {x y : ℝ} (h : I.Has x) (h' : J.Has y) : (I.add J).Has (x + y) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  constructor <;> · simp only [Iv.add]; push_cast; linarith
set_option maxRecDepth 10000 in
theorem Has.neg4 {I : Iv} {x : ℝ} (h : I.Has x) : I.neg4.Has (-4 * x) := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> · simp only [Iv.neg4]; push_cast; linarith
set_option maxRecDepth 10000 in
theorem Has.dbl {I : Iv} {x : ℝ} (h : I.Has x) : I.dbl.Has (2 * x) := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> · simp only [Iv.dbl]; push_cast; linarith
set_option maxRecDepth 10000 in
theorem Has.cos2 {I : Iv} {x : ℝ} (h : I.Has x) : I.cos2.Has (1 - 2 * x) := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> · simp only [Iv.cos2, Dn]; push_cast; linarith
set_option maxRecDepth 10000 in
theorem Has.clamp {I : Iv} {x : ℝ} (h : I.Has x) (hx : |x| ≤ 1) : I.clamp.Has x := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := abs_le.1 hx
  constructor
  · simp only [Iv.clamp, Dn]; push_cast; exact max_le h1 (by linarith)
  · simp only [Iv.clamp, Dn]; push_cast; exact le_min h2 (by linarith)
set_option maxRecDepth 10000 in
theorem Has.mag {I : Iv} {x : ℝ} (h : I.Has x) : |x| * 1048576 ≤ I.mag := by
  obtain ⟨h1, h2⟩ := h
  have e : |x| * 1048576 = |x * 1048576| := by rw [abs_mul]; norm_num
  rw [e, abs_le]
  simp only [Iv.mag]; push_cast
  constructor
  · have := le_max_left (-(I.lo : ℝ)) (I.hi : ℝ); linarith
  · exact h2.trans (le_max_right _ _)
set_option maxRecDepth 10000 in
theorem Has.mul_bd {I : Iv} {x e : ℝ} {E : ℤ} (h : I.Has x) (he : |e| * 1048576 ≤ E) : |x * e| * 1048576 ≤ (I.mag * E : ℤ) / 1048576 := by
  have h1 := h.mag
  have h2 : (|x| * 1048576) * (|e| * 1048576) ≤ (I.mag : ℝ) * E :=
    mul_le_mul h1 he (by positivity) (le_trans (by positivity) h1)
  rw [abs_mul, le_div_iff₀ (by norm_num)]
  push_cast; linarith
end Iv
structure St where
  s : Iv
  c : Iv
  a1 : Iv
  b1 : Iv
  a2 : Iv
  b2 : Iv
  ra : ℤ
  rb : ℤ
set_option maxRecDepth 10000 in
def St.step (x : St) : St :=
  { s := (x.s.mul x.c).dbl.clamp
    c := (x.s.mul x.s).cos2.clamp
    a1 := (x.s.mul x.b1).neg4
    b1 := ((x.c.mul x.b1).add (x.s.mul x.a1)).dbl
    a2 := (x.s.mul x.b2).neg4
    b2 := ((x.c.mul x.b2).add (x.s.mul x.a2)).dbl
    ra := 4 * ce (x.s.mag * x.rb) Dn + 1153434
    rb := 2 * (ce (x.c.mag * x.rb) Dn + ce (x.s.mag * x.ra) Dn) + 1153434 }
set_option maxRecDepth 10000 in
def St.A (x : St) (ec es : ℤ) : ℤ := ce (x.a1.mag * ec + x.a2.mag * es) Dn + x.ra
set_option maxRecDepth 10000 in
def St.B (x : St) (ec es : ℤ) : ℤ := ce (x.b1.mag * ec + x.b2.mag * es) Dn + x.rb
set_option maxRecDepth 10000 in
def St.Inv (x : St) (α β y A B : ℝ) : Prop :=
  x.s.Has (Real.sin y) ∧ x.c.Has (Real.cos y) ∧ ∃ p1 q1 p2 q2 : ℝ, x.a1.Has p1 ∧ x.b1.Has q1 ∧ x.a2.Has p2 ∧ x.b2.Has q2 ∧
    |A - (p1 * α + p2 * β)| * 1048576 ≤ x.ra ∧ |B - (q1 * α + q2 * β)| * 1048576 ≤ x.rb
set_option maxRecDepth 10000 in
theorem le_ceD {x : ℝ} {p : ℤ} (h : x ≤ (p : ℝ) / 1048576) : x ≤ (ce p Dn : ℝ) := by
  have := le_ce (p := p) (q := Dn) (by norm_num [Dn])
  simp only [Dn] at this ⊢; push_cast at this; exact h.trans this
set_option maxRecDepth 10000 in
theorem St.Inv.step {x : St} {α β y A B A' B' S : ℝ} (h : x.Inv α β y A B) (hS : 2 ^ 24 ≤ S) (hA : |A| ≤ 900) (hB : |B| ≤ 900)
    (h1 : |A' - (-4 * Real.sin y * B - 2 * B ^ 2 / S)| ≤ 1) (h2 : |B' - (2 * (Real.cos y * B + Real.sin y * A) + 2 * (A * B) / S)| ≤ 1) :
    x.step.Inv α β (2 * y) A' B' := by
  obtain ⟨hs, hc, p1, q1, p2, q2, g1, g2, g3, g4, r1, r2⟩ := h
  have S0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have u1 : |2 * B ^ 2 / S| ≤ 98 / 1000 := by
    rw [abs_div, abs_of_pos S0, div_le_iff₀ S0]
    have : B ^ 2 ≤ 900 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have u2 : |2 * (A * B) / S| ≤ 98 / 1000 := by
    rw [abs_div, abs_of_pos S0, div_le_iff₀ S0, abs_mul, abs_mul, abs_two]
    have : |A| * |B| ≤ 900 * 900 := mul_le_mul hA hB (abs_nonneg _) (by norm_num)
    nlinarith
  refine ⟨?_, ?_, -4 * (Real.sin y * q1), 2 * (Real.cos y * q1 + Real.sin y * p1), -4 * (Real.sin y * q2), 2 * (Real.cos y * q2 + Real.sin y * p2),
    (hs.mul g2).neg4, ((hc.mul g2).add (hs.mul g1)).dbl, (hs.mul g4).neg4, ((hc.mul g4).add (hs.mul g3)).dbl, ?_, ?_⟩
  · have : Real.sin (2 * y) = 2 * (Real.sin y * Real.cos y) := by rw [Real.sin_two_mul]; ring
    rw [this]
    exact (hs.mul hc).dbl.clamp (by rw [← this]; exact Real.abs_sin_le_one _)
  · have : Real.cos (2 * y) = 1 - 2 * (Real.sin y * Real.sin y) := by rw [Real.cos_two_mul, Real.cos_sq']; ring
    rw [this]
    exact (hs.mul hs).cos2.clamp (by rw [← this]; exact Real.abs_cos_le_one _)
  · have k := le_ceD (hs.mul_bd r2)
    set z : ℝ := B - (q1 * α + q2 * β)
    have e : A' - (-4 * (Real.sin y * q1) * α + -4 * (Real.sin y * q2) * β) =
        (A' - (-4 * Real.sin y * B - 2 * B ^ 2 / S)) - 4 * (Real.sin y * z) - 2 * B ^ 2 / S := by simp only [z]; ring
    have : |A' - (-4 * (Real.sin y * q1) * α + -4 * (Real.sin y * q2) * β)| ≤ 1 + 4 * |Real.sin y * z| + 98 / 1000 := by
      rw [e]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 ?_)) u1)
      rw [abs_mul]; norm_num
    simp only [St.step]; push_cast; linarith
  · have k1 := le_ceD (hc.mul_bd r2)
    have k2 := le_ceD (hs.mul_bd r1)
    set z : ℝ := B - (q1 * α + q2 * β)
    set t : ℝ := A - (p1 * α + p2 * β)
    have e : B' - (2 * (Real.cos y * q1 + Real.sin y * p1) * α + 2 * (Real.cos y * q2 + Real.sin y * p2) * β) =
        (B' - (2 * (Real.cos y * B + Real.sin y * A) + 2 * (A * B) / S)) + 2 * (Real.cos y * z + Real.sin y * t) + 2 * (A * B) / S := by simp only [z, t]; ring
    have : |B' - (2 * (Real.cos y * q1 + Real.sin y * p1) * α + 2 * (Real.cos y * q2 + Real.sin y * p2) * β)| ≤
        1 + 2 * (|Real.cos y * z| + |Real.sin y * t|) + 98 / 1000 := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 ?_)) u2)
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    simp only [St.step]; push_cast; linarith
set_option maxRecDepth 10000 in
theorem St.Inv.bd {x : St} {α β y A B : ℝ} {ec es : ℤ} (h : x.Inv α β y A B) (hα : |α| * 1048576 ≤ ec) (hβ : |β| * 1048576 ≤ es) :
    |A| * 1048576 ≤ x.A ec es ∧ |B| * 1048576 ≤ x.B ec es := by
  obtain ⟨-, -, p1, q1, p2, q2, g1, g2, g3, g4, r1, r2⟩ := h
  have main : ∀ {I J : Iv} {p q Z : ℝ} {r : ℤ}, I.Has p → J.Has q → |Z - (p * α + q * β)| * 1048576 ≤ r →
      |Z| * 1048576 ≤ (ce (I.mag * ec + J.mag * es) Dn + r : ℤ) := by
    intro I J p q Z r hp hq hr
    have k1 := hp.mul_bd hα
    have k2 := hq.mul_bd hβ
    have k3 := le_ceD (x := |p * α| * 1048576 + |q * β| * 1048576) (p := I.mag * ec + J.mag * es) (by push_cast at k1 k2 ⊢; linarith)
    have k4 : |Z| ≤ |Z - (p * α + q * β)| + (|p * α| + |q * β|) := by
      have : Z = (Z - (p * α + q * β)) + (p * α + q * β) := by ring
      calc |Z| = |(Z - (p * α + q * β)) + (p * α + q * β)| := by rw [← this]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    push_cast; linarith
  exact ⟨main g1 g3 r1, main g2 g4 r2⟩
set_option maxRecDepth 10000 in
def cosN (x e : ℤ) : ℤ := Dn * (40320 * 250 ^ 8 - 20160 * x ^ 2 * 250 ^ 6 + 1680 * x ^ 4 * 250 ^ 4 - 56 * x ^ 6 * 250 ^ 2 + e * x ^ 8)
set_option maxRecDepth 10000 in
def sinN (x e : ℤ) : ℤ := Dn * (362880 * x * 250 ^ 8 - 60480 * x ^ 3 * 250 ^ 6 + 3024 * x ^ 5 * 250 ^ 4 - 72 * x ^ 7 * 250 ^ 2 + e * x ^ 9)
set_option maxRecDepth 10000 in
def St.init (i : ℤ) : St :=
  { s := ⟨sinN i (-1) / (362880 * 250 ^ 9), ce (sinN (i + 1) 1) (362880 * 250 ^ 9)⟩
    c := ⟨cosN (i + 1) (-1) / (40320 * 250 ^ 8), ce (cosN i 1) (40320 * 250 ^ 8)⟩
    a1 := ⟨Dn, Dn⟩
    b1 := ⟨0, 0⟩
    a2 := ⟨0, 0⟩
    b2 := ⟨Dn, Dn⟩
    ra := 0
    rb := 0 }
set_option maxRecDepth 10000 in
def tE (i : ℤ) : ℤ := ce (Dn * 1535 * (i + 1) ^ 2) (1000 * (250 ^ 2 - (i + 1) ^ 2))
set_option maxRecDepth 10000 in
def ecI (i : ℤ) : ℤ := ce (Dn * 276) 100 + tE i
set_option maxRecDepth 10000 in
def esI (i : ℤ) : ℤ := ce ((i + 1) * (ce (Dn * 159) 100 + tE i)) 250 + ce (6 * Dn) 10
set_option maxRecDepth 10000 in
theorem cos_encl {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 - x ^ 8 / 40320 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := cos_taylor 4 x
  rw [abs_of_nonneg hx] at h
  have e : cosT 4 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by
    simp only [cosT, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]; ring
  rw [e, show (Nat.factorial (2 * 4) : ℝ) = 40320 by norm_num [Nat.factorial], abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]
set_option maxRecDepth 10000 in
theorem sin_encl {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 - x ^ 9 / 362880 ≤ Real.sin x ∧
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := sin_taylor 4 x
  rw [abs_of_nonneg hx] at h
  have e : sinT 4 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by
    simp only [sinT, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]; ring
  rw [e, show (Nat.factorial (2 * 4 + 1) : ℝ) = 362880 by norm_num [Nat.factorial], abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]
set_option maxRecDepth 10000 in
theorem cosN_eq (x e : ℤ) : ((cosN x e : ℤ) : ℝ) / ((40320 * 250 ^ 8 : ℤ) : ℝ) =
    (1 - (x / 250 : ℝ) ^ 2 / 2 + (x / 250 : ℝ) ^ 4 / 24 - (x / 250 : ℝ) ^ 6 / 720 + e * ((x / 250 : ℝ) ^ 8 / 40320)) * 1048576 := by
  unfold cosN Dn; push_cast; ring
set_option maxRecDepth 10000 in
theorem sinN_eq (x e : ℤ) : ((sinN x e : ℤ) : ℝ) / ((362880 * 250 ^ 9 : ℤ) : ℝ) =
    ((x / 250 : ℝ) - (x / 250 : ℝ) ^ 3 / 6 + (x / 250 : ℝ) ^ 5 / 120 - (x / 250 : ℝ) ^ 7 / 5040 + e * ((x / 250 : ℝ) ^ 9 / 362880)) * 1048576 := by
  unfold sinN Dn; push_cast; ring
set_option maxRecDepth 10000 in
theorem init_inv {i : ℕ} (hi : i < 227) {y : ℝ} (h1 : (i : ℝ) / 250 ≤ y) (h2 : y ≤ ((i : ℝ) + 1) / 250) (α β : ℝ) : (St.init i).Inv α β y α β := by
  have i0 : (0 : ℝ) ≤ (i : ℝ) / 250 := by positivity
  have i1 : ((i : ℝ) + 1) / 250 ≤ 1 := by
    have : (i : ℝ) + 1 ≤ 227 := by exact_mod_cast hi
    linarith
  have pi3 := Real.pi_gt_three
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, 1, 0, 0, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (fl_le (by norm_num)).trans ?_
    rw [sinN_eq]
    have m : Real.sin ((i : ℝ) / 250) ≤ Real.sin y := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
    have := (sin_encl i0).1
    push_cast; nlinarith
  · refine le_trans ?_ (le_ce (by norm_num))
    rw [sinN_eq]
    have m : Real.sin y ≤ Real.sin (((i : ℝ) + 1) / 250) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h2
    have := (sin_encl (i0.trans (h1.trans h2))).2
    push_cast; nlinarith
  · refine (fl_le (by norm_num)).trans ?_
    rw [cosN_eq]
    have m : Real.cos (((i : ℝ) + 1) / 250) ≤ Real.cos y := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
    have := (cos_encl (i0.trans (h1.trans h2))).1
    push_cast; nlinarith
  · refine le_trans ?_ (le_ce (by norm_num))
    rw [cosN_eq]
    have m : Real.cos y ≤ Real.cos ((i : ℝ) / 250) := Real.cos_le_cos_of_nonneg_of_le_pi i0 (by linarith) h1
    have := (cos_encl i0).2
    push_cast; nlinarith
  · simp [St.init, Iv.Has, Dn]
  · simp [St.init, Iv.Has]
  · simp [St.init, Iv.Has]
  · simp [St.init, Iv.Has, Dn]
  · simp [St.init]
  · simp [St.init]
set_option maxRecDepth 10000 in
theorem aux_q {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ 227) : 0 < 1000 * (250 ^ 2 - z ^ 2) := by nlinarith
set_option maxRecDepth 10000 in
theorem aux_h {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 908 / 1000) : 0 < 1 - h ^ 2 := by nlinarith
set_option maxRecDepth 10000 in
theorem tE_le {i : ℕ} (hi : i < 227) {y : ℝ} (y0 : 0 ≤ y) (h2 : y ≤ ((i : ℝ) + 1) / 250) : 1535 / 1000 * y ^ 2 / (1 - y ^ 2) * 1048576 ≤ tE i := by
  have hi' : (i : ℤ) + 1 ≤ 227 := by exact_mod_cast hi
  have hq : (0 : ℤ) < 1000 * (250 ^ 2 - ((i : ℤ) + 1) ^ 2) := aux_q (by positivity) hi'
  refine le_trans ?_ (le_ce hq)
  set h : ℝ := ((i : ℝ) + 1) / 250 with hh
  have h9 : h ≤ 908 / 1000 := by
    have : (i : ℝ) + 1 ≤ 227 := by exact_mod_cast hi
    rw [hh]; linarith
  have e : (((Dn * 1535 * ((i : ℤ) + 1) ^ 2 : ℤ)) : ℝ) / ((1000 * (250 ^ 2 - ((i : ℤ) + 1) ^ 2) : ℤ) : ℝ) = 1535 / 1000 * h ^ 2 / (1 - h ^ 2) * 1048576 := by
    have e1 : (i : ℝ) + 1 = 250 * h := by rw [hh]; ring
    have e2 : (1 - h ^ 2) ≠ 0 := (aux_h (y0.trans h2) h9).ne'
    have e3 : ((Dn * 1535 * ((i : ℤ) + 1) ^ 2 : ℤ) : ℝ) = 62500 * 1535 * 1048576 * h ^ 2 := by unfold Dn; push_cast; rw [e1]; ring
    have e4 : ((1000 * (250 ^ 2 - ((i : ℤ) + 1) ^ 2) : ℤ) : ℝ) = 62500000 * (1 - h ^ 2) := by push_cast; rw [e1]; ring
    rw [e3, e4]
    field_simp; ring
  rw [e]
  have h3 : y ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ y0 h2 2
  have h4 : 0 < 1 - h ^ 2 := aux_h (y0.trans h2) h9
  refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
  rw [div_le_div_iff₀ (by linarith) h4]
  linarith
set_option maxRecDepth 10000 in
def cellOK (P Q R : ℤ) (i : ℕ) : Bool :=
  let ec := ecI i
  let es := esI i
  let x0 := St.init i
  let x1 := x0.step
  let x2 := x1.step
  let x3 := x2.step
  let x4 := x3.step
  let x5 := x4.step
  let m : ℤ := 900 * Dn
  decide (x0.A ec es ≤ m) && decide (x0.B ec es ≤ m) && decide (x1.A ec es ≤ m) && decide (x1.B ec es ≤ m) && decide (x2.A ec es ≤ m) && decide (x2.B ec es ≤ m) &&
    decide (x3.A ec es ≤ m) && decide (x3.B ec es ≤ m) && decide (x4.A ec es ≤ m) && decide (x4.B ec es ≤ m) &&
    decide (x3.A ec es ^ 2 + x3.B ec es ^ 2 ≤ (P * Dn) ^ 2) && decide (x4.A ec es ^ 2 + x4.B ec es ^ 2 ≤ (Q * Dn) ^ 2) &&
    decide (x5.A ec es ^ 2 + x5.B ec es ^ 2 ≤ (R * Dn) ^ 2)
set_option maxRecDepth 100000 in
theorem cells_lo : (List.range 197).all (cellOK 70 235 620) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cells_hi : (List.range 227).all (cellOK 270 800 1740) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem le_of_D {a : ℝ} {b : ℤ} (h : |a| * 1048576 ≤ b) (hb : b ≤ 900 * Dn) : |a| ≤ 900 := by
  have : (b : ℝ) ≤ 900 * 1048576 := by have := (Int.cast_le (R := ℝ)).2 hb; unfold Dn at this; push_cast at this; linarith
  linarith
set_option maxRecDepth 10000 in
theorem sq_of_D {a b : ℝ} {p q N : ℤ} (h : |a| * 1048576 ≤ p) (h' : |b| * 1048576 ≤ q) (hN : p ^ 2 + q ^ 2 ≤ (N * Dn) ^ 2) : a ^ 2 + b ^ 2 ≤ (N : ℝ) ^ 2 := by
  have h1 : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤ (N * 1048576) ^ 2 := by have := (Int.cast_le (R := ℝ)).2 hN; unfold Dn at this; push_cast at this; exact this
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  have h3 := pow_le_pow_left₀ (by positivity) h' 2
  rw [mul_pow, sq_abs] at h2 h3
  nlinarith
set_option maxRecDepth 10000 in
theorem cell_sound {P Q R : ℤ} {i : ℕ} (hi : i < 227) (hc : cellOK P Q R i = true) {S y : ℝ} (hS : 2 ^ 24 ≤ S) (y0 : 0 ≤ y) (h1 : (i : ℝ) / 250 ≤ y)
    (h2 : y ≤ ((i : ℝ) + 1) / 250) {A B : ℕ → ℝ} (hA : |A 0| ≤ 276 / 100 + 1535 / 1000 * y ^ 2 / (1 - y ^ 2))
    (hB : |B 0| ≤ y * (159 / 100 + 1535 / 1000 * y ^ 2 / (1 - y ^ 2)) + 6 / 10)
    (sA : ∀ k < 5, |A (k + 1) - (-4 * Real.sin (2 ^ k * y) * B k - 2 * B k ^ 2 / S)| ≤ 1)
    (sB : ∀ k < 5, |B (k + 1) - (2 * (Real.cos (2 ^ k * y) * B k + Real.sin (2 ^ k * y) * A k) + 2 * (A k * B k) / S)| ≤ 1) :
    (A 3 ^ 2 + B 3 ^ 2 ≤ (P : ℝ) ^ 2 ∧ A 4 ^ 2 + B 4 ^ 2 ≤ (Q : ℝ) ^ 2 ∧ A 5 ^ 2 + B 5 ^ 2 ≤ (R : ℝ) ^ 2) ∧ ∀ k ≤ 4, |A k| ≤ 900 ∧ |B k| ≤ 900 := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, b0⟩, a1⟩, b1⟩, a2⟩, b2⟩, a3⟩, b3⟩, a4⟩, b4⟩, n3⟩, n4⟩, n5⟩ := hc
  have t := tE_le hi y0 h2
  set u : ℝ := 1535 / 1000 * y ^ 2 / (1 - y ^ 2)
  have hα : |A 0| * 1048576 ≤ ecI i := by
    have := le_ce (p := Dn * 276) (q := 100) (by norm_num)
    unfold ecI; push_cast at this ⊢; simp only [Dn] at this ⊢; push_cast at this ⊢; linarith
  have hβ : |B 0| * 1048576 ≤ esI i := by
    have hDn : ((Dn : ℤ) : ℝ) = 1048576 := by unfold Dn; norm_num
    have k1 := le_ce (p := Dn * 159) (q := 100) (by norm_num)
    have k2 := le_ce (p := 6 * Dn) (q := 10) (by norm_num)
    have k3 := le_ce (p := ((i : ℤ) + 1) * (ce (Dn * 159) 100 + tE i)) (q := 250) (by norm_num)
    unfold esI
    generalize ce ((((i : ℕ) : ℤ) + 1) * (ce (Dn * 159) 100 + tE i)) 250 = r3 at k3 ⊢
    generalize ce (6 * Dn) 10 = r2 at k2 ⊢
    generalize ce (Dn * 159) 100 = r1 at k1 k3 ⊢
    push_cast at k1 k2 k3 ⊢
    rw [hDn] at k1 k2
    set w : ℝ := (r1 : ℝ) + (tE i : ℝ)
    have k4 : (159 / 100 + u) * 1048576 ≤ w := by simp only [w]; linarith
    have hy2 : y ^ 2 < 1 := by
      have : (i : ℝ) + 1 ≤ 227 := by exact_mod_cast hi
      have := aux_h y0 (by linarith)
      linarith
    have u0 : 0 ≤ u := div_nonneg (by positivity) (by linarith)
    have k5 : y * ((159 / 100 + u) * 1048576) ≤ ((i : ℝ) + 1) / 250 * w :=
      mul_le_mul h2 k4 (mul_nonneg (by linarith) (by norm_num)) (y0.trans h2)
    have k6 : ((i : ℝ) + 1) / 250 * w = ((i : ℝ) + 1) * w / 250 := by ring
    linarith
  have I0 := init_inv hi h1 h2 (A 0) (B 0)
  have go : ∀ {x : St} {k : ℕ}, k < 5 → x.Inv (A 0) (B 0) (2 ^ k * y) (A k) (B k) → x.A (ecI i) (esI i) ≤ 900 * Dn → x.B (ecI i) (esI i) ≤ 900 * Dn →
      x.step.Inv (A 0) (B 0) (2 ^ (k + 1) * y) (A (k + 1)) (B (k + 1)) := by
    intro x k hk I ha hb
    have b := I.bd hα hβ
    have := I.step hS (le_of_D b.1 ha) (le_of_D b.2 hb) (sA k hk) (sB k hk)
    rwa [show 2 ^ (k + 1) * y = 2 * (2 ^ k * y) by ring]
  have I1 := go (k := 0) (by norm_num) (by simpa using I0) a0 b0
  have I2 := go (k := 1) (by norm_num) I1 a1 b1
  have I3 := go (k := 2) (by norm_num) I2 a2 b2
  have I4 := go (k := 3) (by norm_num) I3 a3 b3
  have I5 := go (k := 4) (by norm_num) I4 a4 b4
  have d3 := I3.bd hα hβ
  have d4 := I4.bd hα hβ
  have d5 := I5.bd hα hβ
  have d0 := I0.bd hα hβ
  have d1 := I1.bd hα hβ
  have d2 := I2.bd hα hβ
  refine ⟨⟨sq_of_D d3.1 d3.2 n3, sq_of_D d4.1 d4.2 n4, sq_of_D d5.1 d5.2 n5⟩, ?_⟩
  intro k hk
  interval_cases k
  · exact ⟨le_of_D d0.1 a0, le_of_D d0.2 b0⟩
  · exact ⟨le_of_D d1.1 a1, le_of_D d1.2 b1⟩
  · exact ⟨le_of_D d2.1 a2, le_of_D d2.2 b2⟩
  · exact ⟨le_of_D d3.1 a3, le_of_D d3.2 b3⟩
  · exact ⟨le_of_D d4.1 a4, le_of_D d4.2 b4⟩
set_option maxRecDepth 10000 in
theorem chain {S y : ℝ} (hS : 2 ^ 24 ≤ S) (y0 : 0 ≤ y) (y1 : y ≤ 907 / 1000) {A B : ℕ → ℝ} (hA : |A 0| ≤ 276 / 100 + 1535 / 1000 * y ^ 2 / (1 - y ^ 2))
    (hB : |B 0| ≤ y * (159 / 100 + 1535 / 1000 * y ^ 2 / (1 - y ^ 2)) + 6 / 10)
    (sA : ∀ k < 5, |A (k + 1) - (-4 * Real.sin (2 ^ k * y) * B k - 2 * B k ^ 2 / S)| ≤ 1)
    (sB : ∀ k < 5, |B (k + 1) - (2 * (Real.cos (2 ^ k * y) * B k + Real.sin (2 ^ k * y) * A k) + 2 * (A k * B k) / S)| ≤ 1) :
    (A 3 ^ 2 + B 3 ^ 2 ≤ 270 ^ 2 ∧ A 4 ^ 2 + B 4 ^ 2 ≤ 800 ^ 2 ∧ A 5 ^ 2 + B 5 ^ 2 ≤ 1740 ^ 2) ∧
      (y ≤ 786 / 1000 → A 3 ^ 2 + B 3 ^ 2 ≤ 70 ^ 2 ∧ A 4 ^ 2 + B 4 ^ 2 ≤ 235 ^ 2 ∧ A 5 ^ 2 + B 5 ^ 2 ≤ 620 ^ 2) ∧ ∀ k ≤ 4, |A k| ≤ 900 ∧ |B k| ≤ 900 := by
  have f1 := Nat.floor_le (show (0 : ℝ) ≤ 250 * y by positivity)
  have f2 := Nat.lt_floor_add_one (250 * y)
  have h1 : ((⌊250 * y⌋₊ : ℕ) : ℝ) / 250 ≤ y := by linarith
  have h2 : y ≤ (((⌊250 * y⌋₊ : ℕ) : ℝ) + 1) / 250 := by linarith
  have hi : ⌊250 * y⌋₊ < 227 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
  have hh := cell_sound hi (List.all_eq_true.1 cells_hi _ (List.mem_range.2 hi)) hS y0 h1 h2 hA hB sA sB
  refine ⟨by exact_mod_cast hh.1, ?_, hh.2⟩
  intro y2
  have hi' : ⌊250 * y⌋₊ < 197 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
  have := (cell_sound hi (List.all_eq_true.1 cells_lo _ (List.mem_range.2 hi')) hS y0 h1 h2 hA hB sA sB).1
  exact_mod_cast this
end E99Hoop.PairCert.Tab
end

section -- E99Hoop.Cert.KernelS
namespace E99Hoop.PairCert
def repS (w k : Nat) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w k)) 1) (Nat.sub (Nat.pow 2 w) 1)
theorem repS_eq (w k : Nat) : repS w k = rep w k := by
  have h : Nat.shiftLeft 1 (Nat.mul w k) = Nat.pow 2 (Nat.mul w k) := by
    show 1 <<< (Nat.mul w k) = 2 ^ (Nat.mul w k)
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  unfold repS rep
  rw [h]
def Par.conS (P : Par) : Con :=
  { P.con with
    rA := repS P.F (Nat.mul 48 (Nat.add (Nat.mul P.c P.nc) 3))
    topA := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) (repS P.F (Nat.mul 48 (Nat.add (Nat.mul P.c P.nc) 3)))
    top := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) (repS P.F (Nat.mul 48 (Nat.mul P.c P.nc))) }
theorem Par.conS_eq (P : Par) : P.conS = P.con := by
  unfold Par.conS
  rw [repS_eq, repS_eq]
  rfl
end E99Hoop.PairCert
end
