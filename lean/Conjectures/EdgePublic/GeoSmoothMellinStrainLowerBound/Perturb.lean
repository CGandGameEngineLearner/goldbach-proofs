import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian

/-!
  General-position perturbation (reducing `net q Q n x` to `net (q/2) (2*Q) n x'` with `noFour x'`),
  plus Euler/chord-area identity (LB13) preparation.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical Matrix

lemma chord_symm (a c : X) : chord a c = chord c a := by
  unfold chord; congr 1; congr 1; ext i; ring

lemma chord_triangle (a c d : X) : chord a d ≤ chord a c + chord c d := by
  rw [chord_eq_norm_toE3, chord_eq_norm_toE3, chord_eq_norm_toE3]
  have := norm_sub_le_norm_sub_add_norm_sub (toE3 a) (toE3 c) (toE3 d)
  exact this

lemma dot_sub_le_chord {a c z : X} (hz : sphere z) :
    |dot z a - dot z c| ≤ chord a c := by
  rw [show dot z a - dot z c = inner ℝ (toE3 z) (toE3 a - toE3 c) by
    rw [inner_sub_right, inner_toE3, inner_toE3]]
  rw [chord_eq_norm_toE3]
  have hnz : ‖toE3 z‖ = 1 := by
    have := norm_sq_toE3 z; rw [hz] at this; nlinarith [norm_nonneg (toE3 z)]
  simpa [hnz] using abs_real_inner_le_norm (toE3 z) (toE3 a - toE3 c)

lemma sphere_chord_le_two {a c : X} (ha : sphere a) (hc : sphere c) : chord a c ≤ 2 := by
  have hd : |dot a c| ≤ 1 := by
    rw [← inner_toE3]
    have hna : ‖toE3 a‖ = 1 := by have := norm_sq_toE3 a; rw [ha] at this; nlinarith [norm_nonneg (toE3 a)]
    have hnc : ‖toE3 c‖ = 1 := by have := norm_sq_toE3 c; rw [hc] at this; nlinarith [norm_nonneg (toE3 c)]
    simpa [hna, hnc] using abs_real_inner_le_norm (toE3 a) (toE3 c)
  have hsq : chord a c ^ 2 ≤ 4 := by
    rw [chord_sq_sphere ha hc]; linarith [(abs_le.mp hd).1]
  nlinarith [chord_nonneg a c]

lemma eq_of_chord_eq_zero {a c : X} (h : chord a c = 0) : a = c := by
  rw [chord_eq_norm_toE3, norm_eq_zero, sub_eq_zero] at h
  exact (WithLp.equiv 2 X).symm.injective h

lemma chord_pos_of_ne {a c : X} (h : a ≠ c) : 0 < chord a c :=
  lt_of_le_of_ne (chord_nonneg a c) (fun he => h (eq_of_chord_eq_zero he.symm))

/-- Cross product of two distinct edge vectors among 3 distinct points on S^2 is nonzero. -/
lemma cross_ne_zero_of_three_sphere {a c d : X}
    (ha : sphere a) (hc : sphere c) (hd : sphere d)
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    (c - a) ⨯₃ (d - a) ≠ 0 := by
  intro hz
  have hu : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hlag := cross_cross_eq_smul_sub_smul (c - a) (d - a) (c - a)
  -- Simpler: Lagrange identity ‖u × v‖² = ‖u‖² ‖v‖² - (u·v)²
  have hdot : (c - a) ⬝ᵥ (c - a) ≠ 0 := by
    rw [← chord_sq]; exact (sq_pos_of_pos (chord_pos_of_ne hac.symm)).ne'
  let t : ℝ := ((c - a) ⬝ᵥ (d - a)) / ((c - a) ⬝ᵥ (c - a))
  have hv_eq : d - a = t • (c - a) := by
    have hpar : ((d - a) - t • (c - a)) ⨯₃ (c - a) = 0 := by
      have h0 : ((c - a) ⨯₃ (d - a)) 0 = 0 := congrFun hz 0
      have h1 : ((c - a) ⨯₃ (d - a)) 1 = 0 := congrFun hz 1
      have h2 : ((c - a) ⨯₃ (d - a)) 2 = 0 := congrFun hz 2
      simp only [cross_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      ext i; fin_cases i
      · change (d 1 - a 1 - t * (c 1 - a 1)) * (c 2 - a 2) - (d 2 - a 2 - t * (c 2 - a 2)) * (c 1 - a 1) = 0; linarith
      · change (d 2 - a 2 - t * (c 2 - a 2)) * (c 0 - a 0) - (d 0 - a 0 - t * (c 0 - a 0)) * (c 2 - a 2) = 0; linarith
      · change (d 0 - a 0 - t * (c 0 - a 0)) * (c 1 - a 1) - (d 1 - a 1 - t * (c 1 - a 1)) * (c 0 - a 0) = 0; linarith
    have horth : ((d - a) - t • (c - a)) ⬝ᵥ (c - a) = 0 := by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hdot,
        dotProduct_comm (d - a) (c - a), sub_self]
    have hnorm : ((d - a) - t • (c - a)) ⬝ᵥ ((d - a) - t • (c - a)) = 0 := by
      have hl : ∀ u v : X, (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
        intro u v; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      have h1 : ((d - a) - t • (c - a)) ⬝ᵥ ((d - a) - t • (c - a)) * ((c - a) ⬝ᵥ (c - a)) = 0 := by
        have := hl ((d - a) - t • (c - a)) (c - a)
        rw [hpar, horth] at this
        simp only [zero_dotProduct, zero_pow two_ne_zero, sub_zero] at this
        exact this.symm
      exact (mul_eq_zero.mp h1).resolve_right hdot
    have heq : (d - a) - t • (c - a) = 0 := by
      ext i
      have : ∑ j : Fin 3, ((d - a) - t • (c - a)) j ^ 2 = 0 := by
        simpa [dotProduct, sq] using hnorm
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp this i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp this
    exact sub_eq_zero.mp heq
  have hqd : t * (t - 1) * ((c - a) ⬝ᵥ (c - a)) = 0 := by
    have hd_eq : d = a + t • (c - a) := by
      ext i; have := congrFun hv_eq i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this ⊢; linarith
    have hs_d : dot d d = 1 := hd
    have hs_c : dot c c = 1 := hc
    have hs_a : dot a a = 1 := ha
    rw [hd_eq] at hs_d
    simp only [dot, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul] at hs_d hs_c hs_a ⊢
    linear_combination hs_d - (1 - t) * hs_a - t * hs_c
  have htm : t = 0 ∨ t = 1 := by
    have := (mul_eq_zero.mp hqd).resolve_right hdot
    rcases mul_eq_zero.mp this with h0 | h1 <;> [left; right] <;> linarith
  rcases htm with h0 | h1
  · rw [h0] at hv_eq; simp at hv_eq; exact had (sub_eq_zero.mp hv_eq).symm
  · rw [h1, one_smul] at hv_eq
    exact hcd (show c = d from by
      ext i; have := congrFun hv_eq i; simp only [Pi.sub_apply] at this; linarith)

/-- Given a finite set of nondegenerate affine planes `{y : dot ν y = c}` (with `ν ≠ 0`),
    there exists a point on S^2 within chord distance `ε` of `x₀` avoiding all of them. -/
lemma exists_sphere_point_avoiding {x₀ : X} (hx₀ : sphere x₀) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (ν : Fin k → X) (c : Fin k → ℝ) (hν : ∀ t, ν t ≠ 0) :
    ∃ y : X, sphere y ∧ chord y x₀ < ε ∧ ∀ t, dot (ν t) y ≠ c t := by
  obtain ⟨U, hU⟩ := exists_orth_map hx₀
  let u : X := ofE3 (U (toE3 ![1, 0, 0]))
  let v : X := ofE3 (U (toE3 ![0, 1, 0]))
  have horth_basis : sphere u ∧ sphere v ∧ dot x₀ u = 0 ∧ dot x₀ v = 0 ∧ dot u v = 0 := by
    have h1 : ∀ a b : X, dot (ofE3 (U (toE3 a))) (ofE3 (U (toE3 b))) = dot a b := by
      intro a b; rw [← inner_toE3, toE3_ofE3, toE3_ofE3, U.inner_map_map, inner_toE3]
    have hx_eq : x₀ = ofE3 (U (toE3 ![0, 0, 1])) := by
      have : e3 = ![0, 0, 1] := rfl
      rw [← this, ← e3E, hU, ofE3_toE3]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sphere, h1]; simp [dot, Fin.sum_univ_three]
    · rw [sphere, h1]; simp [dot, Fin.sum_univ_three]
    · rw [hx_eq, h1]; simp [dot, Fin.sum_univ_three]
    · rw [hx_eq, h1]; simp [dot, Fin.sum_univ_three]
    · rw [h1]; simp [dot, Fin.sum_univ_three]
  -- Parameterize cap by w(s, r) = (1 + s² + r²)⁻¹/² (x₀ + s u + r v)
  let pt : ℝ → ℝ → X := fun s r =>
    (Real.sqrt (1 + s ^ 2 + r ^ 2))⁻¹ • (x₀ + s • u + r • v)
  have hnorm_raw : ∀ s r : ℝ, dot (x₀ + s • u + r • v) (x₀ + s • u + r • v) = 1 + s ^ 2 + r ^ 2 := by
    intro s r
    rcases horth_basis with ⟨hu, hv, hxu, hxv, huv⟩
    simp only [sphere, dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx₀ hu hv hxu hxv huv ⊢
    linear_combination hx₀ + s ^ 2 * hu + r ^ 2 * hv + 2 * s * hxu + 2 * r * hxv + 2 * s * r * huv
  have hpt_sph : ∀ s r : ℝ, sphere (pt s r) := by
    intro s r
    have hpos : 0 < 1 + s ^ 2 + r ^ 2 := by positivity
    have hsq : Real.sqrt (1 + s ^ 2 + r ^ 2) ^ 2 = 1 + s ^ 2 + r ^ 2 := Real.sq_sqrt hpos.le
    unfold sphere dot pt
    simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    have hnr := hnorm_raw s r
    simp only [dot, Fin.sum_univ_three] at hnr
    field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
    nlinarith
  have hpt_ch : ∀ s r : ℝ, chord (pt s r) x₀ ^ 2 ≤ s ^ 2 + r ^ 2 := by
    intro s r
    have hpos : 0 < 1 + s ^ 2 + r ^ 2 := by positivity
    have hge1 : 1 ≤ Real.sqrt (1 + s ^ 2 + r ^ 2) := by
      have := Real.sqrt_le_sqrt (by nlinarith : (1 : ℝ) ≤ 1 + s ^ 2 + r ^ 2)
      simpa using this
    rw [chord_sq_sphere (hpt_sph s r) hx₀]
    have hd : dot (pt s r) x₀ = (Real.sqrt (1 + s ^ 2 + r ^ 2))⁻¹ := by
      rcases horth_basis with ⟨_, _, hxu, hxv, _⟩
      unfold pt
      simp only [dot, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hxu hxv ⊢
      have hx0' : x₀ 0 * x₀ 0 + x₀ 1 * x₀ 1 + x₀ 2 * x₀ 2 = 1 := by simpa [sphere, dot, Fin.sum_univ_three] using hx₀
      linear_combination (Real.sqrt (1 + s ^ 2 + r ^ 2))⁻¹ * (hx0' + s * hxu + r * hxv)
    rw [hd]
    have hinv : 1 - (Real.sqrt (1 + s ^ 2 + r ^ 2))⁻¹ ≤ (s ^ 2 + r ^ 2) / 2 := by
      have h1 : (1 + (s ^ 2 + r ^ 2) / 2) ^ 2 ≥ 1 + s ^ 2 + r ^ 2 := by nlinarith [sq_nonneg (s ^ 2 + r ^ 2)]
      have h2 : Real.sqrt (1 + s ^ 2 + r ^ 2) ≤ 1 + (s ^ 2 + r ^ 2) / 2 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
      have h3 : (1 + (s ^ 2 + r ^ 2) / 2)⁻¹ ≤ (Real.sqrt (1 + s ^ 2 + r ^ 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hpos) h2
      have h4 : 1 - (1 + (s ^ 2 + r ^ 2) / 2)⁻¹ ≤ (s ^ 2 + r ^ 2) / 2 := by
        have hp : 0 < 1 + (s ^ 2 + r ^ 2) / 2 := by positivity
        rw [show 1 - (1 + (s ^ 2 + r ^ 2) / 2)⁻¹ = ((s ^ 2 + r ^ 2) / 2) / (1 + (s ^ 2 + r ^ 2) / 2) by
          field_simp; ring]
        exact div_le_self (by positivity) (by linarith [sq_nonneg s, sq_nonneg r])
      linarith
    linarith
  -- For each t : Fin k, define quadratic f_t(s, r) = (A_t + s B_t + r C_t)² - c_t² (1 + s² + r²)
  let A : Fin k → ℝ := fun t => dot (ν t) x₀
  let B : Fin k → ℝ := fun t => dot (ν t) u
  let C : Fin k → ℝ := fun t => dot (ν t) v
  have hABC_ne : ∀ t, ¬(A t = 0 ∧ B t = 0 ∧ C t = 0 ∧ c t = 0) := by
    intro t ⟨hA, hB, hC, _⟩
    -- (x₀, u, v) is orthonormal, so ν t = A t x₀ + B t u + C t v = 0!
    rcases horth_basis with ⟨hu, hv, hxu, hxv, huv⟩
    have hparseval : dot (ν t) (ν t) = A t ^ 2 + B t ^ 2 + C t ^ 2 := by
      let w := U.symm (toE3 (ν t))
      have hw_norm : dot (ν t) (ν t) = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
        rw [← norm_sq_toE3 (ν t), show ‖toE3 (ν t)‖ = ‖w‖ by simp [w],
          show ‖w‖ ^ 2 = ‖toE3 (ofE3 w)‖ ^ 2 from rfl, norm_sq_toE3 (ofE3 w)]
        simp [dot, Fin.sum_univ_three, ofE3, sq]
      have hw0 : w 0 = B t := by
        have : inner ℝ (toE3 ![1, 0, 0]) w = dot u (ν t) := by
          rw [← inner_toE3, toE3_ofE3, ← U.inner_map_map]; simp [w]
        rw [show dot u (ν t) = B t by simp [B, dot, mul_comm]] at this
        rw [show w = toE3 (ofE3 w) from rfl, inner_toE3] at this
        simp [dot, Fin.sum_univ_three, ofE3] at this; exact this
      have hw1 : w 1 = C t := by
        have : inner ℝ (toE3 ![0, 1, 0]) w = dot v (ν t) := by
          rw [← inner_toE3, toE3_ofE3, ← U.inner_map_map]; simp [w]
        rw [show dot v (ν t) = C t by simp [C, dot, mul_comm]] at this
        rw [show w = toE3 (ofE3 w) from rfl, inner_toE3] at this
        simp [dot, Fin.sum_univ_three, ofE3] at this; exact this
      have hw2 : w 2 = A t := by
        have : inner ℝ e3E w = dot x₀ (ν t) := by
          rw [← inner_toE3, ← hU, ← U.inner_map_map]; simp [w]
        rw [show dot x₀ (ν t) = A t by simp [A, dot, mul_comm]] at this
        rw [e3E, show w = toE3 (ofE3 w) from rfl, inner_toE3] at this
        simp [e3, dot, Fin.sum_univ_three, ofE3] at this; exact this
      rw [hw_norm, hw0, hw1, hw2]; ring
    rw [hA, hB, hC] at hparseval; norm_num at hparseval
    apply hν t; ext i
    have hsum : ∑ j : Fin 3, ν t j ^ 2 = 0 := by simpa [dot, sq] using hparseval
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (ν t j))).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp this
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  -- Pick s ∈ Ioo (-δ) δ such that for every t, the quadratic in r is nonzero!
  have hbad_s : ∀ t : Fin k, ∃ S : Finset ℝ, ∀ s : ℝ, s ∉ S →
      (C t ^ 2 - c t ^ 2 ≠ 0) ∨ (2 * C t * (A t + s * B t) ≠ 0) ∨ ((A t + s * B t) ^ 2 - c t ^ 2 * (1 + s ^ 2) ≠ 0) := by
    intro t
    by_cases h1 : C t ^ 2 - c t ^ 2 ≠ 0
    · exact ⟨∅, fun _ _ => Or.inl h1⟩
    push Not at h1
    by_cases h2 : C t * B t ≠ 0
    · refine ⟨{-A t / B t}, fun s hs => Or.inr (Or.inl ?_)⟩
      simp only [Finset.mem_singleton] at hs
      intro hz
      have hC0 : C t ≠ 0 := left_ne_zero_of_mul h2
      have hB0 : B t ≠ 0 := right_ne_zero_of_mul h2
      have : A t + s * B t = 0 := by
        have := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero hC0)
        exact this
      apply hs; field_simp [hB0]; linarith
    push Not at h2
    have hC0_or_B0 : C t = 0 ∨ B t = 0 := mul_eq_zero.mp h2
    rcases hC0_or_B0 with hC0 | hB0
    · have hc0 : c t = 0 := by rw [hC0] at h1; nlinarith
      by_cases hB0' : B t = 0
      · have hA0 : A t ≠ 0 := fun hA0 => hABC_ne t ⟨hA0, hB0', hC0, hc0⟩
        exact ⟨∅, fun s _ => Or.inr (Or.inr (by simp [hc0, hB0', pow_ne_zero 2 hA0]))⟩
      · refine ⟨{-A t / B t}, fun s hs => Or.inr (Or.inr ?_)⟩
        simp only [Finset.mem_singleton] at hs
        rw [hc0]; simp only [zero_pow two_ne_zero, zero_mul, sub_zero]
        intro hz
        have := sq_eq_zero_iff.mp hz
        apply hs; field_simp [hB0']; linarith
    · -- B t = 0, so A t + s B t = A t
      by_cases hCA : C t * A t ≠ 0
      · refine ⟨∅, fun s _ => Or.inr (Or.inl ?_)⟩
        simp only [hB0, mul_zero, add_zero]
        rw [mul_assoc]; exact mul_ne_zero two_ne_zero hCA
      push Not at hCA
      rcases mul_eq_zero.mp hCA with hC0 | hA0
      · have hc0 : c t = 0 := by rw [hC0] at h1; nlinarith
        have hA0 : A t ≠ 0 := fun hA0 => hABC_ne t ⟨hA0, hB0, hC0, hc0⟩
        exact ⟨∅, fun s _ => Or.inr (Or.inr (by simp [hB0, hc0, pow_ne_zero 2 hA0]))⟩
      · -- A t = 0, B t = 0, C t ≠ 0, so c t ≠ 0 (since C t² = c t²)
        have hC_ne : C t ≠ 0 := fun hC0 => hABC_ne t ⟨hA0, hB0, hC0, by rw [hC0] at h1; nlinarith⟩
        have hc_ne : c t ≠ 0 := by intro hz; rw [hz] at h1; exact hC_ne (by nlinarith)
        refine ⟨∅, fun s _ => Or.inr (Or.inr ?_)⟩
        simp only [hA0, hB0, mul_zero, add_zero, zero_pow two_ne_zero, zero_sub, neg_ne_zero]
        exact mul_ne_zero (pow_ne_zero 2 hc_ne) (by positivity)
  -- Collect union of bad s values and pick good s in Ioo (-δ) δ
  choose Sb hSb using hbad_s
  let allS : Finset ℝ := Finset.univ.biUnion Sb
  have hinf_Ioo : (Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨s, hs_mem, hs_good⟩ := hinf_Ioo.exists_notMem_finset allS
  -- For this fixed s, each quadratic in r has at most 2 roots!
  have hbad_r : ∀ t : Fin k, ∃ R : Finset ℝ, ∀ r : ℝ, r ∉ R →
      (A t + s * B t + r * C t) ^ 2 - c t ^ 2 * (1 + s ^ 2 + r ^ 2) ≠ 0 := by
    intro t
    let α := C t ^ 2 - c t ^ 2
    let β := 2 * C t * (A t + s * B t)
    let γ := (A t + s * B t) ^ 2 - c t ^ 2 * (1 + s ^ 2)
    have hpoly : ∀ r, (A t + s * B t + r * C t) ^ 2 - c t ^ 2 * (1 + s ^ 2 + r ^ 2) =
        α * r ^ 2 + β * r + γ := fun r => by dsimp only [α, β, γ]; ring
    have hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := hSb t s (fun hm => hs_good (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hm⟩))
    let P : Polynomial ℝ := Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ
    have hPne : P ≠ 0 := by
      intro hz
      have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hz
      have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) hz
      have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hz
      simp [P] at h0 h1 h2
      rcases hne with h | h | h <;> contradiction
    refine ⟨P.roots.toFinset, fun r hr heq => hr ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    linarith [hpoly r]
  choose Rb hRb using hbad_r
  let allR : Finset ℝ := Finset.univ.biUnion Rb
  obtain ⟨r, hr_mem, hr_good⟩ := hinf_Ioo.exists_notMem_finset allR
  refine ⟨pt s r, hpt_sph s r, ?_, fun t heq => ?_⟩
  · have hch2 : chord (pt s r) x₀ ^ 2 < ε ^ 2 := by
      have h1 := hpt_ch s r
      have h2 : δ ≤ ε / 2 := min_le_left _ _
      nlinarith [hs_mem.1, hs_mem.2, hr_mem.1, hr_mem.2]
    nlinarith [chord_nonneg (pt s r) x₀]
  · have hdot_pt : dot (ν t) (pt s r) =
        (Real.sqrt (1 + s ^ 2 + r ^ 2))⁻¹ * (A t + s * B t + r * C t) := by
      unfold pt
      simp only [A, B, C, dot, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hdot_pt] at heq
    have hpos : 0 < 1 + s ^ 2 + r ^ 2 := by positivity
    have hsr : Real.sqrt (1 + s ^ 2 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hlin : A t + s * B t + r * C t = c t * Real.sqrt (1 + s ^ 2 + r ^ 2) := by
      field_simp [hsr] at heq; linarith
    have hsq : (A t + s * B t + r * C t) ^ 2 - c t ^ 2 * (1 + s ^ 2 + r ^ 2) = 0 := by
      rw [hlin, mul_pow, Real.sq_sqrt hpos.le]; ring
    exact hRb t r (fun hm => hr_good (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hm⟩)) hsq

lemma exists_noFour_perturb {n : ℕ} {x : Fin n → X} (hg : good n x) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' : Fin n → X, good n x' ∧ noFour x' ∧ (∀ i, chord (x' i) (x i) < ε) := by
  let qmin : ℝ :=
    let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
    if hS : S.Nonempty then S.inf' hS fun p => chord (x p.1) (x p.2) else 1
  have hqmin_pos : 0 < qmin := by
    dsimp only [qmin]; split_ifs with hS
    · rw [Finset.lt_inf'_iff]; intro p hp
      exact chord_pos_of_ne (fun h => (Finset.mem_filter.mp hp).2 (hg.2 h))
    · exact one_pos
  let δ : ℝ := min ε (qmin / 3)
  have hδ : 0 < δ := lt_min hε (by linarith)
  -- Build points 0..m-1 with no 4 coplanar and pairwise distinct
  have hbuild : ∀ m : ℕ, m ≤ n → ∃ y : Fin n → X,
      (∀ i : Fin n, i.val < m → sphere (y i) ∧ chord (y i) (x i) < δ) ∧
      (∀ a c : Fin n, a.val < m → c.val < m → a ≠ c → y a ≠ y c) ∧
      (∀ a c d e : Fin n, a.val < m → c.val < m → d.val < m → e.val < m →
        a ≠ c → a ≠ d → a ≠ e → c ≠ d → c ≠ e → d ≠ e →
        (y c - y a) ⨯₃ (y d - y a) ⬝ᵥ (y e - y a) ≠ 0) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨x, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun a _ ha => absurd ha (Nat.not_lt_zero _),
        fun a _ _ _ ha => absurd ha (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨y, hsp, hdist, hnc⟩ := ih (Nat.le_of_succ_le hm)
      let idx : Fin n := ⟨m, hm⟩
      let triples := ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
        fun t => t.1.val < m ∧ t.2.1.val < m ∧ t.2.2.val < m ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
      let eT := triples.equivFin
      let ν : Fin triples.card → X := fun r =>
        let t := (eT.symm r).1
        (y t.2.1 - y t.1) ⨯₃ (y t.2.2 - y t.1)
      let c : Fin triples.card → ℝ := fun r =>
        let t := (eT.symm r).1
        dot (ν r) (y t.1)
      have hν : ∀ r, ν r ≠ 0 := by
        intro r
        have ht := (Finset.mem_filter.mp (eT.symm r).2).2
        exact cross_ne_zero_of_three_sphere (hsp _ ht.1).1 (hsp _ ht.2.1).1 (hsp _ ht.2.2.1).1
          (hdist _ _ ht.1 ht.2.1 ht.2.2.2.1) (hdist _ _ ht.1 ht.2.2.1 ht.2.2.2.2.1)
          (hdist _ _ ht.2.1 ht.2.2.1 ht.2.2.2.2.2)
      obtain ⟨p, hp_sph, hp_ch, hp_av⟩ := exists_sphere_point_avoiding (hg.1 idx) hδ ν c hν
      let y' : Fin n → X := Function.update y idx p
      have hy'_old : ∀ i : Fin n, i.val < m → y' i = y i := by
        intro i hi
        have hne : i ≠ idx := fun he => by have := congrArg Fin.val he; dsimp only [idx] at this; omega
        exact Function.update_of_ne hne p y
      have hy'_idx : y' idx = p := Function.update_self idx p y
      have hdist' : ∀ a c : Fin n, a.val < m + 1 → c.val < m + 1 → a ≠ c → y' a ≠ y' c := by
        intro a c ha hc hac heq
        have hch_a : chord (y' a) (x a) < δ := by
          by_cases h1 : a = idx
          · subst h1; simpa [hy'_idx] using hp_ch
          · have : a.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun he => h1 (Fin.ext he))
            rw [hy'_old a this]; exact (hsp a this).2
        have hch_c : chord (y' c) (x c) < δ := by
          by_cases h1 : c = idx
          · subst h1; simpa [hy'_idx] using hp_ch
          · have : c.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun he => h1 (Fin.ext he))
            rw [hy'_old c this]; exact (hsp c this).2
        have hmem : (a, c) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac⟩
        have hge : qmin ≤ chord (x a) (x c) := by
          dsimp only [qmin]; rw [dite_eq_left ⟨(a, c), hmem⟩]; exact Finset.inf'_le _ hmem
        have htri : chord (x a) (x c) ≤ chord (x a) (y' a) + chord (y' c) (x c) := by
          calc chord (x a) (x c) ≤ chord (x a) (y' a) + chord (y' a) (x c) := chord_triangle _ _ _
            _ = chord (x a) (y' a) + chord (y' c) (x c) := by rw [heq]
        rw [chord_symm (x a) (y' a)] at htri
        have hδq : δ ≤ qmin / 3 := min_le_right _ _
        linarith [hch_a, hch_c, hge, htri, hδq, hqmin_pos]
      refine ⟨y', ?_, hdist', ?_⟩
      · intro i hi
        by_cases h1 : i = idx
        · subst h1; exact ⟨by simpa [hy'_idx] using hp_sph, by simpa [hy'_idx] using hp_ch⟩
        · have hi' : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun he => h1 (Fin.ext he))
          rw [hy'_old i hi']; exact hsp i hi'
      · intro a c d e ha hc hd he hac had hae hcd hce hde hz
        have hcheck_last : ∀ u1 u2 u3 : Fin n, u1.val < m → u2.val < m → u3.val < m →
            u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
            (y u2 - y u1) ⨯₃ (y u3 - y u1) ⬝ᵥ (p - y u1) ≠ 0 := by
          intro u1 u2 u3 h1 h2 h3 h12 h13 h23 heq
          have hmem : (u1, u2, u3) ∈ triples := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h1, h2, h3, h12, h13, h23⟩
          let r := eT ⟨(u1, u2, u3), hmem⟩
          have hr : (eT.symm r).1 = (u1, u2, u3) := by simp [r]
          apply hp_av r
          change dot ((y (eT.symm r).1.2.1 - y (eT.symm r).1.1) ⨯₃ (y (eT.symm r).1.2.2 - y (eT.symm r).1.1)) p =
            dot ((y (eT.symm r).1.2.1 - y (eT.symm r).1.1) ⨯₃ (y (eT.symm r).1.2.2 - y (eT.symm r).1.1)) (y (eT.symm r).1.1)
          rw [hr]
          have : ((y u2 - y u1) ⨯₃ (y u3 - y u1)) ⬝ᵥ (p - y u1) =
              dot ((y u2 - y u1) ⨯₃ (y u3 - y u1)) p - dot ((y u2 - y u1) ⨯₃ (y u3 - y u1)) (y u1) := by
            simp [dot, dotProduct, Fin.sum_univ_three]; ring
          linarith
        -- Helper: alternating 4-point determinant
        have hswap12 : ∀ u1 u2 u3 u4 : X,
            (u1 - u2) ⨯₃ (u3 - u2) ⬝ᵥ (u4 - u2) = -((u2 - u1) ⨯₃ (u3 - u1) ⬝ᵥ (u4 - u1)) := by
          intro u1 u2 u3 u4; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
        have hswap23 : ∀ u1 u2 u3 u4 : X,
            (u3 - u1) ⨯₃ (u2 - u1) ⬝ᵥ (u4 - u1) = -((u2 - u1) ⨯₃ (u3 - u1) ⬝ᵥ (u4 - u1)) := by
          intro u1 u2 u3 u4; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
        have hswap34 : ∀ u1 u2 u3 u4 : X,
            (u2 - u1) ⨯₃ (u4 - u1) ⬝ᵥ (u3 - u1) = -((u2 - u1) ⨯₃ (u3 - u1) ⬝ᵥ (u4 - u1)) := by
          intro u1 u2 u3 u4; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
        by_cases he' : e = idx
        · subst he'
          have ha' : a.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => hae (Fin.ext h))
          have hc' : c.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun h => hce (Fin.ext h))
          have hd' : d.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hd) (fun h => hde (Fin.ext h))
          rw [hy'_old a ha', hy'_old c hc', hy'_old d hd', hy'_idx] at hz
          exact hcheck_last a c d ha' hc' hd' hac had hcd hz
        · by_cases hd' : d = idx
          · subst hd'
            have ha' : a.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => had (Fin.ext h))
            have hc' : c.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun h => hcd (Fin.ext h))
            have he'' : e.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp he) (fun h => hde.symm (Fin.ext h))
            rw [hy'_old a ha', hy'_old c hc', hy'_old e he'', hy'_idx, hswap34] at hz
            exact hcheck_last a c e ha' hc' he'' hac hae hce (neg_eq_zero.mp hz)
          · by_cases hc' : c = idx
            · subst hc'
              have ha' : a.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => hac (Fin.ext h))
              have hd'' : d.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hd) (fun h => hcd.symm (Fin.ext h))
              have he'' : e.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp he) (fun h => hce.symm (Fin.ext h))
              rw [hy'_old a ha', hy'_old d hd'', hy'_old e he'', hy'_idx, hswap23, hswap34, neg_neg] at hz
              exact hcheck_last a d e ha' hd'' he'' had hae hde hz
            · by_cases ha' : a = idx
              · subst ha'
                have hc'' : c.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun h => hac.symm (Fin.ext h))
                have hd'' : d.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hd) (fun h => had.symm (Fin.ext h))
                have he'' : e.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp he) (fun h => hae.symm (Fin.ext h))
                rw [hy'_old c hc'', hy'_old d hd'', hy'_old e he'', hy'_idx, hswap12, hswap23, hswap34, neg_neg] at hz
                exact hcheck_last c d e hc'' hd'' he'' hcd hce hde (neg_eq_zero.mp hz)
              · have ha'' : a.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => ha' (Fin.ext h))
                have hc'' : c.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun h => hc' (Fin.ext h))
                have hd'' : d.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hd) (fun h => hd' (Fin.ext h))
                have he'' : e.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp he) (fun h => he' (Fin.ext h))
                rw [hy'_old a ha'', hy'_old c hc'', hy'_old d hd'', hy'_old e he''] at hz
                exact hnc a c d e ha'' hc'' hd'' he'' hac had hae hcd hce hde hz
  obtain ⟨y, hsp, hdist, hnc⟩ := hbuild n le_rfl
  refine ⟨y, ⟨fun i => (hsp i i.isLt).1, fun a c heq => by
    by_contra hne; exact hdist a c a.isLt c.isLt hne heq⟩, ?_, fun i => lt_of_lt_of_le (hsp i i.isLt).2 (min_le_left _ _)⟩
  intro z hz
  let S := Finset.univ.filter (fun i : Fin n => ∀ j, dot z (y j) ≤ dot z (y i))
  by_contra hgt
  push Not at hgt
  have h4 : 4 ≤ S.card := hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
  obtain ⟨a, c, d, e, hac, had, hae, hcd, hce, hde, rfl⟩ := Finset.card_eq_four.mp hTcard
  have hmax : ∀ u ∈ ({a, c, d, e} : Finset (Fin n)), dot z (y u) = dot z (y a) := by
    intro u hu
    have ha_m : a ∈ ({a, c, d, e} : Finset (Fin n)) := by simp
    have h1 := (Finset.mem_filter.mp (hTsub hu)).2 a
    have h2 := (Finset.mem_filter.mp (hTsub ha_m)).2 u
    linarith
  have ho : ∀ u ∈ ({a, c, d, e} : Finset (Fin n)), z ⬝ᵥ (y u - y a) = 0 := by
    intro u hu
    have hm := hmax u hu
    simp only [dot, dotProduct, Fin.sum_univ_three, Pi.sub_apply] at hm ⊢; linarith
  have hzn : z ≠ 0 := by intro h0; unfold sphere dot at hz; simp [h0] at hz
  have hdet0 : (y c - y a) ⨯₃ (y d - y a) ⬝ᵥ (y e - y a) = 0 := by
    have hz1 : z ⬝ᵥ (y c - y a) = 0 := ho c (by simp)
    have hz2 : z ⬝ᵥ (y d - y a) = 0 := ho d (by simp)
    have hz3 : z ⬝ᵥ (y e - y a) = 0 := ho e (by simp)
    let M : Matrix (Fin 3) (Fin 3) ℝ := ![y c - y a, y d - y a, y e - y a]
    have hMz : M.mulVec z = 0 := by
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at * <;> linarith
    have hdetM : M.det = 0 := by
      by_contra hne
      have := Matrix.eq_zero_of_mulVec_eq_zero hne hMz
      exact hzn this
    have heq : M.det = (y c - y a) ⨯₃ (y d - y a) ⬝ᵥ (y e - y a) := by
      rw [Matrix.det_fin_three]; simp [M, cross_apply, dotProduct, Fin.sum_univ_three]; ring
    linarith
  exact hnc a c d e a.isLt c.isLt d.isLt e.isLt hac had hae hcd hce hde hdet0

/-- Strict empty circumcap edges persist under sufficiently small sphere perturbations. -/
lemma edge_persist {n : ℕ} (hn : 0 < n) {x : Fin n → X} (hg : good n x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x' : Fin n → X, (∀ i, sphere (x' i)) → (∀ i, chord (x' i) (x i) < δ) →
      ∀ i j, edge x i j → edge x' i j := by
  have hpair : ∀ i j : Fin n, edge x i j → ∃ δ : ℝ, 0 < δ ∧
      ∀ x' : Fin n → X, (∀ m, sphere (x' m)) → (∀ m, chord (x' m) (x m) < δ) → edge x' i j := by
    intro i j ⟨hij, z, hz, heq, hlt⟩
    let rest := Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j)
    let gap : ℝ := if h : rest.Nonempty then rest.inf' h (fun k => dot z (x i) - dot z (x k)) else 1
    have hgap : 0 < gap := by
      dsimp only [gap]; split_ifs with h
      · rw [Finset.lt_inf'_iff]; intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        linarith [hlt k hk'.1 hk'.2]
      · exact one_pos
    let q0 : ℝ := chord (x i) (x j)
    have hq0 : 0 < q0 := chord_pos_of_ne (fun h => hij (hg.2 h))
    let δ : ℝ := min (q0 / 16) (gap * q0 / 64)
    refine ⟨δ, lt_min (by linarith) (by positivity), fun x' hsp' hch' => ?_⟩
    have hdiff : chord (x' i) (x' j) ≥ q0 / 2 := by
      have h1 := chord_triangle (x i) (x' i) (x j)
      have h2 := chord_triangle (x' i) (x' j) (x j)
      rw [chord_symm (x i) (x' i)] at h1
      have hδ1 : δ ≤ q0 / 16 := min_le_left _ _
      linarith [hch' i, hch' j]
    let d := x' i - x' j
    have hch_pos : 0 < chord (x' i) (x' j) := by linarith
    have hd_sq : dot d d = chord (x' i) (x' j) ^ 2 := by
      rw [chord_sq]; rfl
    have hd_pos : 0 < dot d d := by rw [hd_sq]; exact sq_pos_of_pos hch_pos
    let t : ℝ := -dot z d / dot d d
    let w : X := z + t • d
    have hwd : dot w d = 0 := by
      have htd : t * dot d d = -dot z d := div_mul_cancel₀ _ hd_pos.ne'
      have hlin : dot w d = dot z d + t * dot d d := by
        unfold w; simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      linarith
    have ht_bd : |t| * chord (x' i) (x' j) ≤ 4 * δ / q0 := by
      have hnum : |dot z d| ≤ 2 * δ := by
        have hrew : dot z d = (dot z (x' i) - dot z (x i)) - (dot z (x' j) - dot z (x j)) := by
          unfold d; simp only [dot, Fin.sum_univ_three, Pi.sub_apply] at heq ⊢; linarith
        rw [hrew]
        have := abs_sub (dot z (x' i) - dot z (x i)) (dot z (x' j) - dot z (x j))
        linarith [dot_sub_le_chord (a := x' i) (c := x i) hz,
          dot_sub_le_chord (a := x' j) (c := x j) hz, hch' i, hch' j]
      rw [show |t| = |dot z d| / dot d d by simp [t, abs_div, abs_of_pos hd_pos], hd_sq]
      calc |dot z d| / chord (x' i) (x' j) ^ 2 * chord (x' i) (x' j)
          = |dot z d| / chord (x' i) (x' j) := by field_simp [(by linarith : 0 < chord (x' i) (x' j)).ne']
        _ ≤ (2 * δ) / (q0 / 2) := div_le_div₀ (by positivity) hnum (by linarith) hdiff
        _ = 4 * δ / q0 := by ring
    have hδ_small : 4 * δ / q0 ≤ min (1 / 4) (gap / 16) := by
      refine le_min ?_ ?_
      · have : δ ≤ q0 / 16 := min_le_left _ _
        rw [div_le_iff₀ hq0]; linarith
      · have : δ ≤ gap * q0 / 64 := min_le_right _ _
        rw [div_le_iff₀ hq0]; linarith
    have hwn_bd : |chord w 0 - 1| ≤ 4 * δ / q0 := by
      have hw0 : chord w 0 = ‖toE3 w‖ := by
        rw [chord_eq_norm_toE3, show toE3 0 = 0 from rfl, sub_zero]
      have hz0 : ‖toE3 z‖ = 1 := by have := norm_sq_toE3 z; rw [hz] at this; nlinarith [norm_nonneg (toE3 z)]
      have htd : ‖t • toE3 d‖ = |t| * chord (x' i) (x' j) := by
        rw [norm_smul, Real.norm_eq_abs, chord_eq_norm_toE3]
        congr 1
      have hsub : ‖toE3 w - toE3 z‖ = |t| * chord (x' i) (x' j) := by
        rw [show toE3 w - toE3 z = t • toE3 d by ext l; simp [w, toE3], htd]
      have hsub_w_z := abs_norm_sub_norm_le (toE3 w) (toE3 z)
      rw [hw0, ← hz0]; exact le_trans hsub_w_z (by rwa [hsub])
    have hw_pos : 0 < chord w 0 := by
      have h1 := (abs_le.mp hwn_bd).1
      have h2 := hδ_small.trans (min_le_left _ _)
      linarith
    let z' : X := (chord w 0)⁻¹ • w
    have hz'_sph : sphere z' := by
      have hsq : dot w w = chord w 0 ^ 2 := by
        rw [chord_sq]; simp [dot, dotProduct]
      unfold sphere dot z'; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      unfold dot at hsq; rw [Fin.sum_univ_three] at hsq
      field_simp [hw_pos.ne']; linarith [hsq]
    have hz'_eq : dot z' (x' i) = dot z' (x' j) := by
      unfold z'
      have hsub0 : dot w (x' i) - dot w (x' j) = 0 := by
        have := hwd; unfold d at this; simp only [dot, Fin.sum_univ_three, Pi.sub_apply] at this ⊢; linarith
      simp only [dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at hsub0 ⊢
      linear_combination (chord w 0)⁻¹ * hsub0
    have hz'_ch : chord z' z ≤ 8 * δ / q0 := by
      have hz'w : chord z' w = |1 - chord w 0| := by
        rw [chord_eq_norm_toE3, show toE3 z' - toE3 w = ((chord w 0)⁻¹ - 1) • toE3 w by
          ext l; simp [z', toE3]; ring, norm_smul, Real.norm_eq_abs]
        have hw0 : ‖toE3 w‖ = chord w 0 := by
          rw [chord_eq_norm_toE3, show toE3 0 = 0 from rfl, sub_zero]
        rw [hw0, show |(chord w 0)⁻¹ - 1| * chord w 0 = |1 - chord w 0| by
          rw [show |(chord w 0)⁻¹ - 1| * chord w 0 = |(chord w 0)⁻¹ - 1| * |chord w 0| by
            rw [abs_of_pos hw_pos],
            ← abs_mul, sub_mul, inv_mul_cancel₀ hw_pos.ne', one_mul]]
      have hwz : chord w z ≤ 4 * δ / q0 := by
        rw [chord_eq_norm_toE3, show toE3 w - toE3 z = t • toE3 d by ext l; simp [w, toE3],
          norm_smul, Real.norm_eq_abs, show toE3 d = toE3 (x' i) - toE3 (x' j) from rfl,
          ← chord_eq_norm_toE3]; exact ht_bd
      calc chord z' z ≤ chord z' w + chord w z := chord_triangle _ _ _
        _ ≤ 4 * δ / q0 + 4 * δ / q0 := by rw [hz'w, abs_sub_comm]; linarith [hwn_bd, hwz]
        _ = 8 * δ / q0 := by ring
    refine ⟨hij, z', hz'_sph, hz'_eq, fun k hki hkj => ?_⟩
    have hmem : k ∈ rest := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hkj⟩
    have hgk : gap ≤ dot z (x i) - dot z (x k) := by
      dsimp only [gap]; rw [dite_eq_left ⟨k, hmem⟩]; exact Finset.inf'_le _ hmem
    have hmv : ∀ m : Fin n, |dot z' (x' m) - dot z (x m)| ≤ chord z' z + chord (x' m) (x m) := by
      intro m
      have h1 := dot_sub_le_chord (a := x' m) (c := x m) hz'_sph
      have h2 := dot_sub_le_chord (a := z') (c := z) (hg.1 m)
      have hc1 : dot z' (x m) = dot (x m) z' := by simp [dot, mul_comm]
      have hc2 : dot z (x m) = dot (x m) z := by simp [dot, mul_comm]
      calc |dot z' (x' m) - dot z (x m)|
          ≤ |dot z' (x' m) - dot z' (x m)| + |dot z' (x m) - dot z (x m)| := abs_sub_le _ _ _
        _ = |dot z' (x' m) - dot z' (x m)| + |dot (x m) z' - dot (x m) z| := by rw [hc1, hc2]
        _ ≤ chord (x' m) (x m) + chord z' z := by linarith [h1, h2]
        _ = chord z' z + chord (x' m) (x m) := by ring
    have hδ_gap : δ ≤ gap / 16 := by
      have hq2 : q0 ≤ 2 := sphere_chord_le_two (hg.1 i) (hg.1 j)
      have := min_le_right (q0 / 16) (gap * q0 / 64); nlinarith
    have h1 := (abs_le.mp (hmv k)).2
    have h2 := (abs_le.mp (hmv i)).1
    have h3 : 8 * δ / q0 ≤ gap / 8 := by
      have := hδ_small.trans (min_le_right _ _)
      rw [show 8 * δ / q0 = 2 * (4 * δ / q0) by ring]; linarith
    linarith [hch' k, hch' i, hz'_ch]
  let dp : Fin n × Fin n → ℝ := fun p =>
    if he : edge x p.1 p.2 then (hpair p.1 p.2 he).choose else 1
  have hdp_pos : ∀ p, 0 < dp p := fun p => by
    dsimp only [dp]; split_ifs with he
    · exact (hpair p.1 p.2 he).choose_spec.1
    · exact one_pos
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  let δ := Finset.univ.inf' hne dp
  refine ⟨δ, (Finset.lt_inf'_iff hne).mpr fun p _ => hdp_pos p, fun x' hsp' hch' i j he => ?_⟩
  have hle : δ ≤ dp (i, j) := Finset.inf'_le dp (Finset.mem_univ (i, j))
  have hspec := (hpair i j he).choose_spec.2
  exact hspec x' hsp' fun m => lt_of_lt_of_le (hch' m) (by simpa [dp, he] using hle)

/-- Main reduction: if the Mellin strain lower bound holds under `noFour`, it holds unconditionally. -/
lemma reduce_to_noFour {s q Q c C : ℝ} {N : ℕ}
    (hs1 : -2 < s) (hs2 : s ≤ 2) (hq : 0 < q) (hQ : 0 < Q) (hc : 0 < c)
    (hmain : ∀ n ≥ N, ∀ x : Fin n → X, net (q / 2) (2 * Q) n x → noFour x →
      c * (∑ i, ∑ j, if edge x i j then (H n * chord (x i) (x j) - 1) ^ 2 else 0)
        - C * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2) ≤ Mval s 0 x)
    {n : ℕ} (hn : n ≥ max N 1) {x : Fin n → X} (hx : net q Q n x) :
    c * (∑ i, ∑ j, if edge x i j then (H n * chord (x i) (x j) - 1) ^ 2 else 0)
      - C * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2) ≤ Mval s 0 x := by
  have hnN : n ≥ N := le_trans (le_max_left _ _) hn
  have hn1 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
  have hHp : 0 < H n := H_pos hn1
  obtain ⟨δ₀, hδ₀, hpers⟩ := edge_persist hn1 hx.1
  let ε : ℕ → ℝ := fun m => min δ₀ (min (q / (4 * H n)) (Q / H n) / ((m : ℝ) + 1))
  have hε_pos : ∀ m, 0 < ε m := fun m => lt_min hδ₀ (by positivity)
  choose xm hxm_g hxm_4 hxm_ch using fun m => exists_noFour_perturb hx.1 (hε_pos m)
  have hxm_net : ∀ m, net (q / 2) (2 * Q) n (xm m) := by
    intro m
    refine ⟨hxm_g m, ?_, ?_⟩
    · intro i j hij
      have h1 := chord_triangle (x i) (xm m i) (x j)
      have h2 := chord_triangle (xm m i) (xm m j) (x j)
      rw [chord_symm (x i) (xm m i)] at h1
      have hm1 : ε m ≤ q / (4 * H n) := by
        calc ε m ≤ min (q / (4 * H n)) (Q / H n) / ((m : ℝ) + 1) := min_le_right _ _
          _ ≤ min (q / (4 * H n)) (Q / H n) := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
          _ ≤ q / (4 * H n) := min_le_left _ _
      have hd : chord (xm m i) (xm m j) ≥ chord (x i) (x j) - q / (2 * H n) := by
        have hqq : q / (4 * H n) + q / (4 * H n) = q / (2 * H n) := by ring
        linarith [h1, h2, hxm_ch m i, hxm_ch m j, hm1, hqq]
      have hsep := hx.2.1 i j hij
      have : H n * (q / (2 * H n)) = q / 2 := by field_simp [hHp.ne']
      nlinarith
    · intro z hz
      obtain ⟨i, hi⟩ := hx.2.2 z hz
      refine ⟨i, ?_⟩
      have hm2 : ε m ≤ Q / H n := by
        calc ε m ≤ min (q / (4 * H n)) (Q / H n) / ((m : ℝ) + 1) := min_le_right _ _
          _ ≤ min (q / (4 * H n)) (Q / H n) := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
          _ ≤ Q / H n := min_le_right _ _
      have htri := chord_triangle z (x i) (xm m i)
      rw [chord_symm (x i) (xm m i)] at htri
      have : H n * (Q / H n) = Q := by field_simp [hHp.ne']
      nlinarith [hxm_ch m i, hm2]
  have hxm_lim : ∀ i, Tendsto (fun m => xm m i) atTop (𝓝 (x i)) := by
    intro i
    rw [tendsto_pi_nhds]; intro l
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨M, hM⟩ := exists_nat_gt (min (q / (4 * H n)) (Q / H n) / η)
    refine ⟨M, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have h1 := coordinate_le (xm m i) (x i) l
    have h2 : ε m < η := by
      have hm1 : min (q / (4 * H n)) (Q / H n) / η < (m : ℝ) + 1 := by
        linarith [Nat.cast_le (α := ℝ).mpr hm]
      have h3 : min (q / (4 * H n)) (Q / H n) / ((m : ℝ) + 1) < η := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hη] at hm1; linarith
      exact lt_of_le_of_lt (min_le_right _ _) h3
    linarith [hxm_ch m i]
  have hstrain_le : ∀ m,
      (∑ i, ∑ j, if edge x i j then (H n * chord (xm m i) (xm m j) - 1) ^ 2 else 0) ≤
        ∑ i, ∑ j, if edge (xm m) i j then (H n * chord (xm m i) (xm m j) - 1) ^ 2 else 0 := by
    intro m
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hpers (xm m) (hxm_g m).1 (fun k => lt_of_lt_of_le (hxm_ch m k) (min_le_left _ _)) i j h1) h2
    · exact sq_nonneg _
    · exact le_rfl
  have htend_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ),
      (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) →
      Tendsto (fun m => ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
    intro ι s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hfg a (Finset.mem_insert_self a s)).add (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi))
  have hch_t : ∀ i j : Fin n,
      Tendsto (fun m => chord (xm m i) (xm m j)) atTop (𝓝 (chord (x i) (x j))) := fun i j => by
    have hc : Continuous toE3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
    have hsub : Tendsto (fun m => toE3 (xm m i) - toE3 (xm m j)) atTop (𝓝 (toE3 (x i) - toE3 (x j))) :=
      ((hc.tendsto _).comp (hxm_lim i)).sub ((hc.tendsto _).comp (hxm_lim j))
    have hnrm : Tendsto (fun m => ‖toE3 (xm m i) - toE3 (xm m j)‖) atTop
        (𝓝 ‖toE3 (x i) - toE3 (x j)‖) := (continuous_norm.tendsto _).comp hsub
    rw [← chord_eq_norm_toE3 (x i) (x j)] at hnrm
    exact hnrm.congr fun m => (chord_eq_norm_toE3 _ _).symm
  have hsum_pair : ∀ (s : Finset (Fin n)) (a : Fin n → ℕ → ℝ) (a0 : Fin n → ℝ),
      (∀ j ∈ s, Tendsto (a j) atTop (𝓝 (a0 j))) →
      Tendsto (fun m => ∑ j ∈ s, a j m) atTop (𝓝 (∑ j ∈ s, a0 j)) := fun s a a0 ha => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have h1 := (ha k (Finset.mem_insert_self k s)).add
        (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hk] using h1
  have hstrain_t : Tendsto
      (fun m => c * (∑ i, ∑ j, if edge x i j then (H n * chord (xm m i) (xm m j) - 1) ^ 2 else 0)
        - C * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2))
      atTop
      (𝓝 (c * (∑ i, ∑ j, if edge x i j then (H n * chord (x i) (x j) - 1) ^ 2 else 0)
        - C * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2))) := by
    let wE : Fin n → Fin n → ℝ := fun i j => if edge x i j then 1 else 0
    have hrw_s : ∀ y : Fin n → X,
        (∑ i, ∑ j, if edge x i j then (H n * chord (y i) (y j) - 1) ^ 2 else 0) =
          ∑ i, ∑ j, wE i j * (H n * chord (y i) (y j) - 1) ^ 2 := fun y =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        dsimp only [wE]; split_ifs <;> ring
    have hterm_t : ∀ i j : Fin n,
        Tendsto (fun m => wE i j * (H n * chord (xm m i) (xm m j) - 1) ^ 2) atTop
          (𝓝 (wE i j * (H n * chord (x i) (x j) - 1) ^ 2)) := fun i j =>
      ((((hch_t i j).const_mul (H n)).sub_const 1).pow 2).const_mul (wE i j)
    have hrow_t : ∀ i : Fin n,
        Tendsto (fun m => ∑ j : Fin n, wE i j * (H n * chord (xm m i) (xm m j) - 1) ^ 2) atTop
          (𝓝 (∑ j : Fin n, wE i j * (H n * chord (x i) (x j) - 1) ^ 2)) := fun i =>
      hsum_pair Finset.univ
        (fun j m => wE i j * (H n * chord (xm m i) (xm m j) - 1) ^ 2)
        (fun j => wE i j * (H n * chord (x i) (x j) - 1) ^ 2)
        (fun j _ => hterm_t i j)
    have hall_t :
        Tendsto (fun m => ∑ i : Fin n, ∑ j : Fin n, wE i j * (H n * chord (xm m i) (xm m j) - 1) ^ 2) atTop
          (𝓝 (∑ i : Fin n, ∑ j : Fin n, wE i j * (H n * chord (x i) (x j) - 1) ^ 2)) :=
      hsum_pair Finset.univ
        (fun i m => ∑ j : Fin n, wE i j * (H n * chord (xm m i) (xm m j) - 1) ^ 2)
        (fun i => ∑ j : Fin n, wE i j * (H n * chord (x i) (x j) - 1) ^ 2)
        (fun i _ => hrow_t i)
    have hfinal := (hall_t.const_mul c).sub_const
      (C * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2))
    rw [← hrw_s x] at hfinal
    exact hfinal.congr fun m => by rw [hrw_s (xm m)]
  -- DCT for Mval s 0 (xm m) → Mval s 0 x
  have hM_t : Tendsto (fun m => Mval s 0 (xm m)) atTop (𝓝 (Mval s 0 x)) := by
    unfold Mval; simp only [zero_pow two_ne_zero]
    obtain ⟨Cθ, hCθ, hθbd⟩ := theta_sub_bound
    let A := 4 * H n ^ 2
    let c0 := min ((q / 2) ^ 2) (min 1 (4 * H n ^ 2))
    have hc0 : 0 < c0 := lt_min (by positivity) (lt_min one_pos (by positivity))
    let CthInf := ∑' p : ℤ × ℤ, Real.exp (-(1 / 2 : ℝ) * ‖latL p‖ ^ 2)
    let C1 : ℝ := (n : ℝ) ^ 2 * A + (n : ℝ) * Cθ
    let C2 : ℝ := (n : ℝ) ^ 2 + (n : ℝ) * CthInf + (n : ℝ) * Real.pi / b
    let bound : ℝ → ℝ := fun v =>
      if v < 1 then C1 * v ^ (s / 2) else C2 * Real.exp (-(c0 / 2) * v)
    refine tendsto_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · intro m
      exact (difVal_integrableOn (hxm_g m) hn1 hs1 hs2).aestronglyMeasurable
    · have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
        ext v; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]; constructor
        · intro h; by_cases h1 : v < 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (le_of_not_gt h1)]
        · rintro (⟨h, _⟩ | h) <;> linarith
      show IntegrableOn bound (Set.Ioi 0)
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · exact IntegrableOn.congr_fun
          ((((intervalIntegral.intervalIntegrable_rpow' (r := s / 2) (a := (0 : ℝ)) (b := 1)
            (by linarith)).1).congr_set_ae Ioo_ae_eq_Ioc).const_mul C1)
          (fun v hv => by simp [bound, hv.2]) measurableSet_Ioo
      · exact IntegrableOn.congr_fun
          (((integrableOn_exp_mul_Ioi (a := -(c0 / 2)) (by linarith) (1 : ℝ)).congr_set_ae
            Ioi_ae_eq_Ici.symm).const_mul C2)
          (fun v hv => by simp [bound, not_lt.mpr (Set.mem_Ici.mp hv)]) measurableSet_Ici
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hv0 _).le]
      by_cases hv1 : v < 1
      · simp only [bound, ite_eq_left hv1]
        have hnn : 0 ≤ Gsum (xm m) v - Mcont n v := sub_nonneg.mpr (gauss_pd (hxm_g m).1 hv0)
        have hG_le : Gsum (xm m) v ≤ (n : ℝ) ^ 2 := by
          calc Gsum (xm m) v ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (H n * chord (xm m i) (xm m j)), hv0])
            _ = (n : ℝ) ^ 2 := by simp [sq]
        have hM_ge : (n : ℝ) ^ 2 * (1 - A * v) ≤ Mcont n v := by
          unfold Mcont
          have h4 := four_pi_H_sq n
          have hrew : (n : ℝ) * Real.pi / (b * v) = (n : ℝ) ^ 2 / (A * v) := by
            have hApos : 0 < A := by dsimp only [A]; positivity
            have hne1 : b * v ≠ 0 := mul_ne_zero b_pos.ne' hv0.ne'
            have hne2 : A * v ≠ 0 := mul_ne_zero hApos.ne' hv0.ne'
            rw [div_eq_div_iff hne1 hne2]
            calc (n : ℝ) * Real.pi * (A * v)
                = (n : ℝ) * v * (4 * Real.pi * H n ^ 2) := by dsimp only [A]; ring
              _ = (n : ℝ) * v * (b * (n : ℝ)) := by rw [h4]
              _ = (n : ℝ) ^ 2 * (b * v) := by ring
          rw [hrew]
          have hd : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1 - u + u ^ 2 - Real.exp (-u) := by
            intro u hu
            have hdw_all : ∀ w : ℝ, HasDerivAt (fun w : ℝ => Real.exp (-w) - (1 - w + w ^ 2))
                (-Real.exp (-w) + 1 - 2 * w) w := fun w =>
              ((hasDerivAt_id w).neg.exp.sub
                (((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).add ((hasDerivAt_id w).pow 2))).congr_deriv
                (by simp only [Pi.neg_apply, id_eq]; ring)
            have hm : AntitoneOn (fun w => Real.exp (-w) - (1 - w + w ^ 2)) (Set.Ici 0) := by
              refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
                (fun w _ => (hdw_all w).continuousAt.continuousWithinAt)
                (fun w _ => (hdw_all w).differentiableAt.differentiableWithinAt) ?_
              intro w hw; rw [interior_Ici] at hw
              rw [(hdw_all w).deriv]; linarith [Real.add_one_le_exp (-w), show 0 < w from hw]
            have := hm (Set.mem_Ici.mpr le_rfl) hu hu; simp at this; linarith
          have h1 : A * v - (A * v) ^ 2 ≤ 1 - Real.exp (-4 * H n ^ 2 * v) := by
            rw [show -4 * H n ^ 2 * v = -(A * v) by dsimp only [A]; ring]
            linarith [hd (A * v) (by positivity)]
          calc (n : ℝ) ^ 2 * (1 - A * v)
              = (n : ℝ) ^ 2 / (A * v) * (A * v - (A * v) ^ 2) := by
                have hA : 0 < A := by dsimp only [A]; positivity
                field_simp [hA.ne', hv0.ne']
            _ ≤ (n : ℝ) ^ 2 / (A * v) * (1 - Real.exp (-4 * H n ^ 2 * v)) :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg _) (mul_nonneg (by dsimp only [A]; positivity) hv0.le))
        have hth : Theta v - Real.pi / (b * v) ≤ Cθ * v := by
          have h1 := hθbd v hv0 hv1.le
          have hexp : Real.exp (-6 / v) ≤ v ^ 2 := by
            have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 6 / v) 3
            simp [Finset.sum_range_succ, Nat.factorial] at this
            rw [show -6 / v = -(6 / v) by ring, Real.exp_neg]
            calc (Real.exp (6 / v))⁻¹ ≤ ((6 / v) ^ 2 / 2)⁻¹ :=
                  inv_anti₀ (by positivity) (by linarith [show 0 < 6 / v by positivity])
              _ = v ^ 2 / 18 := by field_simp [hv0.ne']; ring
              _ ≤ v ^ 2 := by nlinarith [sq_nonneg v]
          calc _ ≤ Cθ * v⁻¹ * v ^ 2 := mul_le_mul_of_nonneg_left hexp (by positivity) |>.trans' h1
            _ = Cθ * v := by field_simp [hv0.ne']
        have hd_bd : |difVal (xm m) v| ≤ C1 * v := by
          unfold difVal
          have htri := abs_sub (Gsum (xm m) v - Mcont n v) ((n : ℝ) * (Theta v - Real.pi / (b * v)))
          rw [abs_of_nonneg hnn, abs_mul, abs_of_nonneg (theta_sub_nonneg hv0),
            abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)] at htri
          dsimp only [C1]; nlinarith
        calc |difVal (xm m) v| * v ^ (s / 2 - 1)
            ≤ C1 * v * v ^ (s / 2 - 1) := mul_le_mul_of_nonneg_right hd_bd (Real.rpow_pos_of_pos hv0 _).le
          _ = C1 * v ^ (s / 2) := by
              rw [mul_assoc]; congr 1
              calc v * v ^ (s / 2 - 1) = v ^ (1 : ℝ) * v ^ (s / 2 - 1) := by rw [Real.rpow_one]
                _ = v ^ (1 + (s / 2 - 1)) := (Real.rpow_add hv0 _ _).symm
                _ = v ^ (s / 2) := by congr 1; ring
      · simp only [bound, ite_eq_right hv1]
        have hv_ge : 1 ≤ v := le_of_not_gt hv1
        have hrew : difVal (xm m) v =
            (∑ i, ∑ j, if i = j then (0 : ℝ) else Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2))
            - (n : ℝ) * (∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else Real.exp (-v * ‖latL p‖ ^ 2))
            + (n : ℝ) * Real.pi / (b * v) * Real.exp (-4 * H n ^ 2 * v) := by
          unfold difVal Gsum Mcont
          have hG : (∑ i, ∑ j, Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2)) =
              (n : ℝ) + ∑ i, ∑ j, if i = j then 0 else Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2) := by
            have hdiag : ∀ i : Fin n, ∑ j : Fin n, Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2) =
                1 + ∑ j : Fin n, if i = j then 0 else Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2) := by
              intro i
              have : ∀ j : Fin n, Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2) =
                  (if i = j then (1 : ℝ) else 0) +
                    (if i = j then 0 else Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2)) := by
                intro j; by_cases h : i = j
                · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, add_zero]
                  have h0 : chord (xm m i) (xm m i) = 0 := by unfold chord; simp
                  rw [h0, mul_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
                · rw [ite_eq_right h, ite_eq_right h, zero_add]
              rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
              have h1 : (∑ j : Fin n, if i = j then (1 : ℝ) else 0) = 1 := by
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left]
              rw [h1]
            simp_rw [hdiag]
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hT : Theta v = 1 + ∑' p : ℤ × ℤ, if p = (0, 0) then 0 else Real.exp (-v * ‖latL p‖ ^ 2) := by
            unfold Theta
            have hs := (summable_latL hv0).tsum_eq_add_tsum_ite (0, 0)
            have h0 : Real.exp (-v * ‖latL (0, 0)‖ ^ 2) = 1 := by simp [latL]
            rwa [h0] at hs
          rw [hG, hT]; ring
        have h1 : |∑ i, ∑ j, if i = j then (0 : ℝ) else Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2)| ≤
            (n : ℝ) ^ 2 * Real.exp (-(c0 / 2) * v) := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)]
          calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, Real.exp (-(c0 / 2) * v) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                  split_ifs with h
                  · positivity
                  · apply Real.exp_le_exp.mpr
                    have hsep := (hxm_net m).2.1 i j h
                    have : c0 ≤ (H n * chord (xm m i) (xm m j)) ^ 2 := by
                      calc c0 ≤ (q / 2) ^ 2 := min_le_left _ _
                        _ ≤ (H n * chord (xm m i) (xm m j)) ^ 2 := by nlinarith
                    nlinarith
            _ = (n : ℝ) ^ 2 * Real.exp (-(c0 / 2) * v) := by simp [sq]; ring
        have h2 : |∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else Real.exp (-v * ‖latL p‖ ^ 2)| ≤
            CthInf * Real.exp (-(c0 / 2) * v) := by
          rw [abs_of_nonneg (tsum_nonneg fun _ => by split_ifs <;> positivity)]
          calc _ ≤ ∑' p : ℤ × ℤ, Real.exp (-(c0 / 2) * v) * Real.exp (-(1 / 2 : ℝ) * ‖latL p‖ ^ 2) := by
                refine Summable.tsum_le_tsum (fun p => ?_)
                  ((summable_latL hv0).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                    (fun _ => by split_ifs <;> [positivity; exact le_rfl]))
                  ((summable_latL (by norm_num)).mul_left _)
                split_ifs with hp
                · positivity
                · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
                  have hge1 : 1 ≤ ‖latL p‖ ^ 2 := by rw [latL_norm_sq]; exact int_quad_pos_ge_one hp
                  have hc1 : c0 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
                  nlinarith
            _ = CthInf * Real.exp (-(c0 / 2) * v) := by rw [tsum_mul_left, mul_comm]
        have h3 : |(n : ℝ) * Real.pi / (b * v) * Real.exp (-4 * H n ^ 2 * v)| ≤
            (n : ℝ) * Real.pi / b * Real.exp (-(c0 / 2) * v) := by
          rw [abs_of_nonneg (by positivity)]
          have hcH : c0 ≤ 4 * H n ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
          exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) b_pos (by nlinarith [b_pos]))
            (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
        have hpow : v ^ (s / 2 - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv_ge (by linarith)
        have hd_bd : |difVal (xm m) v| ≤ C2 * Real.exp (-(c0 / 2) * v) := by
          rw [hrew]
          have ha1 := abs_add_le
            ((∑ i, ∑ j, if i = j then (0 : ℝ) else Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2))
              - (n : ℝ) * ∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else Real.exp (-v * ‖latL p‖ ^ 2))
            ((n : ℝ) * Real.pi / (b * v) * Real.exp (-4 * H n ^ 2 * v))
          have ha2 := abs_sub
            (∑ i, ∑ j, if i = j then (0 : ℝ) else Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2))
            ((n : ℝ) * ∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else Real.exp (-v * ‖latL p‖ ^ 2))
          rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)] at ha2
          dsimp only [C2]; nlinarith
        calc |difVal (xm m) v| * v ^ (s / 2 - 1) ≤ |difVal (xm m) v| * 1 :=
              mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
          _ = |difVal (xm m) v| := mul_one _
          _ ≤ C2 * Real.exp (-(c0 / 2) * v) := hd_bd
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      unfold difVal Gsum
      have hexp_t : ∀ i j : Fin n,
          Tendsto (fun m => Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2)) atTop
            (𝓝 (Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))) := fun i j =>
        (Real.continuous_exp.tendsto _).comp ((((hch_t i j).const_mul (H n)).pow 2).const_mul (-v))
      have hrow_e : ∀ i : Fin n,
          Tendsto (fun m => ∑ j : Fin n, Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2)) atTop
            (𝓝 (∑ j : Fin n, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))) := fun i =>
        hsum_pair Finset.univ
          (fun j m => Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2))
          (fun j => Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))
          (fun j _ => hexp_t i j)
      have hall_e :
          Tendsto (fun m => ∑ i : Fin n, ∑ j : Fin n, Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2)) atTop
            (𝓝 (∑ i : Fin n, ∑ j : Fin n, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))) :=
        hsum_pair Finset.univ
          (fun i m => ∑ j : Fin n, Real.exp (-v * (H n * chord (xm m i) (xm m j)) ^ 2))
          (fun i => ∑ j : Fin n, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))
          (fun i _ => hrow_e i)
      exact ((hall_e.sub_const _).sub_const _).mul_const _
  exact le_of_tendsto_of_tendsto hstrain_t hM_t (Eventually.of_forall fun m => by
    have h1 := hmain n hnN (xm m) (hxm_net m) (hxm_4 m)
    have h2 := mul_le_mul_of_nonneg_left (hstrain_le m) hc.le
    linarith)

end GeoSmoothMellin
