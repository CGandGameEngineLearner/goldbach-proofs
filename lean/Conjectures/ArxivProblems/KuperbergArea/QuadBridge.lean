import Conjectures.ArxivProblems.KuperbergArea.Defs
import Conjectures.ArxivProblems.KuperbergArea.AreaPolygon
import Conjectures.ArxivProblems.KuperbergArea.ExistenceMaximizer
import Conjectures.ArxivProblems.KuperbergArea.QuadBound

namespace KuperbergArea

noncomputable section

/-!
# Bridge for Proposition 4.1 (`qVal K * mVal 4 K ≤ area K ^ 2`) and EuclideanSpace Target
-/

private def ptAngle (p : Pt) : ℝ := Complex.arg ⟨p.1, p.2⟩

private lemma ptAngle_mem (p : Pt) : -Real.pi < ptAngle p ∧ ptAngle p ≤ Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

private lemma pt_polar (p : Pt) (hp : p ≠ 0) :
    ∃ r > 0, p = (r * Real.cos (ptAngle p), r * Real.sin (ptAngle p)) := by
  let z : ℂ := ⟨p.1, p.2⟩
  have hz : z ≠ 0 := by
    intro h
    apply hp
    ext
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  refine ⟨‖z‖, norm_pos_iff.mpr hz, ?_⟩
  have hcos := Complex.cos_arg hz
  have hsin := Complex.sin_arg z
  have hne : (‖z‖ : ℝ) ≠ 0 := ne_of_gt (norm_pos_iff.mpr hz)
  ext
  · change p.1 = ‖z‖ * Real.cos (Complex.arg z)
    rw [hcos]; change p.1 = ‖z‖ * (p.1 / ‖z‖); field_simp [hne]
  · change p.2 = ‖z‖ * Real.sin (Complex.arg z)
    rw [hsin]; change p.2 = ‖z‖ * (p.2 / ‖z‖); field_simp [hne]

private lemma det2_polar (r₁ r₂ θ₁ θ₂ : ℝ) :
    det2 (r₁ * Real.cos θ₁, r₁ * Real.sin θ₁) (r₂ * Real.cos θ₂, r₂ * Real.sin θ₂) =
      r₁ * r₂ * Real.sin (θ₂ - θ₁) := by
  unfold det2
  rw [Real.sin_sub]
  ring

private lemma unit_sin_combo (θ₁ θ₂ θ₃ : ℝ) :
    (Real.sin (θ₃ - θ₂) * Real.cos θ₁ + Real.sin (θ₂ - θ₁) * Real.cos θ₃,
     Real.sin (θ₃ - θ₂) * Real.sin θ₁ + Real.sin (θ₂ - θ₁) * Real.sin θ₃) =
    (Real.sin (θ₃ - θ₁) * Real.cos θ₂, Real.sin (θ₃ - θ₁) * Real.sin θ₂) := by
  ext <;> simp only [Real.sin_sub] <;> ring

private lemma mem_interior_of_convex_combo_zero {K : Set Pt} (hconv : Convex ℝ K)
    (h0 : (0 : Pt) ∈ interior K) {p₁ p₃ : Pt} (hp₁ : p₁ ∈ K) (hp₃ : p₃ ∈ K)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < 1) :
    s • p₁ + t • p₃ ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0 ⊢
  obtain ⟨ε, hε, hball⟩ := h0
  let c := 1 - s - t
  have hc : 0 < c := by simp only [c]; linarith
  refine ⟨c * ε, mul_pos hc hε, fun q hq => ?_⟩
  let u : Pt := c⁻¹ • (q - (s • p₁ + t • p₃))
  have hu_mem : u ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hq
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
    rw [inv_mul_lt_iff₀ hc]
    linarith
  have htc_pos : 0 < t + c := by linarith
  have htc : t + c ≠ 0 := ne_of_gt htc_pos
  have hq_eq : q = s • p₁ + (t + c) • ((t / (t + c)) • p₃ + (c / (t + c)) • u) := by
    ext
    · simp only [u, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      field_simp [htc, ne_of_gt hc]; ring
    · simp only [u, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      field_simp [htc, ne_of_gt hc]; ring
  rw [hq_eq]
  have h2 : (t / (t + c)) • p₃ + (c / (t + c)) • u ∈ K :=
    hconv hp₃ hu_mem (div_nonneg ht (le_of_lt htc_pos)) (div_nonneg (le_of_lt hc) (le_of_lt htc_pos))
      (by field_simp [htc])
  exact hconv hp₁ h2 hs (le_of_lt htc_pos) (by simp only [c]; ring)

private lemma det2_nonneg_of_frontier_angles {K : Set Pt} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (h0 : (0 : Pt) ∈ interior K)
    {p₁ p₂ p₃ : Pt} (h₁ : p₁ ∈ frontier K) (h₂ : p₂ ∈ frontier K) (h₃ : p₃ ∈ frontier K)
    {θ₁ θ₂ θ₃ : ℝ} (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂₃ : θ₂ ≤ θ₃) (hθ₃₁ : θ₃ ≤ θ₁ + 2 * Real.pi)
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hp₁ : p₁ = (r₁ * Real.cos θ₁, r₁ * Real.sin θ₁))
    (hp₂ : p₂ = (r₂ * Real.cos θ₂, r₂ * Real.sin θ₂))
    (hp₃ : p₃ = (r₃ * Real.cos θ₃, r₃ * Real.sin θ₃)) :
    0 ≤ det2 (p₂ - p₁) (p₃ - p₁) := by
  have hmem : ∀ p ∈ frontier K, p ∈ K := fun p hp => by
    rw [hclosed.frontier_eq] at hp; exact hp.1
  have hnotint : ∀ p ∈ frontier K, p ∉ interior K := fun p hp => by
    rw [hclosed.frontier_eq] at hp; exact hp.2
  have hexp : det2 (p₂ - p₁) (p₃ - p₁) =
      r₁ * r₂ * Real.sin (θ₂ - θ₁) + r₂ * r₃ * Real.sin (θ₃ - θ₂) +
      r₃ * r₁ * Real.sin (θ₁ + 2 * Real.pi - θ₃) := by
    have hd : det2 (p₂ - p₁) (p₃ - p₁) = det2 p₁ p₂ + det2 p₂ p₃ + det2 p₃ p₁ := by
      unfold det2; simp; ring
    rw [hd, hp₁, hp₂, hp₃, det2_polar, det2_polar, det2_polar]
    have hper : Real.sin (θ₁ - θ₃) = Real.sin (θ₁ + 2 * Real.pi - θ₃) := by
      rw [show θ₁ + 2 * Real.pi - θ₃ = (θ₁ - θ₃) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    rw [hper]
  have hno_neg : ∀ (q₁ q₂ q₃ : Pt) (s₁ s₂ s₃ a₁ a₂ a₃ : ℝ),
      q₁ ∈ frontier K → q₂ ∈ frontier K → q₃ ∈ frontier K →
      0 < s₁ → 0 < s₂ → 0 < s₃ →
      q₁ = (s₁ * Real.cos a₁, s₁ * Real.sin a₁) →
      q₂ = (s₂ * Real.cos a₂, s₂ * Real.sin a₂) →
      q₃ = (s₃ * Real.cos a₃, s₃ * Real.sin a₃) →
      a₁ ≤ a₂ → a₂ ≤ a₃ → a₃ - a₁ < Real.pi →
      s₁ * s₂ * Real.sin (a₂ - a₁) + s₂ * s₃ * Real.sin (a₃ - a₂) < s₃ * s₁ * Real.sin (a₃ - a₁) →
      False := by
    intro q₁ q₂ q₃ s₁ s₂ s₃ a₁ a₂ a₃ hq₁ hq₂ hq₃ hs₁ hs₂ hs₃ eq₁ eq₂ eq₃ ha₁₂ ha₂₃ ha₃₁ hlt
    have hsin_pos : 0 < Real.sin (a₃ - a₁) := by
      by_cases h0a : a₃ - a₁ = 0
      · have h12 : a₂ - a₁ = 0 := by linarith
        have h23 : a₃ - a₂ = 0 := by linarith
        rw [h0a, h12, h23, Real.sin_zero] at hlt
        linarith
      · exact Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (by linarith) (Ne.symm h0a)) ha₃₁
    have hsin12 : 0 ≤ Real.sin (a₂ - a₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin23 : 0 ≤ Real.sin (a₃ - a₂) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    let u := (s₂ * Real.sin (a₃ - a₂)) / (s₁ * Real.sin (a₃ - a₁))
    let v := (s₂ * Real.sin (a₂ - a₁)) / (s₃ * Real.sin (a₃ - a₁))
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (le_of_lt hs₂) hsin23) (le_of_lt (mul_pos hs₁ hsin_pos))
    have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg (le_of_lt hs₂) hsin12) (le_of_lt (mul_pos hs₃ hsin_pos))
    have huv_lt : u + v < 1 := by
      have hden : 0 < s₁ * s₃ * Real.sin (a₃ - a₁) := mul_pos (mul_pos hs₁ hs₃) hsin_pos
      have hsum : u + v = (s₂ * s₃ * Real.sin (a₃ - a₂) + s₁ * s₂ * Real.sin (a₂ - a₁)) /
          (s₁ * s₃ * Real.sin (a₃ - a₁)) := by
        simp only [u, v]
        field_simp [ne_of_gt hs₁, ne_of_gt hs₃, ne_of_gt hsin_pos]
      rw [hsum, div_lt_one hden]
      linarith
    have hq2_eq : q₂ = u • q₁ + v • q₃ := by
      have hsc := unit_sin_combo a₁ a₂ a₃
      have hsc1 : Real.sin (a₃ - a₂) * Real.cos a₁ + Real.sin (a₂ - a₁) * Real.cos a₃ =
          Real.sin (a₃ - a₁) * Real.cos a₂ := congrArg Prod.fst hsc
      have hsc2 : Real.sin (a₃ - a₂) * Real.sin a₁ + Real.sin (a₂ - a₁) * Real.sin a₃ =
          Real.sin (a₃ - a₁) * Real.sin a₂ := congrArg Prod.snd hsc
      rw [eq₁, eq₂, eq₃]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, u, v]
        have h1 : s₂ * Real.sin (a₃ - a₂) / (s₁ * Real.sin (a₃ - a₁)) * (s₁ * Real.cos a₁) +
            s₂ * Real.sin (a₂ - a₁) / (s₃ * Real.sin (a₃ - a₁)) * (s₃ * Real.cos a₃) =
            s₂ * (Real.sin (a₃ - a₂) * Real.cos a₁ + Real.sin (a₂ - a₁) * Real.cos a₃) /
              Real.sin (a₃ - a₁) := by
          field_simp [ne_of_gt hs₁, ne_of_gt hs₃, ne_of_gt hsin_pos]
        rw [h1, hsc1]; field_simp [ne_of_gt hsin_pos]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, u, v]
        have h2 : s₂ * Real.sin (a₃ - a₂) / (s₁ * Real.sin (a₃ - a₁)) * (s₁ * Real.sin a₁) +
            s₂ * Real.sin (a₂ - a₁) / (s₃ * Real.sin (a₃ - a₁)) * (s₃ * Real.sin a₃) =
            s₂ * (Real.sin (a₃ - a₂) * Real.sin a₁ + Real.sin (a₂ - a₁) * Real.sin a₃) /
              Real.sin (a₃ - a₁) := by
          field_simp [ne_of_gt hs₁, ne_of_gt hs₃, ne_of_gt hsin_pos]
        rw [h2, hsc2]; field_simp [ne_of_gt hsin_pos]
    have hint : q₂ ∈ interior K := by
      rw [hq2_eq]
      exact mem_interior_of_convex_combo_zero hconv h0 (hmem q₁ hq₁) (hmem q₃ hq₃) hu_nn hv_nn huv_lt
    exact hnotint q₂ hq₂ hint
  by_contra hneg
  push Not at hneg
  rw [hexp] at hneg
  set α := θ₂ - θ₁
  set β := θ₃ - θ₂
  set γ := θ₁ + 2 * Real.pi - θ₃
  have hsum : α + β + γ = 2 * Real.pi := by simp only [α, β, γ]; ring
  have hα : 0 ≤ α := by simp only [α]; linarith
  have hβ : 0 ≤ β := by simp only [β]; linarith
  have hγ : 0 ≤ γ := by simp only [γ]; linarith
  by_cases h1 : Real.pi < γ
  · have hlt : r₁ * r₂ * Real.sin (θ₂ - θ₁) + r₂ * r₃ * Real.sin (θ₃ - θ₂) <
        r₃ * r₁ * Real.sin (θ₃ - θ₁) := by
      have hs : Real.sin γ = -Real.sin (θ₃ - θ₁) := by
        rw [show γ = 2 * Real.pi - (θ₃ - θ₁) by simp only [γ]; ring, Real.sin_two_pi_sub]
      rw [hs] at hneg; linarith
    exact hno_neg p₁ p₂ p₃ r₁ r₂ r₃ θ₁ θ₂ θ₃ h₁ h₂ h₃ hr₁ hr₂ hr₃ hp₁ hp₂ hp₃ hθ₁₂ hθ₂₃
      (by simp only [γ] at h1; linarith) hlt
  · by_cases h2 : Real.pi < α
    · have hlt : r₂ * r₃ * Real.sin (θ₃ - θ₂) + r₃ * r₁ * Real.sin ((θ₁ + 2 * Real.pi) - θ₃) <
          r₁ * r₂ * Real.sin ((θ₁ + 2 * Real.pi) - θ₂) := by
        have hs : Real.sin α = -Real.sin ((θ₁ + 2 * Real.pi) - θ₂) := by
          rw [show (θ₁ + 2 * Real.pi) - θ₂ = 2 * Real.pi - α by simp only [α]; ring,
            Real.sin_two_pi_sub]
          ring
        rw [hs] at hneg; linarith
      have hp1' : p₁ = (r₁ * Real.cos (θ₁ + 2 * Real.pi), r₁ * Real.sin (θ₁ + 2 * Real.pi)) := by
        rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; exact hp₁
      exact hno_neg p₂ p₃ p₁ r₂ r₃ r₁ θ₂ θ₃ (θ₁ + 2 * Real.pi) h₂ h₃ h₁ hr₂ hr₃ hr₁ hp₂ hp₃ hp1'
        hθ₂₃ hθ₃₁ (by simp only [α] at h2; linarith) hlt
    · by_cases h3 : Real.pi < β
      · have hlt : r₃ * r₁ * Real.sin ((θ₁ + 2 * Real.pi) - θ₃) +
            r₁ * r₂ * Real.sin ((θ₂ + 2 * Real.pi) - (θ₁ + 2 * Real.pi)) <
            r₂ * r₃ * Real.sin ((θ₂ + 2 * Real.pi) - θ₃) := by
          have hs : Real.sin β = -Real.sin ((θ₂ + 2 * Real.pi) - θ₃) := by
            rw [show (θ₂ + 2 * Real.pi) - θ₃ = 2 * Real.pi - β by simp only [β]; ring,
              Real.sin_two_pi_sub]
            ring
          have h21 : (θ₂ + 2 * Real.pi) - (θ₁ + 2 * Real.pi) = θ₂ - θ₁ := by ring
          rw [h21]; rw [hs] at hneg; linarith
        have hp1' : p₁ = (r₁ * Real.cos (θ₁ + 2 * Real.pi), r₁ * Real.sin (θ₁ + 2 * Real.pi)) := by
          rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; exact hp₁
        have hp2' : p₂ = (r₂ * Real.cos (θ₂ + 2 * Real.pi), r₂ * Real.sin (θ₂ + 2 * Real.pi)) := by
          rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; exact hp₂
        exact hno_neg p₃ p₁ p₂ r₃ r₁ r₂ θ₃ (θ₁ + 2 * Real.pi) (θ₂ + 2 * Real.pi) h₃ h₁ h₂ hr₃ hr₁ hr₂
          hp₃ hp1' hp2' hθ₃₁ (by linarith) (by simp only [β] at h3; linarith) hlt
      · push Not at h1 h2 h3
        have sα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα h2
        have sβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ h3
        have sγ : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi hγ h1
        have t1 : 0 ≤ r₁ * r₂ * Real.sin α := mul_nonneg (mul_nonneg (le_of_lt hr₁) (le_of_lt hr₂)) sα
        have t2 : 0 ≤ r₂ * r₃ * Real.sin β := mul_nonneg (mul_nonneg (le_of_lt hr₂) (le_of_lt hr₃)) sβ
        have t3 : 0 ≤ r₃ * r₁ * Real.sin γ := mul_nonneg (mul_nonneg (le_of_lt hr₃) (le_of_lt hr₁)) sγ
        linarith

private lemma mem_frontier_of_max_dot2 {K : Set Pt} (hK : Body K) {d : Pt} (hd : d ≠ 0) :
    ∃ x ∈ frontier K, ∀ y ∈ K, dot2 d y ≤ dot2 d x := by
  have hne : K.Nonempty := hK.nonempty_int.mono interior_subset
  obtain ⟨x, hxK, hxMax⟩ := hK.compact.exists_isMaxOn hne (continuous_dot2_right d).continuousOn
  refine ⟨x, ?_, fun y hy => hxMax hy⟩
  rw [hK.compact.isClosed.frontier_eq]
  refine ⟨hxK, fun hxInt => ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxInt
  obtain ⟨ε, hε, hball⟩ := hxInt
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let t := ε / (2 * ‖d‖)
  have ht : 0 < t := div_pos hε (by linarith)
  have hyK : x + t • d ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    simp only [t]
    field_simp [ne_of_gt hdn]
    linarith
  have hle : dot2 d (x + t • d) ≤ dot2 d x := hxMax hyK
  have hdd : 0 < dot2 d d := by
    unfold dot2
    by_contra h0
    push Not at h0
    have h1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    have h2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    exact hd (Prod.ext h1 h2)
  rw [dot2_add_right, dot2_smul_right] at hle
  nlinarith

private lemma push_vertex_to_frontier {K : Set Pt} (hK : Body K)
    {v : Fin 4 → Pt} (hv : ∀ i, v i ∈ K)
    (hmax : area (convexHull ℝ (Set.range v)) = mVal 4 K)
    (i : Fin 4) (hno : v i ∉ convexHull ℝ (v '' {j : Fin 4 | j ≠ i})) :
    v i ∈ frontier K := by
  rw [hK.compact.isClosed.frontier_eq]
  refine ⟨hv i, fun hint => ?_⟩
  have hne : (v '' {j : Fin 4 | j ≠ i}).Nonempty := by
    let j0 : Fin 4 := i + 1
    have hj0 : j0 ≠ i := by fin_cases i <;> decide
    exact ⟨v j0, j0, hj0, rfl⟩
  rcases hne with ⟨p0, hp0⟩
  have hne' : (v '' {j : Fin 4 | j ≠ i}).Nonempty := ⟨p0, hp0⟩
  have hne_pt : v i ≠ p0 := fun heq => hno (heq ▸ subset_convexHull ℝ _ hp0)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  let dir := v i - p0
  have hdir : dir ≠ 0 := sub_ne_zero.mpr hne_pt
  let t := ε / (2 * ‖dir‖)
  have ht : 0 < t := div_pos hε (by linarith [norm_pos_iff.mpr hdir])
  let p' := v i + t • dir
  have hp'K : p' ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [p', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, t]
    have hdn : 0 < ‖dir‖ := norm_pos_iff.mpr hdir
    field_simp [ne_of_gt hdn]
    linarith
  let w : Fin 4 → Pt := Function.update v i p'
  have hwK : ∀ j, w j ∈ K := fun j => by
    by_cases hj : j = i
    · subst hj; simp [w, hp'K]
    · simp [w, hj, hv j]
  have hsub : convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range w) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj
      have hp0_mem : p0 ∈ convexHull ℝ (Set.range w) := by
        obtain ⟨k, hk, rfl⟩ := hp0
        exact subset_convexHull ℝ _ ⟨k, Function.update_of_ne hk p' v⟩
      have hp'_mem : p' ∈ convexHull ℝ (Set.range w) :=
        subset_convexHull ℝ _ ⟨j, by simp [w]⟩
      have hvi_eq : v j = (t / (1 + t)) • p0 + (1 / (1 + t)) • p' := by
        simp only [p', dir]
        have h1t : (1 : ℝ) + t ≠ 0 := by linarith
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]; field_simp [h1t]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]; field_simp [h1t]; ring
      rw [hvi_eq]
      exact (convex_convexHull ℝ _) hp0_mem hp'_mem
        (div_nonneg (le_of_lt ht) (by linarith)) (div_nonneg zero_le_one (by linarith))
        (by field_simp [show (1 : ℝ) + t ≠ 0 by linarith]; ring)
    · exact subset_convexHull ℝ _ ⟨j, by simp [w, hj]⟩
  have hp'_not : p' ∉ convexHull ℝ (Set.range v) := by
    intro hmem
    have hrange : Set.range v = insert (v i) (v '' {j : Fin 4 | j ≠ i}) := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j = i
        · exact Or.inl (hj ▸ rfl)
        · exact Or.inr ⟨j, hj, rfl⟩
      · rintro (rfl | ⟨j, _, rfl⟩)
        · exact ⟨i, rfl⟩
        · exact ⟨j, rfl⟩
    have hsub_join : convexHull ℝ (Set.range v) ⊆
        { x : Pt | ∃ q ∈ convexHull ℝ (v '' {j : Fin 4 | j ≠ i}),
          ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • v i + b • q = x } := by
      refine convexHull_min ?_ ?_
      · rw [hrange]
        rintro x (rfl | hx)
        · exact ⟨p0, subset_convexHull ℝ _ hp0, 1, 0, zero_le_one, le_refl _, by norm_num, by simp⟩
        · exact ⟨x, subset_convexHull ℝ _ hx, 0, 1, le_refl _, zero_le_one, by norm_num, by simp⟩
      · rintro x ⟨qx, hqx, ax, bx, hax, hbx, habx, rfl⟩ y ⟨qy, hqy, ay, by_, hay, hby, haby, rfl⟩ c d hc hd hcd
        by_cases hcb : c * bx + d * by_ = 0
        · have h1 : c * bx = 0 := by nlinarith
          have h2 : d * by_ = 0 := by nlinarith
          refine ⟨p0, subset_convexHull ℝ _ hp0, 1, 0, zero_le_one, le_refl _, by norm_num, ?_⟩
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, one_mul, zero_mul, add_zero]
            linear_combination (v i).1 * (-hcd - c * habx - d * haby + h1 + h2) - qx.1 * h1 - qy.1 * h2
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, one_mul, zero_mul, add_zero]
            linear_combination (v i).2 * (-hcd - c * habx - d * haby + h1 + h2) - qx.2 * h1 - qy.2 * h2
        · have hpos : 0 < c * bx + d * by_ := lt_of_le_of_ne (by nlinarith) (Ne.symm hcb)
          let q' := (c * bx / (c * bx + d * by_)) • qx + (d * by_ / (c * bx + d * by_)) • qy
          have hq' : q' ∈ convexHull ℝ (v '' {j : Fin 4 | j ≠ i}) :=
            (convex_convexHull ℝ _) hqx hqy (div_nonneg (mul_nonneg hc hbx) (le_of_lt hpos))
              (div_nonneg (mul_nonneg hd hby) (le_of_lt hpos)) (by field_simp [hcb])
          refine ⟨q', hq', c * ax + d * ay, c * bx + d * by_, by nlinarith, le_of_lt hpos,
            by linear_combination c * habx + d * haby + hcd, ?_⟩
          ext
          · simp only [q', Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [hcb]; ring
          · simp only [q', Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [hcb]; ring
    obtain ⟨q, hq, a, b, ha, hb, hab, hcomb⟩ := hsub_join hmem
    have hlt1 : a < 1 := by
      by_contra hge
      have ha1 : a = 1 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha1, hb0, one_smul, zero_smul, add_zero] at hcomb
      have : t • dir = 0 := by
        have : p' - v i = 0 := by rw [← hcomb]; abel
        simpa [p'] using this
      exact hdir ((smul_eq_zero.mp this).resolve_left (ne_of_gt ht))
    have hden : 0 < 1 - a + t := by linarith
    have hvi_in : v i = (b / (1 - a + t)) • q + (t / (1 - a + t)) • p0 := by
      have h1 : (1 - a + t) • v i = b • q + t • p0 := by
        have heq : a • v i + b • q = v i + t • (v i - p0) := hcomb
        ext
        · have := congrArg Prod.fst heq; simp at this ⊢; linarith
        · have := congrArg Prod.snd heq; simp at this ⊢; linarith
      have hne0 : 1 - a + t ≠ 0 := ne_of_gt hden
      have h2 := congrArg (fun z : Pt => (1 - a + t)⁻¹ • z) h1
      simp only [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_add] at h2
      simpa only [div_eq_inv_mul] using h2
    rw [hvi_in] at hno
    exact hno ((convex_convexHull ℝ _) hq (subset_convexHull ℝ _ hp0)
      (div_nonneg hb (le_of_lt hden)) (div_nonneg (le_of_lt ht) (le_of_lt hden))
      (by field_simp [ne_of_gt hden]; linarith))
  have hbody_w : Body (convexHull ℝ (Set.range w)) := by
    refine ⟨convex_convexHull ℝ _, Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range w), ?_⟩
    have hmpos : 0 < area (convexHull ℝ (Set.range v)) := by
      rw [hmax]; exact mVal_pos_of_body hK (by norm_num)
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub_int : interior (convexHull ℝ (Set.range v)) ⊆ interior (convexHull ℝ (Set.range w)) :=
      interior_mono hsub
    rw [hemp, Set.subset_empty_iff] at hsub_int
    have hcol : ∀ a b c : Fin 4, det2 (v b - v a) (v c - v a) = 0 := by
      intro a b c
      by_contra hne0
      let M : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(v b - v a).1, (v c - v a).1; (v b - v a).2, (v c - v a).2]
      have hMdet : M.det ≠ 0 := by
        simp only [M, Matrix.det_fin_two_of]
        intro h0; exact hne0 (by unfold det2; linarith)
      have hbod_tri : Body (affMap M (v a) '' stdSimplex2) :=
        body_stdSimplex2.image_affMap hMdet (v a)
      have htri_in : affMap M (v a) '' stdSimplex2 ⊆ convexHull ℝ (Set.range v) := by
        rw [← convexHull_stdSimplex2, affMap_image_convexHull]
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨z, hz, rfl⟩
        rcases hz with rfl | rfl | rfl
        · convert subset_convexHull ℝ (Set.range v) ⟨a, rfl⟩ using 1
          ext <;> simp [affMap, matMulPt, M]
        · convert subset_convexHull ℝ (Set.range v) ⟨b, rfl⟩ using 1
          ext <;> simp [affMap, matMulPt, M]
        · convert subset_convexHull ℝ (Set.range v) ⟨c, rfl⟩ using 1
          ext <;> simp [affMap, matMulPt, M]
      have hne_int := hbod_tri.nonempty_int.mono (interior_mono htri_in)
      rw [hsub_int] at hne_int
      exact hne_int.ne_empty rfl
    have hline : ∃ u : Pt, u ≠ 0 ∧ ∀ j : Fin 4, det2 u (v j - v 0) = 0 := by
      by_cases hall : ∀ j : Fin 4, v j = v 0
      · exact ⟨(1, 0), by simp, fun j => by simp [hall j, det2]⟩
      · push Not at hall
        obtain ⟨j₁, hj₁⟩ := hall
        exact ⟨v j₁ - v 0, sub_ne_zero.mpr hj₁, fun j => hcol 0 j₁ j⟩
    obtain ⟨u, hu, hju⟩ := hline
    have hsubL : convexHull ℝ (Set.range v) ⊆ { p : Pt | det2 u (p - v 0) = 0 } := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩; exact hju j
      · intro x hx y hy a b _ _ hab
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        have hlin : (a • x + b • y) - v 0 = a • (x - v 0) + b • (y - v 0) := by
          ext
          · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linear_combination (v 0).1 * hab
          · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linear_combination (v 0).2 * hab
        rw [hlin, det2_add_right, det2_smul_right, det2_smul_right, hx, hy]
        ring
    have hvolL : MeasureTheory.volume { p : Pt | det2 u (p - v 0) = 0 } = 0 :=
      volume_line_eq_zero (v 0) u hu
    have hzero : area (convexHull ℝ (Set.range v)) = 0 := by
      unfold area
      rw [MeasureTheory.measure_mono_null hsubL hvolL]; simp
    linarith
  have hlt_area : area (convexHull ℝ (Set.range v)) < area (convexHull ℝ (Set.range w)) :=
    area_lt_of_ssubset_closed
      ((Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range v)).isClosed) hbody_w hsub
      ⟨p', subset_convexHull ℝ _ ⟨i, by simp [w]⟩, hp'_not⟩
  have hle_m4 : area (convexHull ℝ (Set.range w)) ≤ mVal 4 K := le_mVal_of_inscribed hK w hwK
  linarith

private lemma push_triangle_vertex_to_frontier {K : Set Pt} (hK : Body K)
    {v : Fin 3 → Pt} (hv : ∀ i, v i ∈ K)
    (hmax : area (convexHull ℝ (Set.range v)) = mVal 4 K) (i : Fin 3) :
    v i ∈ frontier K := by
  let w : Fin 4 → Pt := fun k =>
    match k with
    | 0 => v i
    | 1 => v (i + 1)
    | 2 => v (i + 2)
    | 3 => v (i + 1)
  have hrange_eq : Set.range w = Set.range v := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨i, rfl⟩
      · exact ⟨i + 1, rfl⟩
      · exact ⟨i + 2, rfl⟩
      · exact ⟨i + 1, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases i <;> fin_cases j <;> first
        | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  have hwK : ∀ k, w k ∈ K := fun k => by fin_cases k <;> exact hv _
  have hwmax : area (convexHull ℝ (Set.range w)) = mVal 4 K := by rw [hrange_eq]; exact hmax
  have hno : w 0 ∉ convexHull ℝ (w '' {j : Fin 4 | j ≠ 0}) := by
    intro hmem
    have hsub : Set.range w ⊆ convexHull ℝ (w '' {j : Fin 4 | j ≠ 0}) := by
      rintro _ ⟨k, rfl⟩
      by_cases hk : k = 0
      · subst hk; exact hmem
      · exact subset_convexHull ℝ _ ⟨k, hk, rfl⟩
    have hsub2 : convexHull ℝ (Set.range w) ⊆ convexHull ℝ ({v (i + 1), v (i + 2)} : Set Pt) := by
      refine convexHull_min (Set.Subset.trans hsub ?_) (convex_convexHull ℝ _)
      refine convexHull_mono ?_
      rintro _ ⟨k, hk, rfl⟩
      fin_cases k
      · exact (hk rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hvol0 : area (convexHull ℝ ({v (i + 1), v (i + 2)} : Set Pt)) = 0 := by
      have htri := area_triangle (v (i + 1)) (v (i + 2)) (v (i + 2))
      have heq : ({v (i + 1), v (i + 2), v (i + 2)} : Set Pt) = {v (i + 1), v (i + 2)} := by
        ext x; simp
      rw [heq, det2_self, abs_zero] at htri
      linarith
    have hfin2 : ({v (i + 1), v (i + 2)} : Set Pt).Finite := Set.toFinite _
    have hle := area_mono_of_isCompact hsub2 (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hfin2)
    have hmpos := mVal_pos_of_body hK (j := 4) (by norm_num)
    linarith [area_nonneg (convexHull ℝ (Set.range w))]
  exact push_vertex_to_frontier hK hwK hwmax 0 hno

private lemma exists_max_frontier_quad {K : Set Pt} (hK : Body K) :
    ∃ w : Fin 4 → Pt, (∀ i, w i ∈ frontier K) ∧ area (convexHull ℝ (Set.range w)) = mVal 4 K := by
  obtain ⟨v, hvK, hvmax⟩ := exists_max_inscribed_polygon hK 4 (by norm_num)
  by_cases hred : ∃ i : Fin 4, v i ∈ convexHull ℝ (v '' {j : Fin 4 | j ≠ i})
  · obtain ⟨i0, hi0⟩ := hred
    let rem : Fin 3 → Fin 4 := fun k => i0 + ⟨k.1 + 1, by omega⟩
    let u : Fin 3 → Pt := fun k => v (rem k)
    have hrange_eq : convexHull ℝ (Set.range u) = convexHull ℝ (Set.range v) := by
      apply Set.Subset.antisymm
      · refine convexHull_mono ?_; rintro _ ⟨k, rfl⟩; exact ⟨rem k, rfl⟩
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨j, rfl⟩
        by_cases hj : j = i0
        · subst hj
          refine convexHull_mono ?_ hi0
          rintro _ ⟨k, hk, rfl⟩
          have : ∃ m : Fin 3, rem m = k := by
            fin_cases j <;> fin_cases k <;> first | contradiction | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
          obtain ⟨m, rfl⟩ := this
          exact ⟨m, rfl⟩
        · have : ∃ m : Fin 3, rem m = j := by
            fin_cases i0 <;> fin_cases j <;> first | contradiction | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
          obtain ⟨m, rfl⟩ := this
          exact subset_convexHull ℝ _ ⟨m, rfl⟩
    have huK : ∀ k, u k ∈ K := fun k => hvK (rem k)
    have humax : area (convexHull ℝ (Set.range u)) = mVal 4 K := by rw [hrange_eq]; exact hvmax
    have hufr : ∀ k, u k ∈ frontier K := fun k => push_triangle_vertex_to_frontier hK huK humax k
    refine ⟨![u 0, u 1, u 2, u 2], fun i => by fin_cases i <;> simp [hufr], ?_⟩
    have hsr : Set.range (![u 0, u 1, u 2, u 2] : Fin 4 → Pt) = Set.range u := by
      ext x; simp only [Set.mem_range]
      constructor
      · rintro ⟨k, rfl⟩; fin_cases k
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨k, rfl⟩; fin_cases k
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rw [hsr]; exact humax
  · push Not at hred
    exact ⟨v, fun i => push_vertex_to_frontier hK hvK hvmax i (hred i), hvmax⟩

private def liftAng (base : ℝ) (p : Pt) : ℝ :=
  ptAngle p + (↑(Int.ceil ((base - ptAngle p) / (2 * Real.pi))) : ℝ) * (2 * Real.pi)

private lemma liftAng_ge (base : ℝ) (p : Pt) : base ≤ liftAng base p := by
  unfold liftAng
  have h2pi : 0 < 2 * Real.pi := by positivity
  have := (div_le_iff₀ h2pi).mp (Int.le_ceil ((base - ptAngle p) / (2 * Real.pi)))
  linarith

private lemma liftAng_lt (base : ℝ) (p : Pt) : liftAng base p < base + 2 * Real.pi := by
  unfold liftAng
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hc := Int.ceil_lt_add_one ((base - ptAngle p) / (2 * Real.pi))
  have h1 := mul_lt_mul_of_pos_right hc h2pi
  rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt h2pi)] at h1
  linarith

private lemma liftAng_polar (base : ℝ) (p : Pt) (hp : p ≠ 0) :
    ∃ r > 0, p = (r * Real.cos (liftAng base p), r * Real.sin (liftAng base p)) := by
  obtain ⟨r, hr, hpeq⟩ := pt_polar p hp
  refine ⟨r, hr, ?_⟩
  unfold liftAng
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact hpeq

private lemma octagon_bound_of_sorted_frontier {K0 : Set Pt} (hK0 : Body K0)
    (h0 : (0 : Pt) ∈ interior K0) (Y : Fin 4 → Pt)
    (hYfr : ∀ i, Y i ∈ frontier K0)
    (hYmono : Monotone (fun i : Fin 4 => ptAngle (Y i)))
    (X : Fin 4 → Pt) (hX : ∀ i, X i ∈ K0) :
    ∑ i : Fin 4, dot2 (-rot90 (Y (i + 1) - Y i)) (X i) ≤ 2 * area K0 := by
  have hYne0 : ∀ i, Y i ≠ 0 := fun i h0i => by
    have hf := hYfr i; rw [hK0.compact.isClosed.frontier_eq] at hf; exact hf.2 (h0i ▸ h0)
  let θY : Fin 4 → ℝ := fun i => ptAngle (Y i)
  let θY_next : Fin 4 → ℝ := fun i =>
    match i with
    | 0 => θY 1 | 1 => θY 2 | 2 => θY 3 | 3 => θY 0 + 2 * Real.pi
  have hθY_le : ∀ i : Fin 4, θY i ≤ θY_next i := by
    intro i; match i with
    | 0 => exact hYmono (by decide)
    | 1 => exact hYmono (by decide)
    | 2 => exact hYmono (by decide)
    | 3 =>
      change ptAngle (Y 3) ≤ ptAngle (Y 0) + 2 * Real.pi
      linarith [(ptAngle_mem (Y 0)).1, (ptAngle_mem (Y 3)).2]
  have hYnext_pol : ∀ i : Fin 4, ∃ r > 0,
      Y (i + 1) = (r * Real.cos (θY_next i), r * Real.sin (θY_next i)) := by
    intro i; match i with
    | 0 => exact pt_polar (Y 1) (hYne0 1)
    | 1 => exact pt_polar (Y 2) (hYne0 2)
    | 2 => exact pt_polar (Y 3) (hYne0 3)
    | 3 =>
      obtain ⟨r, hr, hp⟩ := pt_polar (Y 0) (hYne0 0)
      refine ⟨r, hr, ?_⟩
      change Y 0 = (r * Real.cos (ptAngle (Y 0) + 2 * Real.pi),
        r * Real.sin (ptAngle (Y 0) + 2 * Real.pi))
      rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact hp
  have hexW : ∀ i : Fin 4, ∃ (W : Pt) (ψ : ℝ), W ∈ frontier K0 ∧
      θY i ≤ ψ ∧ ψ ≤ θY_next i ∧
      (∃ r > 0, W = (r * Real.cos ψ, r * Real.sin ψ)) ∧
      dot2 (-rot90 (Y (i + 1) - Y i)) (X i) ≤ dot2 (-rot90 (Y (i + 1) - Y i)) W := by
    intro i
    let d_i := -rot90 (Y (i + 1) - Y i)
    by_cases hd : d_i = 0
    · obtain ⟨r, hr, hpeq⟩ := pt_polar (Y i) (hYne0 i)
      have hdot : dot2 d_i (X i) ≤ dot2 d_i (Y i) := by rw [hd]; simp [dot2]
      exact ⟨Y i, θY i, hYfr i, le_refl _, hθY_le i, ⟨r, hr, hpeq⟩, hdot⟩
    · obtain ⟨Z, hZfr, hZmax⟩ := mem_frontier_of_max_dot2 hK0 hd
      have hZne0 : Z ≠ 0 := fun h0z => by
        have hf := hZfr; rw [hK0.compact.isClosed.frontier_eq] at hf; exact hf.2 (h0z ▸ h0)
      let ψ := liftAng (θY i) Z
      by_cases hψ : ψ ≤ θY_next i
      · exact ⟨Z, ψ, hZfr, liftAng_ge _ _, hψ, liftAng_polar _ _ hZne0, hZmax (X i) (hX i)⟩
      · push Not at hψ
        obtain ⟨r1, hr1, hp1⟩ := pt_polar (Y i) (hYne0 i)
        obtain ⟨r2, hr2, hp2⟩ := hYnext_pol i
        obtain ⟨r3, hr3, hp3⟩ := liftAng_polar (θY i) Z hZne0
        have hccwZ : 0 ≤ det2 (Y (i + 1) - Y i) (Z - Y i) :=
          det2_nonneg_of_frontier_angles hK0.convex hK0.compact.isClosed h0
            (hYfr i) (hYfr (i + 1)) hZfr (hθY_le i) (le_of_lt hψ) (le_of_lt (liftAng_lt _ _))
            hr1 hr2 hr3 hp1 hp2 hp3
        have hle_end : dot2 d_i Z ≤ dot2 d_i (Y i) := by
          have : dot2 d_i Z - dot2 d_i (Y i) = -det2 (Y (i + 1) - Y i) (Z - Y i) := by
            simp only [d_i, dot2, rot90, det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        exact ⟨Y i, θY i, hYfr i, le_refl _, hθY_le i, ⟨r1, hr1, hp1⟩, le_trans (hZmax (X i) (hX i)) hle_end⟩
  choose W ψ hWfr hψlo hψhi hWpol hWdom using hexW
  let U : Fin 8 → Pt := fun k =>
    match k with
    | 0 => Y 0 | 1 => W 0 | 2 => Y 1 | 3 => W 1
    | 4 => Y 2 | 5 => W 2 | 6 => Y 3 | 7 => W 3
  let α8 : Fin 8 → ℝ := fun k =>
    match k with
    | 0 => θY 0 | 1 => ψ 0 | 2 => θY 1 | 3 => ψ 1
    | 4 => θY 2 | 5 => ψ 2 | 6 => θY 3 | 7 => ψ 3
  have hUfr : ∀ k : Fin 8, U k ∈ frontier K0 := fun k => by fin_cases k <;> simp [U, hYfr, hWfr]
  have hUK : ∀ k : Fin 8, U k ∈ K0 := fun k => by
    have hf := hUfr k; rw [hK0.compact.isClosed.frontier_eq] at hf; exact hf.1
  have hUpol : ∀ k : Fin 8, ∃ r > 0, U k = (r * Real.cos (α8 k), r * Real.sin (α8 k)) := fun k => by
    fin_cases k
    · exact pt_polar (Y 0) (hYne0 0)
    · exact hWpol 0
    · exact pt_polar (Y 1) (hYne0 1)
    · exact hWpol 1
    · exact pt_polar (Y 2) (hYne0 2)
    · exact hWpol 2
    · exact pt_polar (Y 3) (hYne0 3)
    · exact hWpol 3
  have hα8_step : ∀ k : Fin 7, α8 ⟨k.1, by omega⟩ ≤ α8 ⟨k.1 + 1, by omega⟩ := by
    intro k; fin_cases k
    · exact hψlo 0
    · exact hψhi 0
    · exact hψlo 1
    · exact hψhi 1
    · exact hψlo 2
    · exact hψhi 2
    · exact hψlo 3
  have hα8_mono : Monotone α8 := by
    intro a b hab
    have : ∀ n (a b : Fin 8), a.1 ≤ b.1 → b.1 - a.1 = n → α8 a ≤ α8 b := by
      intro n
      induction n with
      | zero => intro a b h1 h2; have : a = b := Fin.ext (by omega); subst this; exact le_refl _
      | succ m ih =>
        intro a b h1 h2
        let mid : Fin 8 := ⟨a.1 + 1, by omega⟩
        have hstep := hα8_step ⟨a.1, by omega⟩
        have hrest := ih mid b (by simp [mid]; omega) (by simp [mid]; omega)
        exact le_trans hstep hrest
    exact this (b.1 - a.1) a b hab rfl
  have hα8_end : α8 7 ≤ α8 0 + 2 * Real.pi := hψhi 3
  have hUccw : ∀ i j k : Fin 8, i < j → j < k → 0 ≤ det2 (U j - U i) (U k - U i) := by
    intro i j k hij hjk
    obtain ⟨ri, hri, hpi⟩ := hUpol i
    obtain ⟨rj, hrj, hpj⟩ := hUpol j
    obtain ⟨rk, hrk, hpk⟩ := hUpol k
    have h3 : α8 k ≤ α8 i + 2 * Real.pi := by
      have hk7 : α8 k ≤ α8 7 := hα8_mono (Fin.le_last k)
      have h0i : α8 0 ≤ α8 i := hα8_mono (Fin.zero_le i)
      linarith
    exact det2_nonneg_of_frontier_angles hK0.convex hK0.compact.isClosed h0
      (hUfr i) (hUfr j) (hUfr k) (hα8_mono (le_of_lt hij)) (hα8_mono (le_of_lt hjk)) h3
      hri hrj hrk hpi hpj hpk
  have hoct_area := two_area_le_of_inscribed_ccw (m := 8) hK0 (by norm_num) U hUK hUccw
  have hsum_eq : ∑ i : Fin 4, dot2 (-rot90 (Y (i + 1) - Y i)) (W i) =
      ∑ k : Fin 8, det2 (U k) (U (k + 1)) := by
    rw [sum_dot2_d_eq_det, Fin.sum_univ_four, Fin.sum_univ_eight]
    change (det2 (Y 0) (W 0) + det2 (W 0) (Y 1)) + (det2 (Y 1) (W 1) + det2 (W 1) (Y 2)) +
      (det2 (Y 2) (W 2) + det2 (W 2) (Y 3)) + (det2 (Y 3) (W 3) + det2 (W 3) (Y 0)) =
      det2 (Y 0) (W 0) + det2 (W 0) (Y 1) + det2 (Y 1) (W 1) + det2 (W 1) (Y 2) +
      det2 (Y 2) (W 2) + det2 (W 2) (Y 3) + det2 (Y 3) (W 3) + det2 (W 3) (Y 0)
    ring
  have hsum_le : ∑ i : Fin 4, dot2 (-rot90 (Y (i + 1) - Y i)) (X i) ≤
      ∑ i : Fin 4, dot2 (-rot90 (Y (i + 1) - Y i)) (W i) :=
    Finset.sum_le_sum fun i _ => hWdom i
  linarith

/-- Proposition 4.1 (`qVal K * mVal 4 K ≤ area K ^ 2`) directly for any convex body `K`
admitting a `MovingFrame K`. -/
theorem prop_4_1_of_body {K : Set Pt} (hK : Body K) (F : MovingFrame K) :
    qVal K * mVal 4 K ≤ area K ^ 2 := by
  obtain ⟨o, ho⟩ := hK.nonempty_int
  let hhomeo : Pt ≃ₜ Pt := Homeomorph.addLeft (-o)
  let K0 : Set Pt := (fun x : Pt => (-o) + x) '' K
  have hK0_homeo : K0 = hhomeo '' K := rfl
  have hdet1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by simp
  have haff : K0 = affMap 1 (-o) '' K := by
    ext x; simp only [K0, Set.mem_image, affMap, matMulPt, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      one_mul, zero_mul, add_zero, zero_add, Prod.mk.eta]
  have hK0_body : Body K0 := by rw [haff]; exact hK.image_affMap hdet1 (-o)
  have h0_int : (0 : Pt) ∈ interior K0 := by
    rw [hK0_homeo, ← hhomeo.image_interior K]
    exact ⟨o, ho, by simp [hhomeo]⟩
  have hK0_area : area K0 = area K := area_translate (-o) K
  have hK0_q : qVal K0 = qVal K := qVal_translate (-o) K
  have hK0_m4 : mVal 4 K0 = mVal 4 K := by
    rw [haff, mVal_affMap 4 hdet1 (-o) K]; simp
  let F0 : MovingFrame K0 := {
    p := fun s => (-o) + F.p s
    c := fun s => (-o) + F.c s
    P := F.P
    cont_p := continuous_const.add F.cont_p
    cont_c := continuous_const.add F.cont_c
    cont_P := F.cont_P
    mem_K := fun s => ⟨F.p s, F.mem_K s, rfl⟩
    mem_frontier := fun s => by
      rw [hK0_homeo, ← hhomeo.image_frontier K]
      exact ⟨F.p s, F.mem_frontier s, rfl⟩
    periodic_p := fun s => by simp [F.periodic_p s]
    periodic_c := fun s => by simp [F.periodic_c s]
    shift_P := F.shift_P
    det_P := fun s => by rw [hK0_q]; exact F.det_P s
    eq_frame := fun s i => by simp [F.eq_frame s i, add_assoc]
    ccw := fun s₀ s₁ s₂ h01 h12 h20 => by
      have h1 : (-o + F.p s₁) - (-o + F.p s₀) = F.p s₁ - F.p s₀ := by abel
      have h2 : (-o + F.p s₂) - (-o + F.p s₀) = F.p s₂ - F.p s₀ := by abel
      rw [h1, h2]; exact F.ccw s₀ s₁ s₂ h01 h12 h20
  }
  rw [← hK0_q, ← hK0_m4, ← hK0_area]
  obtain ⟨w, hwfr, hwmax⟩ := exists_max_frontier_quad hK0_body
  let fAng : Fin 4 → ℝ := fun i => ptAngle (w i)
  let σ := Tuple.sort fAng
  let Y : Fin 4 → Pt := fun i => w (σ i)
  have hYfr : ∀ i, Y i ∈ frontier K0 := fun i => hwfr (σ i)
  have hYne0 : ∀ i, Y i ≠ 0 := fun i h0i => by
    have hf := hYfr i; rw [hK0_body.compact.isClosed.frontier_eq] at hf; exact hf.2 (h0i ▸ h0_int)
  have hYmono : Monotone (fun i : Fin 4 => ptAngle (Y i)) := fun _ _ hab =>
    Tuple.monotone_sort fAng hab
  have hYrange : Set.range Y = Set.range w := by
    ext x; simp only [Set.mem_range, Y]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
  have hYccw : ∀ i j k : Fin 4, i < j → j < k → 0 ≤ det2 (Y j - Y i) (Y k - Y i) := by
    intro i j k hij hjk
    obtain ⟨ri, hri, hpi⟩ := pt_polar (Y i) (hYne0 i)
    obtain ⟨rj, hrj, hpj⟩ := pt_polar (Y j) (hYne0 j)
    obtain ⟨rk, hrk, hpk⟩ := pt_polar (Y k) (hYne0 k)
    have h3 : ptAngle (Y k) ≤ ptAngle (Y i) + 2 * Real.pi := by
      linarith [(ptAngle_mem (Y i)).1, (ptAngle_mem (Y k)).2]
    exact det2_nonneg_of_frontier_angles hK0_body.convex hK0_body.compact.isClosed h0_int
      (hYfr i) (hYfr j) (hYfr k) (hYmono (le_of_lt hij)) (hYmono (le_of_lt hjk)) h3
      hri hrj hrk hpi hpj hpk
  have hYarea : ∑ i : Fin 4, det2 (Y i) (Y (i + 1)) = 2 * mVal 4 K0 := by
    have hp := area_ccw_polygon (m := 4) (by norm_num) Y hYccw
    rw [hYrange, hwmax] at hp
    exact hp.symm
  exact quad_bound_core F0 Y (mVal 4 K0) hYarea fun X hX =>
    octagon_bound_of_sorted_frontier hK0_body h0_int Y hYfr hYmono X hX

/-- Bridge from the `Pt`-level Kuperberg inequality `∀ K, Body K → qVal K ≤ kappa * area K`
to the exact `EuclideanSpace ℝ (Fin 2)` `ENNReal`-volume statement of `KuperbergArea`. -/
theorem kuperberg_of_pt_bound
    (hmain : ∀ K : Set Pt, Body K → qVal K ≤ kappa * area K) :
    ∀ K : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ K → IsCompact K → (interior K).Nonempty →
      ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
        K ⊆ convexHull ℝ (Set.range q) ∧
        MeasureTheory.volume (convexHull ℝ (Set.range q)) ≤
          ENNReal.ofReal (3 / Real.sqrt 5) * MeasureTheory.volume K := by
  intro K hconv hcomp hint
  let KPt : Set Pt := toPt '' K
  have hKPt : Body KPt :=
    ⟨convex_image_toPt hconv, isCompact_image_toPt hcomp, interior_image_toPt K ▸ hint.image toPt⟩
  obtain ⟨qPt, hsubPt, hareaPt⟩ := exists_optimal_quad_enclosure hKPt
  have hbound : area (convexHull ℝ (Set.range qPt)) ≤ kappa * area KPt := by
    rw [hareaPt]; exact hmain KPt hKPt
  let q : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i => toPt.symm (qPt i)
  refine ⟨q, ?_, ?_⟩
  · intro x hx
    have hxPt : toPt x ∈ convexHull ℝ (Set.range qPt) := hsubPt ⟨x, hx, rfl⟩
    have hpre : toPt.symm (toPt x) ∈ toPt.symm '' convexHull ℝ (Set.range qPt) := ⟨toPt x, hxPt, rfl⟩
    rw [ContinuousLinearEquiv.symm_apply_apply, ← convexHull_image_toPt_symm] at hpre
    have hrange : toPt.symm '' Set.range qPt = Set.range q := by
      ext y; simp only [Set.mem_image, Set.mem_range, q]
      exact ⟨fun ⟨_, ⟨i, rfl⟩, hy⟩ => ⟨i, hy⟩, fun ⟨i, hi⟩ => ⟨qPt i, ⟨i, rfl⟩, hi⟩⟩
    rwa [hrange] at hpre
  · have hrange : toPt '' Set.range q = Set.range qPt := by
      ext y; simp only [Set.mem_image, Set.mem_range, q]
      exact ⟨fun ⟨_, ⟨i, rfl⟩, hy⟩ => ⟨i, by simpa using hy⟩,
        fun ⟨i, hi⟩ => ⟨toPt.symm (qPt i), ⟨i, rfl⟩, by simpa using hi⟩⟩
    have hvolQ : MeasureTheory.volume (convexHull ℝ (Set.range q)) =
        MeasureTheory.volume (convexHull ℝ (Set.range qPt)) := by
      rw [← volume_image_toPt, ← convexHull_image_toPt, hrange]
    have hvolK : MeasureTheory.volume K = MeasureTheory.volume KPt :=
      (volume_image_toPt K).symm
    have hQ_ne_top : MeasureTheory.volume (convexHull ℝ (Set.range qPt)) ≠ ⊤ :=
      volume_ne_top_of_isCompact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range qPt))
    have hK_ne_top : MeasureTheory.volume KPt ≠ ⊤ :=
      volume_ne_top_of_body hKPt
    rw [hvolQ, hvolK]
    rw [← ENNReal.ofReal_toReal hQ_ne_top, ← ENNReal.ofReal_toReal hK_ne_top]
    change ENNReal.ofReal (area (convexHull ℝ (Set.range qPt))) ≤
      ENNReal.ofReal kappa * ENNReal.ofReal (area KPt)
    rw [← ENNReal.ofReal_mul (le_of_lt kappa_pos)]
    exact ENNReal.ofReal_le_ofReal hbound

end

end KuperbergArea
