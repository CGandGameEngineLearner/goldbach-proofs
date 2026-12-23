import Conjectures.ArxivProblems.KuperbergArea.Defs
import Conjectures.ArxivProblems.KuperbergArea.AreaPolygon
import Conjectures.ArxivProblems.KuperbergArea.ExistenceMaximizer
import Conjectures.ArxivProblems.KuperbergArea.EarsAlgebra
import Conjectures.ArxivProblems.KuperbergArea.CapGeometryBase
import Conjectures.ArxivProblems.KuperbergArea.CapGeometry
import Conjectures.ArxivProblems.KuperbergArea.NineQuadratics
import Conjectures.ArxivProblems.KuperbergArea.CapElimination

open scoped BigOperators Pointwise

namespace KuperbergArea

noncomputable section

/-!
# Section 5 Bridge: Global Contradiction from `m5 / q > 279 / 400`

Wires the Section 5 modules (`EarsAlgebra`, `CapGeometryBase`, `CapGeometry`,
`NineQuadratics`, `CapElimination`) together with `AreaPolygon` and
`ExistenceMaximizer` into `sec5_strict_contradiction`.
-/

/-! ### 1. Polar-Angle CCW Reordering of a Convexly Independent Pentagon -/

private def s5PtAngle (p : Pt) : ℝ := Complex.arg ⟨p.1, p.2⟩

private lemma s5PtAngle_mem (p : Pt) : -Real.pi < s5PtAngle p ∧ s5PtAngle p ≤ Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

private lemma s5Pt_polar (p : Pt) (hp : p ≠ 0) :
    ∃ r > 0, p = (r * Real.cos (s5PtAngle p), r * Real.sin (s5PtAngle p)) := by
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

private lemma s5Det2_polar (r₁ r₂ θ₁ θ₂ : ℝ) :
    det2 (r₁ * Real.cos θ₁, r₁ * Real.sin θ₁) (r₂ * Real.cos θ₂, r₂ * Real.sin θ₂) =
      r₁ * r₂ * Real.sin (θ₂ - θ₁) := by
  unfold det2
  rw [Real.sin_sub]
  ring

private lemma s5Unit_sin_combo (θ₁ θ₂ θ₃ : ℝ) :
    (Real.sin (θ₃ - θ₂) * Real.cos θ₁ + Real.sin (θ₂ - θ₁) * Real.cos θ₃,
     Real.sin (θ₃ - θ₂) * Real.sin θ₁ + Real.sin (θ₂ - θ₁) * Real.sin θ₃) =
    (Real.sin (θ₃ - θ₁) * Real.cos θ₂, Real.sin (θ₃ - θ₁) * Real.sin θ₂) := by
  ext <;> simp only [Real.sin_sub] <;> ring

private lemma s5Mem_interior_of_convex_combo_zero {K : Set Pt} (hconv : Convex ℝ K)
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
    hconv hp₃ hu_mem (div_nonneg ht (le_of_lt htc_pos))
      (div_nonneg (le_of_lt hc) (le_of_lt htc_pos)) (by field_simp [htc])
  exact hconv hp₁ h2 hs (le_of_lt htc_pos) (by simp only [c]; ring)

private lemma s5Det2_nonneg_of_frontier_angles {K : Set Pt} (hconv : Convex ℝ K)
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
    rw [hd, hp₁, hp₂, hp₃, s5Det2_polar, s5Det2_polar, s5Det2_polar]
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
      s₁ * s₂ * Real.sin (a₂ - a₁) + s₂ * s₃ * Real.sin (a₃ - a₂) <
        s₃ * s₁ * Real.sin (a₃ - a₁) →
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
    have hu_nn : 0 ≤ u :=
      div_nonneg (mul_nonneg (le_of_lt hs₂) hsin23) (le_of_lt (mul_pos hs₁ hsin_pos))
    have hv_nn : 0 ≤ v :=
      div_nonneg (mul_nonneg (le_of_lt hs₂) hsin12) (le_of_lt (mul_pos hs₃ hsin_pos))
    have huv_lt : u + v < 1 := by
      have hden : 0 < s₁ * s₃ * Real.sin (a₃ - a₁) := mul_pos (mul_pos hs₁ hs₃) hsin_pos
      have hsum : u + v = (s₂ * s₃ * Real.sin (a₃ - a₂) + s₁ * s₂ * Real.sin (a₂ - a₁)) /
          (s₁ * s₃ * Real.sin (a₃ - a₁)) := by
        simp only [u, v]
        field_simp [ne_of_gt hs₁, ne_of_gt hs₃, ne_of_gt hsin_pos]
      rw [hsum, div_lt_one hden]
      linarith
    have hq2_eq : q₂ = u • q₁ + v • q₃ := by
      have hsc := s5Unit_sin_combo a₁ a₂ a₃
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
      exact s5Mem_interior_of_convex_combo_zero hconv h0
        (hmem q₁ hq₁) (hmem q₃ hq₃) hu_nn hv_nn huv_lt
    exact hnotint q₂ hq₂ hint
  by_contra hneg
  push Not at hneg
  rw [hexp] at hneg
  set α := θ₂ - θ₁
  set β := θ₃ - θ₂
  set γ := θ₁ + 2 * Real.pi - θ₃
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
        exact hno_neg p₃ p₁ p₂ r₃ r₁ r₂ θ₃ (θ₁ + 2 * Real.pi) (θ₂ + 2 * Real.pi)
          h₃ h₁ h₂ hr₃ hr₁ hr₂ hp₃ hp1' hp2' hθ₃₁ (by linarith)
          (by simp only [β] at h3; linarith) hlt
      · push Not at h1 h2 h3
        have sα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα h2
        have sβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ h3
        have sγ : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi hγ h1
        have t1 : 0 ≤ r₁ * r₂ * Real.sin α :=
          mul_nonneg (mul_nonneg (le_of_lt hr₁) (le_of_lt hr₂)) sα
        have t2 : 0 ≤ r₂ * r₃ * Real.sin β :=
          mul_nonneg (mul_nonneg (le_of_lt hr₂) (le_of_lt hr₃)) sβ
        have t3 : 0 ≤ r₃ * r₁ * Real.sin γ :=
          mul_nonneg (mul_nonneg (le_of_lt hr₃) (le_of_lt hr₁)) sγ
        linarith

private lemma s5No_three_collinear {v : Fin 5 → Pt}
    (hind : ∀ i : Fin 5, v i ∉ convexHull ℝ (v '' {j : Fin 5 | j ≠ i})) :
    ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → det2 (v j - v i) (v k - v i) ≠ 0 := by
  have hinj : Function.Injective v := by
    intro a b hab
    by_contra hne
    exact hind a (hab ▸ subset_convexHull ℝ _ ⟨b, Ne.symm hne, rfl⟩)
  intro i j k hij hjk hik hdet
  have hu_ne : v j - v i ≠ 0 := sub_ne_zero.mpr fun h => hij (hinj h).symm
  have hrot : det2 (rot90 (v j - v i)) (v j - v i) ≠ 0 := by
    rw [det2_rot90_left]
    unfold dot2
    intro h0
    have h1 : (v j - v i).1 = 0 := by nlinarith [sq_nonneg (v j - v i).1, sq_nonneg (v j - v i).2]
    have h2 : (v j - v i).2 = 0 := by nlinarith [sq_nonneg (v j - v i).1, sq_nonneg (v j - v i).2]
    exact hu_ne (Prod.ext h1 h2)
  have hpar := cg_parallel_of_det2_zero hrot hdet
  set t : ℝ := det2 (rot90 (v j - v i)) (v k - v i) / det2 (rot90 (v j - v i)) (v j - v i)
  have hpar1 : (v k).1 - (v i).1 = t * ((v j).1 - (v i).1) := by
    have := congrArg Prod.fst hpar; simpa using this
  have hpar2 : (v k).2 - (v i).2 = t * ((v j).2 - (v i).2) := by
    have := congrArg Prod.snd hpar; simpa using this
  rcases lt_or_ge t 0 with ht_neg | ht_nn
  · have hden : 0 < 1 - t := by linarith
    have hvi : v i = (1 / (1 - t)) • v k + (-t / (1 - t)) • v j := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [ne_of_gt hden]; linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [ne_of_gt hden]; linarith
    have hvk_m : v k ∈ convexHull ℝ (v '' {m : Fin 5 | m ≠ i}) :=
      subset_convexHull ℝ _ ⟨k, hik.symm, rfl⟩
    have hvj_m : v j ∈ convexHull ℝ (v '' {m : Fin 5 | m ≠ i}) :=
      subset_convexHull ℝ _ ⟨j, hij.symm, rfl⟩
    exact hind i (hvi ▸ convex_convexHull ℝ _ hvk_m hvj_m
      (div_nonneg zero_le_one (le_of_lt hden))
      (div_nonneg (by linarith) (le_of_lt hden))
      (by field_simp [ne_of_gt hden]; ring))
  · rcases le_or_gt t 1 with ht_le1 | ht_gt1
    · have hvk : v k = (1 - t) • v i + t • v j := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith
      have hvi_m : v i ∈ convexHull ℝ (v '' {m : Fin 5 | m ≠ k}) :=
        subset_convexHull ℝ _ ⟨i, hik, rfl⟩
      have hvj_m : v j ∈ convexHull ℝ (v '' {m : Fin 5 | m ≠ k}) :=
        subset_convexHull ℝ _ ⟨j, hjk, rfl⟩
      exact hind k (hvk ▸ convex_convexHull ℝ _ hvi_m hvj_m
        (by linarith) ht_nn (by ring))
    · have ht_pos : 0 < t := by linarith
      have hvj : v j = ((t - 1) / t) • v i + (1 / t) • v k := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [ne_of_gt ht_pos]; linarith
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [ne_of_gt ht_pos]; linarith
      have hvi_m : v i ∈ convexHull ℝ (v '' {m : Fin 5 | m ≠ j}) :=
        subset_convexHull ℝ _ ⟨i, hij, rfl⟩
      have hvk_m : v k ∈ convexHull ℝ (v '' {m : Fin 5 | m ≠ j}) :=
        subset_convexHull ℝ _ ⟨k, hjk.symm, rfl⟩
      exact hind j (hvj ▸ convex_convexHull ℝ _ hvi_m hvk_m
        (div_nonneg (by linarith) (le_of_lt ht_pos))
        (div_nonneg zero_le_one (le_of_lt ht_pos))
        (by field_simp [ne_of_gt ht_pos]; ring))

private lemma s5Vertices_in_frontier_hull {v : Fin 5 → Pt}
    (hind : ∀ i : Fin 5, v i ∉ convexHull ℝ (v '' {j : Fin 5 | j ≠ i})) (i : Fin 5) :
    v i ∈ frontier (convexHull ℝ (Set.range v)) := by
  have hcl : IsClosed (convexHull ℝ (Set.range v)) :=
    ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isClosed
  rw [hcl.frontier_eq]
  refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, fun hint => ?_⟩
  have hne_idx : i + 1 ≠ i := by fin_cases i <;> decide
  have hne_pt : v i ≠ v (i + 1) := fun h =>
    hind i (h ▸ subset_convexHull ℝ _ ⟨i + 1, hne_idx, rfl⟩)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  let dir : Pt := v i - v (i + 1)
  have hdir : dir ≠ 0 := sub_ne_zero.mpr hne_pt
  have hdn : 0 < ‖dir‖ := norm_pos_iff.mpr hdir
  let t : ℝ := ε / (2 * ‖dir‖)
  have ht : 0 < t := div_pos hε (by linarith)
  let p' : Pt := v i + t • dir
  have hp'_mem : p' ∈ convexHull ℝ (Set.range v) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [p', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, t]
    field_simp [ne_of_gt hdn]
    linarith
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := (mem_convexHull_range_iff v p').mp hp'_mem
  have hwi_le : w i ≤ 1 := by
    have h1 : w i ≤ ∑ j : Fin 5, w j :=
      Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i)
    linarith
  have hden_pos : 0 < 1 - w i + t := by linarith
  have hden_ne : 1 - w i + t ≠ 0 := ne_of_gt hden_pos
  let S : Finset (Fin 5) := Finset.univ.erase i
  have hi1_mem : i + 1 ∈ S := Finset.mem_erase.mpr ⟨hne_idx, Finset.mem_univ _⟩
  let w' : Fin 5 → ℝ := fun j => (if j = i + 1 then w j + t else w j) / (1 - w i + t)
  have hw'_nn : ∀ j ∈ S, 0 ≤ w' j := by
    intro j _
    dsimp only [w']
    split_ifs
    · exact div_nonneg (by linarith [hw_nn j]) (le_of_lt hden_pos)
    · exact div_nonneg (hw_nn j) (le_of_lt hden_pos)
  have hw'_sum : ∑ j ∈ S, w' j = 1 := by
    have h1 : ∑ j ∈ S, (if j = i + 1 then w j + t else w j) =
        (∑ j ∈ S, w j) + t := by
      have hite : ∀ j : Fin 5,
          (if j = i + 1 then w j + t else w j) = w j + (if j = i + 1 then t else 0) := by
        intro j; split_ifs <;> ring
      simp_rw [hite]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hi1_mem, ite_true]
    have h2 : w i + ∑ j ∈ S, w j = 1 := by
      rw [← hw_sum]
      exact Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    dsimp only [w']
    rw [← Finset.sum_div, h1]
    have h3 : (∑ j ∈ S, w j) + t = 1 - w i + t := by linarith
    rw [h3, div_self hden_ne]
  have hw'_vec : ∑ j ∈ S, w' j • v j = v i := by
    have hsplit : w i • v i + ∑ j ∈ S, w j • v j = p' := by
      rw [← hw_eq]
      exact Finset.add_sum_erase Finset.univ (fun j => w j • v j) (Finset.mem_univ i)
    have h1 : ∑ j ∈ S, (if j = i + 1 then w j + t else w j) • v j =
        (∑ j ∈ S, w j • v j) + t • v (i + 1) := by
      have hite : ∀ j : Fin 5,
          (if j = i + 1 then w j + t else w j) • v j =
            w j • v j + (if j = i + 1 then t • v j else 0) := by
        intro j; split_ifs with h
        · rw [add_smul]
        · simp
      simp_rw [hite]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hi1_mem, ite_true]
    have h2 : ∑ j ∈ S, w' j • v j =
        (1 - w i + t)⁻¹ • ((∑ j ∈ S, w j • v j) + t • v (i + 1)) := by
      rw [← h1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w']
      rw [div_eq_inv_mul, mul_smul]
    rw [h2]
    have h3 : (∑ j ∈ S, w j • v j) + t • v (i + 1) = (1 - w i + t) • v i := by
      ext
      · have hs := congrArg Prod.fst hsplit
        simp only [p', dir, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at hs ⊢
        linarith
      · have hs := congrArg Prod.snd hsplit
        simp only [p', dir, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at hs ⊢
        linarith
    rw [h3, smul_smul, inv_mul_cancel₀ hden_ne, one_smul]
  have hmem : v i ∈ convexHull ℝ (v '' {j : Fin 5 | j ≠ i}) := by
    rw [← hw'_vec]
    exact (convex_convexHull ℝ _).sum_mem hw'_nn hw'_sum fun j hj =>
      subset_convexHull ℝ _ ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩
  exact hind i hmem

private lemma exists_convexPentagon_reordering {v : Fin 5 → Pt}
    (hind : ∀ i : Fin 5, v i ∉ convexHull ℝ (v '' {j : Fin 5 | j ≠ i})) :
    ∃ V : Fin 5 → Pt, Set.range V = Set.range v ∧ ConvexPentagon V := by
  have hncol := s5No_three_collinear hind
  let P : Set Pt := convexHull ℝ (Set.range v)
  have hP_comp : IsCompact P := (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hP_int : (interior P).Nonempty := by
    have hdet012 : det2 (v 1 - v 0) (v 2 - v 0) ≠ 0 :=
      hncol 0 1 2 (by decide) (by decide) (by decide)
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(v 1 - v 0).1, (v 2 - v 0).1; (v 1 - v 0).2, (v 2 - v 0).2]
    have hMdet : M.det ≠ 0 := by
      simp only [M, Matrix.det_fin_two_of]
      intro h0; exact hdet012 (by unfold det2; linarith)
    have htri_in : affMap M (v 0) '' stdSimplex2 ⊆ P := by
      rw [← convexHull_stdSimplex2, affMap_image_convexHull]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl | rfl
      · convert subset_convexHull ℝ (Set.range v) ⟨0, rfl⟩ using 1
        ext <;> simp [affMap, matMulPt, M]
      · convert subset_convexHull ℝ (Set.range v) ⟨1, rfl⟩ using 1
        ext <;> simp [affMap, matMulPt, M]
      · convert subset_convexHull ℝ (Set.range v) ⟨2, rfl⟩ using 1
        ext <;> simp [affMap, matMulPt, M]
    exact (body_stdSimplex2.image_affMap hMdet (v 0)).nonempty_int.mono (interior_mono htri_in)
  obtain ⟨o, ho⟩ := hP_int
  let hhomeo : Pt ≃ₜ Pt := Homeomorph.addLeft (-o)
  let P0 : Set Pt := hhomeo '' P
  have hP0_conv : Convex ℝ P0 := by
    have haff : P0 = affMap 1 (-o) '' P := by
      ext x
      simp only [P0, hhomeo, Set.mem_image, affMap, matMulPt_one]
      rfl
    rw [haff]
    exact convex_image_affMap 1 (-o) (convex_convexHull ℝ _)
  have hP0_closed : IsClosed P0 := (hP_comp.image hhomeo.continuous).isClosed
  have h0_int : (0 : Pt) ∈ interior P0 := by
    rw [← hhomeo.image_interior P]
    exact ⟨o, ho, by simp [hhomeo]⟩
  let w : Fin 5 → Pt := fun i => v i - o
  have hw_fr : ∀ i : Fin 5, w i ∈ frontier P0 := fun i => by
    rw [← hhomeo.image_frontier P]
    refine ⟨v i, s5Vertices_in_frontier_hull hind i, ?_⟩
    change -o + v i = v i - o
    abel
  have hw_ne0 : ∀ i : Fin 5, w i ≠ 0 := fun i h0i => by
    have hf := hw_fr i
    rw [hP0_closed.frontier_eq] at hf
    exact hf.2 (h0i ▸ h0_int)
  let σ : Equiv.Perm (Fin 5) := Tuple.sort (fun i : Fin 5 => s5PtAngle (w i))
  let V : Fin 5 → Pt := fun i => v (σ i)
  let W : Fin 5 → Pt := fun i => w (σ i)
  have hVrange : Set.range V = Set.range v := by
    ext x; simp only [Set.mem_range, V]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
  have hW_mono : Monotone (fun i : Fin 5 => s5PtAngle (W i)) := fun _ _ hab =>
    Tuple.monotone_sort (fun i : Fin 5 => s5PtAngle (w i)) hab
  have hccw : ∀ a b c : Fin 5, a < b → b < c → 0 < det2 (V b - V a) (V c - V a) := by
    intro a b c hab hbc
    obtain ⟨ra, hra, hpa⟩ := s5Pt_polar (W a) (hw_ne0 (σ a))
    obtain ⟨rb, hrb, hpb⟩ := s5Pt_polar (W b) (hw_ne0 (σ b))
    obtain ⟨rc, hrc, hpc⟩ := s5Pt_polar (W c) (hw_ne0 (σ c))
    have h3 : s5PtAngle (W c) ≤ s5PtAngle (W a) + 2 * Real.pi := by
      linarith [(s5PtAngle_mem (W a)).1, (s5PtAngle_mem (W c)).2]
    have hnn : 0 ≤ det2 (W b - W a) (W c - W a) :=
      s5Det2_nonneg_of_frontier_angles hP0_conv hP0_closed h0_int
        (hw_fr (σ a)) (hw_fr (σ b)) (hw_fr (σ c))
        (hW_mono (le_of_lt hab)) (hW_mono (le_of_lt hbc)) h3
        hra hrb hrc hpa hpb hpc
    have hsub1 : W b - W a = V b - V a := by simp only [W, w, V]; abel
    have hsub2 : W c - W a = V c - V a := by simp only [W, w, V]; abel
    rw [hsub1, hsub2] at hnn
    have hne : det2 (V b - V a) (V c - V a) ≠ 0 :=
      hncol (σ a) (σ b) (σ c)
        (fun h => ne_of_lt hab (σ.injective h))
        (fun h => ne_of_lt hbc (σ.injective h))
        (fun h => ne_of_lt (lt_trans hab hbc) (σ.injective h))
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hcyc1 : ∀ A B C : Pt, det2 (B - A) (C - B) = det2 (B - A) (C - A) := by
    intro A B C; unfold det2; simp; ring
  have hcyc2 : ∀ A B C : Pt, det2 (A - C) (B - A) = det2 (B - A) (C - A) := by
    intro A B C; unfold det2; simp; ring
  have hcyc3 : ∀ A B C : Pt, det2 (C - B) (A - C) = det2 (B - A) (C - A) := by
    intro A B C; unfold det2; simp; ring
  refine ⟨V, hVrange, ?_, ?_⟩
  · intro i
    unfold earD edgeVec
    fin_cases i
    · change 0 < det2 (V 0 - V 4) (V 1 - V 0)
      rw [hcyc2]; exact hccw 0 1 4 (by decide) (by decide)
    · change 0 < det2 (V 1 - V 0) (V 2 - V 1)
      rw [hcyc1]; exact hccw 0 1 2 (by decide) (by decide)
    · change 0 < det2 (V 2 - V 1) (V 3 - V 2)
      rw [hcyc1]; exact hccw 1 2 3 (by decide) (by decide)
    · change 0 < det2 (V 3 - V 2) (V 4 - V 3)
      rw [hcyc1]; exact hccw 2 3 4 (by decide) (by decide)
    · change 0 < det2 (V 4 - V 3) (V 0 - V 4)
      rw [hcyc3]; exact hccw 0 3 4 (by decide) (by decide)
  · intro i
    rw [diagVec_eq_sub]
    unfold edgeVec
    fin_cases i
    · change 0 < det2 (V 1 - V 4) (V 2 - V 1)
      rw [hcyc2]; exact hccw 1 2 4 (by decide) (by decide)
    · change 0 < det2 (V 2 - V 0) (V 3 - V 2)
      rw [hcyc1]; exact hccw 0 2 3 (by decide) (by decide)
    · change 0 < det2 (V 3 - V 1) (V 4 - V 3)
      rw [hcyc1]; exact hccw 1 3 4 (by decide) (by decide)
    · change 0 < det2 (V 4 - V 2) (V 0 - V 4)
      rw [hcyc3]; exact hccw 0 2 4 (by decide) (by decide)
    · change 0 < det2 (V 0 - V 3) (V 1 - V 0)
      rw [hcyc2]; exact hccw 0 1 3 (by decide) (by decide)

/-! ### 2. Quad-Subpolygon Area for Convex Pentagon -/

private lemma inscribed_quad_drop_ear_area {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) :
    let Q : Fin 4 → Pt := ![V (i + 1), V (i + 2), V (i + 3), V (i - 1)]
    2 * area (convexHull ℝ (Set.range Q)) = pentagonDoubleArea V - earD V i := by
  intro Q
  have hQ012 : det2 (V (i + 2) - V (i + 1)) (V (i + 3) - V (i + 1)) = earD V (i + 2) := by
    rw [show V (i + 3) - V (i + 1) = (V (i + 2) - V (i + 1)) + (V (i + 3) - V (i + 2)) by abel,
      det2_add_right, det2_self, zero_add]
    unfold earD edgeVec
    rw [cg_fin5_add2_sub1, cg_fin5_add1_add1, cg_fin5_add2_add1]
  have hQ013 : det2 (V (i + 2) - V (i + 1)) (V (i - 1) - V (i + 1)) = Rminus V i := by
    rw [show V (i - 1) - V (i + 1) = -diagVec V i by rw [diagVec_eq_sub]; abel,
      cg_det2_neg_right, det2_antisymm, neg_neg,
      show V (i + 2) - V (i + 1) = edgeVec V (i + 1) by unfold edgeVec; rw [cg_fin5_add1_add1],
      det2_diagVec_edgeVec_succ_eq_Rminus]
  have hQ023 : det2 (V (i + 3) - V (i + 1)) (V (i - 1) - V (i + 1)) = Rplus V i := by
    have hid : det2 (V (i + 3) - V (i + 1)) (V (i - 1) - V (i + 1)) =
        det2 (V (i - 1) - V (i + 3)) (V (i + 1) - V (i - 1)) := by
      unfold det2; simp; ring
    rw [hid, ← diagVec_eq_sub,
      show V (i - 1) - V (i + 3) = edgeVec V (i + 3) by unfold edgeVec; rw [cg_fin5_add3_add1],
      det2_edgeVec_add3_diagVec_eq_Rplus]
  have hQ123 : det2 (V (i + 3) - V (i + 2)) (V (i - 1) - V (i + 2)) = earD V (i + 3) := by
    rw [show V (i - 1) - V (i + 2) = (V (i + 3) - V (i + 2)) + (V (i - 1) - V (i + 3)) by abel,
      det2_add_right, det2_self, zero_add]
    unfold earD edgeVec
    rw [cg_fin5_add3_sub1, cg_fin5_add2_add1, cg_fin5_add3_add1]
  have hQccw : ∀ a b c : Fin 4, a < b → b < c → 0 ≤ det2 (Q b - Q a) (Q c - Q a) := by
    intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | (exfalso; revert hab hbc; decide)
      | (change 0 ≤ det2 (V (i + 2) - V (i + 1)) (V (i + 3) - V (i + 1))
         rw [hQ012]; exact le_of_lt (hP.hD (i + 2)))
      | (change 0 ≤ det2 (V (i + 2) - V (i + 1)) (V (i - 1) - V (i + 1))
         rw [hQ013]; exact le_of_lt (hP.Rminus_pos i))
      | (change 0 ≤ det2 (V (i + 3) - V (i + 1)) (V (i - 1) - V (i + 1))
         rw [hQ023]; exact le_of_lt (hP.Rplus_pos i))
      | (change 0 ≤ det2 (V (i + 3) - V (i + 2)) (V (i - 1) - V (i + 2))
         rw [hQ123]; exact le_of_lt (hP.hD (i + 3)))
  rw [area_ccw_polygon (m := 4) (by norm_num) Q hQccw]
  rw [Fin.sum_univ_four, pentagonDoubleArea_expand V i]
  simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show (0 : Fin 4) + 1 = 1 by decide, show (1 : Fin 4) + 1 = 2 by decide,
    show (2 : Fin 4) + 1 = 3 by decide, show (3 : Fin 4) + 1 = 0 by decide]
  unfold earD edgeVec
  rw [cg_fin5_sub1_add1]
  unfold det2; simp; ring

/-! ### 3. Algebraic Bridges: `PentagonEars`, `NineQuadratics`, `CapGeometry`, `EdgeCapData` -/

private lemma earW_symm (d_i x y : ℝ) : earW d_i x y = earW d_i y x := by
  unfold earW; ring

private lemma pentagonEars_w_eq_earW (E : PentagonEars) (i : Fin 5) :
    E.w i = earW (1 + E.α i) (1 + E.α (i - 2)) (1 + E.α (i + 2)) := rfl

private lemma fin5_sum_shift_five (f : Fin 5 → ℝ) (j : Fin 5) :
    f (j - 1) + f j + f (j + 1) + f (j + 2) + f (j - 2) = ∑ k : Fin 5, f k := by
  fin_cases j
  · change f 4 + f 0 + f 1 + f 2 + f 3 = ∑ k : Fin 5, f k; rw [Fin.sum_univ_five]; ring
  · change f 0 + f 1 + f 2 + f 3 + f 4 = ∑ k : Fin 5, f k; rw [Fin.sum_univ_five]
  · change f 1 + f 2 + f 3 + f 4 + f 0 = ∑ k : Fin 5, f k; rw [Fin.sum_univ_five]; ring
  · change f 2 + f 3 + f 4 + f 0 + f 1 = ∑ k : Fin 5, f k; rw [Fin.sum_univ_five]; ring
  · change f 3 + f 4 + f 0 + f 1 + f 2 = ∑ k : Fin 5, f k; rw [Fin.sum_univ_five]; ring

private lemma fin5_adj_prod_shift (f : Fin 5 → ℝ) (j : Fin 5) :
    f (j - 1) * f j + f j * f (j + 1) + f (j + 1) * f (j + 2) +
      f (j + 2) * f (j - 2) + f (j - 2) * f (j - 1) =
    ∑ k : Fin 5, f k * f (k + 1) := by
  fin_cases j
  · change f 4 * f 0 + f 0 * f 1 + f 1 * f 2 + f 2 * f 3 + f 3 * f 4 =
      ∑ k : Fin 5, f k * f (k + 1)
    rw [Fin.sum_univ_five]; simp only [Fin.reduceAdd, Fin.isValue]; ring
  · change f 0 * f 1 + f 1 * f 2 + f 2 * f 3 + f 3 * f 4 + f 4 * f 0 =
      ∑ k : Fin 5, f k * f (k + 1)
    rw [Fin.sum_univ_five]; simp only [Fin.reduceAdd, Fin.isValue]
  · change f 1 * f 2 + f 2 * f 3 + f 3 * f 4 + f 4 * f 0 + f 0 * f 1 =
      ∑ k : Fin 5, f k * f (k + 1)
    rw [Fin.sum_univ_five]; simp only [Fin.reduceAdd, Fin.isValue]; ring
  · change f 2 * f 3 + f 3 * f 4 + f 4 * f 0 + f 0 * f 1 + f 1 * f 2 =
      ∑ k : Fin 5, f k * f (k + 1)
    rw [Fin.sum_univ_five]; simp only [Fin.reduceAdd, Fin.isValue]; ring
  · change f 3 * f 4 + f 4 * f 0 + f 0 * f 1 + f 1 * f 2 + f 2 * f 3 =
      ∑ k : Fin 5, f k * f (k + 1)
    rw [Fin.sum_univ_five]; simp only [Fin.reduceAdd, Fin.isValue]; ring

private lemma loc_match_ears (E : PentagonEars) (j : Fin 5) :
    let a := E.α (j - 1); let u := E.α j; let v := E.α (j + 1)
    let b := E.α (j + 2); let c := E.α (j - 2)
    locL a u v b c = E.w (j - 1) ∧
    locU a u v b c = E.w j ∧
    locV a u v b c = E.w (j + 1) ∧
    locR a u v b c = E.w (j + 2) ∧
    locW a u v b c = E.w (j - 2) ∧
    locM a u v b c = E.M ∧
    locN a u v b c = E.N ∧
    a + u + v + b + c = E.ell ∧
    locE a u v b c = 0 ∧
    locQ a u v b c = E.Qquad ∧
    locCstar a u v b c = E.Cstar ∧
    locH a u v b c = E.hEdge j ∧
    locZ a b = E.Z j ∧
    locT u v c = E.T j := by
  dsimp only
  have hL : locL (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = E.w (j - 1) := by
    rw [pentagonEars_w_eq_earW]; unfold locL
    rw [show (j - 1) - 2 = j + 2 by fin_cases j <;> decide,
      show (j - 1) + 2 = j + 1 by fin_cases j <;> decide]
  have hU : locU (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = E.w j := rfl
  have hV : locV (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = E.w (j + 1) := by
    rw [pentagonEars_w_eq_earW]; unfold locV
    rw [show (j + 1) - 2 = j - 1 by fin_cases j <;> decide,
      show (j + 1) + 2 = j - 2 by fin_cases j <;> decide]
  have hR : locR (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = E.w (j + 2) := by
    rw [pentagonEars_w_eq_earW]; unfold locR
    rw [show (j + 2) - 2 = j by fin_cases j <;> decide,
      show (j + 2) + 2 = j - 1 by fin_cases j <;> decide]
  have hW : locW (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = E.w (j - 2) := by
    rw [pentagonEars_w_eq_earW]; unfold locW
    rw [show (j - 2) - 2 = j + 1 by fin_cases j <;> decide,
      show (j - 2) + 2 = j by fin_cases j <;> decide]
  have hM : locM (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = E.M :=
    fin5_sum_shift_five (fun k => (E.α k) ^ 2) j
  have hN : locN (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = E.N :=
    fin5_adj_prod_shift E.α j
  have hell : E.α (j - 1) + E.α j + E.α (j + 1) + E.α (j + 2) + E.α (j - 2) = E.ell :=
    fin5_sum_shift_five E.α j
  have hE0 : locE (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = 0 := by
    unfold locE; rw [hell, hN, E.ell_eq_gGold_mul_N]; ring
  have hQ : locQ (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = E.Qquad := by
    unfold locQ PentagonEars.Qquad; rw [hM, hN]
  have hC : locCstar (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = E.Cstar := by
    unfold locCstar PentagonEars.Cstar
    rw [hL, hU, hV, hR, hW, fin5_sum_shift_five E.w j]
  have hH : locH (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) = E.hEdge j := by
    unfold locH PentagonEars.hEdge; rw [hL, hR]
  exact ⟨hL, hU, hV, hR, hW, hM, hN, hell, hE0, hQ, hC, hH, rfl, rfl⟩

private lemma loc_rev_identities (a u v b c : ℝ) :
    locE b v u a c = locE a u v b c ∧
    locB b v u a c = locB a u v b c ∧
    locL1 b v u a c = locR a u v b c * (S5 - 1 - a) - locH a u v b c * (S5 - 1 - b) ∧
    locL2 b v u a c = locR a u v b c * (S5 - 1 - a) - 2 * locH a u v b c * locZ a b ∧
    locD b v u a = locD a u v b ∧
    locPhi2 b v u a = locPhi2 a u v b ∧
    locPhi1 b v u a = locPhi1 a u v b ∧
    locT v u c = locT u v c := by
  have hL : locL b v u a c = locR a u v b c := by unfold locL locR; exact earW_symm _ _ _
  have hR : locR b v u a c = locL a u v b c := by unfold locR locL; exact earW_symm _ _ _
  have hU : locU b v u a c = locV a u v b c := by unfold locU locV; exact earW_symm _ _ _
  have hV : locV b v u a c = locU a u v b c := by unfold locV locU; exact earW_symm _ _ _
  have hW : locW b v u a c = locW a u v b c := by unfold locW; exact earW_symm _ _ _
  have hH : locH b v u a c = locH a u v b c := by unfold locH; rw [hL, hR]; ring
  have hM : locM b v u a c = locM a u v b c := by unfold locM; ring
  have hN : locN b v u a c = locN a u v b c := by unfold locN; ring
  have hQ : locQ b v u a c = locQ a u v b c := by unfold locQ; rw [hM, hN]
  have hC : locCstar b v u a c = locCstar a u v b c := by
    unfold locCstar; rw [hL, hR, hU, hV, hW]; ring
  have hJ : locJ b v u a c = locJ a u v b c := by unfold locJ; rw [hM]; ring
  have hZ : locZ b a = locZ a b := by unfold locZ; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold locE; rw [hN]; ring
  · unfold locB; rw [hZ, hQ, hC, hH, hW, hJ]
  · unfold locL1; rw [hL, hH]
  · unfold locL2; rw [hL, hH, hZ]
  · unfold locD; ring
  · unfold locPhi2; ring
  · unfold locPhi1; ring
  · unfold locT; ring

private lemma clin_lt_min_w_avg (E : PentagonEars) (p q : Fin 5) :
    Clin_expr (E.α p) (E.α q) < min (E.w p) ((E.w p + E.w q) / 2) := by
  have hp := E.w_gt_linear p
  have hq := E.w_gt_linear q
  have hzp := E.hz p
  have hzq := E.hz q
  unfold PentagonEars.x z5 at hp hq hzp hzq
  unfold Clin_expr
  exact lt_min (by linarith) (by linarith)

private lemma contactProp_of_lemma_5_3 {L0 r0 δ τ y0 Δ : ℝ}
    (h : (τ = 0 ∧ (L0 - r0) / 2 ≤ 0 ∧ y0 = 0 ∧ Δ ≤ 0) ∨
      (0 < τ ∧ τ < 1 ∧ (δ ≤ 0 → τ = (L0 - r0) / 2) ∧
        Δ ≤ (L0 + r0) * y0 - 2 * (τ - (L0 - r0) / 2) * y0 -
          2 * (τ - (L0 - r0) / 2) ^ 2 / max δ 0)) :
    ContactProp L0 (L0 + r0) ((L0 - r0) / 2) δ τ y0 Δ := by
  rcases h with ⟨_, hc0, _, hΔ⟩ | ⟨_, _, hτeq, hΔ⟩
  · exact Or.inl ⟨hc0, hΔ⟩
  · rcases lt_or_ge 0 δ with hδ_pos | hδ_le
    · refine Or.inr (Or.inl ⟨hδ_pos, ?_⟩)
      rw [max_eq_left (le_of_lt hδ_pos)] at hΔ
      linarith
    · refine Or.inr (Or.inr ⟨hδ_le, hτeq hδ_le, ?_⟩)
      rw [max_eq_right hδ_le, hτeq hδ_le] at hΔ
      simp only [sub_self, mul_zero, zero_mul, sub_zero, div_zero] at hΔ
      exact hΔ

/-! ### 4. Constructing `EdgeCapData` and Validating All Section 5 Hypotheses -/

private def mkEdgeCap (K' : Set Pt) (V : Fin 5 → Pt) (E : PentagonEars)
    (τ y Δ τ' y' Δ' : Fin 5 → ℝ) (j : Fin 5) : EdgeCapData where
  a := E.α (j - 1)
  u := E.α j
  v := E.α (j + 1)
  b := E.α (j + 2)
  c := E.α (j - 2)
  L := E.w (j - 1)
  U := E.w j
  V := E.w (j + 1)
  R := E.w (j + 2)
  W := E.w (j - 2)
  Q_val := E.Qquad
  Cstar := E.Cstar
  T_val := E.T j
  J_val := locJ (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2))
  H := capH K' V j
  Hplus := capH K' V (j + 1)
  Hminus := capH K' V (j - 1)
  bcap := capB K' V j
  τ := τ j
  y := y j
  Δ := Δ j
  τ' := τ' j
  y' := y' j
  Δ' := Δ' j

private lemma mkEdgeCap_valid {K' : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V)
    (hK' : Body K') (hVK : ∀ i : Fin 5, V i ∈ K')
    (hSupp : ∀ i : Fin 5, ∀ Y ∈ K', det2 (Y - V i) (diagVec V i) ≤ 0)
    (hpent : pentagonDoubleArea V = S5)
    (E : PentagonEars) (hEα : ∀ i : Fin 5, E.α i = earD V i - 1)
    (hH_lt_r5 : ∀ j : Fin 5, capH K' V j < r5)
    {τ y m τ' y' m' : Fin 5 → ℝ}
    (hP_fwd : ∀ j, fromLocal V j (τ j, y j) ∈ closedCap K' V j)
    (hy_nn : ∀ j, 0 ≤ y j) (hy_le : ∀ j, y j ≤ capH K' V j)
    (hAlt_fwd : ∀ j,
      (τ j = 0 ∧ capC0 K' V j ≤ 0 ∧ y j = 0 ∧
        stripDelta (capU0 K' V j) (capC0 K' V j) (capR0 V j) (capDelta V j) (τ j) (y j) (m j) ≤ 0) ∨
      (0 < τ j ∧ τ j < 1 ∧ (capDelta V j ≤ 0 → τ j = capC0 K' V j) ∧
        stripDelta (capU0 K' V j) (capC0 K' V j) (capR0 V j) (capDelta V j) (τ j) (y j) (m j) ≤
          capU0 K' V j * y j - 2 * (τ j - capC0 K' V j) * y j -
            2 * (τ j - capC0 K' V j) ^ 2 / max (capDelta V j) 0))
    (hP_rev : ∀ j, fromLocalRev V j (τ' j, y' j) ∈ closedCap K' V j)
    (hy'_nn : ∀ j, 0 ≤ y' j) (hy'_le : ∀ j, y' j ≤ capH K' V j)
    (hAlt_rev : ∀ j,
      (τ' j = 0 ∧ capC0Rev K' V j ≤ 0 ∧ y' j = 0 ∧
        stripDelta (capU0Rev K' V j) (capC0Rev K' V j) (capR0Rev V j) (capDeltaRev V j)
          (τ' j) (y' j) (m' j) ≤ 0) ∨
      (0 < τ' j ∧ τ' j < 1 ∧ (capDeltaRev V j ≤ 0 → τ' j = capC0Rev K' V j) ∧
        stripDelta (capU0Rev K' V j) (capC0Rev K' V j) (capR0Rev V j) (capDeltaRev V j)
          (τ' j) (y' j) (m' j) ≤
          capU0Rev K' V j * y' j - 2 * (τ' j - capC0Rev K' V j) * y' j -
            2 * (τ' j - capC0Rev K' V j) ^ 2 / max (capDeltaRev V j) 0))
    (j : Fin 5) :
    (mkEdgeCap K' V E τ y
      (fun k => stripDelta (capU0 K' V k) (capC0 K' V k) (capR0 V k) (capDelta V k)
        (τ k) (y k) (m k))
      τ' y'
      (fun k => stripDelta (capU0Rev K' V k) (capC0Rev K' V k) (capR0Rev V k) (capDeltaRev V k)
        (τ' k) (y' k) (m' k)) j).Valid := by
  set Δ : Fin 5 → ℝ := fun k =>
    stripDelta (capU0 K' V k) (capC0 K' V k) (capR0 V k) (capDelta V k) (τ k) (y k) (m k)
  set Δ' : Fin 5 → ℝ := fun k =>
    stripDelta (capU0Rev K' V k) (capC0Rev K' V k) (capR0Rev V k) (capDeltaRev V k)
      (τ' k) (y' k) (m' k)
  set ej := mkEdgeCap K' V E τ y Δ τ' y' Δ' j
  have hED : ∀ i : Fin 5, E.D i = earD V i := fun i => by
    unfold PentagonEars.D; rw [hEα]; ring
  have hET : E.T j = earT V j := by
    rw [pentagon_earT_eq V j, hpent]
    unfold PentagonEars.T; rw [hEα, hEα, hEα]; unfold S5; ring
  have hEZ : E.Z j = capZ V j := by
    rw [E.Z_eq_Rminus j]; unfold PentagonEars.Rminus capZ Rminus
    rw [hpent, hED, hED]
  have he_Z : ej.Z = capZ V j := hEZ
  have he_lam : ej.lam = earLambda V j := by
    unfold EdgeCapData.lam earLambda
    change E.T j / (E.D j * E.D (j + 1)) = _
    rw [hET, hED, hED]
  have he_δ : ej.δ = capDelta V j := by
    unfold EdgeCapData.δ capDelta
    change (E.α (j + 1) - E.α (j + 2)) / (E.D (j + 1) * ej.Z) = _
    rw [hEα, hEα, hED, he_Z]; ring
  have he_δ' : ej.δ' = capDeltaRev V j := by
    unfold EdgeCapData.δ' capDeltaRev
    change (E.α j - E.α (j - 1)) / (E.D j * ej.Z) = _
    rw [hEα, hEα, hED, he_Z]; ring
  have he_r0 : ej.r0 = capR0 V j := by
    unfold EdgeCapData.r0 capR0
    change E.D (j - 1) / ej.Z = _; rw [hED, he_Z]
  have he_r0' : ej.r0' = capR0Rev V j := by
    unfold EdgeCapData.r0' capR0Rev
    change E.D (j + 2) / ej.Z = _; rw [hED, he_Z]
  have he_L0 : ej.L0 = capL0 K' V j := by
    unfold EdgeCapData.L0 EdgeCapData.ρ capL0
    change 1 + capH K' V (j + 1) / E.D (j + 1) = _; rw [hED]
  have he_L0' : ej.L0' = capL0Rev K' V j := by
    unfold EdgeCapData.L0' EdgeCapData.ρ' capL0Rev
    change 1 + capH K' V (j - 1) / E.D j = _; rw [hED]
  have he_U0 : ej.U0 = capU0 K' V j := by
    unfold EdgeCapData.U0 capU0; rw [he_L0, he_r0]
  have he_U0' : ej.U0' = capU0Rev K' V j := by
    unfold EdgeCapData.U0' capU0Rev; rw [he_L0', he_r0']
  have he_c0 : ej.c0 = capC0 K' V j := by
    unfold EdgeCapData.c0 capC0; rw [he_L0, he_r0]
  have he_c0' : ej.c0' = capC0Rev K' V j := by
    unfold EdgeCapData.c0' capC0Rev; rw [he_L0', he_r0']
  have hm := loc_match_ears E j
  dsimp only at hm
  rcases hm with ⟨hL, hU, hV, hR, hW, _, _, hell, hE0, hQ, hC, hH, hZ, hT⟩
  have hab_le : E.α (j - 1) + E.α (j + 2) ≤ 63 / 100 := by
    have h := E.x_add_x_nonadj_lt (j + 2)
    rw [show (j + 2) + 2 = j - 1 by fin_cases j <;> decide] at h
    unfold PentagonEars.x z5 at h
    linarith
  have hsum3_abv : E.α (j - 1) + E.α (j + 2) + E.α (j + 1) ≤ 588 / 1000 := by
    have hX := E.X_lt
    have hle : E.x (j - 1) + E.x (j + 2) + E.x (j + 1) ≤ E.X := by
      have htot := fin5_sum_shift_five E.x j
      change E.x (j - 1) + E.x j + E.x (j + 1) + E.x (j + 2) + E.x (j - 2) = E.X at htot
      linarith [E.x_nonneg j, E.x_nonneg (j - 2)]
    unfold PentagonEars.x z5 at hle
    linarith
  have hsum3_uab : E.α j + E.α (j - 1) + E.α (j + 2) ≤ 588 / 1000 := by
    have hX := E.X_lt
    have hle : E.x j + E.x (j - 1) + E.x (j + 2) ≤ E.X := by
      have htot := fin5_sum_shift_five E.x j
      change E.x (j - 1) + E.x j + E.x (j + 1) + E.x (j + 2) + E.x (j - 2) = E.X at htot
      linarith [E.x_nonneg (j + 1), E.x_nonneg (j - 2)]
    unfold PentagonEars.x z5 at hle
    linarith
  have h54_fwd := lemma_5_4_one_edge hE0 (by rw [hell]; exact E.ell_gt)
    (by rw [hell]; exact E.ell_lt)
    (E.hz (j - 1)) (E.hz j) (E.hz (j + 1)) (E.hz (j + 2)) (E.hz (j - 2)) hab_le
  have hrev_id := loc_rev_identities (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2))
  have h54_rev := lemma_5_4_one_edge (hrev_id.1.trans hE0)
    (by linarith [hell, E.ell_gt]) (by linarith [hell, E.ell_lt])
    (E.hz (j + 2)) (E.hz (j + 1)) (E.hz j) (E.hz (j - 1)) (E.hz (j - 2)) (by linarith)
  have hB_eq : ej.B_val = locB (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) := by
    unfold EdgeCapData.B_val locB
    change E.Z j * (E.Qquad / r5 + E.Cstar - 2 * E.hEdge j - E.w (j - 2) - _) = _
    rw [hZ, hQ, hC, hH, hW]; rfl
  have hl1_eq : ej.l1 = locL1 (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) := by
    unfold EdgeCapData.l1 EdgeCapData.h locL1 locH
    dsimp only [ej, mkEdgeCap]; rw [hL, hR]
  have hl2_eq : ej.l2 = locL2 (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) := by
    unfold EdgeCapData.l2 EdgeCapData.h EdgeCapData.Z locL2 locH locZ
    dsimp only [ej, mkEdgeCap]; rw [hL, hR]
  have hl1'_eq : ej.l1' =
      locL1 (E.α (j + 2)) (E.α (j + 1)) (E.α j) (E.α (j - 1)) (E.α (j - 2)) := by
    rw [hrev_id.2.2.1]; unfold EdgeCapData.l1' EdgeCapData.h locH
    dsimp only [ej, mkEdgeCap]; rw [hL, hR]
  have hl2'_eq : ej.l2' =
      locL2 (E.α (j + 2)) (E.α (j + 1)) (E.α j) (E.α (j - 1)) (E.α (j - 2)) := by
    rw [hrev_id.2.2.2.1]; unfold EdgeCapData.l2' EdgeCapData.h EdgeCapData.Z locH locZ
    dsimp only [ej, mkEdgeCap]; rw [hL, hR]
  refine {
    ha_lb := E.hz (j - 1)
    hb_lb := E.hz (j + 2)
    hu_pos := E.D_pos j
    hv_pos := E.D_pos (j + 1)
    habv := hsum3_abv
    huab := hsum3_uab
    hZ := E.Z_pos j
    hL_pos := lt_trans (by norm_num) (E.w_gt (j - 1))
    hR_pos := lt_trans (by norm_num) (E.w_gt (j + 2))
    hW_nonneg := le_of_lt (lt_trans (by norm_num) (E.w_gt (j - 2)))
    hL_le := le_of_lt (E.w_lt (j - 1))
    hR_le := le_of_lt (E.w_lt (j + 2))
    hT_nonneg := le_of_lt (E.T_pos j)
    hH_nonneg := (capH_nonneg_le_capB hK' hVK j).1
    hHplus_nonneg := (capH_nonneg_le_capB hK' hVK (j + 1)).1
    hHminus_nonneg := (capH_nonneg_le_capB hK' hVK (j - 1)).1
    hH_le_bcap := (capH_nonneg_le_capB hK' hVK j).2
    hH_le_r5 := le_of_lt (hH_lt_r5 j)
    hy_nonneg := hy_nn j
    hy_le_H := hy_le j
    hy'_nonneg := hy'_nn j
    hy'_le_H := hy'_le j
    hcontact_fwd := by
      rw [he_L0, he_U0, he_c0, he_δ]
      exact contactProp_of_lemma_5_3 (hAlt_fwd j)
    hcontact_rev := by
      rw [he_L0', he_U0', he_c0', he_δ']
      exact contactProp_of_lemma_5_3 (hAlt_rev j)
    hdouble := by
      have hd := double_contact_bound hP hK' hVK hSupp j (hP_fwd j) (hP_rev j)
      dsimp only at hd
      rw [toLocal_fromLocal hP j, toLocalRev_fromLocalRev hP j] at hd
      change (1 - τ' j) * y j + (1 - τ j) * y' j + ej.lam * y j * y' j ≤ capB K' V j
      rw [he_lam]
      exact hd
    h513_t := by
      rw [hB_eq]
      exact le_of_lt h54_fwd.1
    h513_l2 := by
      rw [hl2_eq, hB_eq]
      exact le_of_lt h54_fwd.2.2
    h513_l2' := by
      rw [hl2'_eq, hB_eq, ← hrev_id.2.1]
      exact le_of_lt h54_rev.2.2
    h513_l1 := by
      rw [hl1_eq, hB_eq]
      exact le_of_lt h54_fwd.2.1
    h513_l1' := by
      rw [hl1'_eq, hB_eq, ← hrev_id.2.1]
      have hD : ej.D_val = locD (E.α (j + 2)) (E.α (j + 1)) (E.α j) (E.α (j - 1)) := by
        rw [hrev_id.2.2.2.2.1]; rfl
      have hP2 : ej.Phi2 = locPhi2 (E.α (j + 2)) (E.α (j + 1)) (E.α j) (E.α (j - 1)) := by
        rw [hrev_id.2.2.2.2.2.1]; rfl
      have hP1 : ej.Phi1 = locPhi1 (E.α (j + 2)) (E.α (j + 1)) (E.α j) (E.α (j - 1)) := by
        rw [hrev_id.2.2.2.2.2.2.1]; rfl
      have hTr : ej.T_val = locT (E.α (j + 1)) (E.α j) (E.α (j - 2)) := by
        rw [hrev_id.2.2.2.2.2.2.2]; exact hT.symm
      rw [hD, hP2, hP1, hTr]
      exact le_of_lt h54_rev.2.1
    h518_W := E.W_mul_lam_mul_Z_ge j
    h518_l1 := E.l1_add_l1'_le j
    h518_D := E.corner_quad_le_Dloc j
  }

private lemma sec5_weighted_sum_515 (E : PentagonEars)
    (H bcap Δ Δ' : Fin 5 → ℝ) (areaK : ℝ)
    (hcapB : ∑ j : Fin 5, bcap j = 2 * areaK - S5) :
    let A : Fin 5 → ℝ := fun i =>
      E.A0 i + H (i + 2) - E.lam (i + 2) * (H (i + 2)) ^ 2 / 2 + Δ (i + 1) + Δ' (i + 3)
    ∑ i : Fin 5, E.w i * (A i - kappa * areaK) =
      (∑ i : Fin 5, E.w i * (E.A0 i - kappa * S5 / 2)) +
      ∑ j : Fin 5, (E.w (j - 1) * Δ j + E.w (j + 2) * Δ' j +
        E.w (j - 2) * (H j - E.lam j * (H j) ^ 2 / 2) - E.Cstar * bcap j) := by
  intro A
  have hCdef : E.Cstar = (kappa / 2) * ∑ i : Fin 5, E.w i := rfl
  rw [hCdef]
  simp only [A, Fin.sum_univ_five, Fin.isValue]
  simp only [Fin.sum_univ_five, Fin.isValue] at hcapB
  simp only [Fin.reduceAdd, Fin.reduceSub]
  linear_combination ((kappa / 2) * (E.w 0 + E.w 1 + E.w 2 + E.w 3 + E.w 4)) * hcapB

private lemma sec5_adjacent_514 (K' : Set Pt) (V : Fin 5 → Pt) (E : PentagonEars)
    (τ y Δ τ' y' Δ' : Fin 5 → ℝ) (j : Fin 5) :
    let e := mkEdgeCap K' V E τ y Δ τ' y' Δ'
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      r5 * GhatPair (e j) (e (j + 1)) * x * (1 - x) <
        x * (e j).J_val + (1 - x) * (e (j + 1)).J_val := by
  intro e x hx
  have hm := loc_match_ears E j
  dsimp only at hm
  rcases hm with ⟨hL, hU, _, hR, hW, _, _, hell, hE0, _, _, hH, _, hT⟩
  have hGhat_eq : GhatPair (e j) (e (j + 1)) =
      locGhat (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) := by
    unfold GhatPair locGhat EdgeCapData.G_val EdgeCapData.Wscript
      EdgeCapData.μplus EdgeCapData.μminus EdgeCapData.ν EdgeCapData.h EdgeCapData.lam
      locG locWcal locMuPlus locMuMinusNext locNu locNuNext locH locLam
    dsimp only [e, mkEdgeCap]
    rw [hL, hU, hR, hW, hT, cg_fin5_add1_sub1,
      show (j + 1) + 2 = j - 2 by fin_cases j <;> decide,
      show (j + 1) - 2 = j - 1 by fin_cases j <;> decide,
      show (j + 1) + 1 = j + 2 by fin_cases j <;> decide,
      show E.T (j + 1) = locT (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 1)) by
        unfold PentagonEars.T locT
        rw [show (j + 1) + 1 = j + 2 by fin_cases j <;> decide,
          show (j + 1) - 2 = j - 1 by fin_cases j <;> decide]]
  have hJnext_eq : (e (j + 1)).J_val =
      locJnext (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) := by
    dsimp only [e, mkEdgeCap]
    unfold locJ locJnext locM
    rw [cg_fin5_add1_sub1,
      show (j + 1) + 1 = j + 2 by fin_cases j <;> decide,
      show (j + 1) + 2 = j - 2 by fin_cases j <;> decide,
      show (j + 1) - 2 = j - 1 by fin_cases j <;> decide]
    ring
  have hT2 : 0 < locT (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 1)) := by
    have h := E.T_pos (j + 1)
    unfold PentagonEars.T at h
    rw [show (j + 1) + 1 = j + 2 by fin_cases j <;> decide,
      show (j + 1) - 2 = j - 1 by fin_cases j <;> decide] at h
    exact h
  have hmu1 : Clin_expr (E.α (j - 1)) (E.α (j + 2)) <
      min (locL (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)))
          (locH (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2))) := by
    rw [hL, hH]; exact clin_lt_min_w_avg E (j - 1) (j + 2)
  have hmu2 : Clin_expr (E.α (j - 2)) (E.α j) <
      min (locW (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)))
          ((locU (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2)) +
            locW (E.α (j - 1)) (E.α j) (E.α (j + 1)) (E.α (j + 2)) (E.α (j - 2))) / 2) := by
    rw [hW, hU, add_comm (E.w j) (E.w (j - 2))]
    exact clin_lt_min_w_avg E (j - 2) j
  rw [hGhat_eq, hJnext_eq]
  exact lemma_5_4_adjacent hE0 (by rw [hell]; exact E.ell_gt) (by rw [hell]; exact E.ell_lt)
    (E.hz (j - 1)) (E.hz j) (E.hz (j + 1)) (E.hz (j + 2)) (E.hz (j - 2))
    (E.D_pos j) (E.D_pos (j + 1)) (E.D_pos (j + 2))
    (by rw [hT]; exact E.T_pos j) hT2 hmu1 hmu2 x hx

private lemma sec5_finish_of_pentagon {K' : Set Pt} {V : Fin 5 → Pt}
    (hP : ConvexPentagon V) (hK' : Body K') (hVK : ∀ i : Fin 5, V i ∈ K')
    (hSupp : ∀ i : Fin 5, ∀ Y ∈ K', det2 (Y - V i) (diagVec V i) ≤ 0)
    (hpent : pentagonDoubleArea V = S5)
    (hkappa' : kappa * area K' < qVal K')
    (hsumH_lt : ∑ j : Fin 5, capH K' V j < r5)
    (E : PentagonEars) (hEα : ∀ i : Fin 5, E.α i = earD V i - 1) :
    False := by
  have hED : ∀ i : Fin 5, E.D i = earD V i := fun i => by
    unfold PentagonEars.D; rw [hEα]; ring
  have hET : ∀ j : Fin 5, E.T j = earT V j := fun j => by
    rw [pentagon_earT_eq V j, hpent]
    unfold PentagonEars.T; rw [hEα, hEα, hEα]; unfold S5; ring
  have hERm : ∀ i : Fin 5, E.Rminus i = Rminus V i := fun i => by
    unfold PentagonEars.Rminus Rminus; rw [hpent, hED, hED]
  have hERp : ∀ i : Fin 5, E.Rplus i = Rplus V i := fun i => by
    unfold PentagonEars.Rplus Rplus; rw [hpent, hED, hED]
  have hEA0 : ∀ i : Fin 5, E.A0 i = A0 V i := fun i => by
    unfold PentagonEars.A0 A0; rw [hpent, hED, hED, hED, hERm, hERp]
  have hElam : ∀ j : Fin 5, E.lam j = earLambda V j := fun j => by
    unfold PentagonEars.lam earLambda; rw [hET, hED, hED]
  have hH_lt_r5 : ∀ j : Fin 5, capH K' V j < r5 := by
    intro j
    have hle : capH K' V j ≤ ∑ k : Fin 5, capH K' V k :=
      Finset.single_le_sum (fun k _ => (capH_nonneg_le_capB hK' hVK k).1) (Finset.mem_univ j)
    linarith
  have hc0_lt : ∀ j : Fin 5, capC0 K' V j < 1 := by
    intro j
    unfold capC0 capL0 capR0
    have hHlt : capH K' V (j + 1) < earD V (j + 1) := by
      have h1 := hH_lt_r5 (j + 1)
      have h2 := E.D_ge (j + 1)
      rw [hED] at h2
      unfold r5 at h1
      unfold z5 at h2
      linarith
    have hdiv : capH K' V (j + 1) / earD V (j + 1) < 1 :=
      (div_lt_one (hP.hD (j + 1))).mpr hHlt
    have hr0 : 0 < earD V (j - 1) / capZ V j := div_pos (hP.hD (j - 1)) (capZ_pos hP j)
    linarith
  have hc0'_lt : ∀ j : Fin 5, capC0Rev K' V j < 1 := by
    intro j
    unfold capC0Rev capL0Rev capR0Rev
    have hHlt : capH K' V (j - 1) < earD V j := by
      have h1 := hH_lt_r5 (j - 1)
      have h2 := E.D_ge j
      rw [hED] at h2
      unfold r5 at h1
      unfold z5 at h2
      linarith
    have hdiv : capH K' V (j - 1) / earD V j < 1 :=
      (div_lt_one (hP.hD j)).mpr hHlt
    have hr0 : 0 < earD V (j + 2) / capZ V j := div_pos (hP.hD (j + 2)) (capZ_pos hP j)
    linarith
  have h53_fwd := fun j : Fin 5 => lemma_5_3_forward hP hK' hVK hSupp j (hc0_lt j)
  choose τ y m hP_fwd hy_nn hy_le hm_lo hm_hi hSupp_fwd hAlt_fwd using h53_fwd
  have h53_rev := fun j : Fin 5 => lemma_5_3_reverse hP hK' hVK hSupp j (hc0'_lt j)
  choose τ' y' m' hP_rev hy'_nn hy'_le hm'_lo hm'_hi hSupp_rev hAlt_rev using h53_rev
  let Δ : Fin 5 → ℝ := fun j =>
    stripDelta (capU0 K' V j) (capC0 K' V j) (capR0 V j) (capDelta V j) (τ j) (y j) (m j)
  let Δ' : Fin 5 → ℝ := fun j =>
    stripDelta (capU0Rev K' V j) (capC0Rev K' V j) (capR0Rev V j) (capDeltaRev V j)
      (τ' j) (y' j) (m' j)
  let e : Fin 5 → EdgeCapData := mkEdgeCap K' V E τ y Δ τ' y' Δ'
  let A : Fin 5 → ℝ := fun i =>
    E.A0 i + capH K' V (i + 2) - E.lam (i + 2) * (capH K' V (i + 2)) ^ 2 / 2 +
      Δ (i + 1) + Δ' (i + 3)
  have he_valid : ∀ j : Fin 5, (e j).Valid := fun j =>
    mkEdgeCap_valid hP hK' hVK hSupp hpent E hEα hH_lt_r5
      hP_fwd hy_nn hy_le hAlt_fwd hP_rev hy'_nn hy'_le hAlt_rev j
  have hcapB : ∑ j : Fin 5, capB K' V j = 2 * area K' - S5 := by
    rw [← hpent]; exact sum_capB_eq hP hK' hVK hSupp
  refine strict_kuperberg_contradiction_of_edges e E.w A E.A0 (area K') E.Qquad E.Cstar
    he_valid
    (fun j => le_of_lt (lt_trans (by norm_num) (E.w_gt j)))
    (fun _ => rfl)
    (fun j => by simp only [e, mkEdgeCap, cg_fin5_add1_sub1])
    (fun j => by simp only [e, mkEdgeCap, show (j + 1) + 2 = j - 2 by fin_cases j <;> decide])
    (fun _ => rfl)
    (fun j => by simp only [e, mkEdgeCap, cg_fin5_add1_sub1])
    (fun _ => rfl)
    (fun _ => rfl)
    (fun i => lt_trans (by norm_num) (E.w_gt i))
    (fun i => by
      have henc := enclosure_bound_5_11 hP hK' hVK hSupp i
        (hP_fwd (i + 1)) (by rw [← cg_fin5_add1_add1 i]; exact hm_lo (i + 1)) (hm_hi (i + 1))
        (hSupp_fwd (i + 1))
        (hP_rev (i + 3)) (hm'_lo (i + 3)) (hm'_hi (i + 3)) (hSupp_rev (i + 3))
      have hA_eq : A i = A0 V i + capH K' V (i + 2) -
          earLambda V (i + 2) * (capH K' V (i + 2)) ^ 2 / 2 + Δ (i + 1) + Δ' (i + 3) := by
        simp only [A, hEA0, hElam]
      rw [hA_eq]
      exact lt_of_lt_of_le hkappa' henc)
    (by
      have h515 := sec5_weighted_sum_515 E (capH K' V) (capB K' V) Δ Δ' (area K') hcapB
      have helam : ∀ j : Fin 5, (e j).lam = E.lam j := fun _ => rfl
      simp only [EdgeCapData.I_val, helam]
      exact h515)
    E.weighted_A0_le
    E.Qquad_nonneg
    (le_of_lt hsumH_lt)
    (fun j => by
      change 2 * ((E.w (j - 1) + E.w (j + 2)) / 2) ≤ E.Cstar
      linarith [E.w_add_w_lt_Cstar j])
    (fun j x hx => sec5_adjacent_514 K' V E τ y Δ τ' y' Δ' j x hx)

/-! ### 5. Main Section 5 Strict Contradiction Theorem -/

theorem sec5_strict_contradiction {K : Set Pt} (hK : Body K)
    (hkappa : kappa * area K < qVal K)
    (hm4 : qVal K * mVal 4 K ≤ area K ^ 2)
    (hm5 : 279 * qVal K < 400 * mVal 5 K) :
    False := by
  -- Step 1: Homothety normalization to `2 * mVal 5 K' = S5`
  have hm5_pos : 0 < mVal 5 K := mVal_pos_of_body hK (j := 5) (by norm_num)
  have hS5_pos : 0 < S5 := by linarith [S5_gt]
  let c : ℝ := Real.sqrt (S5 / (2 * mVal 5 K))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hS5_pos (by linarith))
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hc_sq : c ^ 2 = S5 / (2 * mVal 5 K) :=
    Real.sq_sqrt (le_of_lt (div_pos hS5_pos (by linarith)))
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  let K' : Set Pt := c • K
  have hK' : Body K' := hK.smul hc_ne
  have harea' : area K' = c ^ 2 * area K := area_smul_set c K
  have hq' : qVal K' = c ^ 2 * qVal K := qVal_smul hc_ne K
  have hm4' : mVal 4 K' = c ^ 2 * mVal 4 K := mVal_smul 4 hc_ne K
  have hm5' : mVal 5 K' = S5 / 2 := by
    rw [mVal_smul 5 hc_ne K, hc_sq]
    field_simp [ne_of_gt hm5_pos]
  have hkappa' : kappa * area K' < qVal K' := by
    rw [harea', hq']
    have := mul_lt_mul_of_pos_left hkappa hc2_pos
    linarith
  have hm4_ineq' : qVal K' * mVal 4 K' ≤ area K' ^ 2 := by
    rw [hq', hm4', harea']
    have := mul_le_mul_of_nonneg_left hm4 (sq_nonneg (c ^ 2))
    linarith
  have hm5_ineq' : 279 * qVal K' < 400 * (S5 / 2) := by
    rw [hq', ← hm5', mVal_smul 5 hc_ne K]
    have := mul_lt_mul_of_pos_left hm5 hc2_pos
    linarith
  have harea'_pos : 0 < area K' := area_pos_of_body hK'
  have hq'_pos : 0 < qVal K' := qVal_pos_of_body hK'
  have hkappa_sq : kappa ^ 2 = 9 / 5 := by
    unfold kappa
    rw [div_pow, sqrt5_sq]
    norm_num
  have hsq_kappa_area : (9 / 5 : ℝ) * area K' ^ 2 < qVal K' ^ 2 := by
    have hka_pos : 0 < kappa * area K' := mul_pos kappa_pos harea'_pos
    have hsq : (kappa * area K') ^ 2 < qVal K' ^ 2 := by nlinarith
    rw [mul_pow, hkappa_sq] at hsq
    exact hsq
  -- Step 2: Maximal inscribed pentagon `V` with `ConvexPentagon V` and `pentagonDoubleArea V = S5`
  obtain ⟨v, hvK, hv_area⟩ := exists_max_inscribed_pentagon hK'
  rw [hm5'] at hv_area
  have hv_ind : ∀ i : Fin 5, v i ∉ convexHull ℝ (v '' {j : Fin 5 | j ≠ i}) := by
    intro i hi
    let rem : Fin 4 → Fin 5 := fun k => i + ⟨k.1 + 1, by omega⟩
    let u : Fin 4 → Pt := fun k => v (rem k)
    have hsub : convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range u) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj
        refine convexHull_mono ?_ hi
        rintro _ ⟨k, hk, rfl⟩
        have hex : ∃ m : Fin 4, rem m = k := by
          fin_cases j <;> fin_cases k <;>
            first | contradiction | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        obtain ⟨m, rfl⟩ := hex
        exact ⟨m, rfl⟩
      · have hex : ∃ m : Fin 4, rem m = j := by
          fin_cases i <;> fin_cases j <;>
            first | contradiction | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        obtain ⟨m, rfl⟩ := hex
        exact subset_convexHull ℝ _ ⟨m, rfl⟩
    have hm5_le_m4 : S5 / 2 ≤ mVal 4 K' := by
      calc S5 / 2 = area (convexHull ℝ (Set.range v)) := hv_area.symm
        _ ≤ area (convexHull ℝ (Set.range u)) :=
          area_mono_of_isCompact hsub ((Set.finite_range u).isCompact_convexHull (𝕜 := ℝ))
        _ ≤ mVal 4 K' := le_mVal_of_inscribed hK' u (fun k => hvK (rem k))
    have h1 : 279 * qVal K' < 400 * mVal 4 K' := by linarith
    have h2 : 279 * qVal K' ^ 2 < 400 * area K' ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos harea'_pos]
  obtain ⟨V, hVrange, hP⟩ := exists_convexPentagon_reordering hv_ind
  have hVK : ∀ i : Fin 5, V i ∈ K' := by
    intro i
    have hmem : V i ∈ Set.range v := hVrange ▸ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    exact hj ▸ hvK j
  have hV_area : area (convexHull ℝ (Set.range V)) = S5 / 2 := by
    rw [hVrange, hv_area]
  have hpent : pentagonDoubleArea V = S5 := by
    have hpa := pentagon_area_eq hP
    linarith
  have hSupp : ∀ i : Fin 5, ∀ Y ∈ K', det2 (Y - V i) (diagVec V i) ≤ 0 :=
    fun i _ hYK => pentagon_support_diagVec_of_mVal hP hK' hVK (by rw [hV_area, hm5']) i hYK
  -- Step 3: Cap-height bound `∑ capH < r5` and ear lower bound `-z5 ≤ earD V i - 1`
  have h2area_sub_lt : 2 * area K' - S5 < r5 := by
    have h1 : 279 * kappa * area K' < 200 * S5 := by linarith
    have h2 : 837 * area K' < 200 * Real.sqrt 5 * S5 := by
      have hmul := mul_lt_mul_of_pos_right h1 sqrt5_pos
      have hk5 : kappa * Real.sqrt 5 = 3 := by
        unfold kappa; exact div_mul_cancel₀ 3 (ne_of_gt sqrt5_pos)
      have hlhs : 279 * kappa * area K' * Real.sqrt 5 = 837 * area K' := by
        calc 279 * kappa * area K' * Real.sqrt 5 = 279 * (kappa * Real.sqrt 5) * area K' := by ring
          _ = 279 * 3 * area K' := by rw [hk5]
          _ = 837 * area K' := by ring
      linarith
    have hnum : (400 * Real.sqrt 5 - 837) * S5 < 837 * r5 := by
      unfold r5
      nlinarith [sqrt5_lt, S5_lt, S5_gt]
    linarith
  have hsumB_lt : ∑ j : Fin 5, capB K' V j < r5 := by
    rw [sum_capB_eq hP hK' hVK hSupp, hpent]
    exact h2area_sub_lt
  have hsumH_lt : ∑ j : Fin 5, capH K' V j < r5 := by
    have hle : ∑ j : Fin 5, capH K' V j ≤ ∑ j : Fin 5, capB K' V j :=
      Finset.sum_le_sum fun j _ => (capH_nonneg_le_capB hK' hVK j).2
    linarith
  have hearD_lb : ∀ i : Fin 5, -z5 ≤ earD V i - 1 := by
    intro i
    let Q : Fin 4 → Pt := ![V (i + 1), V (i + 2), V (i + 3), V (i - 1)]
    have hQK : ∀ k : Fin 4, Q k ∈ K' := fun k => by fin_cases k <;> exact hVK _
    have hQarea : 2 * area (convexHull ℝ (Set.range Q)) = S5 - earD V i := by
      rw [← hpent]; exact inscribed_quad_drop_ear_area hP i
    have hQm4 : (S5 - earD V i) / 2 ≤ mVal 4 K' := by
      have hle := le_mVal_of_inscribed hK' Q hQK
      linarith
    have h9m4 : 9 * mVal 4 K' < 5 * qVal K' := by
      have h9 : 9 * (qVal K' * mVal 4 K') < 5 * qVal K' ^ 2 := by nlinarith
      nlinarith
    have h2511 : 2511 * mVal 4 K' < 1000 * S5 := by linarith
    have h511 : 511 * S5 < 2511 * earD V i := by linarith
    have hnum : 2511 * (1 - z5) < 511 * S5 := by
      unfold z5; linarith [S5_gt]
    linarith
  -- Step 4: Construct `E : PentagonEars` and finish via `sec5_finish_of_pentagon`
  let E : PentagonEars := {
    α := fun i => earD V i - 1
    hz := hearD_lb
    hsum := by
      refine pentagon_alpha_sum_eq_gGold_mul (earD V) (earT V) (fun i => ?_)
        (pentagon_det_identity V)
      rw [pentagon_earT_eq V i, hpent]
      unfold S5; ring
    hnonadj := by
      intro i
      have hRm := hP.Rminus_pos (i + 1)
      unfold Rminus at hRm
      rw [hpent, show (i + 1) - 2 = i - 1 by fin_cases i <;> decide] at hRm
      unfold S5 at hRm
      unfold phiGold
      linarith
  }
  exact sec5_finish_of_pentagon hP hK' hVK hSupp hpent hkappa' hsumH_lt E (fun _ => rfl)

end

end KuperbergArea
