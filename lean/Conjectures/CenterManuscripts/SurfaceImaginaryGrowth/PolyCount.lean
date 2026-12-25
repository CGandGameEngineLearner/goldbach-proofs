import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Disk

/-! Lattice points of ℤ + ℤ ω in the region where finitely many complex polynomials are bounded by B.
If the largest degree is j ≥ 1 and the largest leading coefficient modulus in degree j is a > 0,
the count divided by B^(2/j) tends to a positive constant. -/

namespace SurfaceImaginaryGrowth

open Filter Topology Polynomial

/-- Lattice membership as a predicate. -/
def InLat (ω : ℂ) (t : ℂ) : Prop := ∃ x y : ℤ, t = x + y * ω

/-- Tail estimate: p(t) − c_j t^j is O(‖t‖^(j−1)) for ‖t‖ ≥ 1. -/
lemma tail_bound (p : ℂ[X]) (j : ℕ) (hj : 0 < j) (hp : p.natDegree ≤ j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℂ, 1 ≤ ‖t‖ →
      ‖p.eval t - p.coeff j * t ^ j‖ ≤ M * ‖t‖ ^ (j - 1) := by
  refine ⟨∑ k ∈ Finset.range j, ‖p.coeff k‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro t ht
  rw [eval_eq_sum_range' (n := j + 1) (by omega), Finset.sum_range_succ, add_sub_cancel_right,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply pow_le_pow_right₀ ht
  have := Finset.mem_range.1 hk
  omega

/-- Two-sided estimate for large ‖t‖. -/
lemma two_sided (p : ℂ[X]) (j : ℕ) (hj : 0 < j) (hp : p.natDegree ≤ j) (ε : ℝ) (hε : 0 < ε) :
    ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ t : ℂ, R0 ≤ ‖t‖ →
      ‖p.eval t‖ ≤ (‖p.coeff j‖ + ε) * ‖t‖ ^ j ∧ (‖p.coeff j‖ - ε) * ‖t‖ ^ j ≤ ‖p.eval t‖ := by
  obtain ⟨M, hM0, hM⟩ := tail_bound p j hj hp
  refine ⟨max 1 (M / ε), le_max_left _ _, fun t ht => ?_⟩
  have h1 : 1 ≤ ‖t‖ := (le_max_left _ _).trans ht
  have h2 : M / ε ≤ ‖t‖ := (le_max_right _ _).trans ht
  have hMt : M ≤ ε * ‖t‖ := by
    rw [div_le_iff₀ hε] at h2; linarith
  have hb := hM t h1
  have hpow : ‖t‖ ^ j = ‖t‖ * ‖t‖ ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 ≤ ‖t‖ ^ (j - 1) := pow_nonneg (norm_nonneg _) _
  have hkey : M * ‖t‖ ^ (j - 1) ≤ ε * ‖t‖ ^ j := by
    rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hMt hpos
  have hlead : ‖p.coeff j * t ^ j‖ = ‖p.coeff j‖ * ‖t‖ ^ j := by rw [norm_mul, norm_pow]
  constructor
  · have := norm_le_norm_add_norm_sub' (p.eval t) (p.coeff j * t ^ j)
    have e := norm_sub_rev (p.coeff j * t ^ j) (p.eval t)
    nlinarith
  · have := norm_sub_norm_le (p.coeff j * t ^ j) (p.eval t)
    have e := norm_sub_rev (p.coeff j * t ^ j) (p.eval t)
    nlinarith

/-- s² ≤ X^(2/j) iff s^j ≤ X, for s, X ≥ 0. -/
lemma sq_le_rpow_iff (s X : ℝ) (hs : 0 ≤ s) (hX : 0 ≤ X) (j : ℕ) (hj : 0 < j) :
    s ^ 2 ≤ X ^ (2 / (j : ℝ)) ↔ s ^ j ≤ X := by
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  set y := X ^ ((j : ℝ)⁻¹) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hX _
  have h2 : X ^ (2 / (j : ℝ)) = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hX]
    congr 1; push_cast; field_simp
  have hj2 : y ^ j = X := Real.rpow_inv_natCast_pow hX hj.ne'
  rw [h2, pow_le_pow_iff_left₀ hs hy0 (by norm_num), ← hj2,
    pow_le_pow_iff_left₀ hs hy0 hj.ne']

/-- Counting function of the disk. -/
noncomputable def dcount (ω : ℂ) (R : ℝ) : ℝ :=
  (Nat.card {z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ R} : ℝ)

lemma dcount_scaled (ω : ℂ) (κ : ℝ) (hκ : Tendsto (fun R : ℝ => dcount ω R / R) atTop (𝓝 κ))
    (c : ℝ) (hc : 0 < c) (j : ℕ) (hj : 0 < j) :
    Tendsto (fun B : ℝ => dcount ω (c * B ^ (2 / (j : ℝ))) / B ^ (2 / (j : ℝ))) atTop
      (𝓝 (κ * c)) := by
  have hexp : 0 < 2 / (j : ℝ) := div_pos two_pos (by exact_mod_cast hj)
  have hR : Tendsto (fun B : ℝ => c * B ^ (2 / (j : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hexp).const_mul_atTop hc
  have h1 := (hκ.comp hR).mul_const c
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  have : 0 < B ^ (2 / (j : ℝ)) := Real.rpow_pos_of_pos hB _
  simp only [Function.comp]
  field_simp

/-- Finiteness of lattice points in a disk. -/
lemma disk_finite (ω : ℂ) (hω : ω.im ≠ 0) (R : ℝ) :
    {z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ R}.Finite := by
  have hfin : (Metric.closedBall (0 : ℂ) (R + 1) ∩ (lat ω hω : Set ℂ)).Finite :=
    ZSpan.setFinite_inter (bas ω hω) Metric.isBounded_closedBall
  refine hfin.subset (fun z hz => ⟨?_, (mem_lat ω hω z).2 hz.1⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [hz.2, norm_nonneg z]

/-- Main polynomial region count. -/
theorem poly_count (ω : ℂ) (hω : ω.im ≠ 0) {ι : Type} [Fintype ι] (p : ι → ℂ[X]) (j : ℕ)
    (hj : 0 < j) (a : ℝ) (hdeg : ∀ i, (p i).natDegree ≤ j)
    (hlc : ∀ i, ‖(p i).coeff j‖ ≤ a) (i0 : ι) (hi0 : ‖(p i0).coeff j‖ = a) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧
      (∀ B : ℝ, {t : ℂ | (∃ x y : ℤ, t = x + y * ω) ∧ ∀ i, ‖(p i).eval t‖ ≤ B}.Finite) ∧
      Tendsto (fun B : ℝ =>
        (Nat.card {t : ℂ | (∃ x y : ℤ, t = x + y * ω) ∧ ∀ i, ‖(p i).eval t‖ ≤ B} : ℝ) /
          B ^ (2 / (j : ℝ))) atTop (𝓝 c) := by
  obtain ⟨κ, hκ0, hκ⟩ := disk_count ω hω
  have hκ' : Tendsto (fun R : ℝ => dcount ω R / R) atTop (𝓝 κ) := hκ
  set N : ℝ → Set ℂ := fun B => {t : ℂ | (∃ x y : ℤ, t = x + y * ω) ∧ ∀ i, ‖(p i).eval t‖ ≤ B}
    with hN
  -- upper inclusion and finiteness, from the dominant polynomial i0 with ε = a / 2
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have upper : ∀ ε, 0 < ε → ε < a → ∃ B1 : ℝ, ∀ B, B1 ≤ B →
      N B ⊆ {z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ (1 / (a - ε) ^ (2 / (j : ℝ))) *
        B ^ (2 / (j : ℝ))} := by
    intro ε hε hεa
    obtain ⟨R0, hR0, hR⟩ := two_sided (p i0) j hj (hdeg i0) ε hε
    refine ⟨(a - ε) * R0 ^ j, fun B hB t ht => ⟨ht.1, ?_⟩⟩
    have hae : 0 < a - ε := by linarith
    have hB0 : 0 ≤ B := le_trans (by positivity) hB
    rw [one_div_mul_eq_div, ← Real.div_rpow hB0 hae.le]
    rw [sq_le_rpow_iff _ _ (norm_nonneg _) (div_nonneg hB0 hae.le) j hj, le_div_iff₀ hae]
    rcases le_or_gt R0 ‖t‖ with h | h
    · have := (hR t h).2
      rw [hi0] at this
      have := ht.2 i0
      nlinarith
    · have : ‖t‖ ^ j ≤ R0 ^ j := pow_le_pow_left₀ (norm_nonneg _) h.le j
      nlinarith
  have hfin : ∀ B, (N B).Finite := by
    intro B
    obtain ⟨B1, hB1⟩ := upper (a / 2) (by linarith) (by linarith)
    exact ((disk_finite ω hω _).subset (hB1 (max B B1) (le_max_right _ _))).subset
      (fun t ht => ⟨ht.1, fun i => (ht.2 i).trans (le_max_left _ _)⟩)
  -- lower inclusion
  have lower : ∀ ε, 0 < ε → ∃ B1 : ℝ, ∀ B, B1 ≤ B →
      {z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ (1 / (a + ε) ^ (2 / (j : ℝ))) *
        B ^ (2 / (j : ℝ))} ⊆ N B := by
    intro ε hε
    have hR : ∀ i, ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ t : ℂ, R0 ≤ ‖t‖ →
        ‖(p i).eval t‖ ≤ (‖(p i).coeff j‖ + ε) * ‖t‖ ^ j ∧
          (‖(p i).coeff j‖ - ε) * ‖t‖ ^ j ≤ ‖(p i).eval t‖ :=
      fun i => two_sided (p i) j hj (hdeg i) ε hε
    choose R0 hR01 hR0 using hR
    -- a common radius and a bound on the polynomials inside it
    set R1 : ℝ := ∑ i, R0 i with hR1
    have hR1i : ∀ i, R0 i ≤ R1 := fun i =>
      Finset.single_le_sum (fun k _ => (zero_le_one.trans (hR01 k))) (Finset.mem_univ i)
    have hbd : ∀ i, ∃ C : ℝ, ∀ t : ℂ, ‖t‖ ≤ R1 → ‖(p i).eval t‖ ≤ C := by
      intro i
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R1).exists_bound_of_continuousOn
        ((p i).continuous.comp continuous_id).continuousOn
      refine ⟨C, fun t ht => hC t ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact ht
    choose C hC using hbd
    refine ⟨∑ i, |C i|, fun B hB t ht => ⟨ht.1, fun i => ?_⟩⟩
    have hCi : C i ≤ B :=
      (le_abs_self _).trans ((Finset.single_le_sum (fun k _ => abs_nonneg (C k))
        (Finset.mem_univ i)).trans hB)
    have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg (fun k _ => abs_nonneg (C k))) hB
    have hae : 0 < a + ε := by linarith
    have h2 := ht.2
    rw [one_div_mul_eq_div, ← Real.div_rpow hB0 hae.le,
      sq_le_rpow_iff _ _ (norm_nonneg _) (div_nonneg hB0 hae.le) j hj, le_div_iff₀ hae] at h2
    rcases le_or_gt R1 ‖t‖ with h | h
    · have := (hR0 i t ((hR1i i).trans h)).1
      have := hlc i
      have : 0 ≤ ‖t‖ ^ j := pow_nonneg (norm_nonneg _) _
      nlinarith
    · exact (hC i t h.le).trans hCi
  -- card monotonicity
  have card_le : ∀ {S T : Set ℂ}, T.Finite → S ⊆ T → (Nat.card S : ℝ) ≤ Nat.card T := by
    intro S T hT hST
    exact_mod_cast Nat.card_mono hT hST
  set c := κ * (1 / a ^ (2 / (j : ℝ))) with hc
  have hapow : 0 < a ^ (2 / (j : ℝ)) := Real.rpow_pos_of_pos ha _
  refine ⟨c, by positivity, hfin, ?_⟩
  rw [tendsto_order]
  -- continuity of ε ↦ κ / (a ± ε)^(2/j) at ε = 0
  have hcont : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun ε : ℝ => κ * (1 / (a + s * ε) ^ (2 / (j : ℝ)))) (𝓝 0) (𝓝 c) := by
    intro s _
    have h1 : Tendsto (fun ε : ℝ => a + s * ε) (𝓝 0) (𝓝 a) := by
      have := ((by fun_prop : Continuous (fun ε : ℝ => a + s * ε)).tendsto (0 : ℝ))
      rwa [mul_zero, add_zero] at this
    have h2 := (h1.rpow_const (Or.inl ha.ne') (p := 2 / (j : ℝ)))
    exact ((h2.inv₀ hapow.ne').const_mul κ).congr (fun ε => by simp [one_div])
      |>.trans (by rw [hc, one_div])
  constructor
  · intro l hl
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), l < κ * (1 / (a + 1 * ε) ^ (2 / (j : ℝ))) :=
      nhdsWithin_le_nhds ((hcont 1 (Or.inl rfl)).eventually (lt_mem_nhds hl))
    obtain ⟨ε, hεl, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [one_mul] at hεl
    have hε0' : (0 : ℝ) < ε := hε0
    have hae : 0 < (a + ε) ^ (2 / (j : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    obtain ⟨B1, hB1⟩ := lower ε hε0'
    have hlim := dcount_scaled ω κ hκ' (1 / (a + ε) ^ (2 / (j : ℝ))) (by positivity) j hj
    filter_upwards [hlim.eventually (lt_mem_nhds hεl), eventually_ge_atTop B1,
      eventually_gt_atTop (0 : ℝ)] with B hB hB1' hB0
    refine lt_of_lt_of_le hB ?_
    have hBp : 0 < B ^ (2 / (j : ℝ)) := Real.rpow_pos_of_pos hB0 _
    apply div_le_div_of_nonneg_right _ hBp.le
    exact card_le (hfin B) (hB1 B hB1')
  · intro l hl
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), κ * (1 / (a + (-1) * ε) ^ (2 / (j : ℝ))) < l :=
      nhdsWithin_le_nhds ((hcont (-1) (Or.inr rfl)).eventually (gt_mem_nhds hl))
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a :=
      nhdsWithin_le_nhds (gt_mem_nhds ha)
    obtain ⟨ε, ⟨hεl, hεa⟩, hε0⟩ := ((hev.and hsmall).and self_mem_nhdsWithin).exists
    have hε0' : (0 : ℝ) < ε := hε0
    have hεl' : κ * (1 / (a - ε) ^ (2 / (j : ℝ))) < l := by
      have : a + (-1) * ε = a - ε := by ring
      rwa [this] at hεl
    have hae : 0 < (a - ε) ^ (2 / (j : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    obtain ⟨B1, hB1⟩ := upper ε hε0' hεa
    have hlim := dcount_scaled ω κ hκ' (1 / (a - ε) ^ (2 / (j : ℝ))) (by positivity) j hj
    filter_upwards [hlim.eventually (gt_mem_nhds hεl'), eventually_ge_atTop B1,
      eventually_gt_atTop (0 : ℝ)] with B hB hB1' hB0
    refine lt_of_le_of_lt ?_ hB
    have hBp : 0 < B ^ (2 / (j : ℝ)) := Real.rpow_pos_of_pos hB0 _
    apply div_le_div_of_nonneg_right _ hBp.le
    exact card_le (disk_finite ω hω _) (hB1 B hB1')

end SurfaceImaginaryGrowth
