import Conjectures.TriangleLogSaving.Gi02.PriorBase

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Adapted from our verified GH08 Smooth, with telescoping endpoint corrections.
open Finset Filter Real DR AreaH
open scoped Topology Classical
namespace FArc

theorem approx (n : ℕ) (l u E R : ℝ) (f : ℝ → ℝ)
    (hl : 1/8 ≤ l) (hu : u ≤ 3/4) (hlu : l ≤ u) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hf : ContinuousOn f (Set.Icc l u))
    (hb : ∀ z ∈ Set.Icc l u, |f z| ≤ R)
    (hm : MonotoneOn f (Set.Icc l u) ∨ AntitoneOn f (Set.Icc l u))
    (hd : ∀ s t : ℝ, l ≤ s → s ≤ t → t ≤ u →
      |(∑ p ∈ layer n s t, 1/(p:ℝ)) - ∫ z in s..t, 1/z| ≤ E) :
    |(∑ p ∈ layer n l u, 1/(p:ℝ)*f (lv n p)) - ∫ z in l..u, (1/z)*f z| ≤ 4*R*E := by
  let W (a b : ℝ) := ∑ p ∈ layer n a b, 1/(p:ℝ)
  let D (a b : ℝ) := W a b - ∫ z in a..b, 1/z
  let F (a b : ℝ) := (∑ p ∈ layer n a b, 1/(p:ℝ)*f (lv n p)) - ∫ z in a..b, (1/z)*f z
  have hc : ContinuousOn (fun z : ℝ => 1/z) (Set.Icc l u) :=
    continuousOn_const.div continuousOn_id fun z hz => ne_of_gt (by
      change 0 < z
      linarith [hz.1])
  have splitSum (a m b : ℝ) (ham : a ≤ m) (hmb : m ≤ b) (g : ℕ → ℝ) :
      (∑ p ∈ layer n a b, g p) = (∑ p ∈ layer n a m, g p) + ∑ p ∈ layer n m b, g p := by
    simp only [layer, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split_ifs <;> grind
  have aux (η : ℝ) (hη : 0 < η) :
      |F l u - D l u * f l| ≤ (W l u + 8*(u-l))*η + E*|f u - f l| := by
    obtain ⟨h, hh, ho⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
    obtain ⟨k, hk⟩ := exists_nat_gt ((u-l)/h)
    suffices H : ∀ (j : ℕ) (a : ℝ), l ≤ a → a ≤ u → u-a ≤ j*h →
        |F a u - D a u * f a| ≤ (W a u + 8*(u-a))*η + E*|f u - f a| from
      H k l le_rfl hlu ((div_lt_iff₀ hh).mp hk).le
    intro j
    induction j with
    | zero =>
      intro a _ ha hj
      simp only [Nat.cast_zero, zero_mul] at hj
      obtain rfl : a = u := by linarith
      simp [F, D, W, layer, show ∀ p, ¬(a < lv n p ∧ lv n p ≤ a) from fun _ t => t.1.not_ge t.2]
    | succ j ih =>
      intro a ha hau hj
      rw [Nat.cast_succ, add_mul, one_mul] at hj
      let m := min (a + h) u
      have ham : a ≤ m := le_min (by linarith) hau
      have hmu : m ≤ u := min_le_right _ _
      have hm' : m ≤ a + h := min_le_left _ _
      have hj' : u - m ≤ j*h := by
        rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
        exact le_min (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      have ax : a ∈ Set.Icc l u := ⟨ha,hau⟩
      have mx : m ∈ Set.Icc l u := ⟨ha.trans ham,hmu⟩
      have ux : u ∈ Set.Icc l u := ⟨hlu, le_rfl⟩
      have osc (z : ℝ) (hz : z ∈ Set.Icc a m) : |f z - f a| ≤ η := by
        rw [← Real.dist_eq]
        apply ho z ⟨ha.trans hz.1,hz.2.trans hmu⟩ a ax
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
        linarith [hz.2]
      have hs : |(∑ p ∈ layer n a m, 1/(p:ℝ)*f (lv n p)) - W a m*f a| ≤ W a m*η := by
        unfold W
        rw [sum_mul, sum_mul, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro p hp
        obtain ⟨_, h1, h2⟩ := mem_filter.mp hp
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(p:ℝ))]
        exact mul_le_mul_of_nonneg_left (osc _ ⟨h1.le,h2⟩) (by positivity)
      have hsub := Set.Icc_subset_Icc ha hmu
      have hsub' := Set.Icc_subset_Icc mx.1 (le_refl u)
      have hi : |(∫ z in a..m, (1/z)*f z) - (∫ z in a..m, 1/z)*f a| ≤
          8*η*(m-a) := by
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
          (f := fun t => (1/t)*f t) (g := fun t => (1/t)*f a)
          (((hc.mul hf).mono hsub).intervalIntegrable_of_Icc ham)
          (((hc.mono hsub).mul continuousOn_const).intervalIntegrable_of_Icc ham),
          ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr ham)]
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro z hz
        rw [Set.uIoc_of_le ham] at hz
        have hz' : 0 < z := by linarith [hz.1]
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/z)]
        exact mul_le_mul ((div_le_iff₀ hz').mpr (by linarith [hz.1]))
          (osc _ ⟨hz.1.le,hz.2⟩) (abs_nonneg _) (by norm_num)
      have localE : |F a m - D a m * f a| ≤ W a m*η + 8*η*(m-a) := by
        unfold F D
        rw [sub_mul, sub_sub_sub_comm]
        exact (abs_sub _ _).trans (add_le_add hs hi)
      have dc : |D m u * (f m - f a)| ≤ E * |f m - f a| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hd m u mx.1 hmu le_rfl) (abs_nonneg _)
      have varEq : |f u - f a| = |f u - f m| + |f m - f a| := by
        rcases hm with h₁ | h₁
        · rw [abs_of_nonneg (sub_nonneg.mpr (h₁ ax ux hau)),
            abs_of_nonneg (sub_nonneg.mpr (h₁ mx ux hmu)),
            abs_of_nonneg (sub_nonneg.mpr (h₁ ax mx ham))]
          ring
        · rw [abs_of_nonpos (sub_nonpos.mpr (h₁ ax ux hau)),
            abs_of_nonpos (sub_nonpos.mpr (h₁ mx ux hmu)),
            abs_of_nonpos (sub_nonpos.mpr (h₁ ax mx ham))]
          ring
      have ws : W a u = W a m + W m u := splitSum a m u ham hmu _
      have ds : D a u = D a m + D m u := by
        unfold D
        rw [ws, ← intervalIntegral.integral_add_adjacent_intervals
          ((hc.mono hsub).intervalIntegrable_of_Icc ham)
          ((hc.mono hsub').intervalIntegrable_of_Icc hmu)]
        ring
      have fs : F a u = F a m + F m u := by
        unfold F
        rw [splitSum a m u ham hmu, ← intervalIntegral.integral_add_adjacent_intervals (f := fun z => (1/z)*f z)
          (((hc.mul hf).mono hsub).intervalIntegrable_of_Icc ham)
          (((hc.mul hf).mono hsub').intervalIntegrable_of_Icc hmu)]
        ring
      rw [ws, ds, fs, varEq]
      have ih' := ih m mx.1 hmu hj'
      rw [abs_le] at localE dc ih' ⊢
      constructor <;> linarith
  have hlim : |F l u - D l u * f l| ≤ E*|f u - f l| := by
    have ht : Tendsto (fun η : ℝ => (W l u + 8*(u-l))*η + E*|f u - f l|)
        (𝓝[>] 0) (𝓝 ((W l u + 8*(u-l))*0 + E*|f u - f l|)) :=
      (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
    simpa using ge_of_tendsto ht (eventually_mem_nhdsWithin.mono aux)
  have h1 := hb l ⟨le_rfl,hlu⟩
  have h2 := hb u ⟨hlu,le_rfl⟩
  have h3 : |D l u * f l| ≤ E * R := by
    rw [abs_mul]
    exact mul_le_mul (hd l u le_rfl hlu le_rfl) h1 (abs_nonneg _) he
  have h4 := hlim.trans (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add h2 h1)) he)
  change |F l u| ≤ _
  rw [abs_le] at h3 h4 ⊢
  have hpos : 0 ≤ R * E := mul_nonneg hr he
  constructor <;> linarith only [hpos, h3.1, h3.2, h4.1, h4.2]
end FArc
