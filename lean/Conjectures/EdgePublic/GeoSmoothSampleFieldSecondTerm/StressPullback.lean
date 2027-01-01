import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.StressIdentity
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.MI2CollarEnergy
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MQ2Theo

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# `(MT7)` Weighted Energy / Stress Bounds and `(MT8)` Pullback Energy Expansion

1. Elementary finite-grid summation bounds (`∑ 1/(1+m^2+n^2)^2 ≤ 16`,
   `∑ log(2(1+m^2+n^2))/(1+m^2+n^2)^2 ≤ 288`).
2. `(MT7a)` `mt7_matter_integral`: `∫_S η^2 e ≤ (256 C_mi2 / c_hull^2) * L / (h d^2)`
   via uniform square grid covering `S` and `mi2_energy_all_Q`.
3. `(MT7b)` `mt7_mag_integral`: `∫_Ω η^2 |M - M(z)| ≤ C * (log(2 + K d) + C') / (h d^2)`
   via uniform square grid and `mq2_pair_diff`.
4. `(MT8)` `mt8_pullback_energy`: pullback + flux-form hybrid energy bound with explicit
   `O(1)` error plus `C_rem * (1/2)^N` from finite Picard iteration `F = picardMap W1 W2 J (N + 1)`.
-/

/-- Finite-cover integral subadditivity for nonnegative functions. -/
lemma setIntegral_le_sum_of_subset_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) {A : Set ℂ} {B : ι → Set ℂ}
    {f : ℂ → ℝ} (hA : MeasurableSet A) (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hf_int : IntegrableOn f A) (hf_nn : ∀ x ∈ A, 0 ≤ f x)
    (hcov : A ⊆ ⋃ i ∈ s, B i) :
    ∫ x in A, f x ≤ ∑ i ∈ s, ∫ x in A ∩ B i, f x := by
  have hind_le : ∀ t : Finset ι, (∀ i ∈ t, MeasurableSet (B i)) →
      ∫ x in A ∩ (⋃ i ∈ t, B i), f x ≤ ∑ i ∈ t, ∫ x in A ∩ B i, f x := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert a t ha ih =>
      intro ht
      have hBa : MeasurableSet (B a) := ht a (Finset.mem_insert_self a t)
      have hBt : ∀ i ∈ t, MeasurableSet (B i) := fun i hi => ht i (Finset.mem_insert_of_mem hi)
      have hUt : MeasurableSet (⋃ i ∈ t, B i) :=
        Finset.measurableSet_biUnion t fun i hi => hBt i hi
      have hset : A ∩ (⋃ i ∈ insert a t, B i) = (A ∩ B a) ∪ (A ∩ (⋃ i ∈ t, B i)) := by
        ext x; simp [and_or_left]
      have h1 : Integrable ((A ∩ B a).indicator f) :=
        (integrable_indicator_iff (hA.inter hBa)).mpr (hf_int.mono_set Set.inter_subset_left)
      have h2 : Integrable ((A ∩ (⋃ i ∈ t, B i)).indicator f) :=
        (integrable_indicator_iff (hA.inter hUt)).mpr (hf_int.mono_set Set.inter_subset_left)
      have h3 : Integrable (((A ∩ B a) ∪ (A ∩ (⋃ i ∈ t, B i))).indicator f) :=
        (integrable_indicator_iff ((hA.inter hBa).union (hA.inter hUt))).mpr
          (hf_int.mono_set (Set.union_subset Set.inter_subset_left Set.inter_subset_left))
      have hpt : ∀ x, ((A ∩ B a) ∪ (A ∩ (⋃ i ∈ t, B i))).indicator f x ≤
          (A ∩ B a).indicator f x + (A ∩ (⋃ i ∈ t, B i)).indicator f x := fun x => by
        by_cases h1x : x ∈ A ∩ B a
        · by_cases h2x : x ∈ A ∩ (⋃ i ∈ t, B i)
          · rw [Set.indicator_of_mem (Or.inl h1x), Set.indicator_of_mem h1x, Set.indicator_of_mem h2x]
            linarith only [hf_nn x h1x.1]
          · rw [Set.indicator_of_mem (Or.inl h1x), Set.indicator_of_mem h1x, Set.indicator_of_notMem h2x, add_zero]
        · by_cases h2x : x ∈ A ∩ (⋃ i ∈ t, B i)
          · rw [Set.indicator_of_mem (Or.inr h2x), Set.indicator_of_notMem h1x, Set.indicator_of_mem h2x, zero_add]
          · rw [Set.indicator_of_notMem (by rintro (h | h) <;> contradiction),
                Set.indicator_of_notMem h1x, Set.indicator_of_notMem h2x, add_zero]
      have hstep : ∫ x in (A ∩ B a) ∪ (A ∩ (⋃ i ∈ t, B i)), f x ≤
          (∫ x in A ∩ B a, f x) + ∫ x in A ∩ (⋃ i ∈ t, B i), f x := by
        rw [← integral_indicator ((hA.inter hBa).union (hA.inter hUt)),
            ← integral_indicator (hA.inter hBa), ← integral_indicator (hA.inter hUt), ← integral_add h1 h2]
        exact integral_mono h3 (h1.add h2) hpt
      rw [hset, Finset.sum_insert ha]
      exact hstep.trans (add_le_add le_rfl (ih hBt))
  have heq : A ∩ (⋃ i ∈ s, B i) = A := Set.inter_eq_left.mpr hcov
  conv_lhs => rw [← heq]
  exact hind_le s hB

/-- Closed square grid cell of side `s` centered at `z + s * (p.1 + I * p.2)`. -/
def gridCenter (z : ℂ) (s : ℝ) (p : ℤ × ℤ) : ℂ :=
  z + (s : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))

def gridCell (z : ℂ) (s : ℝ) (p : ℤ × ℤ) : Set ℂ :=
  {x : ℂ | (p.1 : ℝ) * s - s / 2 ≤ x.re - z.re ∧ x.re - z.re ≤ (p.1 : ℝ) * s + s / 2 ∧
           (p.2 : ℝ) * s - s / 2 ≤ x.im - z.im ∧ x.im - z.im ≤ (p.2 : ℝ) * s + s / 2}

lemma measurableSet_gridCell (z : ℂ) (s : ℝ) (p : ℤ × ℤ) : MeasurableSet (gridCell z s p) := by
  have hc1 : Continuous (fun x : ℂ => x.re - z.re) := Complex.continuous_re.sub continuous_const
  have hc2 : Continuous (fun x : ℂ => x.im - z.im) := Complex.continuous_im.sub continuous_const
  have heq : gridCell z s p =
      {x : ℂ | (p.1 : ℝ) * s - s / 2 ≤ x.re - z.re} ∩
      ({x : ℂ | x.re - z.re ≤ (p.1 : ℝ) * s + s / 2} ∩
       ({x : ℂ | (p.2 : ℝ) * s - s / 2 ≤ x.im - z.im} ∩
        {x : ℂ | x.im - z.im ≤ (p.2 : ℝ) * s + s / 2})) := rfl
  rw [heq]
  exact (isClosed_le continuous_const hc1).measurableSet.inter
    ((isClosed_le hc1 continuous_const).measurableSet.inter
      ((isClosed_le continuous_const hc2).measurableSet.inter
        (isClosed_le hc2 continuous_const).measurableSet))

lemma gridCell_norm_sub_center {z : ℂ} {s : ℝ} (hs : 0 < s) (p : ℤ × ℤ) {x : ℂ} (hx : x ∈ gridCell z s p) :
    ‖x - gridCenter z s p‖ ≤ (3 / 4 : ℝ) * s := by
  have hre : |(x - gridCenter z s p).re| ≤ s / 2 := by
    have heq : (x - gridCenter z s p).re = (x.re - z.re) - (p.1 : ℝ) * s := by
      dsimp [gridCenter]; simp [Complex.mul_re]; ring
    rw [heq, abs_le]; exact ⟨by linarith only [hx.1], by linarith only [hx.2.1]⟩
  have him : |(x - gridCenter z s p).im| ≤ s / 2 := by
    have heq : (x - gridCenter z s p).im = (x.im - z.im) - (p.2 : ℝ) * s := by
      dsimp [gridCenter]; simp [Complex.mul_im]; ring
    rw [heq, abs_le]; exact ⟨by linarith only [hx.2.2.1], by linarith only [hx.2.2.2]⟩
  have hsq : ‖x - gridCenter z s p‖ ^ 2 ≤ ((3 / 4 : ℝ) * s) ^ 2 := by
    have hns : ‖x - gridCenter z s p‖ ^ 2 = |(x - gridCenter z s p).re| ^ 2 + |(x - gridCenter z s p).im| ^ 2 := by
      rw [sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns]
    have hr2 : |(x - gridCenter z s p).re| ^ 2 ≤ (s / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hre 2
    have hi2 : |(x - gridCenter z s p).im| ^ 2 ≤ (s / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) him 2
    nlinarith only [hr2, hi2, hs]
  have hnn : 0 ≤ (3 / 4 : ℝ) * s := by positivity
  nlinarith only [hsq, norm_nonneg (x - gridCenter z s p), hnn]

lemma gridCell_subset_ball {z : ℂ} {s : ℝ} (hs : 0 < s) (p : ℤ × ℤ) :
    gridCell z s p ⊆ Metric.ball (gridCenter z s p) s := fun x hx => by
  rw [Metric.mem_ball, dist_eq_norm]
  exact (gridCell_norm_sub_center hs p hx).trans_lt (by linarith only [hs])

lemma gridCenter_norm_sub {z : ℂ} {s : ℝ} (hs : 0 ≤ s) (p : ℤ × ℤ) :
    ‖gridCenter z s p - z‖ = s * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
  have heq : gridCenter z s p - z = (s : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) := by
    dsimp [gridCenter]; ring
  rw [heq, norm_mul, Complex.norm_of_nonneg hs]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

lemma exists_grid_cover {z : ℂ} {s : ℝ} (hs : 0 < s) {A : Set ℂ} (hA : Bornology.IsBounded A) :
    ∃ M : ℕ, A ⊆ ⋃ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M, gridCell z s p := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall z
  obtain ⟨M, hM⟩ := exists_nat_gt ((max R 0) / s + 2)
  refine ⟨M, fun x hx => ?_⟩
  have hxz : ‖x - z‖ ≤ max R 0 := (by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hx : ‖x - z‖ ≤ R).trans (le_max_left _ _)
  let m : ℤ := ⌊(x.re - z.re) / s + 1 / 2⌋
  let n : ℤ := ⌊(x.im - z.im) / s + 1 / 2⌋
  have hm_lo : (m : ℝ) * s - s / 2 ≤ x.re - z.re := by
    have h1 : (m : ℝ) ≤ (x.re - z.re) / s + 1 / 2 := Int.floor_le _
    have h2 := mul_le_mul_of_nonneg_right h1 hs.le
    rw [add_mul, div_mul_cancel₀ _ hs.ne'] at h2; linarith only [h2]
  have hm_hi : x.re - z.re ≤ (m : ℝ) * s + s / 2 := by
    have h1 : (x.re - z.re) / s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne'] at h2; linarith only [h2]
  have hn_lo : (n : ℝ) * s - s / 2 ≤ x.im - z.im := by
    have h1 : (n : ℝ) ≤ (x.im - z.im) / s + 1 / 2 := Int.floor_le _
    have h2 := mul_le_mul_of_nonneg_right h1 hs.le
    rw [add_mul, div_mul_cancel₀ _ hs.ne'] at h2; linarith only [h2]
  have hn_hi : x.im - z.im ≤ (n : ℝ) * s + s / 2 := by
    have h1 : (x.im - z.im) / s + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne'] at h2; linarith only [h2]
  have hre_bd : |x.re - z.re| ≤ max R 0 := by
    have := Complex.abs_re_le_norm (x - z); simpa using this.trans hxz
  have him_bd : |x.im - z.im| ≤ max R 0 := by
    have := Complex.abs_im_le_norm (x - z); simpa using this.trans hxz
  have hm_mem : m ∈ Finset.Icc (-(M : ℤ)) M := by
    rw [Finset.mem_Icc]
    have hm1 : -(max R 0 / s) - 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ max R 0 / s + 2 := by
      have h1 : (x.re - z.re) / s ≤ max R 0 / s := div_le_div_of_nonneg_right (abs_le.mp hre_bd).2 hs.le
      have h2 : -(max R 0 / s) ≤ (x.re - z.re) / s := by rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp hre_bd).1 hs.le
      exact ⟨by linarith only [Int.lt_floor_add_one ((x.re - z.re) / s + 1 / 2), h2],
        by linarith only [Int.floor_le ((x.re - z.re) / s + 1 / 2), h1]⟩
    exact ⟨by exact_mod_cast (by push_cast; linarith only [hm1.1, hM] : ((-(M : ℤ) : ℤ) : ℝ) ≤ (m : ℝ)),
      by exact_mod_cast (by push_cast; linarith only [hm1.2, hM] : (m : ℝ) ≤ ((M : ℤ) : ℝ))⟩
  have hn_mem : n ∈ Finset.Icc (-(M : ℤ)) M := by
    rw [Finset.mem_Icc]
    have hn1 : -(max R 0 / s) - 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ max R 0 / s + 2 := by
      have h1 : (x.im - z.im) / s ≤ max R 0 / s := div_le_div_of_nonneg_right (abs_le.mp him_bd).2 hs.le
      have h2 : -(max R 0 / s) ≤ (x.im - z.im) / s := by rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp him_bd).1 hs.le
      exact ⟨by linarith only [Int.lt_floor_add_one ((x.im - z.im) / s + 1 / 2), h2],
        by linarith only [Int.floor_le ((x.im - z.im) / s + 1 / 2), h1]⟩
    exact ⟨by exact_mod_cast (by push_cast; linarith only [hn1.1, hM] : ((-(M : ℤ) : ℤ) : ℝ) ≤ (n : ℝ)),
      by exact_mod_cast (by push_cast; linarith only [hn1.2, hM] : (n : ℝ) ≤ ((M : ℤ) : ℝ))⟩
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨(m, n), Finset.mem_product.mpr ⟨hm_mem, hn_mem⟩, hm_lo, hm_hi, hn_lo, hn_hi⟩

private lemma sum_nat_inv_one_add_sq_le (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ 5 / 2 := by
  induction M with
  | zero => simp; norm_num
  | succ n ih =>
    have hstep : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤
        5 / 2 - (if N = 0 then 3 / 2 else 1 / (N : ℝ)) := by
      intro N
      induction N with
      | zero => simp; norm_num
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        cases m with
        | zero => simp; norm_num
        | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte] at ihm ⊢
          have hm1 : (0 : ℝ) < (m' + 1 : ℕ) := by positivity
          have hm2 : (0 : ℝ) < (m' + 2 : ℕ) := by positivity
          have htel : (1 : ℝ) / (1 + ((m' + 2 : ℕ) : ℝ) ^ 2) ≤
              1 / ((m' + 1 : ℕ) : ℝ) - 1 / ((m' + 2 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ hm1.ne' hm2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; nlinarith only
          linarith only [ihm, htel]
    have h0 := hstep (n + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte] at h0
    have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith only [h0, hpos]

private lemma sum_Icc_even_le (f : ℝ → ℝ) (hf_even : ∀ x, f (-x) = f x) (hf_nn : ∀ x, 0 ≤ f x) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f (m : ℝ) ≤ 2 * ∑ k ∈ Finset.range (M + 1), f (k : ℝ) := by
  have hsplit : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f (m : ℝ) ≤
      (∑ k ∈ Finset.range (M + 1), f (k : ℝ)) + (∑ k ∈ Finset.range (M + 1), f (-(k : ℝ))) := by
    let S1 : Finset ℤ := (Finset.range (M + 1)).image (fun k : ℕ => (k : ℤ))
    let S2 : Finset ℤ := (Finset.range (M + 1)).image (fun k : ℕ => -(k : ℤ))
    have h1 : Finset.Icc (-(M : ℤ)) M ⊆ S1 ∪ S2 := fun m hm => by
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      by_cases h0 : 0 ≤ m
      · left; refine ⟨m.toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg h0⟩
        have : (m.toNat : ℤ) ≤ M := by rw [Int.toNat_of_nonneg h0]; exact hm.2
        omega
      · right; refine ⟨(-m).toNat, Finset.mem_range.mpr ?_, ?_⟩
        · have : ((-m).toNat : ℤ) ≤ M := by rw [Int.toNat_of_nonneg (by omega)]; omega
          omega
        · rw [Int.toNat_of_nonneg (by omega)]; omega
    have hunion : ∑ m ∈ S1 ∪ S2, f (m : ℝ) ≤ (∑ m ∈ S1, f (m : ℝ)) + ∑ m ∈ S2, f (m : ℝ) := by
      have hiu := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun m : ℤ => f (m : ℝ))
      have hnn : 0 ≤ ∑ m ∈ S1 ∩ S2, f (m : ℝ) := Finset.sum_nonneg fun _ _ => hf_nn _
      linarith only [hiu, hnn]
    calc ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f (m : ℝ)
        ≤ ∑ m ∈ S1 ∪ S2, f (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => hf_nn _
      _ ≤ (∑ m ∈ S1, f (m : ℝ)) + (∑ m ∈ S2, f (m : ℝ)) := hunion
      _ = (∑ k ∈ Finset.range (M + 1), f (k : ℝ)) + (∑ k ∈ Finset.range (M + 1), f (-(k : ℝ))) := by
          dsimp [S1, S2]
          rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
              Finset.sum_image (fun a _ b _ h => by exact_mod_cast (neg_inj.mp h))]
          simp
  have heq : ∑ k ∈ Finset.range (M + 1), f (-(k : ℝ)) = ∑ k ∈ Finset.range (M + 1), f (k : ℝ) :=
    Finset.sum_congr rfl fun k _ => hf_even _
  linarith only [hsplit, heq]

lemma sum_inv_one_add_sq_le (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (1 : ℝ) / (1 + (m : ℝ) ^ 2) ≤ 5 := by
  have h1 := sum_Icc_even_le (fun x => (1 : ℝ) / (1 + x ^ 2)) (fun x => by simp) (fun x => by positivity) M
  linarith only [h1, sum_nat_inv_one_add_sq_le M]

private lemma sum_nat_log_div_one_add_sq_le (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), Real.log (1 + (k : ℝ) ^ 2) / (1 + (k : ℝ) ^ 2) ≤ 17 := by
  have hstep : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), Real.log (1 + (k : ℝ) ^ 2) / (1 + (k : ℝ) ^ 2) ≤
      17 - (if N = 0 then 17 else 16 / Real.sqrt (N : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ]
      cases m with
      | zero =>
        simp only [Finset.sum_range_one, Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.cast_zero,
          Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.log_one, one_pow, Real.sqrt_one, div_one]
        have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h11 : (1 : ℝ) + 1 = 2 := by norm_num
        rw [h11]; linarith only [hl2]
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at ihm ⊢
        set a : ℝ := ((m' + 1 : ℕ) : ℝ)
        set b : ℝ := ((m' + 2 : ℕ) : ℝ)
        have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast Nat.succ_pos m'
        have ha_pos : 0 < a := by linarith only [ha]
        have hb : b = a + 1 := by dsimp [a, b]; push_cast; ring
        have hb_pos : 0 < b := by linarith only [ha_pos, hb]
        have hlog_bd : Real.log (1 + b ^ 2) ≤ 8 * Real.sqrt b := by
          have h1 : 1 + b ^ 2 ≤ (2 * b) ^ 2 := by nlinarith only [ha, hb]
          have h2 : Real.log (1 + b ^ 2) ≤ Real.log ((2 * b) ^ 2) := Real.log_le_log (by positivity) h1
          have h3 : Real.log ((2 * b) ^ 2) = 4 * Real.log (Real.sqrt (2 * b)) := by
            rw [Real.log_pow, Real.log_sqrt (by positivity)]; ring
          have h4 : Real.log (Real.sqrt (2 * b)) ≤ Real.sqrt (2 * b) := by
            linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * b))]
          have h5 : Real.sqrt (2 * b) ≤ 2 * Real.sqrt b := by
            rw [Real.sqrt_mul (by norm_num)]
            have hs2 : Real.sqrt 2 ≤ 2 := by
              rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
            exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg b)
          linarith only [h2, h3, h4, h5]
        have hterm : Real.log (1 + b ^ 2) / (1 + b ^ 2) ≤ 8 / (b * Real.sqrt b) := by
          calc Real.log (1 + b ^ 2) / (1 + b ^ 2)
              ≤ (8 * Real.sqrt b) / b ^ 2 :=
                div_le_div₀ (by positivity) hlog_bd (by positivity) (by linarith only)
            _ = 8 / (b * Real.sqrt b) := by
                have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
                field_simp [hb_pos.ne', hsb]
                rw [Real.sq_sqrt hb_pos.le]
        have htel : 8 / (b * Real.sqrt b) ≤ 16 / Real.sqrt a - 16 / Real.sqrt b := by
          have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
          have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
          rw [div_sub_div _ _ hsa.ne' hsb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          have hdiff : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = 1 := by
            have := Real.sq_sqrt hb_pos.le; have := Real.sq_sqrt ha_pos.le
            nlinarith only [this, ‹Real.sqrt b ^ 2 = b›, hb]
          have hsum_le : Real.sqrt b + Real.sqrt a ≤ 2 * Real.sqrt b := by
            have : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith only [hb])
            linarith only [this]
          have hlow : 1 / (2 * Real.sqrt b) ≤ Real.sqrt b - Real.sqrt a := by
            rw [div_le_iff₀ (by positivity)]
            have hnn : 0 ≤ Real.sqrt b - Real.sqrt a := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith only [hb]))
            nlinarith only [hdiff, hsum_le, hnn]
          have ha_le_b : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith only [hb])
          have hsqb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb_pos.le
          have hmul : 16 * Real.sqrt b - Real.sqrt a * 16 = 16 * (Real.sqrt b - Real.sqrt a) := by ring
          rw [hmul]
          have hkey : 8 * (Real.sqrt a * Real.sqrt b) ≤ 8 * b := by nlinarith only [ha_le_b, hsqb, hsa, hsb]
          have hkey2 : 8 * b ≤ 16 * (Real.sqrt b - Real.sqrt a) * (b * Real.sqrt b) := by
            have h1 := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ 16 * (b * Real.sqrt b))
            have h2 : 1 / (2 * Real.sqrt b) * (16 * (b * Real.sqrt b)) = 8 * b := by field_simp [hsb.ne']; ring
            linarith only [h1, h2]
          linarith only [hkey, hkey2]
        linarith only [ihm, hterm, htel]
  have h0 := hstep M
  by_cases hM : M = 0
  · subst hM; simp
  · simp only [hM, ↓reduceIte] at h0
    have hpos : (0 : ℝ) ≤ 16 / Real.sqrt (M : ℝ) := by positivity
    linarith only [h0, hpos]

lemma sum_log_div_one_add_sq_le (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, Real.log (1 + (m : ℝ) ^ 2) / (1 + (m : ℝ) ^ 2) ≤ 34 := by
  have h1 := sum_Icc_even_le (fun x => Real.log (1 + x ^ 2) / (1 + x ^ 2))
    (fun x => by simp)
    (fun x => div_nonneg (Real.log_nonneg (by linarith only [sq_nonneg x])) (by positivity)) M
  linarith only [h1, sum_nat_log_div_one_add_sq_le M]

lemma sum_grid_inv_sq_le (M : ℕ) :
    ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
      (1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 ≤ 25 := by
  have hpt : ∀ p : ℤ × ℤ, (1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 ≤
      ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2)) * ((1 : ℝ) / (1 + (p.2 : ℝ) ^ 2)) := fun p => by
    rw [div_mul_div_comm, one_mul]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    nlinarith only [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  calc _ ≤ ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
          ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2)) * ((1 : ℝ) / (1 + (p.2 : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = (∑ m ∈ Finset.Icc (-(M : ℤ)) M, (1 : ℝ) / (1 + (m : ℝ) ^ 2)) *
        (∑ n ∈ Finset.Icc (-(M : ℤ)) M, (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ 5 * 5 := mul_le_mul (sum_inv_one_add_sq_le M) (sum_inv_one_add_sq_le M)
        (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 25 := by norm_num

lemma sum_grid_log_inv_sq_le (M : ℕ) :
    ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
      Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 ≤ 365 := by
  have hpt : ∀ p : ℤ × ℤ,
      Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 ≤
      ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2)) * ((1 : ℝ) / (1 + (p.2 : ℝ) ^ 2)) +
      (Real.log (1 + (p.1 : ℝ) ^ 2) / (1 + (p.1 : ℝ) ^ 2)) * ((1 : ℝ) / (1 + (p.2 : ℝ) ^ 2)) +
      ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2)) * (Real.log (1 + (p.2 : ℝ) ^ 2) / (1 + (p.2 : ℝ) ^ 2)) := fun p => by
    have ha : 1 ≤ 1 + (p.1 : ℝ) ^ 2 := by linarith only [sq_nonneg (p.1 : ℝ)]
    have hb : 1 ≤ 1 + (p.2 : ℝ) ^ 2 := by linarith only [sq_nonneg (p.2 : ℝ)]
    have hle1 : 2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ 2 * ((1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2)) := by
      nlinarith only [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
    have hlog : Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ≤
        1 + Real.log (1 + (p.1 : ℝ) ^ 2) + Real.log (1 + (p.2 : ℝ) ^ 2) := by
      have h1 : Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ≤
          Real.log (2 * ((1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2))) := Real.log_le_log (by positivity) hle1
      have h2 : Real.log (2 * ((1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2))) =
          Real.log 2 + Real.log (1 + (p.1 : ℝ) ^ 2) + Real.log (1 + (p.2 : ℝ) ^ 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)]; ring
      have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h1, h2, hl2]
    have hden : (1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2) ≤ (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 := by
      nlinarith only [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
    have hln_nn : 0 ≤ 1 + Real.log (1 + (p.1 : ℝ) ^ 2) + Real.log (1 + (p.2 : ℝ) ^ 2) := by
      linarith only [Real.log_nonneg ha, Real.log_nonneg hb]
    calc Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2
        ≤ (1 + Real.log (1 + (p.1 : ℝ) ^ 2) + Real.log (1 + (p.2 : ℝ) ^ 2)) /
            ((1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2)) :=
          div_le_div₀ hln_nn hlog (by positivity) hden
      _ = _ := by field_simp [show 1 + (p.1 : ℝ) ^ 2 ≠ 0 by positivity, show 1 + (p.2 : ℝ) ^ 2 ≠ 0 by positivity]
  let S := Finset.Icc (-(M : ℤ)) M
  have hS1 := sum_inv_one_add_sq_le M
  have hS2 := sum_log_div_one_add_sq_le M
  have hS1_nn : 0 ≤ ∑ m ∈ S, (1 : ℝ) / (1 + (m : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
  have hS2_nn : 0 ≤ ∑ m ∈ S, Real.log (1 + (m : ℝ) ^ 2) / (1 + (m : ℝ) ^ 2) :=
    Finset.sum_nonneg fun m _ => div_nonneg (Real.log_nonneg (by linarith only [sq_nonneg (m : ℝ)])) (by positivity)
  calc _ ≤ ∑ p ∈ S ×ˢ S,
          (((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2)) * ((1 : ℝ) / (1 + (p.2 : ℝ) ^ 2)) +
           (Real.log (1 + (p.1 : ℝ) ^ 2) / (1 + (p.1 : ℝ) ^ 2)) * ((1 : ℝ) / (1 + (p.2 : ℝ) ^ 2)) +
           ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2)) * (Real.log (1 + (p.2 : ℝ) ^ 2) / (1 + (p.2 : ℝ) ^ 2))) :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = (∑ m ∈ S, (1 : ℝ) / (1 + (m : ℝ) ^ 2)) * (∑ n ∈ S, (1 : ℝ) / (1 + (n : ℝ) ^ 2)) +
        (∑ m ∈ S, Real.log (1 + (m : ℝ) ^ 2) / (1 + (m : ℝ) ^ 2)) * (∑ n ∈ S, (1 : ℝ) / (1 + (n : ℝ) ^ 2)) +
        (∑ m ∈ S, (1 : ℝ) / (1 + (m : ℝ) ^ 2)) * (∑ n ∈ S, Real.log (1 + (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ 5 * 5 + 34 * 5 + 5 * 34 := by
        have t1 := mul_le_mul hS1 hS1 hS1_nn (by norm_num)
        have t2 := mul_le_mul hS2 hS1 hS1_nn (by norm_num)
        have t3 := mul_le_mul hS1 hS2 hS2_nn (by norm_num)
        linarith only [t1, t2, t3]
    _ = 365 := by norm_num

/-- Universal `L^2` bound on `etaW z d h`: `∫_A η^2 ≤ 6400 π / (h^2 d^2)` for any bounded measurable `A`. -/
lemma integral_etaW_sq_le (z : ℂ) {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    {A : Set ℂ} (hA_m : MeasurableSet A) (hA_bd : Bornology.IsBounded A) :
    ∫ x in A, etaW z d h x ^ 2 ≤ 6400 * Real.pi / (h ^ 2 * d ^ 2) := by
  obtain ⟨M, hcov⟩ := exists_grid_cover (z := z) hd hA_bd
  have hcont : Continuous (fun x => etaW z d h x ^ 2) := by
    have hden : Continuous (fun x : ℂ => h * (d + ‖x - z‖) ^ 2) :=
      continuous_const.mul ((continuous_const.add (continuous_id.sub continuous_const).norm).pow 2)
    exact (continuous_const.div hden fun x => by
      have : 0 < d + ‖x - z‖ := by linarith only [hd, norm_nonneg (x - z)]
      positivity).pow 2
  have hint : IntegrableOn (fun x => etaW z d h x ^ 2) A := by
    obtain ⟨R, hR⟩ := hA_bd.subset_closedBall z
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall z R)).mono_set hR
  have hsum := setIntegral_le_sum_of_subset_biUnion _ hA_m
    (fun p _ => measurableSet_gridCell z d p) hint (fun _ _ => sq_nonneg _) hcov
  have hcell : ∀ p : ℤ × ℤ,
      ∫ x in A ∩ gridCell z d p, etaW z d h x ^ 2 ≤
        (256 * Real.pi / (h ^ 2 * d ^ 2)) * ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := fun p => by
    have hpt : ∀ x ∈ A ∩ gridCell z d p,
        etaW z d h x ^ 2 ≤ 256 / (h ^ 2 * d ^ 4 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := fun x hx => by
      have hxc := gridCell_norm_sub_center hd p hx.2
      have hcz := gridCenter_norm_sub (z := z) hd.le p
      have htri : ‖gridCenter z d p - z‖ ≤ ‖x - z‖ + ‖x - gridCenter z d p‖ := by
        calc ‖gridCenter z d p - z‖ = ‖(x - z) - (x - gridCenter z d p)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      have hr_lo : (d / 4) * (1 + Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ≤ d + ‖x - z‖ := by
        have h1 : d * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) - (3 / 4) * d ≤ ‖x - z‖ := by
          linarith only [htri, hcz, hxc]
        have hsq_nn : 0 ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := Real.sqrt_nonneg _
        nlinarith only [h1, hd, hsq_nn]
      have hsq_lo : (d / 4) ^ 2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ (d + ‖x - z‖) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hr_lo 2
        rw [mul_pow] at h1
        have h2 : 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (1 + Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ 2 := by
          have hs := Real.sq_sqrt (by positivity : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
          have hnn := Real.sqrt_nonneg ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
          nlinarith only [hs, hnn]
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
      have h4_lo : (d ^ 4 / 256) * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 ≤ (d + ‖x - z‖) ^ 4 := by
        have h1 := pow_le_pow_left₀ (by positivity) hsq_lo 2
        rw [mul_pow] at h1
        linarith only [h1]
      dsimp [etaW]
      rw [one_div, inv_pow, mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num, ← one_div]
      calc (1 : ℝ) / (h ^ 2 * (d + ‖x - z‖) ^ 4)
          ≤ 1 / (h ^ 2 * ((d ^ 4 / 256) * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left h4_lo (by positivity))
        _ = 256 / (h ^ 2 * d ^ 4 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
            field_simp [hh.ne', hd.ne', show 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0 by positivity]
    have hsub : A ∩ gridCell z d p ⊆ Metric.ball (gridCenter z d p) d :=
      Set.inter_subset_right.trans (gridCell_subset_ball hd p)
    have hvol_lt : volume (A ∩ gridCell z d p) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) (measure_ball_lt_top (μ := volume))
    have hm_set : MeasurableSet (A ∩ gridCell z d p) := hA_m.inter (measurableSet_gridCell z d p)
    have hmono := setIntegral_mono_on (hint.mono_set Set.inter_subset_left) (integrableOn_const hvol_lt.ne) hm_set hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
    have hvol_le : (volume (A ∩ gridCell z d p)).toReal ≤ d ^ 2 * Real.pi := by
      have h1 := ENNReal.toReal_mono (measure_ball_lt_top (μ := volume)).ne (measure_mono hsub)
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hd.le,
          ENNReal.coe_toReal] at h1
      exact h1
    refine hmono.trans ?_
    calc (volume (A ∩ gridCell z d p)).toReal *
            (256 / (h ^ 2 * d ^ 4 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2))
        ≤ (d ^ 2 * Real.pi) * (256 / (h ^ 2 * d ^ 4 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_right hvol_le (by positivity)
      _ = (256 * Real.pi / (h ^ 2 * d ^ 2)) * ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
          field_simp [hh.ne', hd.ne', show 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0 by positivity]
  calc ∫ x in A, etaW z d h x ^ 2
      ≤ ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
          (256 * Real.pi / (h ^ 2 * d ^ 2)) * ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) :=
        hsum.trans (Finset.sum_le_sum fun p _ => hcell p)
    _ = (256 * Real.pi / (h ^ 2 * d ^ 2)) *
          ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
            (1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (256 * Real.pi / (h ^ 2 * d ^ 2)) * 25 :=
        mul_le_mul_of_nonneg_left (sum_grid_inv_sq_le M) (by positivity)
    _ = 6400 * Real.pi / (h ^ 2 * d ^ 2) := by ring

/-- `(MT7a)` Weighted matter energy bound on `S ⊆ Ω` using `mi2_energy_all_Q` on a uniform grid. -/
lemma mt7_matter_integral {Ω : Set ℂ} (hΩ : SmoothDom Ω) {C_g C_t c_hull : ℝ}
    (hCg : 0 < C_g) (hCt : 1 ≤ C_t) (hch_pos : 0 < c_hull) (hch_le : c_hull ≤ 1 / 8) :
    ∃ C_mt7a : ℝ, 1 ≤ C_mt7a ∧
      ∀ {K h d : ℝ} {U : Field} {z : ℂ} {S : Set ℂ},
        1 ≤ K → 0 < h → 0 < d →
        max 2 (Real.log (K / Real.sqrt h)) ≤ h →
        Real.sqrt (max 2 (Real.log (K / Real.sqrt h))) ≤ Real.sqrt h * (c_hull * d / 4) →
        Real.sqrt h * (c_hull * d / 4) ≤ C_t * Real.sqrt (max 2 (Real.log (K / Real.sqrt h))) →
        hMin Ω K h U →
        (∀ w ∈ closure Ω, ‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2 ≤ (C_g * K) ^ 2) →
        (∀ w ∈ closure Ω, h / 2 ≤ B U w ∧ B U w ≤ 2 * h) →
        S ⊆ Ω → MeasurableSet S →
        (∀ x ∈ S, Metric.closedBall x (c_hull * d) ⊆ Ω) →
        ∫ x in S, etaW z d h x ^ 2 * matterDens K U x ≤
          C_mt7a * max 2 (Real.log (K / Real.sqrt h)) / (h * d ^ 2) := by
  obtain ⟨C_mi2, hCmi2_1, hmi2⟩ := mi2_energy_all_Q hΩ hCg hCt
  refine ⟨400 * C_mi2 / c_hull ^ 2, ?_, ?_⟩
  · have hch2 : c_hull ^ 2 ≤ 1 := by nlinarith only [hch_pos, hch_le]
    rw [one_le_div (by positivity)]; nlinarith only [hCmi2_1, hch2]
  intro K h d U z S hK hh hd hLh ht_lo ht_hi hm hgrad hBbd hSΩ hS_m hclear
  set R : ℝ := c_hull * d / 4
  have hR_pos : 0 < R := by positivity
  have hR_le : R ≤ d / 32 := by dsimp [R]; nlinarith only [hch_le, hd]
  have hS_bd : Bornology.IsBounded S := (hΩ.2.2.1.isBounded).subset (hSΩ.trans subset_closure)
  obtain ⟨M, hcov⟩ := exists_grid_cover (z := z) hR_pos hS_bd
  have hη_cont : Continuous (fun x => etaW z d h x ^ 2) := by
    have hden : Continuous (fun x : ℂ => h * (d + ‖x - z‖) ^ 2) :=
      continuous_const.mul ((continuous_const.add (continuous_id.sub continuous_const).norm).pow 2)
    exact (continuous_const.div hden fun x => by
      have : 0 < d + ‖x - z‖ := by linarith only [hd, norm_nonneg (x - z)]
      positivity).pow 2
  have hint : IntegrableOn (fun x => etaW z d h x ^ 2 * matterDens K U x) S :=
    (intOn_of_contOn_compact hΩ.2.2.1 (hη_cont.mul (contDiff_matterDens (K := K) hm.1).continuous).continuousOn).mono_set hSΩ
  have hsum := setIntegral_le_sum_of_subset_biUnion _ hS_m
    (fun p _ => measurableSet_gridCell z R p) hint
    (fun x _ => mul_nonneg (sq_nonneg _) (matterDens_nonneg K U x)) hcov
  set L : ℝ := max 2 (Real.log (K / Real.sqrt h))
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hcell : ∀ p : ℤ × ℤ,
      ∫ x in S ∩ gridCell z R p, etaW z d h x ^ 2 * matterDens K U x ≤
        (C_mi2 * L / (h * R ^ 2)) * ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := fun p => by
    by_cases hne : (S ∩ gridCell z R p).Nonempty
    · obtain ⟨x₀, hx₀S, hx₀c⟩ := hne
      have h2R_sub : Metric.closedBall (gridCenter z R p) (2 * R) ⊆ Ω := fun w hw => by
        have hw' : ‖w - gridCenter z R p‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have hxc := gridCell_norm_sub_center hR_pos p hx₀c
        have hwx : ‖w - x₀‖ ≤ c_hull * d := by
          calc ‖w - x₀‖ = ‖(w - gridCenter z R p) - (x₀ - gridCenter z R p)‖ := by congr 1; ring
            _ ≤ ‖w - gridCenter z R p‖ + ‖x₀ - gridCenter z R p‖ := norm_sub_le _ _
            _ ≤ 2 * R + (3 / 4) * R := by linarith only [hw', hxc]
            _ ≤ c_hull * d := by
                have hcd : 0 < c_hull * d := mul_pos hch_pos hd
                dsimp [R]; linarith only [hcd]
        exact hclear x₀ hx₀S (by simpa [Metric.mem_closedBall, dist_eq_norm] using hwx)
      have hη_pt : ∀ x ∈ S ∩ gridCell z R p,
          etaW z d h x ^ 2 ≤ 1 / (h ^ 2 * R ^ 4 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := fun x hx => by
        have hxc := gridCell_norm_sub_center hR_pos p hx.2
        have hcz := gridCenter_norm_sub (z := z) hR_pos.le p
        have htri : ‖gridCenter z R p - z‖ ≤ ‖x - z‖ + ‖x - gridCenter z R p‖ := by
          calc ‖gridCenter z R p - z‖ = ‖(x - z) - (x - gridCenter z R p)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        have hr_lo : R * (1 + Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ≤ d + ‖x - z‖ := by
          have h1 : R * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) - (3 / 4) * R ≤ ‖x - z‖ := by
            linarith only [htri, hcz, hxc]
          linarith only [h1, hR_le, hR_pos]
        have hsq_lo : R ^ 2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ (d + ‖x - z‖) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hr_lo 2
          rw [mul_pow] at h1
          have h2 : 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (1 + Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ 2 := by
            have hs := Real.sq_sqrt (by positivity : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
            have hnn := Real.sqrt_nonneg ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
            nlinarith only [hs, hnn]
          exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
        have h4_lo : R ^ 4 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 ≤ (d + ‖x - z‖) ^ 4 := by
          have h1 := pow_le_pow_left₀ (by positivity) hsq_lo 2
          rw [mul_pow] at h1
          linarith only [h1]
        dsimp [etaW]
        rw [one_div, inv_pow, mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num, ← one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4_lo (by positivity))
      let W : ℝ := 1 / (h ^ 2 * R ^ 4 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)
      have hmat_le : ∀ x : ℂ, matterDens K U x ≤ ‖covX U x‖ ^ 2 + ‖covY U x‖ ^ 2 + K ^ 2 * (1 - ‖U.1 x‖ ^ 2) ^ 2 := fun x => by
        dsimp [matterDens]
        have h1 : 0 ≤ ‖covX U x‖ ^ 2 := sq_nonneg _
        have h2 : 0 ≤ ‖covY U x‖ ^ 2 := sq_nonneg _
        have h3 : 0 ≤ K ^ 2 * (1 - ‖U.1 x‖ ^ 2) ^ 2 := by positivity
        linarith only [h1, h2, h3]
      have hcont_full : Continuous (fun x => ‖covX U x‖ ^ 2 + ‖covY U x‖ ^ 2 + K ^ 2 * (1 - ‖U.1 x‖ ^ 2) ^ 2) :=
        (((contDiff_covX hm.1).continuous.norm.pow 2).add ((contDiff_covY hm.1).continuous.norm.pow 2)).add
          (continuous_const.mul ((continuous_const.sub (hm.1.1.continuous.norm.pow 2)).pow 2))
      have hint_ball : IntegrableOn (fun x => ‖covX U x‖ ^ 2 + ‖covY U x‖ ^ 2 + K ^ 2 * (1 - ‖U.1 x‖ ^ 2) ^ 2)
          (Metric.ball (gridCenter z R p) R) :=
        (hcont_full.continuousOn.integrableOn_compact (isCompact_closedBall _ R)).mono_set Metric.ball_subset_closedBall
      have hsub : S ∩ gridCell z R p ⊆ Metric.ball (gridCenter z R p) R :=
        Set.inter_subset_right.trans (gridCell_subset_ball hR_pos p)
      have hstep1 : ∫ x in S ∩ gridCell z R p, etaW z d h x ^ 2 * matterDens K U x ≤
          ∫ x in S ∩ gridCell z R p, W * (‖covX U x‖ ^ 2 + ‖covY U x‖ ^ 2 + K ^ 2 * (1 - ‖U.1 x‖ ^ 2) ^ 2) :=
        setIntegral_mono_on (hint.mono_set Set.inter_subset_left) ((hint_ball.mono_set hsub).const_mul W)
          (hS_m.inter (measurableSet_gridCell z R p)) fun x hx =>
            mul_le_mul (hη_pt x hx) (hmat_le x) (matterDens_nonneg K U x) (by positivity)
      rw [integral_const_mul] at hstep1
      have hstep2 : ∫ x in S ∩ gridCell z R p,
            (‖covX U x‖ ^ 2 + ‖covY U x‖ ^ 2 + K ^ 2 * (1 - ‖U.1 x‖ ^ 2) ^ 2) ≤
          ∫ x in Metric.ball (gridCenter z R p) R,
            (‖covX U x‖ ^ 2 + ‖covY U x‖ ^ 2 + K ^ 2 * (1 - ‖U.1 x‖ ^ 2) ^ 2) :=
        setIntegral_mono_set hint_ball (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hsub)
      have hmi2_p := hmi2 hK hh hR_pos hLh ht_lo ht_hi hm h2R_sub hgrad
        (fun w hw => hBbd w (subset_closure (h2R_sub hw)))
      calc ∫ x in S ∩ gridCell z R p, etaW z d h x ^ 2 * matterDens K U x
          ≤ W * (C_mi2 * L * (h * R ^ 2)) :=
            hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hmi2_p) (by positivity))
        _ = (C_mi2 * L / (h * R ^ 2)) * ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
            dsimp [W]; field_simp [hh.ne', hR_pos.ne', show 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0 by positivity]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, setIntegral_empty]
      have : 0 ≤ C_mi2 := by linarith only [hCmi2_1]
      positivity
  calc ∫ x in S, etaW z d h x ^ 2 * matterDens K U x
      ≤ ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
          (C_mi2 * L / (h * R ^ 2)) * ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) :=
        hsum.trans (Finset.sum_le_sum fun p _ => hcell p)
    _ = (C_mi2 * L / (h * R ^ 2)) *
          ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
            (1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (C_mi2 * L / (h * R ^ 2)) * 25 :=
        mul_le_mul_of_nonneg_left (sum_grid_inv_sq_le M) (div_nonneg (mul_nonneg (by linarith only [hCmi2_1]) hL_pos.le) (by positivity))
    _ = (400 * C_mi2 / c_hull ^ 2) * L / (h * d ^ 2) := by
        dsimp [R]; field_simp [hh.ne', hd.ne', hch_pos.ne']; ring

/-- `(MT7b)` Weighted magnetic-stress oscillation bound on `Ω` via `mq2_pair_diff` and a uniform grid. -/
lemma mt7_mag_integral {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {C_g C_r : ℝ} (hCg : 0 < C_g) (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    {K h d : ℝ} (hK : 1 ≤ K) (hh : 0 < h) (hd : 0 < d)
    {U : Field} (hm : hMin Ω K h U)
    (hgrad : ∀ w ∈ closure Ω, ‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2 ≤ (C_g * K) ^ 2)
    {z : ℂ} (hz : z ∈ closure Ω) :
    let C_q : ℝ := 16 * C_r ^ 2 + 14 * C_r * C_g + 4 * C_g + 22
    ∫ x in Ω, etaW z d h x ^ 2 * |magStress h U x - magStress h U z| ≤
      512 * Real.pi * (25 * (Real.log (2 + K * d) + C_q) + 365) / (h * d ^ 2) := by
  dsimp only
  set C_q : ℝ := 16 * C_r ^ 2 + 14 * C_r * C_g + 4 * C_g + 22
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hBbd := hB_bounds hΩ hK_pos hh hm
  have hmq2 := mq2_pair_diff hΩ hCg hCr_pos hCr hK hm hgrad
  obtain ⟨M, hcov⟩ := exists_grid_cover (z := z) hd (hΩ.2.2.1.isBounded.subset subset_closure)
  have hη_cont : Continuous (fun x => etaW z d h x ^ 2) := by
    have hden : Continuous (fun x : ℂ => h * (d + ‖x - z‖) ^ 2) :=
      continuous_const.mul ((continuous_const.add (continuous_id.sub continuous_const).norm).pow 2)
    exact (continuous_const.div hden fun x => by
      have : 0 < d + ‖x - z‖ := by linarith only [hd, norm_nonneg (x - z)]
      positivity).pow 2
  have hM_cont : Continuous (fun x => |magStress h U x - magStress h U z|) := by
    have hmc : Continuous (magStress h U) :=
      (((contDiff_B hm.1).continuous.sub continuous_const).mul (contDiff_B hm.1).continuous).sub
        ((((contDiff_B hm.1).continuous.sub continuous_const).pow 2).div_const 2)
    exact (hmc.sub continuous_const).abs
  have hint : IntegrableOn (fun x => etaW z d h x ^ 2 * |magStress h U x - magStress h U z|) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (hη_cont.mul hM_cont).continuousOn
  have hsum := setIntegral_le_sum_of_subset_biUnion _ hΩ.1.measurableSet
    (fun p _ => measurableSet_gridCell z d p) hint
    (fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) hcov
  have hlogKd_nn : 0 ≤ Real.log (2 + K * d) := Real.log_nonneg (by nlinarith only [hK_pos, hd])
  have hCq_nn : 0 ≤ C_q := by dsimp [C_q]; positivity
  have hcell : ∀ p : ℤ × ℤ,
      ∫ x in Ω ∩ gridCell z d p, etaW z d h x ^ 2 * |magStress h U x - magStress h U z| ≤
        (512 * Real.pi / (h * d ^ 2)) *
          ((Real.log (2 + K * d) + C_q) * ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) +
           Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := fun p => by
    have hpt : ∀ x ∈ Ω ∩ gridCell z d p,
        etaW z d h x ^ 2 * |magStress h U x - magStress h U z| ≤
          (512 / (h * d ^ 4)) *
            ((Real.log (2 + K * d) + C_q) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 +
             Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := fun x hx => by
      have hxc := gridCell_norm_sub_center hd p hx.2
      have hcz := gridCenter_norm_sub (z := z) hd.le p
      have htri_lo : ‖gridCenter z d p - z‖ ≤ ‖x - z‖ + ‖x - gridCenter z d p‖ := by
        calc ‖gridCenter z d p - z‖ = ‖(x - z) - (x - gridCenter z d p)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      have htri_hi : ‖x - z‖ ≤ ‖x - gridCenter z d p‖ + ‖gridCenter z d p - z‖ := by
        calc ‖x - z‖ = ‖(x - gridCenter z d p) + (gridCenter z d p - z)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have hη_bd : etaW z d h x ^ 2 ≤ 256 / (h ^ 2 * d ^ 4 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
        have hr_lo : (d / 4) * (1 + Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ≤ d + ‖x - z‖ := by
          have h1 : d * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) - (3 / 4) * d ≤ ‖x - z‖ := by
            linarith only [htri_lo, hcz, hxc]
          have hsq_nn := Real.sqrt_nonneg ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
          nlinarith only [h1, hd, hsq_nn]
        have hsq_lo : (d / 4) ^ 2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ (d + ‖x - z‖) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hr_lo 2
          rw [mul_pow] at h1
          have h2 : 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (1 + Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ 2 := by
            have hs := Real.sq_sqrt (by positivity : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
            have hnn := Real.sqrt_nonneg ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
            nlinarith only [hs, hnn]
          exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
        have h4_lo : (d ^ 4 / 256) * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 ≤ (d + ‖x - z‖) ^ 4 := by
          have h1 := pow_le_pow_left₀ (by positivity) hsq_lo 2
          rw [mul_pow] at h1; linarith only [h1]
        dsimp [etaW]
        rw [one_div, inv_pow, mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num, ← one_div]
        calc (1 : ℝ) / (h ^ 2 * (d + ‖x - z‖) ^ 4)
            ≤ 1 / (h ^ 2 * ((d ^ 4 / 256) * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left h4_lo (by positivity))
          _ = 256 / (h ^ 2 * d ^ 4 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
              field_simp [hh.ne', hd.ne', show 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0 by positivity]
      have hM_bd : |magStress h U x - magStress h U z| ≤
          2 * h * (Real.log (2 + K * d) + C_q + Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
        rw [magStress_sub, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hBx := hBbd x (subset_closure hx.1)
        have hBz := hBbd z hz
        have hsumB : |B U x + B U z| ≤ 4 * h := by
          rw [abs_of_nonneg (by linarith only [hBx.1, hBz.1])]; linarith only [hBx.2, hBz.2]
        have hdiffB := hmq2 x (subset_closure hx.1) z hz
        have hlog_split : Real.log (2 + K * ‖x - z‖) ≤
            Real.log (2 + K * d) + Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
          have hr_hi : 1 + ‖x - z‖ / d ≤ 2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
            have h1 : ‖x - z‖ / d ≤ 3 / 4 + Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
              rw [div_le_iff₀ hd]; linarith only [htri_hi, hxc, hcz]
            have h2 : Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ 1 / 4 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
              have hs := Real.sq_sqrt (by positivity : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
              nlinarith only [hs, sq_nonneg (Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) - 1 / 2)]
            linarith only [h1, h2, sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
          have hprod : 2 + K * ‖x - z‖ ≤ (2 + K * d) * (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
            have h1 : 2 + K * ‖x - z‖ ≤ (2 + K * d) * (1 + ‖x - z‖ / d) := by
              have heq : (2 + K * d) * (1 + ‖x - z‖ / d) = 2 + K * ‖x - z‖ + (K * d + 2 * ‖x - z‖ / d) := by
                field_simp [hd.ne']; ring
              rw [heq]; have : 0 ≤ K * d + 2 * ‖x - z‖ / d := by positivity
              linarith only [this]
            exact h1.trans (mul_le_mul_of_nonneg_left hr_hi (by positivity))
          calc Real.log (2 + K * ‖x - z‖)
              ≤ Real.log ((2 + K * d) * (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
                Real.log_le_log (by positivity) hprod
            _ = Real.log (2 + K * d) + Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) :=
                Real.log_mul (by positivity) (by positivity)
        have hdiff_le : |B U x - B U z| ≤ Real.log (2 + K * d) + C_q + Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
          linarith only [hdiffB, hlog_split]
        have h1 := mul_le_mul hdiff_le hsumB (abs_nonneg _)
          (by linarith only [hlogKd_nn, hCq_nn, Real.log_nonneg (by linarith only [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)] : (1 : ℝ) ≤ 2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))])
        linarith only [h1]
      calc etaW z d h x ^ 2 * |magStress h U x - magStress h U z|
          ≤ (256 / (h ^ 2 * d ^ 4 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)) *
              (2 * h * (Real.log (2 + K * d) + C_q + Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))) :=
            mul_le_mul hη_bd hM_bd (abs_nonneg _) (by positivity)
        _ = (512 / (h * d ^ 4)) *
              ((Real.log (2 + K * d) + C_q) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 +
               Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
            field_simp [hh.ne', hd.ne', show 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0 by positivity]; ring
    have hsub : Ω ∩ gridCell z d p ⊆ Metric.ball (gridCenter z d p) d :=
      Set.inter_subset_right.trans (gridCell_subset_ball hd p)
    have hvol_lt : volume (Ω ∩ gridCell z d p) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) (measure_ball_lt_top (μ := volume))
    have hm_set : MeasurableSet (Ω ∩ gridCell z d p) := hΩ.1.measurableSet.inter (measurableSet_gridCell z d p)
    have hmono := setIntegral_mono_on (hint.mono_set Set.inter_subset_left) (integrableOn_const hvol_lt.ne) hm_set hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
    have hvol_le : (volume (Ω ∩ gridCell z d p)).toReal ≤ d ^ 2 * Real.pi := by
      have h1 := ENNReal.toReal_mono (measure_ball_lt_top (μ := volume)).ne (measure_mono hsub)
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hd.le,
          ENNReal.coe_toReal] at h1
      exact h1
    have hnn_rhs : 0 ≤ (512 / (h * d ^ 4)) *
        ((Real.log (2 + K * d) + C_q) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 +
         Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
      have hl_nn : 0 ≤ Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) :=
        Real.log_nonneg (by linarith only [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)])
      positivity
    refine hmono.trans ?_
    calc (volume (Ω ∩ gridCell z d p)).toReal * _
        ≤ (d ^ 2 * Real.pi) * _ := mul_le_mul_of_nonneg_right hvol_le hnn_rhs
      _ = (512 * Real.pi / (h * d ^ 2)) *
            ((Real.log (2 + K * d) + C_q) * ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) +
             Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
          field_simp [hh.ne', hd.ne', show 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0 by positivity]
  let B := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M
  calc ∫ x in Ω, etaW z d h x ^ 2 * |magStress h U x - magStress h U z|
      ≤ ∑ p ∈ B, (512 * Real.pi / (h * d ^ 2)) *
          ((Real.log (2 + K * d) + C_q) * ((1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) +
           Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) :=
        hsum.trans (Finset.sum_le_sum fun p _ => hcell p)
    _ = (512 * Real.pi / (h * d ^ 2)) *
          ((Real.log (2 + K * d) + C_q) * (∑ p ∈ B, (1 : ℝ) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) +
           ∑ p ∈ B, Real.log (2 * (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (512 * Real.pi / (h * d ^ 2)) * ((Real.log (2 + K * d) + C_q) * 25 + 365) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (sum_grid_inv_sq_le M) (by linarith only [hlogKd_nn, hCq_nn]))
          (sum_grid_log_inv_sq_le M)) (by positivity)
    _ = 512 * Real.pi * (25 * (Real.log (2 + K * d) + C_q) + 365) / (h * d ^ 2) := by ring

/-- Change-of-variables corollary `∫_Ω f x = ∫_Ω jacDet G y * f (G y)` for `G = picardInv`. -/
lemma integral_eq_picardInv_change {z : ℂ} {d h : ℝ} {S Ω : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) (hΩ_m : MeasurableSet Ω) (hSΩ : S ⊆ Ω)
    (f : ℂ → ℝ) :
    ∫ x in Ω, f x = ∫ y in Ω, jacDet (picardInv W1 W2 J (k + 1)) y * f (picardInv W1 W2 J (k + 1) y) := by
  let F := picardMap W1 W2 J (k + 1)
  let G := picardInv W1 W2 J (k + 1)
  have hcv := picardMap_integral_change H (k + 1) hΩ_m hSΩ (fun y => jacDet G y * f (G y))
  rw [hcv]
  refine setIntegral_congr_fun hΩ_m fun x _ => ?_
  have hdetG := (picardInv_mt5_bounds H k (F x)).2.1
  have hGF : G (F x) = x := picardInv_left_inv H (k + 1) x
  have hdetF_pos : 0 < jacDet F x := by linarith only [(picardMap_jacDet_pos H (k + 1) x).1]
  dsimp only [F, G] at hdetG hGF hdetF_pos ⊢
  rw [hdetG, hGF, ← mul_assoc, mul_inv_cancel₀ hdetF_pos.ne', one_mul]

/-- Helper: outside a closed `S`, `W1`, `W2` and their first partials vanish, and `F = id`, `DF = I`, `jacDet G = 1`. -/
private lemma picard_id_derivs_outside {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) (hS_cl : IsClosed S) {y : ℂ} (hy : y ∉ S) :
    let F := picardMap W1 W2 J (k + 1)
    let G := picardInv W1 W2 J (k + 1)
    dx W1 y = 0 ∧ dy W1 y = 0 ∧ dx W2 y = 0 ∧ dy W2 y = 0 ∧
    G y = y ∧ D11 F y = 1 ∧ D12 F y = 0 ∧ D21 F y = 0 ∧ D22 F y = 1 ∧ jacDet G y = 1 := by
  dsimp only
  have hopen : IsOpen Sᶜ := hS_cl.isOpen_compl
  have hnhds : Sᶜ ∈ 𝓝 y := hopen.mem_nhds hy
  have hW1_ev : W1 =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem hnhds fun u hu => (H.hzero_out u hu).1
  have hW2_ev : W2 =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem hnhds fun u hu => (H.hzero_out u hu).2.1
  have hF_ev : picardMap W1 W2 J (k + 1) =ᶠ[𝓝 y] id :=
    Filter.eventually_of_mem hnhds fun u hu => picardF_fixed_out H (k + 1) 1 hu
  have hre_ev : (fun u => (picardMap W1 W2 J (k + 1) u).re) =ᶠ[𝓝 y] fun u => u.re :=
    hF_ev.mono fun u hu => by simp [hu]
  have him_ev : (fun u => (picardMap W1 W2 J (k + 1) u).im) =ᶠ[𝓝 y] fun u => u.im :=
    hF_ev.mono fun u hu => by simp [hu]
  have hdx_eq : ∀ {f g : ℂ → ℝ}, f =ᶠ[𝓝 y] g → dx f y = dx g y := fun {f g} hev => by
    have hc : ContinuousAt (fun s : ℝ => y + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
    dsimp [dx]; exact (hev.comp_tendsto (by simpa using hc.tendsto)).deriv_eq
  have hdy_eq : ∀ {f g : ℂ → ℝ}, f =ᶠ[𝓝 y] g → dy f y = dy g y := fun {f g} hev => by
    have hc : ContinuousAt (fun s : ℝ => y + Complex.I * (s : ℂ)) 0 :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    dsimp [dy]; exact (hev.comp_tendsto (by simpa using hc.tendsto)).deriv_eq
  have hD11 : D11 (picardMap W1 W2 J (k + 1)) y = 1 := by
    dsimp [D11]; rw [hdx_eq hre_ev]; exact (D_id y).1
  have hD12 : D12 (picardMap W1 W2 J (k + 1)) y = 0 := by
    dsimp [D12]; rw [hdy_eq hre_ev]; exact (D_id y).2.1
  have hD21 : D21 (picardMap W1 W2 J (k + 1)) y = 0 := by
    dsimp [D21]; rw [hdx_eq him_ev]; exact (D_id y).2.2.1
  have hD22 : D22 (picardMap W1 W2 J (k + 1)) y = 1 := by
    dsimp [D22]; rw [hdy_eq him_ev]; exact (D_id y).2.2.2
  have hGy : picardInv W1 W2 J (k + 1) y = y := picardInv_fixed_out H (k + 1) hy
  have hdetG : jacDet (picardInv W1 W2 J (k + 1)) y = 1 := by
    rw [(picardInv_mt5_bounds H k y).2.1, hGy]
    dsimp [jacDet]; rw [hD11, hD12, hD21, hD22]; norm_num
  exact ⟨dx_zero_of_ev_zero hW1_ev, dy_zero_of_ev_zero hW1_ev,
    dx_zero_of_ev_zero hW2_ev, dy_zero_of_ev_zero hW2_ev,
    hGy, hD11, hD12, hD21, hD22, hdetG⟩

/-- `(MT8)` Hybrid pullback-plus-flux-form energy bound for every finite Picard step `N : ℕ`. -/
theorem mt8_pullback_energy {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {z z_far : ℂ} {d r_far h m K M_B E_mat E_mag : ℝ} {S : Set ℂ} {C_W C_J : ℝ}
    {W1 W2 J : ℂ → ℝ} {U : Field}
    (H : TransportHyp z d h S C_W C_J W1 W2 J)
    (hSΩ : S ⊆ Ω) (hS_cl : IsClosed S)
    (hK : 1 ≤ K) (hm : hMin Ω K h U)
    (_hMB_nn : 0 ≤ M_B) (hMB : ∀ w ∈ closure Ω, |B U w - h| ≤ M_B)
    (hcancel : ∀ x, (J x - 1) * h + 2 * Real.pi * m * pDens z d x = 2 * Real.pi * m * xiDens z_far r_far x)
    (hEmat : ∫ x in S, etaW z d h x ^ 2 * matterDens K U x ≤ E_mat)
    (hEmag : ∫ x in Ω, etaW z d h x ^ 2 * |magStress h U x - magStress h U z| ≤ E_mag)
    (N : ℕ) :
    let F := picardMap W1 W2 J (N + 1)
    let U_F := pullbackField U F
    let U_α : Field := (U_F.1, fun x => U_F.2.1 x + alpha1 z d m x, fun x => U_F.2.2 x + alpha2 z d m x)
    (∫ x in Ω, (matterDens K U_F x + (B U_α x - h) ^ 2 / 2)) - hEnergy Ω K h U ≤
      (∫ x in Ω, (B U (F x) - h) * (2 * Real.pi * m * pDens z d x)) +
      (6000000 * (C_W + C_J) ^ 2 * E_mat + 2000000 * (C_W + C_J) ^ 2 * E_mag +
       9600 * Real.pi * C_J ^ 2 * M_B ^ 2 / (h ^ 2 * d ^ 2) +
       (3 / 2 : ℝ) * ∫ x in Ω, (2 * Real.pi * m * xiDens z_far r_far x) ^ 2) +
      (40000 ^ 2 * (C_W + C_J) ^ 2 * 38400 * Real.pi / d ^ 2) * (1 / 2 : ℝ) ^ N := by
  dsimp only
  set F := picardMap W1 W2 J (N + 1)
  set G := picardInv W1 W2 J (N + 1)
  set U_F := pullbackField U F
  set U_α : Field := (U_F.1, fun x => U_F.2.1 x + alpha1 z d m x, fun x => U_F.2.2 x + alpha2 z d m x)
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hF_cd : ContDiff ℝ smTop F := contDiff_picardMap H (N + 1)
  have hG_cd : ContDiff ℝ smTop G := contDiff_picardInv H (N + 1)
  have hUF_ok : okS U_F := okS_pullbackField hm.1 hF_cd
  have hα_cd := contDiff_alpha (z := z) (m := m) H.hd
  have hUα_ok : okS U_α := ⟨hUF_ok.1, hUF_ok.2.1.add hα_cd.1, hUF_ok.2.2.add hα_cd.2⟩
  let C_m : ℂ → ℝ := fun x => 2 * Real.pi * m * pDens z d x
  let R_m : ℂ → ℝ := fun x => (jacDet F x - 1) * B U (F x) + C_m x
  have hBUα : ∀ x, B U_α x = B U (F x) + R_m x := fun x => by
    have h1 : B U_α x = B U_F x + (dx (alpha2 z d m) x - dy (alpha1 z d m) x) := by
      dsimp [B, U_α]
      rw [congrFun (dx_add_eq hUF_ok.2.2 hα_cd.2) x, congrFun (dy_add_eq hUF_ok.2.1 hα_cd.1) x]; ring
    rw [h1, B_pullback hm.1 hF_cd x, curl_alpha_eq z H.hd x]
    dsimp [R_m, C_m]; ring
  have hmag_exp : ∀ x, (B U_α x - h) ^ 2 / 2 =
      ((B U (F x) - h) ^ 2 / 2 + (B U (F x) - h) * (jacDet F x - 1) * B U (F x)) +
      (B U (F x) - h) * C_m x + R_m x ^ 2 / 2 := fun x => by
    rw [hBUα x]; dsimp [R_m]; ring
  have hB_cd : ContDiff ℝ smTop (B U) := contDiff_B hm.1
  have hJ_det_cd : ContDiff ℝ smTop (jacDet F) :=
    ((contDiff_dx (Complex.reCLM.contDiff.comp hF_cd)).mul (contDiff_dy (Complex.imCLM.contDiff.comp hF_cd))).sub
      ((contDiff_dy (Complex.reCLM.contDiff.comp hF_cd)).mul (contDiff_dx (Complex.imCLM.contDiff.comp hF_cd)))
  have hJG_cd : ContDiff ℝ smTop (jacDet G) :=
    ((contDiff_dx (Complex.reCLM.contDiff.comp hG_cd)).mul (contDiff_dy (Complex.imCLM.contDiff.comp hG_cd))).sub
      ((contDiff_dy (Complex.reCLM.contDiff.comp hG_cd)).mul (contDiff_dx (Complex.imCLM.contDiff.comp hG_cd)))
  have hCm_cd : ContDiff ℝ smTop C_m := contDiff_const.mul (contDiff_pDens z d)
  have hRm_cd : ContDiff ℝ smTop R_m := ((hJ_det_cd.sub contDiff_const).mul (hB_cd.comp hF_cd)).add hCm_cd
  have hmatF_cd : ContDiff ℝ smTop (matterDens K U_F) := contDiff_matterDens hUF_ok
  let fMainX : ℂ → ℝ := fun x => matterDens K U_F x + (B U (F x) - h) ^ 2 / 2 +
      (B U (F x) - h) * (jacDet F x - 1) * B U (F x)
  let fCmX : ℂ → ℝ := fun x => (B U (F x) - h) * C_m x
  let fRmX : ℂ → ℝ := fun x => R_m x ^ 2 / 2
  have hi_main_x : IntegrableOn fMainX Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      ((hmatF_cd.continuous.add ((((hB_cd.comp hF_cd).continuous.sub continuous_const).pow 2).div_const 2)).add
        ((((hB_cd.comp hF_cd).continuous.sub continuous_const).mul (hJ_det_cd.continuous.sub continuous_const)).mul
          (hB_cd.comp hF_cd).continuous)).continuousOn
  have hi_Cm : IntegrableOn fCmX Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (((hB_cd.comp hF_cd).continuous.sub continuous_const).mul hCm_cd.continuous).continuousOn
  have hi_Rm2 : IntegrableOn fRmX Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 ((hRm_cd.continuous.pow 2).div_const 2).continuousOn
  have hsplit_lhs : ∫ x in Ω, (matterDens K U_F x + (B U_α x - h) ^ 2 / 2) =
      (∫ x in Ω, fMainX x) + (∫ x in Ω, fCmX x) + (∫ x in Ω, fRmX x) := by
    have h1 := integral_add (hi_main_x.add hi_Cm) hi_Rm2
    have h2 := integral_add hi_main_x hi_Cm
    have h3 : ∫ x in Ω, (matterDens K U_F x + (B U_α x - h) ^ 2 / 2) =
        ∫ x in Ω, ((fMainX x + fCmX x) + fRmX x) :=
      setIntegral_congr_fun hΩ.1.measurableSet fun x _ => by dsimp only [fMainX, fCmX, fRmX]; rw [hmag_exp x]; ring
    change ∫ x in Ω, ((fMainX x + fCmX x) + fRmX x) = (∫ x in Ω, (fMainX x + fCmX x)) + ∫ x in Ω, fRmX x at h1
    change ∫ x in Ω, (fMainX x + fCmX x) = (∫ x in Ω, fMainX x) + ∫ x in Ω, fCmX x at h2
    linarith only [h1, h2, h3]
  -- Change of variables on the main term: `y = F x` (`x = G y`)
  have hcv_main : ∫ x in Ω, fMainX x = ∫ y in Ω, jacDet G y * fMainX (G y) :=
    integral_eq_picardInv_change H N hΩ.1.measurableSet hSΩ fMainX
  -- Stress identity `(MT6)` and zero-mean identity `∫ (1 - J_G - div W) = 0`
  have hWfr : ∀ x ∈ frontier Ω, W1 x = 0 ∧ W2 x = 0 := fun x hx => by
    have hnot : x ∉ S := fun hxS => hx.2 (by rw [hΩ.1.interior_eq]; exact hSΩ hxS)
    exact ⟨(H.hzero_out x hnot).1, (H.hzero_out x hnot).2.1⟩
  have hmt6 := mt6_stress_identity hΩ hm H.hW1 H.hW2 (fun x hx => (hWfr x hx).1) (fun x hx => (hWfr x hx).2)
  have hzero_mean := picardInv_integral_one_sub_det_sub_div H (N + 1) hΩ hSΩ
  -- Define pointwise residuals `E_mat y` and `E_mag y`
  let E_mat_fn : ℂ → ℝ := fun y =>
    (jacDet G y - (1 - (dx W1 y + dy W2 y))) * matterDens K U y +
    (jacDet G y * (D11 F (G y) ^ 2 + D12 F (G y) ^ 2 - 1) / 2 - dx W1 y) * stressT11 U y +
    (jacDet G y * (D11 F (G y) * D21 F (G y) + D12 F (G y) * D22 F (G y)) - (dy W1 y + dx W2 y)) * stressT12 U y +
    (jacDet G y * (D21 F (G y) ^ 2 + D22 F (G y) ^ 2 - 1) / 2 - dy W2 y) * stressT22 U y
  let E_mag_fn : ℂ → ℝ := fun y =>
    (1 - jacDet G y - (dx W1 y + dy W2 y)) * (magStress h U y - magStress h U z)
  let fCV : ℂ → ℝ := fun y => jacDet G y * fMainX (G y)
  let fMT6 : ℂ → ℝ := fun y =>
    stressT11 U y * dx W1 y + stressT12 U y * (dy W1 y + dx W2 y) + stressT22 U y * dy W2 y +
    (magStress h U y - matterDens K U y) * (dx W1 y + dy W2 y)
  let fZM : ℂ → ℝ := fun y => magStress h U z * (1 - jacDet G y - (dx W1 y + dy W2 y))
  have hdiff_pt : ∀ y : ℂ,
      ((fCV y - hDens K h U y) - fMT6 y) - fZM y = E_mat_fn y + E_mag_fn y := fun y => by
    have hFG : F (G y) = y := picardInv_right_inv H (N + 1) y
    have hdetG : jacDet G y = (jacDet F (G y))⁻¹ := (picardInv_mt5_bounds H N y).2.1
    have hdetF_ne : jacDet F (G y) ≠ 0 := (by linarith only [(picardMap_jacDet_pos H (N + 1) (G y)).1] : 0 < jacDet F (G y)).ne'
    have hmag_id : jacDet G y * ((B U y - h) ^ 2 / 2 + (B U y - h) * (jacDet F (G y) - 1) * B U y) - (B U y - h) ^ 2 / 2 =
        (1 - jacDet G y) * magStress h U y := by
      rw [hdetG]; dsimp [magStress]; field_simp [hdetF_ne]; ring
    dsimp only [fCV, fMainX, fMT6, fZM, E_mat_fn, E_mag_fn]
    rw [matterDens_pullback hm.1 hF_cd (G y), hFG, hDens_eq_matter_add_mag]
    linear_combination hmag_id
  -- Integrability of the combined pieces on `Ω`
  have hT := contDiff_stressT hm.1
  have hmat_cd : ContDiff ℝ smTop (matterDens K U) := contDiff_matterDens hm.1
  have hhd_cd : ContDiff ℝ smTop (hDens K h U) := contDiff_hDens hm.1
  have hM_cd : ContDiff ℝ smTop (magStress h U) :=
    ((hB_cd.sub contDiff_const).mul hB_cd).sub (((hB_cd.sub contDiff_const).pow 2).div_const 2)
  have hi_cv : IntegrableOn fCV Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (hJG_cd.continuous.mul
      (((hmatF_cd.comp hG_cd).continuous.add ((((hB_cd.comp (hF_cd.comp hG_cd)).continuous.sub continuous_const).pow 2).div_const 2)).add
        ((((hB_cd.comp (hF_cd.comp hG_cd)).continuous.sub continuous_const).mul ((hJ_det_cd.comp hG_cd).continuous.sub continuous_const)).mul
          (hB_cd.comp (hF_cd.comp hG_cd)).continuous))).continuousOn
  have hi_U : IntegrableOn (hDens K h U) Ω := intOn_of_contOn_compact hΩ.2.2.1 hhd_cd.continuous.continuousOn
  have hi_mt6 : IntegrableOn fMT6 Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      ((((hT.1.continuous.mul (contDiff_dx H.hW1).continuous).add
        (hT.2.2.continuous.mul ((contDiff_dy H.hW1).continuous.add (contDiff_dx H.hW2).continuous))).add
        (hT.2.1.continuous.mul (contDiff_dy H.hW2).continuous)).add
        ((hM_cd.continuous.sub hmat_cd.continuous).mul ((contDiff_dx H.hW1).continuous.add (contDiff_dy H.hW2).continuous))).continuousOn
  have hi_zm : IntegrableOn fZM Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (continuous_const.mul
      ((continuous_const.sub hJG_cd.continuous).sub ((contDiff_dx H.hW1).continuous.add (contDiff_dy H.hW2).continuous))).continuousOn
  have hD_cont : Continuous (fun y => D11 F (G y)) ∧ Continuous (fun y => D12 F (G y)) ∧
      Continuous (fun y => D21 F (G y)) ∧ Continuous (fun y => D22 F (G y)) :=
    ⟨(contDiff_dx (Complex.reCLM.contDiff.comp hF_cd)).continuous.comp hG_cd.continuous,
     (contDiff_dy (Complex.reCLM.contDiff.comp hF_cd)).continuous.comp hG_cd.continuous,
     (contDiff_dx (Complex.imCLM.contDiff.comp hF_cd)).continuous.comp hG_cd.continuous,
     (contDiff_dy (Complex.imCLM.contDiff.comp hF_cd)).continuous.comp hG_cd.continuous⟩
  have hi_Emat : IntegrableOn E_mat_fn Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      (((((hJG_cd.continuous.sub (continuous_const.sub ((contDiff_dx H.hW1).continuous.add (contDiff_dy H.hW2).continuous))).mul hmat_cd.continuous).add
        (((hJG_cd.continuous.mul (((hD_cont.1.pow 2).add (hD_cont.2.1.pow 2)).sub continuous_const)).div_const 2 |>.sub (contDiff_dx H.hW1).continuous).mul hT.1.continuous)).add
        (((hJG_cd.continuous.mul ((hD_cont.1.mul hD_cont.2.2.1).add (hD_cont.2.1.mul hD_cont.2.2.2))).sub ((contDiff_dy H.hW1).continuous.add (contDiff_dx H.hW2).continuous)).mul hT.2.2.continuous)).add
        (((hJG_cd.continuous.mul (((hD_cont.2.2.1.pow 2).add (hD_cont.2.2.2.pow 2)).sub continuous_const)).div_const 2 |>.sub (contDiff_dy H.hW2).continuous).mul hT.2.1.continuous)).continuousOn
  have hi_Emag : IntegrableOn E_mag_fn Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      (((continuous_const.sub hJG_cd.continuous).sub ((contDiff_dx H.hW1).continuous.add (contDiff_dy H.hW2).continuous)).mul
        (hM_cd.continuous.sub continuous_const)).continuousOn
  have hmain_sub_U :
      (∫ x in Ω, fMainX x) - hEnergy Ω K h U = (∫ y in Ω, E_mat_fn y) + (∫ y in Ω, E_mag_fn y) := by
    change (∫ x in Ω, fMainX x) - (∫ y in Ω, hDens K h U y) = _
    rw [hcv_main]
    have hzm_mul : ∫ y in Ω, fZM y = 0 := by
      dsimp only [fZM]; rw [integral_const_mul, hzero_mean, mul_zero]
    have hsub1 := integral_sub hi_cv hi_U
    have hsub2 := integral_sub (hi_cv.sub hi_U) hi_mt6
    have hsub3 := integral_sub ((hi_cv.sub hi_U).sub hi_mt6) hi_zm
    have hadd_e := integral_add hi_Emat hi_Emag
    have hcongr : ∫ y in Ω, (((fCV y - hDens K h U y) - fMT6 y) - fZM y) =
        ∫ y in Ω, (E_mat_fn y + E_mag_fn y) :=
      setIntegral_congr_fun hΩ.1.measurableSet fun y _ => hdiff_pt y
    change ∫ y in Ω, (fCV y - hDens K h U y) = (∫ y in Ω, fCV y) - ∫ y in Ω, hDens K h U y at hsub1
    change ∫ y in Ω, ((fCV y - hDens K h U y) - fMT6 y) = (∫ y in Ω, (fCV y - hDens K h U y)) - ∫ y in Ω, fMT6 y at hsub2
    change ∫ y in Ω, (((fCV y - hDens K h U y) - fMT6 y) - fZM y) =
        (∫ y in Ω, ((fCV y - hDens K h U y) - fMT6 y)) - ∫ y in Ω, fZM y at hsub3
    change ∫ y in Ω, (E_mat_fn y + E_mag_fn y) = (∫ y in Ω, E_mat_fn y) + ∫ y in Ω, E_mag_fn y at hadd_e
    change ∫ x in Ω, fMT6 x = 0 at hmt6
    change (∫ y in Ω, fCV y) - (∫ y in Ω, hDens K h U y) = _
    linarith only [hsub1, hsub2, hsub3, hadd_e, hcongr, hmt6, hzm_mul]
  -- Bound `∫_Ω E_mat_fn ≤ 6000000 * (C_W + C_J)^2 * E_mat`
  have hEmat_int_le : ∫ y in Ω, E_mat_fn y ≤ 6000000 * (C_W + C_J) ^ 2 * E_mat := by
    have hzero_out : ∀ y ∈ Ω, y ∉ S → E_mat_fn y = 0 := fun y _ hy => by
      obtain ⟨w1x, w1y, w2x, w2y, hGy, d11, d12, d21, d22, hdetG⟩ := picard_id_derivs_outside H N hS_cl hy
      dsimp only [E_mat_fn, F, G]; rw [hGy, w1x, w1y, w2x, w2y, d11, d12, d21, d22, hdetG]; ring
    have hrewS : ∫ y in Ω, E_mat_fn y = ∫ y in S, E_mat_fn y := by
      rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator hS_cl.measurableSet]
      congr 1; ext y
      by_cases hyS : y ∈ S
      · rw [Set.indicator_of_mem (hSΩ hyS), Set.indicator_of_mem hyS]
      · rw [Set.indicator_of_notMem hyS]
        by_cases hyΩ : y ∈ Ω
        · rw [Set.indicator_of_mem hyΩ, hzero_out y hyΩ hyS]
        · rw [Set.indicator_of_notMem hyΩ]
    rw [hrewS]
    have hpt_mat : ∀ y ∈ S, E_mat_fn y ≤ 6000000 * (C_W + C_J) ^ 2 * (etaW z d h y ^ 2 * matterDens K U y) := fun y _ => by
      set η := etaW z d h y
      set δ := (C_W + C_J) * η
      have hη_pos : 0 < η := etaW_pos H.hd H.hh y
      have hCW_pos : 0 < C_W := by linarith only [H.hCW]
      have hCJ_pos : 0 < C_J := by linarith only [H.hCJ]
      have hδ_nn : 0 ≤ δ := by positivity
      have hδ_sm : δ ≤ 1 / 10 ^ 5 := small_CW_eta H y
      have hmt5 := picardInv_mt5_bounds H N y
      have hW := H.hW_bd y
      have hW1x : |dx W1 y| ≤ δ := hW.2.2.1.trans (by
        change C_W * η ≤ (C_W + C_J) * η; nlinarith only [hCJ_pos, hη_pos])
      have hW1y : |dy W1 y| ≤ δ := hW.2.2.2.1.trans (by
        change C_W * η ≤ (C_W + C_J) * η; nlinarith only [hCJ_pos, hη_pos])
      have hW2x : |dx W2 y| ≤ δ := hW.2.2.2.2.1.trans (by
        change C_W * η ≤ (C_W + C_J) * η; nlinarith only [hCJ_pos, hη_pos])
      have hW2y : |dy W2 y| ≤ δ := hW.2.2.2.2.2.1.trans (by
        change C_W * η ≤ (C_W + C_J) * η; nlinarith only [hCJ_pos, hη_pos])
      have hF11 : |D11 F (G y) - (1 + dx W1 y)| ≤ 400000 * δ ^ 2 := by
        simpa [δ, η, mul_pow, mul_assoc] using hmt5.2.2.2.2.2.2.1
      have hF12 : |D12 F (G y) - dy W1 y| ≤ 400000 * δ ^ 2 := by
        simpa [δ, η, mul_pow, mul_assoc] using hmt5.2.2.2.2.2.2.2.1
      have hF21 : |D21 F (G y) - dx W2 y| ≤ 400000 * δ ^ 2 := by
        simpa [δ, η, mul_pow, mul_assoc] using hmt5.2.2.2.2.2.2.2.2.1
      have hF22 : |D22 F (G y) - (1 + dy W2 y)| ≤ 400000 * δ ^ 2 := by
        simpa [δ, η, mul_pow, mul_assoc] using hmt5.2.2.2.2.2.2.2.2.2.1
      have hJG_tay : |jacDet G y - (1 - (dx W1 y + dy W2 y))| ≤ 2000000 * δ ^ 2 := by
        simpa [δ, η, mul_pow, mul_assoc] using hmt5.2.2.2.2.2.2.2.2.2.2
      have hJG_m1 : |jacDet G y - 1| ≤ 22 * δ := by
        have h1 : jacDet G y - 1 = (jacDet G y - (1 - (dx W1 y + dy W2 y))) - (dx W1 y + dy W2 y) := by ring
        rw [h1]
        have h2 : 2000000 * δ ^ 2 ≤ 20 * δ := by nlinarith only [hδ_nn, hδ_sm]
        calc _ ≤ |jacDet G y - (1 - (dx W1 y + dy W2 y))| + |dx W1 y + dy W2 y| := abs_sub _ _
          _ ≤ 2000000 * δ ^ 2 + (|dx W1 y| + |dy W2 y|) := add_le_add hJG_tay (abs_add_le _ _)
          _ ≤ 22 * δ := by linarith only [h2, hW1x, hW2y]
      have hJG_le : |jacDet G y| ≤ 2 := by
        have h1 : jacDet G y = (jacDet G y - 1) + 1 := by ring
        rw [h1]
        have h1a : |(1 : ℝ)| = 1 := abs_one
        exact (abs_add_le _ _).trans (by linarith only [h1a, hJG_m1, hδ_sm])
      have hD11_m1 : |D11 F (G y) - 1| ≤ 5 * δ := by
        have h1 : D11 F (G y) - 1 = (D11 F (G y) - (1 + dx W1 y)) + dx W1 y := by ring
        rw [h1]; exact (abs_add_le _ _).trans (by nlinarith only [hF11, hW1x, hδ_nn, hδ_sm])
      have hD12_bd : |D12 F (G y)| ≤ 5 * δ := by
        have h1 : D12 F (G y) = (D12 F (G y) - dy W1 y) + dy W1 y := by ring
        rw [h1]; exact (abs_add_le _ _).trans (by nlinarith only [hF12, hW1y, hδ_nn, hδ_sm])
      have hD21_bd : |D21 F (G y)| ≤ 5 * δ := by
        have h1 : D21 F (G y) = (D21 F (G y) - dx W2 y) + dx W2 y := by ring
        rw [h1]; exact (abs_add_le _ _).trans (by nlinarith only [hF21, hW2x, hδ_nn, hδ_sm])
      have hD22_m1 : |D22 F (G y) - 1| ≤ 5 * δ := by
        have h1 : D22 F (G y) - 1 = (D22 F (G y) - (1 + dy W2 y)) + dy W2 y := by ring
        rw [h1]; exact (abs_add_le _ _).trans (by nlinarith only [hF22, hW2y, hδ_nn, hδ_sm])
      have hc11 : |jacDet G y * (D11 F (G y) ^ 2 + D12 F (G y) ^ 2 - 1) / 2 - dx W1 y| ≤ 900000 * δ ^ 2 := by
        have heq : jacDet G y * (D11 F (G y) ^ 2 + D12 F (G y) ^ 2 - 1) / 2 - dx W1 y =
            (jacDet G y - 1) * dx W1 y + jacDet G y * (D11 F (G y) - (1 + dx W1 y)) +
            jacDet G y * ((D11 F (G y) - 1) ^ 2 + D12 F (G y) ^ 2) / 2 := by ring
        rw [heq]
        have t1 : |(jacDet G y - 1) * dx W1 y| ≤ 22 * δ ^ 2 := by
          rw [abs_mul]; exact (mul_le_mul hJG_m1 hW1x (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have t2 : |jacDet G y * (D11 F (G y) - (1 + dx W1 y))| ≤ 800000 * δ ^ 2 := by
          rw [abs_mul]; exact (mul_le_mul hJG_le hF11 (abs_nonneg _) (by norm_num)).trans (by linarith only [sq_nonneg δ])
        have t3 : |jacDet G y * ((D11 F (G y) - 1) ^ 2 + D12 F (G y) ^ 2) / 2| ≤ 50 * δ ^ 2 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (show 0 ≤ (D11 F (G y) - 1) ^ 2 + D12 F (G y) ^ 2 by positivity)]
          have hs1 : (D11 F (G y) - 1) ^ 2 ≤ 25 * δ ^ 2 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hD11_m1 2).trans_eq (by ring)
          have hs2 : D12 F (G y) ^ 2 ≤ 25 * δ ^ 2 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hD12_bd 2).trans_eq (by ring)
          have hmul := mul_le_mul hJG_le (by linarith only [hs1, hs2] : (D11 F (G y) - 1) ^ 2 + D12 F (G y) ^ 2 ≤ 50 * δ ^ 2)
            (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
          linarith only [hmul]
        calc _ ≤ |(jacDet G y - 1) * dx W1 y + jacDet G y * (D11 F (G y) - (1 + dx W1 y))| +
                 |jacDet G y * ((D11 F (G y) - 1) ^ 2 + D12 F (G y) ^ 2) / 2| := abs_add_le _ _
          _ ≤ (|(jacDet G y - 1) * dx W1 y| + |jacDet G y * (D11 F (G y) - (1 + dx W1 y))|) +
              |jacDet G y * ((D11 F (G y) - 1) ^ 2 + D12 F (G y) ^ 2) / 2| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ 900000 * δ ^ 2 := by linarith only [t1, t2, t3, sq_nonneg δ]
      have hc22 : |jacDet G y * (D21 F (G y) ^ 2 + D22 F (G y) ^ 2 - 1) / 2 - dy W2 y| ≤ 900000 * δ ^ 2 := by
        have heq : jacDet G y * (D21 F (G y) ^ 2 + D22 F (G y) ^ 2 - 1) / 2 - dy W2 y =
            (jacDet G y - 1) * dy W2 y + jacDet G y * (D22 F (G y) - (1 + dy W2 y)) +
            jacDet G y * (D21 F (G y) ^ 2 + (D22 F (G y) - 1) ^ 2) / 2 := by ring
        rw [heq]
        have t1 : |(jacDet G y - 1) * dy W2 y| ≤ 22 * δ ^ 2 := by
          rw [abs_mul]; exact (mul_le_mul hJG_m1 hW2y (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have t2 : |jacDet G y * (D22 F (G y) - (1 + dy W2 y))| ≤ 800000 * δ ^ 2 := by
          rw [abs_mul]; exact (mul_le_mul hJG_le hF22 (abs_nonneg _) (by norm_num)).trans (by linarith only [sq_nonneg δ])
        have t3 : |jacDet G y * (D21 F (G y) ^ 2 + (D22 F (G y) - 1) ^ 2) / 2| ≤ 50 * δ ^ 2 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (show 0 ≤ D21 F (G y) ^ 2 + (D22 F (G y) - 1) ^ 2 by positivity)]
          have hs1 : D21 F (G y) ^ 2 ≤ 25 * δ ^ 2 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hD21_bd 2).trans_eq (by ring)
          have hs2 : (D22 F (G y) - 1) ^ 2 ≤ 25 * δ ^ 2 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hD22_m1 2).trans_eq (by ring)
          have hmul := mul_le_mul hJG_le (by linarith only [hs1, hs2] : D21 F (G y) ^ 2 + (D22 F (G y) - 1) ^ 2 ≤ 50 * δ ^ 2)
            (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
          linarith only [hmul]
        calc _ ≤ |(jacDet G y - 1) * dy W2 y + jacDet G y * (D22 F (G y) - (1 + dy W2 y))| +
                 |jacDet G y * (D21 F (G y) ^ 2 + (D22 F (G y) - 1) ^ 2) / 2| := abs_add_le _ _
          _ ≤ (|(jacDet G y - 1) * dy W2 y| + |jacDet G y * (D22 F (G y) - (1 + dy W2 y))|) +
              |jacDet G y * (D21 F (G y) ^ 2 + (D22 F (G y) - 1) ^ 2) / 2| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ 900000 * δ ^ 2 := by linarith only [t1, t2, t3, sq_nonneg δ]
      have hc12 : |jacDet G y * (D11 F (G y) * D21 F (G y) + D12 F (G y) * D22 F (G y)) - (dy W1 y + dx W2 y)| ≤
          1700000 * δ ^ 2 := by
        have heq : jacDet G y * (D11 F (G y) * D21 F (G y) + D12 F (G y) * D22 F (G y)) - (dy W1 y + dx W2 y) =
            (jacDet G y - 1) * (dy W1 y + dx W2 y) +
            jacDet G y * ((D21 F (G y) - dx W2 y) + (D12 F (G y) - dy W1 y)) +
            jacDet G y * ((D11 F (G y) - 1) * D21 F (G y) + D12 F (G y) * (D22 F (G y) - 1)) := by ring
        rw [heq]
        have t1 : |(jacDet G y - 1) * (dy W1 y + dx W2 y)| ≤ 44 * δ ^ 2 := by
          rw [abs_mul]
          have hsumW : |dy W1 y + dx W2 y| ≤ 2 * δ := (abs_add_le _ _).trans (by linarith only [hW1y, hW2x])
          exact (mul_le_mul hJG_m1 hsumW (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have t2 : |jacDet G y * ((D21 F (G y) - dx W2 y) + (D12 F (G y) - dy W1 y))| ≤ 1600000 * δ ^ 2 := by
          rw [abs_mul]
          have hs := (abs_add_le _ _).trans (add_le_add hF21 hF12)
          exact (mul_le_mul hJG_le hs (abs_nonneg _) (by norm_num)).trans (by linarith only [sq_nonneg δ])
        have t3 : |jacDet G y * ((D11 F (G y) - 1) * D21 F (G y) + D12 F (G y) * (D22 F (G y) - 1))| ≤ 100 * δ ^ 2 := by
          rw [abs_mul]
          have hp1 : |(D11 F (G y) - 1) * D21 F (G y)| ≤ 25 * δ ^ 2 := by
            rw [abs_mul]; exact (mul_le_mul hD11_m1 hD21_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have hp2 : |D12 F (G y) * (D22 F (G y) - 1)| ≤ 25 * δ ^ 2 := by
            rw [abs_mul]; exact (mul_le_mul hD12_bd hD22_m1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
          exact (mul_le_mul hJG_le ((abs_add_le _ _).trans (add_le_add hp1 hp2)) (abs_nonneg _) (by norm_num)).trans
            (by linarith only [sq_nonneg δ])
        calc _ ≤ |(jacDet G y - 1) * (dy W1 y + dx W2 y) +
                  jacDet G y * ((D21 F (G y) - dx W2 y) + (D12 F (G y) - dy W1 y))| +
                 |jacDet G y * ((D11 F (G y) - 1) * D21 F (G y) + D12 F (G y) * (D22 F (G y) - 1))| := abs_add_le _ _
          _ ≤ (|(jacDet G y - 1) * (dy W1 y + dx W2 y)| +
               |jacDet G y * ((D21 F (G y) - dx W2 y) + (D12 F (G y) - dy W1 y))|) +
              |jacDet G y * ((D11 F (G y) - 1) * D21 F (G y) + D12 F (G y) * (D22 F (G y) - 1))| :=
              by exact add_le_add (abs_add_le _ _) le_rfl
          _ ≤ 1700000 * δ ^ 2 := by linarith only [t1, t2, t3, sq_nonneg δ]
      have hm_nn := matterDens_nonneg K U y
      have hT11_nn : 0 ≤ stressT11 U y := sq_nonneg _
      have hT22_nn : 0 ≤ stressT22 U y := sq_nonneg _
      have hT12_le := stressT12_abs_le U y
      have hTsum := stressT_le_two_matter K U y
      have b0 : (jacDet G y - (1 - (dx W1 y + dy W2 y))) * matterDens K U y ≤ 2000000 * δ ^ 2 * matterDens K U y :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hJG_tay) hm_nn
      have b1 : (jacDet G y * (D11 F (G y) ^ 2 + D12 F (G y) ^ 2 - 1) / 2 - dx W1 y) * stressT11 U y ≤
          900000 * δ ^ 2 * stressT11 U y := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc11) hT11_nn
      have b2 : (jacDet G y * (D11 F (G y) * D21 F (G y) + D12 F (G y) * D22 F (G y)) - (dy W1 y + dx W2 y)) * stressT12 U y ≤
          1700000 * δ ^ 2 * matterDens K U y := by
        calc _ ≤ |jacDet G y * (D11 F (G y) * D21 F (G y) + D12 F (G y) * D22 F (G y)) - (dy W1 y + dx W2 y)| * |stressT12 U y| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ (1700000 * δ ^ 2) * matterDens K U y :=
              mul_le_mul hc12 (hT12_le.trans (by linarith only [hTsum])) (abs_nonneg _) (by positivity)
      have b3 : (jacDet G y * (D21 F (G y) ^ 2 + D22 F (G y) ^ 2 - 1) / 2 - dy W2 y) * stressT22 U y ≤
          900000 * δ ^ 2 * stressT22 U y := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc22) hT22_nn
      have hδ2 : δ ^ 2 = (C_W + C_J) ^ 2 * etaW z d h y ^ 2 := by dsimp [δ, η]; ring
      dsimp only [E_mat_fn]
      have hfin : 2000000 * δ ^ 2 * matterDens K U y + 900000 * δ ^ 2 * stressT11 U y +
          1700000 * δ ^ 2 * matterDens K U y + 900000 * δ ^ 2 * stressT22 U y ≤ 6000000 * δ ^ 2 * matterDens K U y := by
        nlinarith only [hTsum, sq_nonneg δ, hm_nn]
      have heq_rhs : 6000000 * δ ^ 2 * matterDens K U y = 6000000 * (C_W + C_J) ^ 2 * (etaW z d h y ^ 2 * matterDens K U y) := by
        rw [hδ2]; ring
      linarith only [b0, b1, b2, b3, hfin, heq_rhs]
    have hη_cont : Continuous (fun y => etaW z d h y ^ 2) := by
      have hden : Continuous (fun y : ℂ => h * (d + ‖y - z‖) ^ 2) :=
        continuous_const.mul ((continuous_const.add (continuous_id.sub continuous_const).norm).pow 2)
      exact (continuous_const.div hden fun y => by
        have hhh := H.hh
        have : 0 < d + ‖y - z‖ := by linarith only [H.hd, norm_nonneg (y - z)]
        positivity).pow 2
    have hi_rhs : IntegrableOn (fun y => 6000000 * (C_W + C_J) ^ 2 * (etaW z d h y ^ 2 * matterDens K U y)) S :=
      ((intOn_of_contOn_compact hΩ.2.2.1 (hη_cont.mul hmat_cd.continuous).continuousOn).mono_set hSΩ).const_mul _
    have hmono := setIntegral_mono_on (hi_Emat.mono_set hSΩ) hi_rhs hS_cl.measurableSet hpt_mat
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hEmat (by positivity))
  -- Bound `∫_Ω E_mag_fn ≤ 2000000 * (C_W + C_J)^2 * E_mag`
  have hEmag_int_le : ∫ y in Ω, E_mag_fn y ≤ 2000000 * (C_W + C_J) ^ 2 * E_mag := by
    have hpt_mag : ∀ y ∈ Ω, E_mag_fn y ≤
        2000000 * (C_W + C_J) ^ 2 * (etaW z d h y ^ 2 * |magStress h U y - magStress h U z|) := fun y _ => by
      dsimp only [E_mag_fn]
      have hJG_tay := (picardInv_mt5_bounds H N y).2.2.2.2.2.2.2.2.2.2
      have hcomm : |1 - jacDet G y - (dx W1 y + dy W2 y)| = |jacDet G y - (1 - (dx W1 y + dy W2 y))| := by
        rw [show 1 - jacDet G y - (dx W1 y + dy W2 y) = -(jacDet G y - (1 - (dx W1 y + dy W2 y))) by ring, abs_neg]
      calc (1 - jacDet G y - (dx W1 y + dy W2 y)) * (magStress h U y - magStress h U z)
          ≤ |1 - jacDet G y - (dx W1 y + dy W2 y)| * |magStress h U y - magStress h U z| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ (2000000 * (C_W + C_J) ^ 2 * etaW z d h y ^ 2) * |magStress h U y - magStress h U z| := by
            rw [hcomm]; exact mul_le_mul_of_nonneg_right hJG_tay (abs_nonneg _)
        _ = 2000000 * (C_W + C_J) ^ 2 * (etaW z d h y ^ 2 * |magStress h U y - magStress h U z|) := by ring
    have hη_cont : Continuous (fun y => etaW z d h y ^ 2) := by
      have hden : Continuous (fun y : ℂ => h * (d + ‖y - z‖) ^ 2) :=
        continuous_const.mul ((continuous_const.add (continuous_id.sub continuous_const).norm).pow 2)
      exact (continuous_const.div hden fun y => by
        have hhh := H.hh
        have : 0 < d + ‖y - z‖ := by linarith only [H.hd, norm_nonneg (y - z)]
        positivity).pow 2
    have hi_rhs : IntegrableOn (fun y => 2000000 * (C_W + C_J) ^ 2 * (etaW z d h y ^ 2 * |magStress h U y - magStress h U z|)) Ω :=
      (intOn_of_contOn_compact hΩ.2.2.1 (hη_cont.mul (hM_cd.continuous.sub continuous_const).abs).continuousOn).const_mul _
    have hmono := setIntegral_mono_on hi_Emag hi_rhs hΩ.1.measurableSet hpt_mag
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hEmag (by positivity))
  -- Bound `∫_Ω R_m^2 / 2`
  have hRm2_le : ∫ x in Ω, fRmX x ≤
      9600 * Real.pi * C_J ^ 2 * M_B ^ 2 / (h ^ 2 * d ^ 2) +
      (3 / 2 : ℝ) * (∫ x in Ω, (2 * Real.pi * m * xiDens z_far r_far x) ^ 2) +
      (40000 ^ 2 * (C_W + C_J) ^ 2 * 38400 * Real.pi / d ^ 2) * (1 / 2 : ℝ) ^ N := by
    have hBbd := hB_bounds hΩ hK_pos H.hh hm
    have himg : F '' Ω = Ω := (picardMap_image_eq H (N + 1) hSΩ).1
    let fT1 : ℂ → ℝ := fun x => (3 / 2 : ℝ) * (C_J ^ 2 * M_B ^ 2 * etaW z d h x ^ 2)
    let fT2 : ℂ → ℝ := fun x => (3 / 2 : ℝ) * (2 * Real.pi * m * xiDens z_far r_far x) ^ 2
    let fT3 : ℂ → ℝ := fun x => (3 / 2 : ℝ) * ((40000 ^ 2 * (C_W + C_J) ^ 2 * 4 * h ^ 2 * (1 / 2 : ℝ) ^ N) * etaW z d h x ^ 2)
    have hpt_R : ∀ x ∈ Ω, fRmX x ≤ (fT1 x + fT2 x) + fT3 x := fun x hx => by
      have hFx_Ω : F x ∈ Ω := himg ▸ Set.mem_image_of_mem F hx
      have hR_split : R_m x = (jacDet F x - J x) * B U (F x) + (J x - 1) * (B U (F x) - h) +
          2 * Real.pi * m * xiDens z_far r_far x := by
        dsimp [R_m, C_m]; linarith only [hcancel x]
      have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c => by
        nlinarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have hdef := picardMap_jacobian_defect H N x
      have hsm := small_CW_eta H x
      have hdef1 : |jacDet F x - J x| ≤ 40000 * (C_W + C_J) * etaW z d h x * (1 / 2 : ℝ) ^ N := by
        have h1 : (C_W + C_J) * etaW z d h x ≤ 1 := hsm.trans (by norm_num)
        calc |jacDet F x - J x|
            ≤ 40000 * ((C_W + C_J) * etaW z d h x) * ((C_W + C_J) * etaW z d h x * (1 / 2 : ℝ) ^ N) := by
              linarith only [hdef]
          _ ≤ 40000 * 1 * ((C_W + C_J) * etaW z d h x * (1 / 2 : ℝ) ^ N) := by
              have hnn : 0 ≤ (C_W + C_J) * etaW z d h x * (1 / 2 : ℝ) ^ N := by
                have := etaW_pos (z := z) H.hd H.hh x; have : 0 ≤ C_W + C_J := by linarith only [H.hCW, H.hCJ]
                positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hnn
          _ = 40000 * (C_W + C_J) * etaW z d h x * (1 / 2 : ℝ) ^ N := by ring
      have hBF_abs : |B U (F x)| ≤ 2 * h := by
        have hb := hBbd (F x) (subset_closure hFx_Ω)
        rw [abs_of_nonneg hb.1]; exact hb.2
      have ha2 : ((jacDet F x - J x) * B U (F x)) ^ 2 ≤
          (40000 ^ 2 * (C_W + C_J) ^ 2 * 4 * h ^ 2 * (1 / 2 : ℝ) ^ N) * etaW z d h x ^ 2 := by
        have h1 : |(jacDet F x - J x) * B U (F x)| ≤
            40000 * (C_W + C_J) * etaW z d h x * (1 / 2 : ℝ) ^ N * (2 * h) := by
          have hnn1 : 0 ≤ 40000 * (C_W + C_J) * etaW z d h x * (1 / 2 : ℝ) ^ N := by
            have h1 := etaW_pos (z := z) H.hd H.hh x
            have h2 : 0 ≤ C_W + C_J := by linarith only [H.hCW, H.hCJ]
            positivity
          rw [abs_mul]; exact mul_le_mul hdef1 hBF_abs (abs_nonneg _) hnn1
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        have hpow_le : ((1 / 2 : ℝ) ^ N) ^ 2 ≤ (1 / 2 : ℝ) ^ N := by
          have h0 : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
          have hle1 : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith only [h0, hle1]
        have hnn_fac : 0 ≤ 40000 ^ 2 * (C_W + C_J) ^ 2 * etaW z d h x ^ 2 * (4 * h ^ 2) := by positivity
        calc _ ≤ (40000 * (C_W + C_J) * etaW z d h x * (1 / 2 : ℝ) ^ N * (2 * h)) ^ 2 := h2
          _ = 40000 ^ 2 * (C_W + C_J) ^ 2 * etaW z d h x ^ 2 * (4 * h ^ 2) * ((1 / 2 : ℝ) ^ N) ^ 2 := by ring
          _ ≤ 40000 ^ 2 * (C_W + C_J) ^ 2 * etaW z d h x ^ 2 * (4 * h ^ 2) * (1 / 2 : ℝ) ^ N :=
              mul_le_mul_of_nonneg_left hpow_le hnn_fac
          _ = _ := by ring
      have hb2 : ((J x - 1) * (B U (F x) - h)) ^ 2 ≤ C_J ^ 2 * M_B ^ 2 * etaW z d h x ^ 2 := by
        have h1 : |(J x - 1) * (B U (F x) - h)| ≤ C_J * etaW z d h x * M_B := by
          have hnn1 : 0 ≤ C_J * etaW z d h x := by
            have h1 := etaW_pos (z := z) H.hd H.hh x
            have h2 : 0 ≤ C_J := by linarith only [H.hCJ]
            positivity
          rw [abs_mul]; exact mul_le_mul (H.hJ_bd x).1 (hMB (F x) (subset_closure hFx_Ω)) (abs_nonneg _) hnn1
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        linarith only [h2]
      dsimp only [fRmX, fT1, fT2, fT3]
      rw [hR_split]
      have hsq := h3sq ((jacDet F x - J x) * B U (F x)) ((J x - 1) * (B U (F x) - h)) (2 * Real.pi * m * xiDens z_far r_far x)
      linarith only [hsq, ha2, hb2]
    have hη_cont : Continuous (fun x => etaW z d h x ^ 2) := by
      have hden : Continuous (fun x : ℂ => h * (d + ‖x - z‖) ^ 2) :=
        continuous_const.mul ((continuous_const.add (continuous_id.sub continuous_const).norm).pow 2)
      exact (continuous_const.div hden fun x => by
        have hhh := H.hh
        have : 0 < d + ‖x - z‖ := by linarith only [H.hd, norm_nonneg (x - z)]
        positivity).pow 2
    have hi_η : IntegrableOn (fun x => etaW z d h x ^ 2) Ω := intOn_of_contOn_compact hΩ.2.2.1 hη_cont.continuousOn
    have hi_xi : IntegrableOn (fun x => (2 * Real.pi * m * xiDens z_far r_far x) ^ 2) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 ((continuous_const.mul (contDiff_xiDens z_far r_far).continuous).pow 2).continuousOn
    have hi_t1 : IntegrableOn fT1 Ω := (hi_η.const_mul _).const_mul _
    have hi_t2 : IntegrableOn fT2 Ω := hi_xi.const_mul _
    have hi_t3 : IntegrableOn fT3 Ω := (hi_η.const_mul _).const_mul _
    have hmono := setIntegral_mono_on hi_Rm2 ((hi_t1.add hi_t2).add hi_t3) hΩ.1.measurableSet hpt_R
    have hadd1 := integral_add (hi_t1.add hi_t2) hi_t3
    have hadd2 := integral_add hi_t1 hi_t2
    have hη_le := integral_etaW_sq_le z H.hd H.hh hΩ.1.measurableSet (hΩ.2.2.1.isBounded.subset subset_closure)
    have ht1_eq : ∫ x in Ω, fT1 x = ((3 / 2 : ℝ) * C_J ^ 2 * M_B ^ 2) * ∫ x in Ω, etaW z d h x ^ 2 := by
      dsimp only [fT1]; simp only [← mul_assoc]; exact integral_const_mul _ _
    have ht2_eq : ∫ x in Ω, fT2 x = (3 / 2 : ℝ) * ∫ x in Ω, (2 * Real.pi * m * xiDens z_far r_far x) ^ 2 :=
      integral_const_mul _ _
    have ht3_eq : ∫ x in Ω, fT3 x =
        ((3 / 2 : ℝ) * 40000 ^ 2 * (C_W + C_J) ^ 2 * 4 * h ^ 2 * (1 / 2 : ℝ) ^ N) * ∫ x in Ω, etaW z d h x ^ 2 := by
      dsimp only [fT3]; simp only [← mul_assoc]; exact integral_const_mul _ _
    have ht1_le : ((3 / 2 : ℝ) * C_J ^ 2 * M_B ^ 2) * ∫ x in Ω, etaW z d h x ^ 2 ≤
        9600 * Real.pi * C_J ^ 2 * M_B ^ 2 / (h ^ 2 * d ^ 2) := by
      calc _ ≤ ((3 / 2 : ℝ) * C_J ^ 2 * M_B ^ 2) * (6400 * Real.pi / (h ^ 2 * d ^ 2)) :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = 9600 * Real.pi * C_J ^ 2 * M_B ^ 2 / (h ^ 2 * d ^ 2) := by ring
    have ht3_le : ((3 / 2 : ℝ) * 40000 ^ 2 * (C_W + C_J) ^ 2 * 4 * h ^ 2 * (1 / 2 : ℝ) ^ N) * ∫ x in Ω, etaW z d h x ^ 2 ≤
        (40000 ^ 2 * (C_W + C_J) ^ 2 * 38400 * Real.pi / d ^ 2) * (1 / 2 : ℝ) ^ N := by
      calc _ ≤ ((3 / 2 : ℝ) * 40000 ^ 2 * (C_W + C_J) ^ 2 * 4 * h ^ 2 * (1 / 2 : ℝ) ^ N) *
              (6400 * Real.pi / (h ^ 2 * d ^ 2)) := mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = (40000 ^ 2 * (C_W + C_J) ^ 2 * 38400 * Real.pi / d ^ 2) * (1 / 2 : ℝ) ^ N := by
            field_simp [H.hh.ne', H.hd.ne']; ring
    change ∫ x in Ω, ((fT1 x + fT2 x) + fT3 x) = (∫ x in Ω, (fT1 x + fT2 x)) + ∫ x in Ω, fT3 x at hadd1
    change ∫ x in Ω, (fT1 x + fT2 x) = (∫ x in Ω, fT1 x) + ∫ x in Ω, fT2 x at hadd2
    change ∫ x in Ω, fRmX x ≤ ∫ x in Ω, ((fT1 x + fT2 x) + fT3 x) at hmono
    linarith only [hmono, hadd1, hadd2, ht1_eq, ht2_eq, ht3_eq, ht1_le, ht3_le]
  linarith only [hsplit_lhs, hmain_sub_U, hEmat_int_le, hEmag_int_le, hRm2_le]

end GeoSampleMI1
