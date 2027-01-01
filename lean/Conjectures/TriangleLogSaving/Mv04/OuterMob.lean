import Conjectures.TriangleLogSaving.Mv04.Base
import Conjectures.TriangleLogSaving.Mv01.Mobius

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from TriangleLogSaving.Mv01.Mobius and Mv08.Moments.
open Filter Topology Finset MeasureTheory MvPairEight
open scoped BigOperators ArithmeticFunction.Moebius Classical
noncomputable section
namespace MVFour.Outer
private noncomputable def bSeq (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)

private lemma mertens_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |KMSource.AquilaHinge.partialSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x| ≤
        C * x ^ (1 / 2 + ε) := by
  have hRH := AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr
    riemannHypothesis
  obtain ⟨C, hC, hM⟩ := AnalyticNumberTheory.RiemannZeta.mertensM_isBigO_of_riemannHypothesisProp
    hRH ε hε
  refine ⟨C, hC, fun x hx => ?_⟩
  have heq : KMSource.AquilaHinge.partialSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x =
      (AnalyticNumberTheory.RiemannZeta.mertensM x : ℝ) := by
    unfold KMSource.AquilaHinge.partialSum AnalyticNumberTheory.RiemannZeta.mertensM
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    rw [Int.cast_sum]; simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_add]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [heq]
  exact hM x hx

private lemma cut_sum (c : ℕ → ℝ) (x y : ℝ) (hxy : x ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, c n) =
      KMSource.AquilaHinge.partialSum c y - KMSource.AquilaHinge.partialSum c x := by
  classical
  have he : Finset.Icc 0 ⌊y⌋₊ \ Finset.Icc 0 ⌊x⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and, not_le, and_comm]
  have hsub : Finset.Icc 0 ⌊x⌋₊ ⊆ Finset.Icc 0 ⌊y⌋₊ := fun n hn =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hxy)⟩
  unfold KMSource.AquilaHinge.partialSum
  rw [← he, Finset.sum_sdiff_eq_sub hsub]

private lemma bSeq_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      |KMSource.AquilaHinge.partialSum bSeq y - KMSource.AquilaHinge.partialSum bSeq x| ≤ C * x ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C0, hC0, hM⟩ := mertens_bound (1 / 4) (by norm_num)
  let c : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ)
  refine ⟨6 * C0, by positivity, fun x y hx hxy => ?_⟩
  let f : ℝ → ℝ := fun t => t⁻¹
  have hder (t : ℝ) (ht : 1 ≤ t) : HasDerivAt f (-(t ^ 2)⁻¹) t := by
    simpa only [f, neg_div, one_div, id_eq] using (hasDerivAt_id t).fun_inv (show t ≠ 0 by linarith)
  have hint : IntegrableOn (deriv f) (Set.Icc x y) := by
    apply IntegrableOn.congr_fun (f := fun t : ℝ => -(t ^ 2)⁻¹) _ _ measurableSet_Icc
    · apply ContinuousOn.integrableOn_compact isCompact_Icc
      exact (((continuous_pow 2 : Continuous fun t : ℝ => t ^ 2).continuousOn).inv₀
        (fun t ht => pow_ne_zero 2 (show t ≠ 0 by linarith [ht.1]))).neg
    · intro t ht; exact (hder t (hx.trans ht.1)).deriv.symm
  have hab := sum_mul_eq_sub_sub_integral_mul c (zero_le_one.trans hx) hxy
    (fun t ht => (hder t (hx.trans ht.1)).differentiableAt) hint
  have hsum : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n * c n) =
      KMSource.AquilaHinge.partialSum bSeq y - KMSource.AquilaHinge.partialSum bSeq x := by
    rw [← cut_sum bSeq x y hxy]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [f, bSeq, c, div_eq_mul_inv, mul_comm]
  rw [hsum] at hab
  have hbd (t : ℝ) (ht : 1 ≤ t) : |f t * KMSource.AquilaHinge.partialSum c t| ≤ C0 * t ^ (-(1 / 4 : ℝ)) := by
    have ht0 : 0 < t := by linarith
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * |KMSource.AquilaHinge.partialSum c t|
        ≤ t⁻¹ * (C0 * t ^ (1 / 2 + 1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hM t ht) (inv_nonneg.mpr ht0.le)
      _ = C0 * (t ^ (-1 : ℝ) * t ^ (3 / 4 : ℝ)) := by
          rw [Real.rpow_neg_one]; norm_num; ring
      _ = C0 * t ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add ht0]; norm_num
  have hmono : y ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by norm_num)
  have hmaj : IntegrableOn (fun t : ℝ => C0 * t ^ (-(5 / 4 : ℝ))) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) (by linarith)).const_mul C0
  have hint_bd : |∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t| ≤
      4 * C0 * x ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t‖
        ≤ ∫ t in Set.Ioc x y, C0 * t ^ (-(5 / 4 : ℝ)) := by
          refine norm_integral_le_of_norm_le (hmaj.mono_set (fun _ ht => ht.1)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht1 : 1 ≤ t := hx.trans ht.1.le
          have ht0 : 0 < t := by linarith
          rw [Real.norm_eq_abs, (hder t ht1).deriv, abs_mul, abs_neg,
            abs_of_nonneg (by positivity : 0 ≤ (t ^ 2)⁻¹)]
          calc (t ^ 2)⁻¹ * |KMSource.AquilaHinge.partialSum c t|
              ≤ (t ^ 2)⁻¹ * (C0 * t ^ (1 / 2 + 1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hM t ht1) (by positivity)
            _ = C0 * (t ^ (-2 : ℝ) * t ^ (3 / 4 : ℝ)) := by
                rw [Real.rpow_neg ht0.le, Real.rpow_two]; norm_num; ring
            _ = C0 * t ^ (-(5 / 4 : ℝ)) := by
                rw [← Real.rpow_add ht0]; norm_num
      _ ≤ ∫ t in Set.Ioi x, C0 * t ^ (-(5 / 4 : ℝ)) :=
          setIntegral_mono_set hmaj
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
              mul_nonneg hC0.le (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _))
            (Filter.Eventually.of_forall fun _ ht => ht.1)
      _ = 4 * C0 * x ^ (-(1 / 4 : ℝ)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) (by linarith)]
          norm_num; ring
  have h1 : |f y * KMSource.AquilaHinge.partialSum c y| ≤ C0 * x ^ (-(1 / 4 : ℝ)) :=
    (hbd y (hx.trans hxy)).trans (mul_le_mul_of_nonneg_left hmono hC0.le)
  have h2 := hbd x hx
  have heq : KMSource.AquilaHinge.partialSum bSeq y - KMSource.AquilaHinge.partialSum bSeq x =
      (f y * KMSource.AquilaHinge.partialSum c y - f x * KMSource.AquilaHinge.partialSum c x) -
      ∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t := by
    simpa [c, KMSource.AquilaHinge.partialSum] using hab
  rw [heq]
  calc |(f y * KMSource.AquilaHinge.partialSum c y - f x * KMSource.AquilaHinge.partialSum c x) -
          ∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t|
      ≤ |f y * KMSource.AquilaHinge.partialSum c y - f x * KMSource.AquilaHinge.partialSum c x| +
        |∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t| := abs_sub _ _
    _ ≤ |f y * KMSource.AquilaHinge.partialSum c y| + |f x * KMSource.AquilaHinge.partialSum c x| +
        |∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t| := by
        linarith [abs_sub (f y * KMSource.AquilaHinge.partialSum c y) (f x * KMSource.AquilaHinge.partialSum c x)]
    _ ≤ 6 * C0 * x ^ (-(1 / 4 : ℝ)) := by linarith

private theorem mob_blocks :
    ∃ C x : ℝ, 0 < C ∧ 0 < x ∧ x < 1 ∧ ∀ r i j : ℕ, 2^r ≤ i → j ≤ 2^(r+1) →
    |∑ k ∈ Ioc i j, mu k / (k:ℝ)| ≤ C * x^r := by
  obtain ⟨C,hC,h⟩ := bSeq_tail_bound
  refine ⟨C,(2:ℝ)^(-(1/4:ℝ)),hC,by positivity,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num),?_⟩
  intro r i j hi _
  by_cases hij : i ≤ j
  · have hi₁ : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ (2:ℕ)^r from one_le_pow₀ (by decide)).trans hi
    have hcut := cut_sum bSeq i j (by exact_mod_cast hij)
    rw [Nat.floor_natCast, Nat.floor_natCast] at hcut
    change |∑ k ∈ Ioc i j, bSeq k| ≤ _
    rw [hcut]
    refine (h i j hi₁ (by exact_mod_cast hij)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm,Real.rpow_mul (by norm_num)]
    rw [Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hi) (by norm_num)
  rw [Ioc_eq_empty_of_le (by omega : j ≤ i),sum_empty,abs_zero]
  positivity

private theorem block_partition (u : Finset ℕ) (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Icc 1 (2^N) ∩ u, f k =
    (if 1 ∈ u then f 1 else 0) + ∑ r ∈ range N, ∑ k ∈ block r ∩ u, f k := by
  induction N with
  | zero =>
    by_cases hu : 1 ∈ u <;> simp [hu, singleton_inter]
  | succ N ih =>
    have hl : 1 ≤ (2:ℕ)^N := show 0 < _ by positivity
    have hh : (2:ℕ)^N ≤ 2^(N+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have he : Icc 1 (2^(N+1)) ∩ u = (Icc 1 (2^N) ∩ u) ∪ (block N ∩ u) := by
      ext k
      simp only [mem_inter, mem_Icc, mem_union, block, mem_Ioc]
      grind
    have hd : Disjoint (Icc 1 (2^N) ∩ u) (block N ∩ u) := by
      rw [disjoint_left]
      intro k hk hk'
      exact not_lt.mpr (mem_Icc.mp (mem_inter.mp hk).1).2 (mem_Ioc.mp (mem_inter.mp hk').1).1
    rw [he, sum_union hd, ih, sum_range_succ, add_assoc]

theorem mob_family :
    ∃ D : ℝ, 0 < D ∧ ∀ (ι : Type) (s : Finset ι) (i j : ι → ℕ) (L : ℕ),
    (s.filter fun a => 1 ∈ Ioc (i a) (j a)).card ≤ L →
    (∀ r, (s.filter fun a => (block r ∩ Ioc (i a) (j a)).Nonempty).card ≤ L) →
    ∑ a ∈ s, |∑ k ∈ Ioc (i a) (j a), mu k / k| ≤ D * L := by
  obtain ⟨C,x,hC,hx,hx1,h⟩ := mob_blocks
  refine ⟨1+(∑' r : ℕ, x^r)*C, by positivity, ?_⟩
  intro ι s i j L h1 hL
  let N := s.sup j
  let f := fun k : ℕ => mu k / k
  let F := fun (r : ℕ) (a : ι) => ∑ k ∈ block r ∩ Ioc (i a) (j a), f k
  let G := fun a => if 1 ∈ Ioc (i a) (j a) then (1:ℝ) else 0
  have hb (a : ι) (ha : a ∈ s) :
      |∑ k ∈ Ioc (i a) (j a), mu k / k| ≤ G a + ∑ r ∈ range N, |F r a| := by
    have hs : Ioc (i a) (j a) ⊆ Icc 1 (2^N) := by
      intro k hk
      have hp := mem_Ioc.mp hk
      have hj : j a ≤ N := le_sup (f := j) ha
      have hn := Nat.lt_two_pow_self (n := N)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hh := block_partition (Ioc (i a) (j a)) f N
    rw [inter_eq_right.mpr hs] at hh
    change |∑ k ∈ Ioc (i a) (j a), f k| ≤ _
    rw [hh]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_sum_le_sum_abs _ _))
    simp [f, mu, G, apply_ite abs]
  have hg : (∑ a ∈ s, G a) ≤ L := by
    unfold G
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr h1
  have hf (r : ℕ) :
      (∑ a ∈ s, |F r a|) ≤ (L:ℝ) * C * (x^r) := by
    let t := s.filter fun a => (block r ∩ Ioc (i a) (j a)).Nonempty
    have hs : ∑ a ∈ t, |F r a| = ∑ a ∈ s, |F r a| := by
      refine sum_subset (filter_subset _ _) fun a ha hn => ?_
      have hem : block r ∩ Ioc (i a) (j a) = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hne => hn (mem_filter.mpr ⟨ha,hne⟩))
      simp [F, hem]
    rw [← hs]
    calc
      _ ≤ ∑ _a ∈ t, C * x^r := by
        refine sum_le_sum fun a _ => ?_
        unfold F block
        rw [Ioc_inter_Ioc]
        exact h _ _ _ (le_max_left _ _) (min_le_left _ _)
      _ ≤ (L:ℝ) * (C * x^r) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hL r)) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, sum_comm (s := s) (t := range N)]
  refine (add_le_add hg (sum_le_sum (fun r _ => hf r))).trans ?_
  rw [← mul_sum]
  have hv := (summable_geometric_of_lt_one hx.le hx1).sum_le_tsum (range N)
    (fun _ _ => by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (L:ℝ)*C)]

end MVFour.Outer
