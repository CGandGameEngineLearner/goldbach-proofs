import Conjectures.EdgePublic.TothQuantitativePrefixLaw
namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Equiv

-- Refine the pair expansion of SymSplitMergeArcs.exp_cycle_sum_sq by conditioning
-- on the length of a marked orbit.  The off-diagonal terms have nonpositive sum.
private lemma cycleDiag {k : ℕ} (c : Fin k → ℝ) (hc : ∑ i, c i = 0)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ k) :
    unifK k (fun π => ∑ C ∈ (cyclesOf π).filter (fun C => C.card = n),
      (∑ j ∈ C, c j)^2) ≤ (1 / (k:ℝ)) * ∑ i, c i ^ 2 := by
  let J (x y : Fin k) (π : Perm (Fin k)) : ℝ :=
    if lenK k π x = n ∧ π.SameCycle x y then 1 else 0
  have hexp (π : Perm (Fin k)) :
      (∑ C ∈ (cyclesOf π).filter (fun C => C.card = n), (∑ j ∈ C, c j)^2) =
        ∑ i, ∑ j, (c i * c j) * J i j π := by
    rw [sum_filter, ← sum_cyclesOf_biUnion π]
    refine sum_congr rfl fun C hC => ?_
    rcases mem_image.mp hC with ⟨x, _, rfl⟩
    by_cases H : (orbitOf π x).card = n
    · rw [ite_eq_left H, sq, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hi' := (card_cycle_eq_lenK hC hi).symm.trans H
      rw [← orbitOf_eq_of_sameCycle (mem_orbitOf.mp hi)]
      simp [J, hi', orbitOf, mul_sum, ← sum_filter]
    · rw [ite_eq_right H]
      symm
      refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
      have hi' : lenK k π i ≠ n := fun h => H ((card_cycle_eq_lenK hC hi).trans h)
      simp [J, hi']
  simp_rw [hexp, unifK_sum, unifK_smul]
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hprob : ∃ t : ℝ, 0 ≤ t ∧ ∀ j, i ≠ j → unifK k (J i j) = t := by
    by_cases h : ∃ z, i ≠ z
    · obtain ⟨z, hz⟩ := h
      refine ⟨unifK k (J i z), unifK_nonneg fun _ => by unfold J; split <;> simp, ?_⟩
      intro j hj
      let e := swap z j
      rw [← unifK_conj k e (J i j)]
      congr 1
      ext π
      have hi : e i = i := swap_apply_of_ne_of_ne hz hj
      have hj' : e z = j := swap_apply_left z j
      have hsc : (e * π * e⁻¹).SameCycle (e i) (e z) ↔ π.SameCycle i z := by
        simp only [sameCycle_iff_exists_nat_iterate]
        exact ⟨fun ⟨r, hr⟩ => ⟨r, e.injective (by rwa [iterate_perm_conj] at hr)⟩,
          fun ⟨r, hr⟩ => ⟨r, by rw [iterate_perm_conj, hr]⟩⟩
      have he := lenK_conj k e π i
      rw [hi, hj'] at hsc
      rw [hi] at he
      simp only [J, he, hsc]
    exact ⟨0, le_rfl, fun j hj => (h ⟨j,hj⟩).elim⟩
  obtain ⟨t, ht, hh⟩ := hprob
  have hd : unifK k (J i i) = 1 / (k:ℝ) := by
    simpa [J, Perm.SameCycle.refl] using prob_lenK_eq k i hn hn'
  have hterm (j : Fin k) : c i * c j * unifK k (J i j) =
      (if i = j then (1 / (k:ℝ) - t) * c i ^ 2 else 0) + (c i * t) * c j := by
    by_cases hij : i = j
    · subst j; rw [hd, ite_eq_left rfl]; ring
    rw [hh j hij, ite_eq_right hij]; ring
  simp_rw [hterm]
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _), ← mul_sum, hc]
  nlinarith [mul_nonneg ht (sq_nonneg (c i))]

private lemma cycleMean {k : ℕ} (c : Fin k → ℝ) (hc : ∑ i, c i = 0)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ k) :
    unifK k (fun π => ∑ C ∈ (cyclesOf π).filter (fun C => C.card = n),
      |∑ j ∈ C, c j|) ≤ Real.sqrt ((1 / (k:ℝ)) * ∑ i, c i ^ 2) *
        (Real.sqrt (n:ℝ))⁻¹ := by
  let S (π : Perm (Fin k)) := (cyclesOf π).filter fun C => C.card = n
  let D (π : Perm (Fin k)) := ∑ C ∈ S π, |∑ j ∈ C, c j|
  let m := unifK k D
  let t := (n:ℝ) * m
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have H (π : Perm (Fin k)) : 2 * t * D π ≤
      t^2 * ((S π).card:ℝ) + ∑ C ∈ S π, (∑ j ∈ C, c j)^2 := by
    change 2 * t * (∑ C ∈ S π, |∑ j ∈ C, c j|) ≤ _
    rw [mul_sum, mul_comm (t^2), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun C _ => ?_
    nlinarith [sq_nonneg (t - |∑ j ∈ C, c j|), sq_abs (∑ j ∈ C, c j)]
  have H' := unifK_mono H
  rw [unifK_smul, unifK_add, unifK_smul, exp_count_cycles_of_len k hn hn'] at H'
  have ht : t^2 * (1 / (n:ℝ)) = (n:ℝ) * m^2 := by
    dsimp [t]; field_simp
  rw [ht] at H'
  have hsq : (n:ℝ) * m^2 ≤ (1 / (k:ℝ)) * ∑ i, c i ^ 2 := by
    refine le_trans ?_ (cycleDiag c hc hn hn')
    change 2 * ((n:ℝ) * m) * m ≤ (n:ℝ) * m ^ 2 + _ at H'
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hn0)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hn0.le, mul_comm]
  exact hsq

-- Telescope the increments of the square root.
private lemma cycleSqrt (K : ℕ) :
    ∑ j ∈ range K, (Real.sqrt ((j+1:ℕ):ℝ))⁻¹ ≤ 2 * Real.sqrt (K:ℝ) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hn : (0:ℝ) < (n+1:ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hi : (Real.sqrt ((n+1:ℕ):ℝ))⁻¹ ≤
        2 * (Real.sqrt ((n+1:ℕ):ℝ) - Real.sqrt (n:ℝ)) := by
      rw [inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr hn)]
      have ha := Real.sq_sqrt hn.le
      have hb := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      have hc : ((n+1:ℕ):ℝ) = (n:ℝ) + 1 := by push_cast; rfl
      nlinarith [sq_nonneg (Real.sqrt ((n+1:ℕ):ℝ) - Real.sqrt (n:ℝ))]
    linarith

theorem initialCycles {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℝ) :
    unifK k (fun π => ∑ C ∈ cyclesOf π, |(∑ i ∈ C, w i) -
      (∑ i, w i) * ((C.card:ℝ) / k)|) ≤ 2 * Real.sqrt (∑ i, w i ^ 2) := by
  let W := ∑ i, w i
  let c (i : Fin k) := w i - W / k
  have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hc : ∑ i, c i = 0 := by
    simp only [c, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ W hk0.ne', W, sub_self]
  have hc2 : ∑ i, c i ^ 2 ≤ ∑ i, w i ^ 2 := by
    have he i : c i ^ 2 = w i ^ 2 - (2 * (W/k)) * w i + (W/k)^2 := by dsimp [c]; ring
    simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hmul : (k:ℝ) * (W/k)^2 = W / k * W := by field_simp
    change (∑ i, w i ^ 2) - (2 * (W/k)) * W + _ ≤ _
    nlinarith [mul_nonneg hk0.le (sq_nonneg (W/k))]
  let F (j : ℕ) (π : Perm (Fin k)) :=
    ∑ C ∈ (cyclesOf π).filter (fun C => C.card = j+1), |∑ i ∈ C, c i|
  have hexp (π : Perm (Fin k)) : (∑ C ∈ cyclesOf π, |(∑ i ∈ C, w i) -
      (∑ i, w i) * ((C.card:ℝ) / k)|) = ∑ j ∈ range k, F j π := by
    simp only [F, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun C hC => ?_
    have hs : 0 < C.card ∧ C.card ≤ k := by
      rcases mem_image.mp hC with ⟨x, _, rfl⟩
      rw [card_orbitOf]
      exact ⟨lenK_pos k π x, lenK_le k π x⟩
    rw [sum_eq_single_of_mem (C.card-1) (mem_range.mpr (by omega))
      (fun j _ hj => ite_eq_right (by omega)), ite_eq_left (by omega)]
    congr 1
    simp only [c, W, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  simp_rw [hexp]
  rw [unifK_sum]
  refine le_trans (b := ∑ j ∈ range k, Real.sqrt ((1 / (k:ℝ)) * ∑ i, c i ^ 2) *
    (Real.sqrt ((j+1:ℕ):ℝ))⁻¹) (sum_le_sum fun j hj => cycleMean c hc (Nat.succ_pos _)
      (mem_range.mp hj)) ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (cycleSqrt k) (Real.sqrt_nonneg _)) ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one]
  have hs := Real.sqrt_pos.mpr hk0
  calc
    _ = 2 * Real.sqrt (∑ i, c i ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc2) (by norm_num)

end
end Path765
