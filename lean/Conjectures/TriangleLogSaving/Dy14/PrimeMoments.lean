import Conjectures.TriangleLogSaving.Dy14.PrimeMomentsDefs

/-!
Uniform logarithmic moments of primes up to a variable power of N.
The first moment uses ErdosStraus.PrimeEstimates.Mertens.mertensFirst
from Goldbach.BinaryShiftShortMixedEnergy. Its sources include Goldbach
at 5a7853e, PrimeNumberTheoremAnd at c39a7511 and Sushaan Kandukoori's
erdos-straus-lean at f6c99eaa (Apache-2.0).
-/

namespace TriangleDensity

open Finset ErdosStraus.PrimeEstimates.Mertens
open scoped Classical

noncomputable section

private def momentAtom (N p : ℕ) : ℝ := tp N p / (p : ℝ)

private def momentSum (N : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ upto N b, momentAtom N p * tp N p ^ j

private theorem moment_mass_eq (N : ℕ) (b : ℝ) (j : ℕ) :
    mass (upto N b) (fun p => tp N p ^ (j + 1)) = momentSum N b j := by
  unfold mass momentSum
  refine Finset.sum_congr rfl fun p _ => ?_
  change tp N p ^ (j + 1) / (p : ℝ) = _
  rw [pow_succ, momentAtom]
  ring

private theorem moment_sum_zero (N : ℕ) (b : ℝ) :
    momentSum N b 0 = ∑ p ∈ upto N b, momentAtom N p := by
  simp only [momentSum, pow_zero, mul_one]

private theorem moment_log_pos {N : ℕ} (hN : 1 < N) : 0 < lg N :=
  Real.log_pos (by exact_mod_cast hN)

private theorem moment_log_atTop : Filter.Tendsto lg Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Extend the real cutoff in Mertens' estimate down to one. -/
private theorem moment_mertens :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      |(∑ p ∈ primesUpTo ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log y| ≤ C := by
  obtain ⟨C, hC, h⟩ := mertensFirst
  refine ⟨C + 2, by positivity, fun y hy => ?_⟩
  by_cases h2 : 2 ≤ y
  · exact (h y h2).trans (by linarith)
  · have hy0 := zero_le_one.trans hy
    have hf : ⌊y⌋₊ < 2 := by
      rw [Nat.floor_lt hy0]
      push_cast
      linarith
    rw [primesUpTo_eq_empty_of_le_one (show ⌊y⌋₊ ≤ 1 by omega), Finset.sum_empty,
      zero_sub, abs_neg, abs_of_nonneg (Real.log_nonneg hy)]
    linarith only [hC, h2, Real.log_le_self hy0]

private theorem moment_base :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ∀ b : ℝ, 0 ≤ b →
      |momentSum N b 0 - b| ≤ C / lg N := by
  obtain ⟨C, hC, h⟩ := moment_mertens
  refine ⟨C, hC, fun N hN b hb => ?_⟩
  have hL := moment_log_pos hN
  have hNr : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog : Real.log ((N : ℝ) ^ b) / lg N = b := by
    rw [Real.log_rpow (zero_lt_one.trans hNr)]
    change b * lg N / lg N = b
    field_simp
  have he : momentSum N b 0 - b =
      ((∑ p ∈ upto N b, Real.log (p : ℝ) / (p : ℝ)) - Real.log ((N : ℝ) ^ b)) / lg N := by
    rw [sub_div, hlog, moment_sum_zero, Finset.sum_div]
    apply congrArg (fun x : ℝ => x - b)
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold momentAtom tp
    ring
  rw [he, abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (h _ (Real.one_le_rpow hNr.le hb)) hL.le

/-- At a prime in the sum the moving cutoff selects exactly its initial segment. -/
private theorem moment_segment {N p : ℕ} {b : ℝ} (hN : 1 < N) (hp : p ∈ upto N b) :
    upto N (tp N p) = (upto N b).filter (fun q => q ≤ p) := by
  obtain ⟨hpp, hpb⟩ := mem_upto.mp hp
  have hL := moment_log_pos hN
  have hNr : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hep : Real.log (N : ℝ) * tp N p = Real.log (p : ℝ) := by
    change lg N * (Real.log (p : ℝ) / lg N) = _
    field_simp
  have hpow : (N : ℝ) ^ tp N p = (p : ℝ) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hNr), hep,
      Real.exp_log (by exact_mod_cast hpp.pos : (0 : ℝ) < (p : ℝ))]
  ext q
  rw [mem_upto, hpow, Nat.cast_le, Finset.mem_filter, mem_upto]
  exact ⟨fun h => ⟨⟨h.1, (Nat.cast_le.mpr h.2).trans hpb⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

private theorem moment_point {N p : ℕ} {b : ℝ} (hN : 1 < N) (hb : b ≤ 1)
    (hp : p ∈ upto N b) :
    0 ≤ tp N p ∧ tp N p ≤ 1 ∧ 0 ≤ momentAtom N p ∧ momentAtom N p ≤ 1 / lg N := by
  obtain ⟨hpp, hpb⟩ := mem_upto.mp hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans hN)
  have hL := moment_log_pos hN
  have ht : 0 ≤ tp N p := div_nonneg (Real.log_natCast_nonneg p) hL.le
  refine ⟨ht, ?_, div_nonneg ht hp0.le, ?_⟩
  · refine le_trans ?_ hb
    rw [tp, div_le_iff₀ hL]
    have hlog := Real.log_le_log hp0 hpb
    rw [Real.log_rpow hN0] at hlog
    exact hlog
  · calc
      momentAtom N p = Real.log (p : ℝ) / (p : ℝ) / lg N := by
        unfold momentAtom tp
        ring
      _ ≤ 1 / lg N := div_le_div_of_nonneg_right
        ((div_le_one hp0).mpr (Real.log_le_self hp0.le)) hL.le

/-- Split the square into the two triangles, counting the diagonal just once. -/
private theorem moment_triangle (P : Finset ℕ) (A B : ℕ → ℝ) :
    (∑ p ∈ P, A p) * (∑ q ∈ P, B q) =
      ∑ p ∈ P, (A p * (∑ q ∈ P.filter (fun q => q ≤ p), B q) +
        B p * ((∑ q ∈ P.filter (fun q => q ≤ p), A q) - A p)) := by
  have hs : (∑ p ∈ P, B p * ((∑ q ∈ P.filter (fun q => q ≤ p), A q) - A p)) =
      ∑ p ∈ P, ∑ q ∈ P, if p < q then A p * B q else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hset : P.filter (fun q => q ≤ p) = insert p (P.filter (fun q => q < p)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hqp⟩
        rcases hqp.eq_or_lt with he | hl
        · exact Or.inl he
        · exact Or.inr ⟨hq, hl⟩
      · rintro (rfl | ⟨hq, hl⟩)
        · exact ⟨hp, le_rfl⟩
        · exact ⟨hq, hl.le⟩
    rw [hset, Finset.sum_insert (by simp), add_sub_cancel_left,
      Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q < p <;> simp [hq, mul_comm]
  rw [Finset.sum_add_distrib, hs, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases le_or_gt q p with hle | hgt
  · rw [ite_eq_left hle, ite_eq_right (not_lt.mpr hle), add_zero]
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hgt, mul_zero, zero_add]

private theorem moment_product {N : ℕ} (hN : 1 < N) (b : ℝ) (j : ℕ) :
    momentSum N b 0 * momentSum N b j =
      ∑ p ∈ upto N b, momentAtom N p * (momentSum N (tp N p) j +
        tp N p ^ j * (momentSum N (tp N p) 0 - momentAtom N p)) := by
  rw [moment_sum_zero, momentSum, moment_triangle]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [moment_sum_zero, momentSum, moment_segment hN hp]
  ring

/-- Error in the product at the outer endpoint. -/
private theorem moment_outer_error {u v x y E F : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 2) (hy0 : 0 ≤ y) (hy : y ≤ 1)
    (hux : |u - x| ≤ F) (hvy : |v - y| ≤ E) :
    |u * v - x * y| ≤ 2 * E + F := by
  rw [show u * v - x * y = u * (v - y) + y * (u - x) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hu0]
    exact mul_le_mul hu hvy (abs_nonneg _) (by norm_num)
  · rw [abs_mul, abs_of_nonneg hy0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans hux

/-- At one moving endpoint, the omitted diagonal contributes at most R. -/
private theorem moment_inner_error (j : ℕ) {x y z a E F R : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (ha : 0 ≤ a) (haR : a ≤ R)
    (hy : |y - x| ≤ F) (hz : |z - x ^ (j + 1) / ((j : ℝ) + 1)| ≤ E) :
    |z + x ^ j * (y - a) - x ^ (j + 1) * (1 + 1 / ((j : ℝ) + 1))| ≤ E + (F + R) := by
  have he : z + x ^ j * (y - a) - x ^ (j + 1) * (1 + 1 / ((j : ℝ) + 1)) =
      (z - x ^ (j + 1) / ((j : ℝ) + 1)) + x ^ j * ((y - x) - a) := by
    rw [pow_succ]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add hz ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx j)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx hx1)).trans ?_
  exact (abs_sub _ _).trans (add_le_add hy ((abs_of_nonneg ha).le.trans haR))

/-- Compare two estimates of the same product and discard a factor at least one. -/
private theorem moment_recover {A B P c U V : ℝ} (hc : 1 ≤ c)
    (hleft : |P - B * c| ≤ U) (hright : |P - A * c| ≤ V) :
    |A - B| ≤ U + V := by
  calc
    _ ≤ |A - B| * c := le_mul_of_one_le_right (abs_nonneg _) hc
    _ = |(P - B * c) - (P - A * c)| := by
      rw [show (P - B * c) - (P - A * c) = (A - B) * c by ring, abs_mul,
        abs_of_nonneg (zero_le_one.trans hc)]
    _ ≤ U + V := (abs_sub _ _).trans (add_le_add hleft hright)

set_option maxHeartbeats 1000000 in
private theorem moment_inner_sum {N j : ℕ} {b E F : ℝ} (hN : 1 < N) (hb : b ≤ 1)
    (hzero : ∀ x : ℝ, 0 ≤ x → |momentSum N x 0 - x| ≤ F)
    (hj : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |momentSum N x j - x ^ (j + 1) / ((j : ℝ) + 1)| ≤ E) :
    |momentSum N b 0 * momentSum N b j -
      momentSum N b (j + 1) * (1 + 1 / ((j : ℝ) + 1))| ≤
      momentSum N b 0 * (E + (F + 1 / lg N)) := by
  have hs : momentSum N b (j + 1) = ∑ p ∈ upto N b, momentAtom N p * tp N p ^ (j + 1) := rfl
  rw [moment_product hN b j, hs, moment_sum_zero N b, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  obtain ⟨ht, ht1, ha, haR⟩ := moment_point hN hb hp
  rw [mul_assoc (momentAtom N p) (tp N p ^ (j + 1)), ← mul_sub, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left
    (moment_inner_error j ht ht1 ha haR (hzero _ ht) (hj _ ht ht1)) ha

set_option maxHeartbeats 1000000 in
private theorem moment_step {N j : ℕ} {b E F : ℝ} (hN : 1 < N) (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (hF : F ≤ 1) (hzero : ∀ x : ℝ, 0 ≤ x → |momentSum N x 0 - x| ≤ F)
    (hj : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |momentSum N x j - x ^ (j + 1) / ((j : ℝ) + 1)| ≤ E) :
    |momentSum N b (j + 1) - b ^ (j + 1 + 1) / (((j + 1 : ℕ) : ℝ) + 1)| ≤
      (2 * E + F) + 2 * (E + (F + 1 / lg N)) := by
  have hL := moment_log_pos hN
  have h0 := hzero b hb0
  have h1 := hj b hb0 hb
  have hF0 := (abs_nonneg _).trans h0
  have hE0 := (abs_nonneg _).trans h1
  have hmass : 0 ≤ momentSum N b 0 := by
    rw [moment_sum_zero]
    exact Finset.sum_nonneg fun p hp => (moment_point hN hb hp).2.2.1
  have htwo : momentSum N b 0 ≤ 2 := by
    linarith only [hb, hF, h0, le_abs_self (momentSum N b 0 - b)]
  have hy : b ^ (j + 1) / ((j : ℝ) + 1) ≤ 1 :=
    (div_le_self (pow_nonneg hb0 _) (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans
      (pow_le_one₀ hb0 hb)
  have hc : 1 ≤ 1 + 1 / ((j : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
  have hright := (moment_inner_sum hN hb hzero hj).trans
    (mul_le_mul_of_nonneg_right htwo (by positivity))
  refine moment_recover hc ?_ hright
  have hscale : b ^ (j + 1 + 1) / (((j + 1 : ℕ) : ℝ) + 1) * (1 + 1 / ((j : ℝ) + 1)) =
      b * (b ^ (j + 1) / ((j : ℝ) + 1)) := by
    rw [Nat.cast_add, Nat.cast_one, pow_succ b (j + 1)]
    field_simp
  rw [hscale]
  exact moment_outer_error hmass htwo (by positivity) hy h0 h1

theorem moment_bound (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in Filter.atTop, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      |mass (upto N b) (fun p => tp N p ^ (j + 1)) -
        b ^ (j + 1) / ((j : ℝ) + 1)| ≤ C / lg N := by
  simp only [moment_mass_eq]
  obtain ⟨K, hK, hzero⟩ := moment_base
  induction j with
  | zero =>
    refine ⟨K, hK, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (1 : ℕ)] with N hN
    intro b hb _
    simpa only [Nat.zero_add, Nat.cast_zero, zero_add, pow_one, div_one] using hzero N hN b hb
  | succ j ih =>
    obtain ⟨C, hC, he⟩ := ih
    refine ⟨4 * C + 3 * K + 2, by positivity, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (1 : ℕ), moment_log_atTop.eventually_ge_atTop K,
      he] with N hN hL hj
    intro b hb0 hb
    have hF : K / lg N ≤ 1 := (div_le_one (moment_log_pos hN)).mpr hL
    refine (moment_step hN hb0 hb hF (hzero N hN) hj).trans_eq ?_
    ring

theorem moment_close (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      |mass (upto N b) (fun p => tp N p ^ (j + 1)) -
        b ^ (j + 1) / ((j : ℝ) + 1)| ≤ t := by
  obtain ⟨C, hC, h⟩ := moment_bound j
  filter_upwards [h, moment_log_atTop.eventually_ge_atTop (C / t)] with N hN hL
  intro b hb0 hb
  have hpos := (div_pos hC ht).trans_le hL
  refine (hN b hb0 hb).trans ((div_le_iff₀ hpos).mpr ?_)
  rw [mul_comm t]
  exact (div_le_iff₀ ht).mp hL

end
end TriangleDensity
