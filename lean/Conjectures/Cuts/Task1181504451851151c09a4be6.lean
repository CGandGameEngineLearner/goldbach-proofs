import Mathlib

open Filter Finset ArithmeticFunction

private noncomputable def primeLog (m : ℕ) : ℝ :=
  if m.Prime then Real.log (m : ℝ) else 0

-- Adapted from goldbach-proofs PR #4998 (Apache-2.0). Working directly with
-- the nonnegative real sum avoids introducing the exponential weight at frequency zero.
private theorem primePowerSum_small :
    ∃ N : ℕ, ∀ n ≥ N,
      (∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m - primeLog m)) ≤
        (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp_tendsto
    hcast).bound (by norm_num : (0 : ℝ) < 1 / 2)
  apply eventually_atTop.mp
  filter_upwards [hlog, eventually_ge_atTop (1 : ℕ)] with n hl hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hl' : Real.log (n : ℝ) ≤ 1 / 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn'),
      abs_of_nonneg (Real.rpow_nonneg hpos.le (1 / 6 : ℝ))] using hl
  calc
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi, Chebyshev.theta, primeLog, Finset.sum_filter, Finset.sum_sub_distrib]
    _ ≤ 2 * Real.sqrt n * Real.log n := Chebyshev.psi_sub_theta_le hn'
    _ ≤ 2 * Real.sqrt n * (1 / 2 * (n : ℝ) ^ (1 / 6 : ℝ)) := by gcongr
    _ = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      ring
    _ = _ := by rw [← Real.rpow_add hpos]; norm_num

private theorem logAbsorbed :
    ∃ N : ℕ, ∀ n ≥ N,
      2 * Real.log (n : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) / 1000 := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto
    hcast).bound (by norm_num : (0 : ℝ) < 1 / 2000)
  apply eventually_atTop.mp
  filter_upwards [hlog, eventually_ge_atTop (1 : ℕ)] with n hl hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hl' : Real.log (n : ℝ) ≤ 1 / 2000 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn'),
      abs_of_nonneg (Real.rpow_nonneg hpos.le (1 / 3 : ℝ))] using hl
  calc
    _ ≤ 2 * (1 / 2000 * (n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr
    _ = ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) / 1000 := by ring
    _ = _ := by rw [← Real.rpow_add hpos]; norm_num

private theorem blockGeometry (n b w : ℕ) (hBW : b * w ≤ n / 2) :
    let box := (Finset.range b).product (Finset.range w)
    let f := fun p : ℕ × ℕ => n / 2 + p.1 * w + p.2
    (∀ p ∈ box, f p ≤ n) ∧
      Set.InjOn f (↑box : Set (ℕ × ℕ)) ∧
      Set.InjOn (fun p => n - f p) (↑box : Set (ℕ × ℕ)) := by
  intro box f
  have bound : ∀ p ∈ box, f p ≤ n := by
    intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    have hi' := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hi'
    have hj' := Finset.mem_range.mp hj
    dsimp [f]
    omega
  have hInj : Set.InjOn f (↑box : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := q
    have hj := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
    have hj' := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2
    change j < w at hj
    change j' < w at hj'
    change n / 2 + i * w + j = n / 2 + i' * w + j' at he
    have hi : i = i' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ht := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at ht
        omega
      · have ht := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at ht
        omega
    subst i'
    have hjEq : j = j' := by omega
    simp [hjEq]
  refine ⟨bound, hInj, ?_⟩
  intro p hp q hq he
  apply hInj hp hq
  have hp' := bound p (Finset.mem_coe.mp hp)
  have hq' := bound q (Finset.mem_coe.mp hq)
  dsimp only at he
  omega

private theorem sumBlockLe (n b w : ℕ) (f : ℕ × ℕ → ℕ) (u : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i)
    (hbound : ∀ p ∈ (Finset.range b).product (Finset.range w), f p ≤ n)
    (hinj : Set.InjOn f (↑((Finset.range b).product (Finset.range w)) :
      Set (ℕ × ℕ))) :
    (∑ i ∈ Finset.range b, ∑ j ∈ Finset.range w, u (f (i,j))) ≤
      ∑ i ∈ Finset.range (n + 1), u i := by
  classical
  rw [← Finset.sum_product (Finset.range b) (Finset.range w) (fun p => u (f p))]
  change (∑ p ∈ (Finset.range b).product (Finset.range w), u (f p)) ≤ _
  rw [← Finset.sum_image (f := u) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound p hp))) (by
    intro k _ _
    exact hu k)

private theorem dyadicBlockSize (k : ℕ) (hk : 12 ≤ k) :
    (2 : ℕ) ^ (k / 4 - 3) * 2 ^ (k - k / 4) ≤ 2 ^ k / 2 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ)), ← pow_add, ← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  omega

private theorem block_product_error (n H B : ℕ) (f : ℕ → ℕ → ℕ)
    (w : ℕ → ℝ) (E : ℝ) (hn : 1 ≤ n)
    (hw : ∀ k, w k ≤ vonMangoldt k)
    (hf : ∀ i ∈ range H, ∀ j ∈ range B, f i j ≤ n)
    (hsum : ∑ k ∈ range (n+1), (vonMangoldt k - w k) ≤ E)
    (hsum_left : (∑ i ∈ range H, ∑ j ∈ range B, (vonMangoldt (f i j) - w (f i j))) ≤
      ∑ k ∈ range (n+1), (vonMangoldt k - w k))
    (hsum_right : (∑ i ∈ range H, ∑ j ∈ range B, (vonMangoldt (n - f i j) - w (n - f i j))) ≤
      ∑ k ∈ range (n+1), (vonMangoldt k - w k)) :
    (∑ i ∈ range H, ∑ j ∈ range B, vonMangoldt (f i j) * vonMangoldt (n - f i j)) -
      (∑ i ∈ range H, ∑ j ∈ range B, w (f i j) * w (n - f i j)) ≤
      2 * Real.log (n:ℝ) * E := by
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hbound (k : ℕ) (hk : k ≤ n) : vonMangoldt k ≤ Real.log (n:ℝ) := by
    by_cases hzero : k = 0
    · subst k
      simpa using hlog
    · exact vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hzero) (by exact_mod_cast hk))
  calc
    _ = ∑ i ∈ range H, ∑ j ∈ range B,
        (vonMangoldt (f i j) * vonMangoldt (n - f i j) - w (f i j) * w (n - f i j)) := by
      simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ range H, ∑ j ∈ range B, Real.log (n:ℝ) *
        ((vonMangoldt (f i j) - w (f i j)) + (vonMangoldt (n - f i j) - w (n - f i j))) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      let a := f i j
      let b := n - a
      calc
        _ = (vonMangoldt a - w a) * vonMangoldt b + w a * (vonMangoldt b - w b) := by
          dsimp only [a, b]
          ring
        _ ≤ (vonMangoldt a - w a) * Real.log (n:ℝ) +
            Real.log (n:ℝ) * (vonMangoldt b - w b) := by
          have hleft := mul_le_mul_of_nonneg_left
            (hbound b (Nat.sub_le _ _)) (sub_nonneg.mpr (hw a))
          have hright := mul_le_mul_of_nonneg_right
            ((hw a).trans (hbound a (hf i hi j hj))) (sub_nonneg.mpr (hw b))
          linarith only [hleft, hright]
        _ = _ := by
          dsimp only [a, b]
          ring
    _ = Real.log (n:ℝ) *
        ((∑ i ∈ range H, ∑ j ∈ range B, (vonMangoldt (f i j) - w (f i j))) +
          (∑ i ∈ range H, ∑ j ∈ range B, (vonMangoldt (n - f i j) - w (n - f i j)))) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ Real.log (n:ℝ) * (E + E) := by
      apply mul_le_mul_of_nonneg_left _ hlog
      linarith only [hsum_left.trans hsum, hsum_right.trans hsum]
    _ = _ := by ring

theorem Conjectures.Cuts.Task1181504451851151c09a4be6 : (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := (2 : ℕ) ^ x2;     have x5 : ℕ := (2 : ℕ) ^ (x2 - x2 / (4 : ℕ));     have x6 : ℕ := (2 : ℕ) ^ (x2 / (4 : ℕ) - (3 : ℕ));     have x7 : ℕ → ℕ → ℕ := fun (x7 x8 : ℕ) => x4 / (2 : ℕ) + x7 * x5 + x8;     have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ);     ∑ x9 ∈ Finset.range x6, ∑ x10 ∈ Finset.range x5, ArithmeticFunction.vonMangoldt (x7 x9 x10) * ArithmeticFunction.vonMangoldt (x4 - x7 x9 x10) - ∑ x9 ∈ Finset.range x6, ∑ x10 ∈ Finset.range x5, x8 (x7 x9 x10) * x8 (x4 - x7 x9 x10) ≤ ↑x4 / (1000 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := primePowerSum_small
  obtain ⟨N₂, hN₂⟩ := logAbsorbed
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlarge : ∀ᶠ k : ℕ in atTop, max N₁ N₂ ≤ (2 : ℕ) ^ k :=
    ht.eventually (eventually_ge_atTop _)
  apply eventually_atTop.mp
  filter_upwards [hlarge, eventually_ge_atTop (12 : ℕ)] with k hk hk12
  let n : ℕ := 2 ^ k
  let b : ℕ := 2 ^ (k / 4 - 3)
  let w : ℕ := 2 ^ (k - k / 4)
  let f : ℕ × ℕ → ℕ := fun p => n / 2 + p.1 * w + p.2
  let u : ℕ → ℝ := fun m => vonMangoldt m - primeLog m
  change (∑ i ∈ range b, ∑ j ∈ range w,
      vonMangoldt (f (i,j)) * vonMangoldt (n - f (i,j))) -
    (∑ i ∈ range b, ∑ j ∈ range w, primeLog (f (i,j)) * primeLog (n - f (i,j))) ≤
      (n : ℝ) / 1000
  obtain ⟨hbound, hInj, hrefInj⟩ := blockGeometry n b w (dyadicBlockSize k hk12)
  have hw (m : ℕ) : primeLog m ≤ vonMangoldt m := by
    by_cases hm : m.Prime
    · simp [primeLog, hm, vonMangoldt_apply_prime]
    · simp [primeLog, hm]
  have hu (m : ℕ) : 0 ≤ u m := sub_nonneg.mpr (hw m)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hb (i : ℕ) (hi : i ∈ range b) (j : ℕ) (hj : j ∈ range w) : f (i,j) ≤ n :=
    hbound _ (mem_product.mpr ⟨hi, hj⟩)
  have hleft := sumBlockLe n b w f u hu hbound hInj
  have hright := sumBlockLe n b w (fun p => n - f p) u hu (fun p _ => Nat.sub_le _ _) hrefInj
  exact (block_product_error n b w (fun i j => f (i,j)) primeLog ((n : ℝ) ^ (2 / 3 : ℝ))
    hn hw hb (hN₁ n ((le_max_left _ _).trans hk)) hleft hright).trans
      (hN₂ n ((le_max_right _ _).trans hk))
