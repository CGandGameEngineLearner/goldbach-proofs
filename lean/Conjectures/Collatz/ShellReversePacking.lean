import Mathlib
import Conjectures.Collatz.ShellTiltedDictionary
import Conjectures.Collatz.ArcEndpoint

theorem Conjectures.Collatz.ShellReversePacking : (by
  classical
  exact (let lg := fun z : ℝ => Real.log z / Real.log 2;
    let α := lg 3;
    ∀ (n : ℕ) (S : Finset ℕ) (x a : ℕ → ℕ → ℕ),
      (∀ i ∈ S, (∀ j ≤ n, x i j % 2 = 1) ∧ x i 0 < 2 * 3 ^ n ∧
        ∀ j < n, 0 < a i j ∧ 2 ^ a i j * x i j = 3 * x i (j+1) + 1) →
      Set.InjOn (fun i => x i 0) (↑S : Set ℕ) →
      (∑ i ∈ S, ((7 : ℝ) / 5) ^ ((∑ j ∈ Finset.range n, (a i j : ℝ)) - α * n) *
        ((1 : ℝ) / 65536) ^ (∑ j ∈ Finset.range n, (a i j - 2))) ≤
        ((1973 : ℝ) / 1000) ^ n)) := by
  classical
  dsimp only
  intro n S x a hx hinj
  let z : ℝ := (7 : ℝ) / 5
  let u : ℝ := (1 : ℝ) / 65536
  let α : ℝ := Real.log 3 / Real.log 2
  let c : ℝ := (1973 : ℝ) / 1000
  change (∑ i ∈ S, z ^ ((∑ j ∈ Finset.range n, (a i j : ℝ)) - α * n) *
      u ^ (∑ j ∈ Finset.range n, (a i j - 2))) ≤ c ^ n
  let β : ℝ := z ^ (1 - α)
  let C : ℝ := 1 + z / (1 - z * u)
  let w : ℕ → (Fin n → ℕ) := fun i j => a i (j : ℕ)
  let G : (Fin n → ℕ) → ℝ := fun v =>
    z ^ (∑ j : Fin n, (v j - 1)) * u ^ (∑ j : Fin n, (v j - 2))
  have hzpos : 0 < z := by dsimp only [z]; norm_num
  have hz1 : 1 < z := by dsimp only [z]; norm_num
  have hu0 : 0 ≤ u := by dsimp only [u]; norm_num
  have hzu1 : z * u < 1 := by dsimp only [z, u]; norm_num
  -- Endpoints are injective, hence the word map is injective on S.
  have hwinj : Set.InjOn w (↑S : Set ℕ) := by
    intro i hi j hj hwij
    have hiS : i ∈ S := Finset.mem_coe.mp hi
    have hjS : j ∈ S := Finset.mem_coe.mp hj
    let b : ℕ → ℕ := fun k => if k < n then a i (n - 1 - k) else 0
    let yi : ℕ → ℕ := fun k => x i (n - k)
    let yj : ℕ → ℕ := fun k => x j (n - k)
    have hodd_i : ∀ k : ℕ, k ≤ n → yi k % 2 = 1 := by
      intro k hk
      dsimp only [yi]
      exact (hx i hiS).1 (n - k) (Nat.sub_le n k)
    have hodd_j : ∀ k : ℕ, k ≤ n → yj k % 2 = 1 := by
      intro k hk
      dsimp only [yj]
      exact (hx j hjS).1 (n - k) (Nat.sub_le n k)
    have hstep_i : ∀ k : ℕ, k < n → 0 < b k ∧ 2 ^ b k * yi (k + 1) = 3 * yi k + 1 := by
      intro k hk
      have hbk : b k = a i (n - 1 - k) := by simp [b, hk]
      have hkn : n - 1 - k < n := by omega
      have hstep := ((hx i hiS).2.2 (n - 1 - k) hkn)
      refine ⟨by rw [hbk]; exact hstep.1, ?_⟩
      rw [hbk]
      have h1 : yi (k + 1) = x i (n - 1 - k) := by
        dsimp only [yi]
        have harg : n - (k + 1) = n - 1 - k := by omega
        rw [harg]
      have h2 : yi k = x i (n - 1 - k + 1) := by
        dsimp only [yi]
        have harg : n - k = n - 1 - k + 1 := by omega
        rw [harg]
      rw [h1, h2]
      exact hstep.2
    have hstep_j : ∀ k : ℕ, k < n → 0 < b k ∧ 2 ^ b k * yj (k + 1) = 3 * yj k + 1 := by
      intro k hk
      have hbk : b k = a i (n - 1 - k) := by simp [b, hk]
      have heqa : a i (n - 1 - k) = a j (n - 1 - k) := by
        have h := congrFun hwij ⟨n - 1 - k, by omega⟩
        simpa only [w] using h
      have hbkj : b k = a j (n - 1 - k) := by rw [hbk, heqa]
      have hkn : n - 1 - k < n := by omega
      have hstep := ((hx j hjS).2.2 (n - 1 - k) hkn)
      refine ⟨by rw [hbkj]; exact hstep.1, ?_⟩
      rw [hbkj]
      have h1 : yj (k + 1) = x j (n - 1 - k) := by
        dsimp only [yj]
        have harg : n - (k + 1) = n - 1 - k := by omega
        rw [harg]
      have h2 : yj k = x j (n - 1 - k + 1) := by
        dsimp only [yj]
        have harg : n - k = n - 1 - k + 1 := by omega
        rw [harg]
      rw [h1, h2]
      exact hstep.2
    have heq := Conjectures.Collatz.ArcEndpoint n yi yj b ⟨hodd_i, hstep_i⟩ ⟨hodd_j, hstep_j⟩
      (by simpa only [yi, Nat.sub_self] using (hx i hiS).2.1)
      (by simpa only [yj, Nat.sub_self] using (hx j hjS).2.1)
    have hx0 : x i 0 = x j 0 := by
      simpa only [yi, yj, Nat.sub_self] using heq
    exact hinj hi hj hx0
  have hwinjF : ∀ i ∈ S, ∀ j ∈ S, w i = w j → i = j := by
    intro i hi j hj h
    exact hwinj (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) h
  have hposW : ∀ v ∈ S.image w, ∀ j : Fin n, 0 < v j := by
    intro v hv j
    rw [Finset.mem_image] at hv
    rcases hv with ⟨i, hi, rfl⟩
    dsimp only [w]
    exact ((hx i hi).2.2 (j : ℕ) j.isLt).1
  have hdict := Conjectures.Collatz.ShellTiltedDictionary n (S.image w) z u hzpos hu0 hzu1 hposW
  change (∑ v ∈ S.image w, G v) ≤ C ^ n at hdict
  have hterm : ∀ i ∈ S,
      z ^ ((∑ j ∈ Finset.range n, (a i j : ℝ)) - α * n) *
        u ^ (∑ j ∈ Finset.range n, (a i j - 2)) = β ^ n * G (w i) := by
    intro i hi
    have hposij : ∀ j ∈ Finset.range n, 0 < a i j :=
      fun j hj => ((hx i hi).2.2 j (Finset.mem_range.mp hj)).1
    let N : ℕ := ∑ j ∈ Finset.range n, (a i j - 1)
    have hnat : (∑ j ∈ Finset.range n, a i j) = N + n := by
      have hpt : ∀ j ∈ Finset.range n, a i j = (a i j - 1) + 1 := by
        intro j hj
        have := hposij j hj
        omega
      calc (∑ j ∈ Finset.range n, a i j)
          = ∑ j ∈ Finset.range n, ((a i j - 1) + 1) := Finset.sum_congr rfl hpt
        _ = (∑ j ∈ Finset.range n, (a i j - 1)) + ∑ j ∈ Finset.range n, (1 : ℕ) :=
              Finset.sum_add_distrib
        _ = (∑ j ∈ Finset.range n, (a i j - 1)) + n := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        _ = N + n := rfl
    have hA : (∑ j ∈ Finset.range n, (a i j : ℝ)) = (N : ℝ) + n := by
      rw [← Nat.cast_sum, hnat]
      push_cast
      ring
    have hExp : (∑ j ∈ Finset.range n, (a i j : ℝ)) - α * n =
        (N : ℝ) + (n : ℝ) * (1 - α) := by
      rw [hA]
      ring
    have hzpow : z ^ ((N : ℝ) + (n : ℝ) * (1 - α)) = z ^ N * β ^ n := by
      rw [Real.rpow_add hzpos]
      rw [show (n : ℝ) * (1 - α) = (1 - α) * (n : ℝ) by ring]
      rw [Real.rpow_mul (le_of_lt hzpos), Real.rpow_natCast, Real.rpow_natCast]
    have hw1 : (∑ j : Fin n, (w i j - 1)) = ∑ j ∈ Finset.range n, (a i j - 1) := by
      dsimp only [w]
      rw [Fin.sum_univ_eq_sum_range (fun k => a i k - 1)]
    have hw2 : (∑ j : Fin n, (w i j - 2)) = ∑ j ∈ Finset.range n, (a i j - 2) := by
      dsimp only [w]
      rw [Fin.sum_univ_eq_sum_range (fun k => a i k - 2)]
    have hN : N = ∑ j : Fin n, (w i j - 1) := hw1.symm
    calc z ^ ((∑ j ∈ Finset.range n, (a i j : ℝ)) - α * n) *
          u ^ (∑ j ∈ Finset.range n, (a i j - 2))
        = z ^ ((N : ℝ) + (n : ℝ) * (1 - α)) *
            u ^ (∑ j ∈ Finset.range n, (a i j - 2)) := by rw [hExp]
      _ = (z ^ N * β ^ n) * u ^ (∑ j : Fin n, (w i j - 2)) := by rw [hzpow, ← hw2]
      _ = (z ^ (∑ j : Fin n, (w i j - 1)) * β ^ n) *
            u ^ (∑ j : Fin n, (w i j - 2)) := by rw [hN]
      _ = β ^ n * G (w i) := by
            dsimp only [G]
            ring
  -- Numerical comparison: z^(1 - alpha) * (1 + z/(1 - z*u)) <= 1973/1000.
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloglt : (19 : ℝ) * Real.log 2 < 12 * Real.log 3 := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 19)
      (by norm_num : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    exact h
  have hα : (19 : ℝ) / 12 < α := by
    dsimp only [α]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 12) hlog2pos]
    linarith
  have hβ12 : β ^ 12 ≤ ((5 : ℝ) / 7) ^ 7 := by
    have hEq : β ^ 12 = z ^ ((1 - α) * (12 : ℝ)) := by
      dsimp only [β]
      rw [← Real.rpow_natCast (z ^ (1 - α)) 12]
      rw [← Real.rpow_mul (le_of_lt hzpos)]
      norm_num
    have hExp : (1 - α) * (12 : ℝ) ≤ (-7 : ℝ) := by linarith
    calc β ^ 12 = z ^ ((1 - α) * (12 : ℝ)) := hEq
      _ ≤ z ^ (-7 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hz1) hExp
      _ = ((5 : ℝ) / 7) ^ 7 := by
            have hneg : z ^ (-7 : ℝ) = (z ^ (7 : ℕ))⁻¹ := by
              rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg (le_of_lt hzpos), Real.rpow_natCast]
            rw [hneg]
            dsimp only [z]
            rw [← inv_pow, show ((7 : ℝ) / 5)⁻¹ = (5 : ℝ) / 7 by norm_num]
  have hCpos : 0 < C := by
    dsimp only [C]
    have h1 : 0 < 1 - z * u := by linarith
    have h2 : 0 ≤ z / (1 - z * u) := div_nonneg (le_of_lt hzpos) (le_of_lt h1)
    linarith
  have hrat : ((5 : ℝ) / 7) ^ 7 * C ^ 12 ≤ ((1973 : ℝ) / 1000) ^ 12 := by
    dsimp only [C, z, u]
    norm_num
  have hβ_nonneg : 0 ≤ β := le_of_lt (Real.rpow_pos_of_pos hzpos (1 - α))
  have hC_nonneg : 0 ≤ C := le_of_lt hCpos
  have hcpos : 0 < c := by dsimp only [c]; norm_num
  have hpowle : (β * C) ^ 12 ≤ c ^ 12 := by
    rw [mul_pow]
    calc β ^ 12 * C ^ 12 ≤ ((5 : ℝ) / 7) ^ 7 * C ^ 12 :=
          mul_le_mul_of_nonneg_right hβ12 (pow_nonneg hC_nonneg 12)
      _ ≤ c ^ 12 := by dsimp only [c]; exact hrat
  have hβC : β * C ≤ c :=
    le_of_pow_le_pow_left₀ (by norm_num : (12 : ℕ) ≠ 0) (le_of_lt hcpos) hpowle
  have hβC_nonneg : 0 ≤ β * C := mul_nonneg hβ_nonneg hC_nonneg
  calc (∑ i ∈ S, z ^ ((∑ j ∈ Finset.range n, (a i j : ℝ)) - α * n) *
        u ^ (∑ j ∈ Finset.range n, (a i j - 2)))
      = ∑ i ∈ S, β ^ n * G (w i) := Finset.sum_congr rfl hterm
    _ = β ^ n * ∑ i ∈ S, G (w i) :=
          (Finset.mul_sum (s := S) (a := β ^ n) (f := fun i => G (w i))).symm
    _ = β ^ n * ∑ v ∈ S.image w, G v := by
          rw [Finset.sum_image hwinj]
    _ ≤ β ^ n * C ^ n :=
          mul_le_mul_of_nonneg_left hdict (pow_nonneg hβ_nonneg n)
    _ = (β * C) ^ n := by rw [mul_pow]
    _ ≤ c ^ n := pow_le_pow_left₀ hβC_nonneg hβC n
