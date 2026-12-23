import Mathlib

namespace ClosureC15AxisMonomialShrinkProof

private lemma head_eq_scaled {R : Type} [CommRing R] (k j : ℕ)
    (hdeg : 2 * (j / 2 - j % 2 - k) + 3 * (j % 2) + (4 * k - j) = 2 * k)
    (N x y z : R) :
    N ^ (2 * k) * x ^ (j / 2 - j % 2 - k) * y ^ (j % 2) * z ^ (4 * k - j) =
      (N ^ 2 * x) ^ (j / 2 - j % 2 - k) * (N ^ 3 * y) ^ (j % 2) * (N * z) ^ (4 * k - j) := by
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  calc N ^ (2 * k) * x ^ (j / 2 - j % 2 - k) * y ^ (j % 2) * z ^ (4 * k - j)
      = N ^ (2 * (j / 2 - j % 2 - k) + 3 * (j % 2) + (4 * k - j)) *
          x ^ (j / 2 - j % 2 - k) * y ^ (j % 2) * z ^ (4 * k - j) := by rw [hdeg]
    _ = N ^ (2 * (j / 2 - j % 2 - k)) * N ^ (3 * (j % 2)) * N ^ (4 * k - j) *
          x ^ (j / 2 - j % 2 - k) * y ^ (j % 2) * z ^ (4 * k - j) := by rw [pow_add, pow_add]
    _ = N ^ (2 * (j / 2 - j % 2 - k)) * x ^ (j / 2 - j % 2 - k) *
          (N ^ (3 * (j % 2)) * y ^ (j % 2)) * (N ^ (4 * k - j) * z ^ (4 * k - j)) := by ring

private lemma ultrametric_sum_le {F : Type} [Field F] (v : AbsoluteValue F ℝ)
    (hul : ∀ a b : F, v (a + b) ≤ max (v a) (v b)) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → F) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (s.sum f) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simp [hB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hul _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

end ClosureC15AxisMonomialShrinkProof

theorem Conjectures.Bsd.ClosureC15AxisMonomialShrink : (∀ (k : ℕ),
  (let poles : Finset ℕ := (Finset.range (4*k+1)).erase 1;
   let xp : ℕ → ℕ := fun j => j / 2 - j % 2;
   let yp : ℕ → ℕ := fun j => j % 2;
   poles.card = max (4*k) 1 ∧
   (∀ j ∈ poles, 2*xp j + 3*yp j = j ∧ yp j ≤ 1 ∧
     (k ≤ xp j → 2*(xp j - k) + 3*yp j + (4*k - j) = 2*k ∧
       (xp j - k) + yp j + (4*k - j) ≤ 2*k) ∧
     (xp j < k → k ≤ 4*k - j)) ∧
   (∀ (R : Type) [CommRing R] (N : Rˣ) (x y z : R) (c : ℕ → R),
     (let mono : ℕ → R := fun j => x ^ (xp j) * y ^ (yp j) * z^(4*k - j);
      let head : ℕ → R := fun j => if k ≤ xp j then
        (N : R)^(2*k) * x^(xp j - k) * y ^ (yp j) * z^(4*k - j) else 0;
      let V : R := ((N⁻¹ : Rˣ) : R)^(2*k) * x^k;
      (∀ j ∈ poles, k ≤ xp j →
        head j = ((N : R)^2*x)^(xp j - k) * ((N : R)^3*y) ^ (yp j) * ((N : R)*z)^(4*k - j)) ∧
      (z^k = 0 → ∀ j ∈ poles, head j * V = mono j) ∧
      (z^k = 0 → poles.sum (fun j => c j * mono j) =
        poles.sum (fun j => c j * head j) * V))) ∧
   (∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (N x y z : F) (c : ℕ → F),
     (let head : ℕ → F := fun j => if k ≤ xp j then
        N^(2*k) * x^(xp j - k) * y ^ (yp j) * z^(4*k - j) else 0;
      let t : F := poles.sum (fun j => c j * head j);
      (∀ B C L : ℝ, 0 ≤ B → 0 ≤ C → 0 ≤ L →
        (∀ j ∈ poles, v (c j) ≤ B * Real.exp (4*C*(k : ℝ))) →
        v (N^2*x) ≤ Real.exp L → v (N^3*y) ≤ Real.exp L →
        v (N*z) ≤ Real.exp L →
        v t ≤ B * Real.exp ((4+4*C+2*L)*(k : ℝ))) ∧
      (∀ B : ℝ, 0 ≤ B →
        (∀ a b : F, v (a+b) ≤ max (v a) (v b)) →
        (∀ j ∈ poles, v (c j) ≤ B) →
        v (N^2*x) ≤ 1 → v (N^3*y) ≤ 1 → v (N*z) ≤ 1 → v t ≤ B))))) := by
  intro k poles xp yp
  have hcard : poles.card = max (4 * k) 1 := by
    cases k with
    | zero =>
      simp [poles]
    | succ m =>
      have h1 : 1 ∈ Finset.range (4 * (m + 1) + 1) := Finset.mem_range.mpr (by omega)
      rw [show poles = (Finset.range (4 * (m + 1) + 1)).erase 1 from rfl,
        Finset.card_erase_of_mem h1, Finset.card_range]
      omega
  have hdeg : ∀ j ∈ poles, 2 * xp j + 3 * yp j = j ∧ yp j ≤ 1 ∧
      (k ≤ xp j → 2 * (xp j - k) + 3 * yp j + (4 * k - j) = 2 * k ∧
        (xp j - k) + yp j + (4 * k - j) ≤ 2 * k) ∧
      (xp j < k → k ≤ 4 * k - j) := by
    intro j hj
    have hj' : j ≠ 1 ∧ j < 4 * k + 1 := by
      simpa [poles] using hj
    refine ⟨by simp only [xp, yp]; omega, by simp only [yp]; omega, ?_, ?_⟩
    · intro hle
      simp only [xp, yp] at hle ⊢
      omega
    · intro hlt
      simp only [xp] at hlt
      omega
  refine ⟨hcard, hdeg, ?_, ?_⟩
  · intro R _ N x y z c mono head V
    have hhead : ∀ j ∈ poles, k ≤ xp j →
        head j = ((N : R) ^ 2 * x) ^ (xp j - k) * ((N : R) ^ 3 * y) ^ (yp j) *
          ((N : R) * z) ^ (4 * k - j) := by
      intro j hj hle
      simp only [head, hle, ↓reduceIte]
      exact ClosureC15AxisMonomialShrinkProof.head_eq_scaled k j ((hdeg j hj).2.2.1 hle).1 (N : R) x y z
    have hmul : z ^ k = 0 → ∀ j ∈ poles, head j * V = mono j := by
      intro hz j hj
      by_cases hle : k ≤ xp j
      · simp only [head, hle, ↓reduceIte, V, mono]
        have hNinv : (N : R) ^ (2 * k) * ((N⁻¹ : Rˣ) : R) ^ (2 * k) = 1 := by
          rw [← mul_pow, Units.mul_inv, one_pow]
        have hxpow : x ^ (xp j - k) * x ^ k = x ^ (xp j) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        calc (N : R) ^ (2 * k) * x ^ (xp j - k) * y ^ (yp j) * z ^ (4 * k - j) *
              (((N⁻¹ : Rˣ) : R) ^ (2 * k) * x ^ k)
            = ((N : R) ^ (2 * k) * ((N⁻¹ : Rˣ) : R) ^ (2 * k)) *
              (x ^ (xp j - k) * x ^ k) * y ^ (yp j) * z ^ (4 * k - j) := by ring
          _ = 1 * x ^ (xp j) * y ^ (yp j) * z ^ (4 * k - j) := by rw [hNinv, hxpow]
          _ = x ^ (xp j) * y ^ (yp j) * z ^ (4 * k - j) := by ring
      · have hlt : xp j < k := Nat.lt_of_not_le hle
        have hzk : k ≤ 4 * k - j := (hdeg j hj).2.2.2 hlt
        have hz0 : z ^ (4 * k - j) = 0 := by
          rw [← Nat.add_sub_of_le hzk, pow_add, hz, zero_mul]
        simp [head, hle, mono, hz0]
    refine ⟨hhead, hmul, ?_⟩
    intro hz
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_assoc, hmul hz j hj]
  · intro F _ v N x y z c head t
    refine ⟨?_, ?_⟩
    · intro B C L hB hC hL hc hx hy hz
      have hterm : ∀ j ∈ poles, v (c j * head j) ≤ B * Real.exp ((4 * C + 2 * L) * (k : ℝ)) := by
        intro j hj
        by_cases hle : k ≤ xp j
        · have hheq : head j = (N ^ 2 * x) ^ (xp j - k) * (N ^ 3 * y) ^ (yp j) *
              (N * z) ^ (4 * k - j) := by
            simp only [head, hle, ↓reduceIte]
            exact ClosureC15AxisMonomialShrinkProof.head_eq_scaled k j ((hdeg j hj).2.2.1 hle).1 N x y z
          have hvhead : v (head j) ≤ Real.exp (2 * L * (k : ℝ)) := by
            rw [hheq, map_mul, map_mul, map_pow, map_pow, map_pow]
            have h1 : v (N ^ 2 * x) ^ (xp j - k) ≤ Real.exp L ^ (xp j - k) :=
              pow_le_pow_left₀ (v.nonneg _) hx _
            have h2 : v (N ^ 3 * y) ^ (yp j) ≤ Real.exp L ^ (yp j) :=
              pow_le_pow_left₀ (v.nonneg _) hy _
            have h3 : v (N * z) ^ (4 * k - j) ≤ Real.exp L ^ (4 * k - j) :=
              pow_le_pow_left₀ (v.nonneg _) hz _
            have hprod : v (N ^ 2 * x) ^ (xp j - k) * v (N ^ 3 * y) ^ (yp j) *
                v (N * z) ^ (4 * k - j) ≤
                Real.exp L ^ (xp j - k) * Real.exp L ^ (yp j) * Real.exp L ^ (4 * k - j) :=
              mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
                (by positivity) (by positivity)
            refine hprod.trans ?_
            rw [← pow_add, ← pow_add, ← Real.exp_nat_mul]
            apply Real.exp_le_exp.mpr
            have hle_sum : ((xp j - k + yp j + (4 * k - j) : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
              have hnat : xp j - k + yp j + (4 * k - j) ≤ 2 * k := ((hdeg j hj).2.2.1 hle).2
              exact_mod_cast hnat
            nlinarith
          rw [map_mul]
          calc v (c j) * v (head j)
              ≤ (B * Real.exp (4 * C * (k : ℝ))) * Real.exp (2 * L * (k : ℝ)) :=
                mul_le_mul (hc j hj) hvhead (v.nonneg _) (by positivity)
            _ = B * (Real.exp (4 * C * (k : ℝ)) * Real.exp (2 * L * (k : ℝ))) := by ring
            _ = B * Real.exp ((4 * C + 2 * L) * (k : ℝ)) := by
                rw [← Real.exp_add]; congr 2; ring
        · simp only [head, hle, ↓reduceIte, mul_zero, map_zero]
          positivity
      have hsum : v t ≤ (poles.card : ℝ) * (B * Real.exp ((4 * C + 2 * L) * (k : ℝ))) := by
        calc v t ≤ poles.sum (fun j => v (c j * head j)) := v.sum_le poles _
          _ ≤ poles.sum (fun _ => B * Real.exp ((4 * C + 2 * L) * (k : ℝ))) :=
              Finset.sum_le_sum hterm
          _ = (poles.card : ℝ) * (B * Real.exp ((4 * C + 2 * L) * (k : ℝ))) := by
              simp [nsmul_eq_mul]
      have hcard_exp : (poles.card : ℝ) ≤ Real.exp (4 * (k : ℝ)) := by
        rw [hcard]
        cases k with
        | zero => simp
        | succ m =>
          have hmx : max (4 * (m + 1)) 1 = 4 * (m + 1) := by omega
          rw [hmx]
          have hexp := Real.add_one_le_exp (4 * ((m + 1 : ℕ) : ℝ))
          push_cast at hexp ⊢
          linarith
      calc v t ≤ (poles.card : ℝ) * (B * Real.exp ((4 * C + 2 * L) * (k : ℝ))) := hsum
        _ ≤ Real.exp (4 * (k : ℝ)) * (B * Real.exp ((4 * C + 2 * L) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_exp (by positivity)
        _ = B * (Real.exp (4 * (k : ℝ)) * Real.exp ((4 * C + 2 * L) * (k : ℝ))) := by ring
        _ = B * Real.exp ((4 + 4 * C + 2 * L) * (k : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    · intro B hB hul hc hx hy hz
      refine ClosureC15AxisMonomialShrinkProof.ultrametric_sum_le v hul poles _ B hB ?_
      intro j hj
      by_cases hle : k ≤ xp j
      · have hheq : head j = (N ^ 2 * x) ^ (xp j - k) * (N ^ 3 * y) ^ (yp j) *
            (N * z) ^ (4 * k - j) := by
          simp only [head, hle, ↓reduceIte]
          exact ClosureC15AxisMonomialShrinkProof.head_eq_scaled k j ((hdeg j hj).2.2.1 hle).1 N x y z
        have hvhead : v (head j) ≤ 1 := by
          rw [hheq, map_mul, map_mul, map_pow, map_pow, map_pow]
          have h1 : v (N ^ 2 * x) ^ (xp j - k) ≤ 1 := pow_le_one₀ (v.nonneg _) hx
          have h2 : v (N ^ 3 * y) ^ (yp j) ≤ 1 := pow_le_one₀ (v.nonneg _) hy
          have h3 : v (N * z) ^ (4 * k - j) ≤ 1 := pow_le_one₀ (v.nonneg _) hz
          exact mul_le_one₀ (mul_le_one₀ h1 (by positivity) h2) (by positivity) h3
        rw [map_mul]
        calc v (c j) * v (head j) ≤ B * 1 := mul_le_mul (hc j hj) hvhead (v.nonneg _) hB
          _ = B := mul_one B
      · simp [head, hle, hB]
