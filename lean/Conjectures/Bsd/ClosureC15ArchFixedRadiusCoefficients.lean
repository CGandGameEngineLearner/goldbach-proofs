import Mathlib

namespace QuickArch

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

theorem cauchy (v : AbsoluteValue F ℝ) (hv : ∀ N : ℕ, v (N : F) = (N : ℝ)) {k : ℕ}
    (s : Finset (Fin k)) (p : Fin k → ℕ) (c : Fin k → F) (x : F) (A : ℝ)
    (inj : Set.InjOn p (↑s : Set (Fin k)))
    (h : ∀ z : F, v z = v x → v (s.sum (fun i => c i * z ^ (p i))) ≤ A)
    (i : Fin k) (hi : i ∈ s) : v (c i * x ^ (p i)) ≤ A := by
  set n := s.sup p + 1 with hn
  have pos : 0 < n := by omega
  have sm : ∀ {j}, j ∈ s → p j < n := fun hj => Nat.lt_succ_of_le (Finset.le_sup (f := p) hj)
  haveI : NeZero (n : F) := ⟨by exact_mod_cast pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F n
  have vζ : v ζ = 1 := by
    rw [← pow_left_inj₀ (v.nonneg _) zero_le_one pos.ne', ← map_pow, hζ.pow_eq_one,
      map_one, one_pow]
  have nz : ζ ^ p i ≠ 0 := pow_ne_zero _ (by rintro rfl; simp at vζ)
  have sum : ∑ m ∈ Finset.range n, ∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ m =
      c i * x ^ p i * n := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [div_self nz]
    · intro j hj ne
      have u : ζ ^ p j / ζ ^ p i ≠ 1 := mt (div_eq_one_iff_eq nz).mp
        (mt (hζ.pow_inj (sm hj) (sm hi)) (mt (inj hj hi) ne))
      rw [geom_sum_eq u, div_pow, pow_right_comm ζ _ n, pow_right_comm ζ (p i) n,
        hζ.pow_eq_one]
      simp
  have b : ∀ m : ℕ, v (∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ m) ≤ A := by
    intro m
    have a : ∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ m =
        (∑ j ∈ s, c j * (x * ζ ^ m) ^ p j) / (ζ ^ p i) ^ m := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by rw [div_pow, mul_pow, pow_right_comm ζ m]; ring)
    rw [a, map_div₀, map_pow, map_pow, vζ, one_pow, one_pow, div_one]
    exact h _ (by simp [vζ])
  have ub := v.sum_le (Finset.range n)
    (fun m => ∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ m)
  have ub2 : ∑ m ∈ Finset.range n, v (∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ m) ≤
      n * A := by
    have := Finset.sum_le_card_nsmul (Finset.range n) _ A (fun m _ => b m)
    simpa [nsmul_eq_mul] using this
  rw [sum, map_mul, hv] at ub
  have hnpos : (0 : ℝ) < n := by exact_mod_cast pos
  have : v (c i * x ^ p i) * n ≤ A * n := by linarith
  exact le_of_mul_le_mul_right this hnpos

theorem exists_M (v : AbsoluteValue F ℝ) (a b : F) :
    ∃ M : ℕ, 1 ≤ M ∧ v a * (M : ℝ) + v b + 1 ≤ (M : ℝ) ^ 3 := by
  refine ⟨⌈v a + v b⌉₊ + 1, by omega, ?_⟩
  have h1 := Nat.le_ceil (v a + v b)
  have ha := v.nonneg a
  have hb := v.nonneg b
  set M : ℝ := ((⌈v a + v b⌉₊ + 1 : ℕ) : ℝ) with hM
  have hM1 : v a + v b + 1 ≤ M := by rw [hM]; push_cast; linarith
  have hM0 : 1 ≤ M := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hM0 (by linarith : (0:ℝ) ≤ M)]

theorem one_le_vy (v : AbsoluteValue F ℝ) (a b x y : F) (M : ℕ) (hM : 1 ≤ M)
    (hx : v x = (M : ℝ)) (hab : v a * (M : ℝ) + v b + 1 ≤ (M : ℝ) ^ 3)
    (hy : y ^ 2 = x ^ 3 + a * x + b) : 1 ≤ v y := by
  have e : x ^ 3 = y ^ 2 + -(a * x) + -b := by rw [hy]; ring
  have h1 : v (x ^ 3) ≤ v (y ^ 2) + v (a * x) + v b := by
    rw [e]
    have := v.add_le (y ^ 2 + -(a * x)) (-b)
    have := v.add_le (y ^ 2) (-(a * x))
    rw [map_neg_eq_map] at *
    linarith
  rw [map_pow, map_pow, map_mul, hx] at h1
  have hvy := v.nonneg y
  by_contra hc
  push_neg at hc
  have : v y ^ 2 < 1 := by nlinarith
  linarith

theorem split {k : ℕ} (c : Fin k → F) (u e : Fin k → ℕ) (he : ∀ i, e i ≤ 1) (x y : F) :
    Finset.univ.sum (fun j => c j * x ^ (u j) * y ^ (e j)) =
      (Finset.univ.filter (fun j => e j = 0)).sum (fun j => c j * x ^ (u j)) +
      y * (Finset.univ.filter (fun j => e j ≠ 0)).sum (fun j => c j * x ^ (u j)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => e j = 0), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_filter] at hj
    rw [hj.2, pow_zero, mul_one]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_filter] at hj
    have : e j = 1 := by have := he j; omega
    rw [this, pow_one]; ring

end QuickArch

theorem Conjectures.Bsd.ClosureC15ArchFixedRadiusCoefficients : (∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (v : AbsoluteValue F ℝ),
  (∀ N : ℕ, v (N : F) = (N : ℝ)) →
  (∀ (k : ℕ) (s : Finset (Fin k)) (u : Fin k → ℕ) (c : Fin k → F)
    (x : F) (B : ℝ), Set.InjOn u (↑s : Set (Fin k)) →
    (∀ z : F, v z = v x → v (s.sum (fun i => c i * z^(u i))) ≤ B) →
    ∀ i ∈ s, v (c i * x^(u i)) ≤ B) ∧
  (∀ a b : F, ∃ M : ℕ, 1 ≤ M ∧ v a * (M : ℝ) + v b + 1 ≤ (M : ℝ)^3) ∧
  (∀ (a b x y : F) (M : ℕ), 1 ≤ M → v x = (M : ℝ) →
    v a * (M : ℝ) + v b + 1 ≤ (M : ℝ)^3 →
    y^2 = x^3 + a*x + b → 1 ≤ v y) ∧
  (∀ (n k : ℕ) (M : ℕ) (a b : F) (u e : Fin k → ℕ) (c : Fin k → F)
    (g : F → F → ℝ) (C B : ℝ),
    1 ≤ M → 1 ≤ C → 0 ≤ B →
    v a * (M : ℝ) + v b + 1 ≤ (M : ℝ)^3 →
    (∀ i, e i ≤ 1) → Function.Injective (fun i => (u i,e i)) →
    (∀ i, 2*u i + 3*e i ≤ n) →
    (∀ x y : F, v x = (M : ℝ) → y^2 = x^3 + a*x + b →
      0 < g x y ∧ 1 ≤ C * (M : ℝ) * (g x y)^2 ∧
      v (Finset.univ.sum (fun j => c j * x^(u j) * y^(e j))) * (g x y)^n ≤ B) →
    ∀ i : Fin k, v (c i) ≤ B * Real.exp ((Real.log (C * (M : ℝ)) / 2) * (n : ℝ)))) := by
  intro F _ _ _ v hv
  refine ⟨fun k s u c x B inj h i hi => QuickArch.cauchy v hv s u c x B inj h i hi,
    fun a b => QuickArch.exists_M v a b,
    fun a b x y M hM hx hab hy => QuickArch.one_le_vy v a b x y M hM hx hab hy, ?_⟩
  intro n k M a b u e c g C B hM hC hB hab he hinj _ hpts
  set K := B * Real.exp ((Real.log (C * (M : ℝ)) / 2) * (n : ℝ)) with hK
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have stepA : ∀ x y : F, v x = (M : ℝ) → y ^ 2 = x ^ 3 + a * x + b →
      v (Finset.univ.sum (fun j => c j * x ^ (u j) * y ^ (e j))) ≤ K := by
    intro x y hx hy
    obtain ⟨hg0, hg1, hgB⟩ := hpts x y hx hy
    have hCM : 0 < C * (M : ℝ) := by positivity
    have hlog : -(Real.log (C * (M : ℝ)) / 2) ≤ Real.log (g x y) := by
      have := Real.log_nonneg hg1
      rw [Real.log_mul hCM.ne' (by positivity), Real.log_pow] at this
      push_cast at this
      linarith
    have e0 : Real.exp (n * Real.log (g x y)) = (g x y) ^ n := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hg0 n)]
    have e1 : (g x y) ^ n * Real.exp (-(n * Real.log (g x y))) = 1 := by
      rw [← e0, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc v (Finset.univ.sum (fun j => c j * x ^ (u j) * y ^ (e j)))
        = (v (Finset.univ.sum (fun j => c j * x ^ (u j) * y ^ (e j))) * (g x y) ^ n) *
            Real.exp (-(n * Real.log (g x y))) := by rw [mul_assoc, e1, mul_one]
      _ ≤ B * Real.exp (-(n * Real.log (g x y))) :=
          mul_le_mul_of_nonneg_right hgB (Real.exp_pos _).le
      _ ≤ K := by
          rw [hK]
          apply mul_le_mul_of_nonneg_left _ hB
          apply Real.exp_le_exp.mpr
          nlinarith
  have v2 : v (2 : F) = 2 := by have := hv 2; push_cast at this; exact this
  have stepB : ∀ x : F, v x = (M : ℝ) →
      v ((Finset.univ.filter (fun j => e j = 0)).sum (fun j => c j * x ^ (u j))) ≤ K ∧
      v ((Finset.univ.filter (fun j => e j ≠ 0)).sum (fun j => c j * x ^ (u j))) ≤ K := by
    intro x hx
    obtain ⟨y, hy0⟩ := IsAlgClosed.exists_eq_mul_self (x ^ 3 + a * x + b)
    have hy : y ^ 2 = x ^ 3 + a * x + b := by rw [hy0]; ring
    have hy' : (-y) ^ 2 = x ^ 3 + a * x + b := by rw [neg_sq]; exact hy
    set E0 := (Finset.univ.filter (fun j => e j = 0)).sum (fun j => c j * x ^ (u j))
    set O0 := (Finset.univ.filter (fun j => e j ≠ 0)).sum (fun j => c j * x ^ (u j))
    have f1 := stepA x y hx hy
    have f2 := stepA x (-y) hx hy'
    rw [QuickArch.split c u e he x y] at f1
    rw [QuickArch.split c u e he x (-y)] at f2
    have hvy := QuickArch.one_le_vy v a b x y M hM hx hab hy
    constructor
    · have eq : (2 : F) * E0 = (E0 + y * O0) + (E0 + -y * O0) := by ring
      have h2 : v ((2 : F) * E0) ≤ 2 * K := by
        rw [eq]; linarith [v.add_le (E0 + y * O0) (E0 + -y * O0)]
      rw [map_mul, v2] at h2
      linarith
    · have eq : (2 : F) * y * O0 = (E0 + y * O0) + -(E0 + -y * O0) := by ring
      have h2 : v ((2 : F) * y * O0) ≤ 2 * K := by
        rw [eq]
        have := v.add_le (E0 + y * O0) (-(E0 + -y * O0))
        rw [map_neg_eq_map] at this
        linarith
      rw [map_mul, map_mul, v2] at h2
      have hO := v.nonneg O0
      nlinarith
  have hx0 : v ((M : ℕ) : F) = (M : ℝ) := hv M
  intro i
  have fin : v (c i * ((M : ℕ) : F) ^ (u i)) ≤ K := by
    by_cases hi : e i = 0
    · refine QuickArch.cauchy v hv (Finset.univ.filter (fun j => e j = 0)) u c _ K ?_
        (fun z hz => (stepB z (hz.trans hx0)).1) i (by simp [hi])
      intro j hj j' hj' huj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj hj'
      exact hinj (Prod.ext huj (hj.trans hj'.symm))
    · refine QuickArch.cauchy v hv (Finset.univ.filter (fun j => e j ≠ 0)) u c _ K ?_
        (fun z hz => (stepB z (hz.trans hx0)).2) i (by simp [hi])
      intro j hj j' hj' huj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj hj'
      have h1 : e j = 1 := by have := he j; omega
      have h2 : e j' = 1 := by have := he j'; omega
      exact hinj (Prod.ext huj (h1.trans h2.symm))
  rw [map_mul, map_pow, hx0] at fin
  have hpow : (1 : ℝ) ≤ (M : ℝ) ^ (u i) := one_le_pow₀ hM1
  have := le_mul_of_one_le_right (v.nonneg (c i)) hpow
  linarith
