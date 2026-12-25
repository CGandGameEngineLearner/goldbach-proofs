import Mathlib



theorem Conjectures.Goldbach.RoughVaughanFourthMomentAndConvolutionFloor : (by
  classical
  exact
    ((∀ (F : Finset ℕ) (Δ₁ Δ₁₂ Δ₂ : ℕ → ℝ),
        (∑ n ∈ F, (Δ₁ n + 2 * Δ₁₂ n + Δ₂ n) ^ 4 ≤
          27 * (∑ n ∈ F, Δ₁ n ^ 4) +
          432 * (∑ n ∈ F, Δ₁₂ n ^ 4) +
          27 * (∑ n ∈ F, Δ₂ n ^ 4)) ∧
        (∀ B : ℝ, 0 ≤ B → (∀ n ∈ F, |Δ₁₂ n| ≤ B) →
          ∑ n ∈ F, Δ₁₂ n ^ 4 ≤ B ^ 2 * ∑ n ∈ F, Δ₁₂ n ^ 2) ∧
        (∀ N₀ ∈ F, ∀ M₀ : ℝ, 0 < M₀ →
          ∑ n ∈ F, (Δ₁ n + 2 * Δ₁₂ n + Δ₂ n) ^ 4 < M₀ ^ 4 →
          0 < M₀ + (Δ₁ N₀ + 2 * Δ₁₂ N₀ + Δ₂ N₀))) ∧
     (∀ (P : ℕ) [NeZero P] (h : ZMod P → ℝ),
        (∀ x : ZMod P, 0 ≤ h x) →
        ((1 / (P : ℝ)) * ∑ x : ZMod P, h x) ^ 4 ≤
          (1 / (P : ℝ)) * ∑ x : ZMod P,
            ((1 / (P : ℝ)) * ∑ y : ZMod P, h y * h (x - y)) ^ 2) ∧
     (∀ (ι : Type*) [Fintype ι] (κ : ℝ) (K : (ι × ι) → (ι × ι) → ℂ),
        (∀ v : (ι × ι) → ℂ,
          κ * ∑ a : ι × ι, ‖v a‖ ^ 2 ≤
            (∑ a : ι × ι, ∑ b : ι × ι, star (v a) * K a b * v b).re) →
        ∀ g : ι → ℂ,
          κ * (∑ i : ι, ‖g i‖ ^ 2) ^ 2 ≤
            (∑ a : ι × ι, ∑ b : ι × ι,
              star (g a.1 * g a.2) * K a b * (g b.1 * g b.2)).re))) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro F f g h
    have sq3 (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
      linarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
    refine ⟨?_,?_,?_⟩
    · simp only [Finset.mul_sum,←Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      have a := sq3 (f n) (2*g n) (h n)
      have b := pow_le_pow_left₀ (sq_nonneg _) a 2
      linarith only [b,sq3 ((f n)^2) ((2*g n)^2) ((h n)^2)]
    · intro B _ hB
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have e := pow_le_pow_left₀ (abs_nonneg _) (hB n hn) 2
      rw [sq_abs] at e
      nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (g n))]
    · intro x hx M hm loss
      have t := Finset.single_le_sum
        (f:=fun n => (f n + 2*g n + h n)^4) (fun _ _ => by positivity) hx
      by_contra! bad
      have e := pow_le_pow_left₀ hm.le (show M ≤ -(f x+2*g x+h x) by linarith) 4
      linarith only [loss,t,e]
  · intro P _ h _
    let c := fun x => 1/(P:ℝ)*∑ y, h y*h (x-y)
    have pc : 0 < (P:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
    have avg : (1/(P:ℝ)*∑ x, h x)^2 = 1/P*∑ x, c x := by
      unfold c
      rw [←Finset.mul_sum,Finset.sum_comm]
      simp_rw [←Finset.mul_sum,show ∀ y, (∑ x, h (x-y)) = ∑ x, h x from
        fun y => Equiv.sum_comp (Equiv.subRight y) h]
      rw [←Finset.sum_mul]
      ring
    rw [show 4=2*2 by decide,pow_mul,avg]
    have a := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=c)
    simp only [Finset.card_univ,ZMod.card] at a
    change _ ≤ 1/(P:ℝ)*∑ x, (c x)^2
    field_simp
    exact a
  intro ι _ κ K lower g
  have h := lower fun a => g a.1*g a.2
  simp only [norm_mul,mul_pow,Fintype.sum_prod_type,←Finset.mul_sum,←Finset.sum_mul] at h
  simpa only [sq,Fintype.sum_prod_type] using h
