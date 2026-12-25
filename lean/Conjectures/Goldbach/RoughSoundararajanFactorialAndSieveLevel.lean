import Mathlib

namespace RoughSoundararajanAux
open scoped BigOperators
open Finset

private theorem fiber_card (j : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (n : ℕ) (hn : n ∈ (Finset.univ : Finset (Fin j → P)).image
      (fun f => ∏ i : Fin j, (f i : ℕ))) :
    ((Finset.univ : Finset (Fin j → P)).filter
      (fun f => (∏ i : Fin j, (f i : ℕ)) = n)).card ≤ Nat.factorial j := by
  classical
  obtain ⟨f, -, hf⟩ := Finset.mem_image.mp hn
  let a : (Fin j → P) → List ℕ := fun g => List.ofFn (fun i => (g i : ℕ))
  have hprime (g : Fin j → P) (p : ℕ) (hpg : p ∈ a g) : p.Prime := by
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hpg
    rw [← hi]
    exact hp _ (g i).property
  have hlf : (a f).Perm n.primeFactorsList :=
    Nat.primeFactorsList_unique (by simpa [a, List.prod_ofFn] using hf) (hprime f)
  calc
    _ ≤ (a f).permutations.toFinset.card := by
      apply Finset.card_le_card_of_injOn a
      · intro g hg
        have hg' := (Finset.mem_filter.mp hg).2
        have hlg : (a g).Perm n.primeFactorsList :=
          Nat.primeFactorsList_unique (by simpa [a, List.prod_ofFn] using hg') (hprime g)
        exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hlg.trans hlf.symm))
      · intro g _ g' _ h
        have he := List.ofFn_injective h
        funext i
        exact Subtype.ext (congrFun he i)
    _ ≤ (a f).permutations.length := List.toFinset_card_le _
    _ = Nat.factorial j := by simp [a, List.length_permutations]

theorem factorial_bound (j : ℕ) (P : Finset ℕ) (b : ℕ → ℂ) (hp : ∀ p ∈ P, Nat.Prime p) :
    let c : ℕ → ℂ := fun n =>
      ∑ f ∈ (Finset.univ : Finset (Fin j → P)).filter (fun f => (∏ i : Fin j, (f i : ℕ)) = n),
        ∏ i : Fin j, b (f i : ℕ)
    (∑ n ∈ (Finset.univ : Finset (Fin j → P)).image (fun f => ∏ i : Fin j, (f i : ℕ)),
        ‖c n‖ ^ 2) ≤
      (Nat.factorial j : ℝ) * (∑ p ∈ P, ‖b p‖ ^ 2) ^ j := by
  classical
  intro c
  let g : (Fin j → P) → ℕ := fun f => ∏ i : Fin j, (f i : ℕ)
  let w : (Fin j → P) → ℂ := fun f => ∏ i : Fin j, b (f i : ℕ)
  let T := (Finset.univ : Finset (Fin j → P)).image g
  let S := fun n => (Finset.univ : Finset (Fin j → P)).filter (fun f => g f = n)
  change (∑ n ∈ T, ‖∑ f ∈ S n, w f‖ ^ 2) ≤ _
  have hbound (n : ℕ) (hn : n ∈ T) :
      ‖∑ f ∈ S n, w f‖ ^ 2 ≤ (Nat.factorial j : ℝ) * ∑ f ∈ S n, ‖w f‖ ^ 2 := by
    have hc : ((S n).card : ℝ) ≤ (Nat.factorial j : ℝ) := by
      exact_mod_cast fiber_card j P hp n hn
    calc
      _ ≤ (∑ f ∈ S n, ‖w f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((S n).card : ℝ) * ∑ f ∈ S n, ‖w f‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (S n) (fun _ => (1 : ℝ)) (fun f => ‖w f‖)
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ n ∈ T, (Nat.factorial j : ℝ) * ∑ f ∈ S n, ‖w f‖ ^ 2 := Finset.sum_le_sum hbound
    _ = (Nat.factorial j : ℝ) * (∑ f : Fin j → P, ‖w f‖ ^ 2) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := g)
        (fun f hf => Finset.mem_image.mpr ⟨f, hf, rfl⟩) _
    _ = _ := by
      congr 1
      rw [← Finset.sum_coe_sort P (fun p => ‖b p‖ ^ 2), Fintype.sum_pow]
      apply Finset.sum_congr rfl
      intro f _
      simp only [w, norm_prod]
      rw [Finset.prod_pow]

end RoughSoundararajanAux

theorem Conjectures.Goldbach.RoughSoundararajanFactorialAndSieveLevel : (by
  classical
  exact
    (∀ (j₀ : ℕ) (P : Finset ℕ) (b : ℕ → ℂ), (∀ p ∈ P, Nat.Prime p) →
      let c : ℕ → ℂ := fun n =>
        ∑ f ∈ (Finset.univ : Finset (Fin j₀ → P)).filter (fun f => (∏ i : Fin j₀, (f i : ℕ)) = n),
          ∏ i : Fin j₀, b (f i : ℕ)
      (∑ n ∈ (Finset.univ : Finset (Fin j₀ → P)).image (fun f => ∏ i : Fin j₀, (f i : ℕ)),
          ‖c n‖ ^ 2) ≤
        (Nat.factorial j₀ : ℝ) * (∑ p ∈ P, ‖b p‖ ^ 2) ^ j₀) ∧
    (∀ (c₀ : ℝ) (h : ℕ), 0 < c₀ →
      let γ : ℝ := c₀ / (4 * (h : ℝ) + 3)
      0 < γ ∧ γ * (4 * (h : ℝ) + 2) < c₀) ∧
    (∀ M Cx S₁ S₂ E₁ E₂ ε : ℝ, 0 ≤ M → 0 ≤ Cx → 0 ≤ ε →
      |S₁ - Cx * M| ≤ ε * Cx * M + E₁ → |S₂ - M| ≤ ε * M + E₂ →
      |S₁ - Cx * S₂| ≤ 2 * ε * Cx * M + E₁ + Cx * E₂) ∧
    (∀ (j z m : ℕ) (γ x : ℝ) (p : Fin j → ℕ),
      2 ≤ z → 1 ≤ m → 0 < γ → 1 < x → x ^ γ ≤ (z : ℝ) → (m : ℝ) ≤ 2 * x →
      m = (∏ i : Fin j, p i) → (∀ i : Fin j, z < p i) →
      (j : ℝ) * γ ≤ 1 + Real.log 2 / Real.log x)) := by
  classical
  refine ⟨RoughSoundararajanAux.factorial_bound, ?_, ?_, ?_⟩
  · intro c₀ h hc γ
    have hd : 0 < 4 * (h : ℝ) + 3 := by positivity
    have hg : 0 < γ := div_pos hc hd
    refine ⟨hg, ?_⟩
    calc
      γ * (4 * (h : ℝ) + 2) < γ * (4 * (h : ℝ) + 3) :=
        mul_lt_mul_of_pos_left (by linarith) hg
      _ = c₀ := div_mul_cancel₀ _ hd.ne'
  · intro M Cx S₁ S₂ E₁ E₂ ε hM hC he h₁ h₂
    have heq : S₁ - Cx * S₂ = (S₁ - Cx * M) + Cx * (M - S₂) := by ring
    calc
      _ = |(S₁ - Cx * M) + Cx * (M - S₂)| := congrArg abs heq
      _ ≤ |S₁ - Cx * M| + |Cx * (M - S₂)| := abs_add_le _ _
      _ = |S₁ - Cx * M| + Cx * |S₂ - M| := by rw [abs_mul, abs_of_nonneg hC, abs_sub_comm M S₂]
      _ ≤ _ := by nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ hC]
  · intro j z m γ x p hz hm hg hx hxz hmx heq hp
    have hx0 : 0 < x := by linarith
    have hzpow : z ^ j ≤ m := by
      rw [heq]
      simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin j => z)
        (g := p) (fun i _ => (hp i).le))
    have hprod : (x ^ γ) ^ j ≤ 2 * x := calc
      _ ≤ (z : ℝ) ^ j := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hxz j
      _ ≤ (m : ℝ) := by exact_mod_cast hzpow
      _ ≤ _ := hmx
    have hl := Real.log_le_log (by positivity : 0 < (x ^ γ) ^ j) hprod
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.log_rpow hx0,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne'] at hl
    have hlog : 0 < Real.log x := Real.log_pos hx
    apply (le_of_mul_le_mul_right ?_ hlog)
    calc
      ((j : ℝ) * γ) * Real.log x ≤ Real.log 2 + Real.log x := by linarith only [hl]
      _ = (1 + Real.log 2 / Real.log x) * Real.log x := by field_simp; ring
