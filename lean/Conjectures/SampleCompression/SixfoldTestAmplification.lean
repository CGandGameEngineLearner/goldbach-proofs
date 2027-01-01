import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.SampleCompression.SixfoldTestAmplification : (by
  classical
  exact ∀ (X V : Type) [Fintype X] [Fintype V]
    (a : Fin 6 → V → X → ℝ) (w : V → ℝ),
    (∀ i v x, 0 ≤ a i v x ∧ a i v x ≤ 1) →
    (∀ v, 0 ≤ w v) → (∑ v, w v) = 1 →
    (∀ x : Fin 6 → X, (1:ℝ)/2 ≤ ∑ v, w v * ∏ i, a i v (x i)) →
    ∃ i, ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
      ∃ v, (7:ℝ)/8 ≤ ∑ x, p x * a i v x) := by
  classical
  intro X V _ _ a w ha hw sw ok
  by_contra! bad
  choose p hn hp hm using bad
  let q := fun x : Fin 6 → X => ∏ i, p i (x i)
  have sq : ∑ x, q x = 1 := by
    unfold q
    rw [← Fintype.prod_sum (κ:=fun _ : Fin 6 => X) p]
    simp [hp]
  have ub (v : V) : (∑ x : Fin 6 → X, q x * ∏ i, a i v (x i)) ≤ ((7:ℝ)/8)^6 := by
    simp only [q, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ:=fun _ : Fin 6 => X) (fun i u => p i u * a i v u)]
    have t := Finset.prod_le_prod₀ (s:=Finset.univ)
      (f:=fun i => ∑ u, p i u * a i v u) (g:=fun _ => (7:ℝ)/8)
      (fun i _ => Finset.sum_nonneg fun u _ => mul_nonneg (hn i u) (ha i v u).1)
      (fun i _ => (hm i v).le)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using t
  have no : (1:ℝ)/2 ≤ (7/8:ℝ)^6 := by
    calc
      _ = ∑ x, q x * (1/2) := by rw [← Finset.sum_mul,sq,one_mul]
      _ ≤ ∑ x, q x * ∑ v, w v * ∏ i, a i v (x i) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ok x)
          (Finset.prod_nonneg fun i _ => hn i _)
      _ = ∑ v, w v * ∑ x, q x * ∏ i, a i v (x i) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
      _ ≤ ∑ v, w v * ((7:ℝ)/8)^6 :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (ub v) (hw v)
      _ = _ := by rw [← Finset.sum_mul,sw,one_mul]
  norm_num at no
