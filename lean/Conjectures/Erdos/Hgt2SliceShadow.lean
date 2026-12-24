import Mathlib

theorem Conjectures.Erdos.Hgt2SliceShadow : (∀ (V : Type) [DecidableEq V] (W : Finset V) (k : ℕ) (p : ℝ)
  (f : Finset V → ℝ), k ≤ W.card → 0 ≤ p → p ≤ 1 →
  (∀ X ⊆ W, 0 ≤ f X) → (∀ X Y, X ⊆ Y → Y ⊆ W → f Y ≤ f X) →
  let m := fun X : Finset V => (∏ _x ∈ X, p) * ∏ _x ∈ W \ X, (1 - p)
  (∑ X ∈ W.powersetCard k, f X) *
      (∑ Y ∈ W.powerset, m Y * (if Y.card < k + 1 then 1 else 0)) ≤
    (W.card.choose k : ℝ) * ∑ X ∈ W.powerset, m X * f X) := by
  classical
  intro V _ W k p f hk hp hp' hf h m
  let S := fun i => ∑ X ∈ W.powersetCard i, f X
  have av (j : ℕ) (hj : j ≤ k) :
      S k * (W.card.choose j : ℝ) ≤ (W.card.choose k : ℝ) * S j := by
    have cross : S k * (k.choose j : ℝ) ≤
        S j * ((W.card-j).choose (k-j) : ℝ) := by
      calc
        _ = ∑ X ∈ W.powersetCard k, ∑ Y ∈ W.powersetCard j,
              if Y ⊆ X then f X else 0 := by
          unfold S
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun X hX => ?_
          obtain ⟨xw,xk⟩ := Finset.mem_powersetCard.mp hX
          have he : ((W.powersetCard j).filter (· ⊆ X))=X.powersetCard j := by
            ext Y
            simp only [Finset.mem_filter,Finset.mem_powersetCard]
            exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨a.1.trans xw,a.2⟩,a.1⟩⟩
          rw [←Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul,
            Finset.card_powersetCard,xk,mul_comm]
        _ ≤ ∑ X ∈ W.powersetCard k, ∑ Y ∈ W.powersetCard j,
              if Y ⊆ X then f Y else 0 := by
          refine Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun Y _ => ?_
          split
          · exact h Y X ‹Y ⊆ X› (Finset.mem_powersetCard.mp hX).1
          · exact le_rfl
        _ = _ := by
          rw [Finset.sum_comm]
          unfold S
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Y hY => ?_
          obtain ⟨yw,yj⟩ := Finset.mem_powersetCard.mp hY
          rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
            Finset.card_filter_powersetCard_subset Y W k yw (yj.le.trans hj),yj,mul_comm]
    have hc : (0:ℝ)<(k.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
    have he : (W.card.choose k:ℝ)*k.choose j =
        (W.card.choose j:ℝ)*(W.card-j).choose (k-j) := by
      exact_mod_cast Nat.choose_mul (n:=W.card) hj
    apply le_of_mul_le_mul_right _ hc
    calc
      _ = S k * (k.choose j:ℝ) * W.card.choose j := by ring
      _ ≤ S j * ((W.card-j).choose (k-j) : ℝ) * W.card.choose j :=
        mul_le_mul_of_nonneg_right cross (by positivity)
      _ = S j * ((W.card.choose k:ℝ)*k.choose j) := by rw [he]; ring
      _ = _ := by ring
  rw [Finset.sum_powerset,Finset.sum_powerset W (fun X => m X * f X),
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let q := p^j * (1-p)^(W.card-j)
  have hq : 0 ≤ q := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
  have eq (X) (hX : X ∈ W.powersetCard j) : m X=q := by
    obtain ⟨xw,xj⟩ := Finset.mem_powersetCard.mp hX
    simp only [m,q,Finset.prod_const,Finset.card_sdiff_of_subset xw,xj]
  have sr : (∑ X ∈ W.powersetCard j, m X * f X) = q * S j := by
    unfold S
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X hX => by rw [eq _ hX]
  have sl : (∑ Y ∈ W.powersetCard j, m Y * (if Y.card < k+1 then 1 else 0)) =
      (W.card.choose j:ℝ) * (q*(if j < k+1 then 1 else 0)) := by
    calc
      _ = ∑ _Y ∈ W.powersetCard j, q * (if j < k+1 then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro Y hy
        rw [eq Y hy,(Finset.mem_powersetCard.mp hy).2]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard]
  rw [sr,sl]
  by_cases t : j<k+1
  · rw [if_pos t,mul_one]
    change S k * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right (av j (by omega)) hq]
  · rw [if_neg t,mul_zero,mul_zero,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hq
      (Finset.sum_nonneg fun X hX => hf X (Finset.mem_powersetCard.mp hX).1))
