import Mathlib

theorem Conjectures.Erdos.Hgt2WeightedCantelli : (∀ (V : Type) [DecidableEq V] (W : Finset V) (p a : V → ℝ) (z : ℝ),
  (∀ x ∈ W, 0 ≤ p x ∧ p x ≤ 1) →
  let m := fun X : Finset V => (∏ x ∈ X, p x) * ∏ x ∈ W \ X, (1 - p x)
  let μ := ∑ x ∈ W, p x * a x
  let v := ∑ x ∈ W, p x * (1 - p x) * (a x)^2
  μ < z →
  (z - μ)^2 ≤ (v + (z - μ)^2) *
    (∑ X ∈ W.powerset, m X * (if (∑ x ∈ X, a x) < z then 1 else 0))) := by
  intro V inst W p a z hp m μ v hz
  let M (U X : Finset V) := (∏ x ∈ X, p x) * ∏ x ∈ U \ X, (1 - p x)
  let A (X : Finset V) := ∑ x ∈ X, a x
  let E (U : Finset V) := ∑ x ∈ U, p x * a x
  let R (U : Finset V) := ∑ x ∈ U, p x * (1 - p x) * a x ^ 2
  have moment (s : ℝ) (U : Finset V) (t : ℝ) :
      (∑ X ∈ U.powerset, M U X * (s * A X + t)^2) =
      s^2 * R U + (s * E U + t)^2 := by
    induction U using Finset.induction_on generalizing t with
    | empty => simp [M, A, R, E]
    | @insert x U h ih =>
      rw [Finset.sum_powerset_insert h]
      have hR : R (insert x U) = p x * (1 - p x) * a x ^ 2 + R U :=
        Finset.sum_insert h
      have hE : E (insert x U) = p x * a x + E U := Finset.sum_insert h
      rw [hR, hE]
      let Q (u : ℝ) (X : Finset V) := M U X * (s * A X + u)^2
      trans (1 - p x) * (∑ X ∈ U.powerset, Q t X) +
        p x * (∑ X ∈ U.powerset, Q (s * a x + t) X)
      · rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro X hX
          have hx := Finset.notMem_mono (Finset.mem_powerset.mp hX) h
          have hn : x ∉ U \ X := fun e => h (Finset.mem_sdiff.mp e).1
          dsimp only [Q, M]
          rw [Finset.insert_sdiff_of_notMem _ hx, Finset.prod_insert hn]
          ring
        · apply Finset.sum_congr rfl
          intro X hX
          have hx := Finset.notMem_mono (Finset.mem_powerset.mp hX) h
          have hn : x ∉ U \ X := fun e => h (Finset.mem_sdiff.mp e).1
          dsimp only [Q, M, A]
          rw [Finset.insert_sdiff_insert, Finset.sdiff_insert, Finset.erase_eq_of_notMem hn,
            Finset.prod_insert hx, Finset.sum_insert hx]
          ring
      · dsimp only [Q]
        rw [ih, ih]
        ring
  have mass : (∑ X ∈ W.powerset, m X) = 1 := by
    change (∑ X ∈ W.powerset, (∏ x ∈ X, p x) * ∏ x ∈ W \ X, (1 - p x)) = 1
    rw [← Finset.prod_add p (fun x => 1 - p x) W]
    simp
  have hm (X : Finset V) (hX : X ∈ W.powerset) : 0 ≤ m X := by
    exact mul_nonneg (Finset.prod_nonneg (fun x hx => (hp x (Finset.mem_powerset.mp hX hx)).1))
      (Finset.prod_nonneg (fun x hx => sub_nonneg.mpr (hp x (Finset.mem_sdiff.mp hx).1).2))
  have hv : 0 ≤ v := Finset.sum_nonneg fun x hx =>
    mul_nonneg (mul_nonneg (hp x hx).1 (sub_nonneg.mpr (hp x hx).2)) (sq_nonneg _)
  let d := z - μ
  let B := v + d^2
  have hd : 0 < d := sub_pos.mpr hz
  have hB : 0 < B := add_pos_of_nonneg_of_pos hv (pow_pos hd _)
  let I (X : Finset V) : ℝ := if A X < z then 1 else 0
  let P := ∑ X ∈ W.powerset, m X * I X
  let t := v - d * μ
  have he : (∑ X ∈ W.powerset, m X * (d * A X + t)^2) = v * B := by
    change (∑ X ∈ W.powerset, M W X * (d * A X + t)^2) = v * B
    rw [moment]
    change d^2 * v + (d * μ + t)^2 = v * B
    dsimp only [t, B]
    ring
  have eq : B^2 ≤ v * B + B^2 * P := by
    calc
      B^2 = ∑ X ∈ W.powerset, m X * B^2 := by rw [← Finset.sum_mul, mass, one_mul]
      _ ≤ ∑ X ∈ W.powerset, (m X * (d * A X + t)^2 + B^2 * (m X * I X)) := by
        apply Finset.sum_le_sum
        intro X hX
        by_cases e : A X < z
        · rw [show I X = 1 from if_pos e, mul_one, mul_comm (B^2)]
          exact le_add_of_nonneg_left (mul_nonneg (hm X hX) (sq_nonneg _))
        · rw [show I X = 0 from if_neg e, mul_zero, mul_zero, add_zero]
          apply mul_le_mul_of_nonneg_left _ (hm X hX)
          apply pow_le_pow_left₀ hB.le
          have l := mul_le_mul_of_nonneg_left (le_of_not_gt e) hd.le
          dsimp only [t, B]
          rw [show d^2 = d*z - d*μ by dsimp only [d]; ring]
          linarith only [l]
      _ = v * B + B^2 * P := by rw [Finset.sum_add_distrib, he, ← Finset.mul_sum]
  change d^2 ≤ B * P
  apply (mul_le_mul_iff_right₀ hB).mp
  calc
    B * d^2 = B^2 - v * B := by dsimp only [B]; ring
    _ ≤ B^2 * P := sub_le_iff_le_add'.mpr eq
    _ = B * (B * P) := by ring
