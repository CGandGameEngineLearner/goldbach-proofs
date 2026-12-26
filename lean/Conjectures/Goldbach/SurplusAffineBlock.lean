import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions

theorem Conjectures.Goldbach.SurplusAffineBlock : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (D E : ℕ) (j : ℤ) (α β : ℕ → ℂ),
      0 < D → 0 < E → (D:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000) → (E:ℝ) ≤ (N:ℝ)^((501:ℝ)/1000) →
      (N:ℝ)^((999:ℝ)/1000) < (D:ℝ)*E → j ≠ 0 → |(j:ℝ)| ≤ (N:ℝ)^((1003:ℝ)/1000) →
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) →
      ‖∑ d ∈ Finset.Ioc (D/2) D, ∑ e ∈ (Finset.Ioc (E/2) E).filter (fun e => d.Coprime e),
        α d * β e * Complex.exp (2 * Real.pi * Complex.I * (j:ℂ) * (((d:ZMod e)⁻¹).val:ℂ) / e)‖
        ≤ (N:ℝ)^((985:ℝ)/1000)) := by
  classical
  obtain ⟨C,hC,h⟩ := (Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions).2 (1/2000) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((max C 2) ^ ((1/1000:ℝ)⁻¹))
  refine ⟨max n 1, ?_⟩
  intro N hN D E j α β hd he hD hE hDE hj hj' hα hβ
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast (le_trans (le_max_right n 1) hN)
  have hp : 0 < (N:ℝ) := by linarith
  let P := fun a : ℝ => (N:ℝ) ^ a
  have hP (a : ℝ) : 0 < P a := Real.rpow_pos_of_pos hp _
  have expLe {a b : ℝ} (hab : a ≤ b) : P a ≤ P b := Real.rpow_le_rpow_of_exponent_le h1 hab
  have hcp : max C 2 ≤ P (1/1000) := by
    have hnn : (max C 2) ^ ((1/1000:ℝ)⁻¹) ≤ (N:ℝ) :=
      hn.le.trans (by exact_mod_cast ((le_max_left n 1).trans hN))
    have hpow := Real.rpow_le_rpow (by positivity) hnn (by norm_num : (0:ℝ) ≤ 1/1000)
    rwa [Real.rpow_inv_rpow (by positivity) (by norm_num)] at hpow
  have hc := (le_max_left C 2).trans hcp
  have htwo := (le_max_right C 2).trans hcp
  have pair {x y a : ℝ} (hx : x ≤ P a) (hy : y ≤ P a) :
      x+y ≤ P (a+1/1000) := by
    calc
      _ ≤ P a * 2 := by linarith
      _ ≤ P a * P (1/1000) := mul_le_mul_of_nonneg_left htwo (hP a).le
      _ = _ := (Real.rpow_add hp _ _).symm
  have hM : (D:ℝ) * E ≤ P (1002/1000) := by
    have q := mul_le_mul hD hE (by positivity) (by positivity)
    rw [← Real.rpow_add hp, show (501:ℝ)/1000 + 501/1000 = 1002/1000 by norm_num] at q
    exact q
  have hsum : (D:ℝ) + E ≤ P (502/1000) := by
    rw [show (502:ℝ)/1000 = 501/1000 + 1/1000 by norm_num]
    exact pair hD hE
  have hjl : (j.natAbs:ℝ) ≤ P (1003/1000) := by rwa [Nat.cast_natAbs, Int.cast_abs]
  have hs : (j.natAbs:ℝ) + (D:ℝ)*E ≤ P (1004/1000) := by
    rw [show (1004:ℝ)/1000 = 1003/1000 + 1/1000 by norm_num]
    exact pair hjl (hM.trans (expLe (by norm_num)))
  have hrr : (j.natAbs:ℝ) / ((D:ℝ)*E) ≤ P (4/1000) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (D:ℝ)*E)).mpr
    apply hjl.trans
    rw [show (1003:ℝ)/1000 = 4/1000 + 999/1000 by norm_num]
    unfold P
    rw [Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left hDE.le (by positivity)
  have hrt : Real.sqrt (1 + (j.natAbs:ℝ) / ((D:ℝ)*E)) ≤ P ((4/1000+1/1000)*(1/2)) := by
    rw [Real.sqrt_eq_rpow]
    unfold P
    rw [Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow (by positivity) (pair (Real.one_le_rpow h1 (by norm_num)) hrr) (by norm_num)
  have floor (m : ℕ) : ⌊(m:ℝ)/2⌋₊ = m/2 := by
    simpa using Nat.floor_div_natCast (m:ℝ) 2
  have l2 (m : ℕ) (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hm : (m:ℝ) ≤ P (501/1000)) :
      Real.sqrt (∑ i ∈ Finset.Ioc (m/2) m, ‖f i‖^2) ≤ P (501/1000*(1/2)) := by
    rw [Real.sqrt_eq_rpow]
    unfold P
    rw [Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    calc
      _ ≤ ∑ _i ∈ Finset.Ioc (m/2) m, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
      _ ≤ (m:ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]; exact_mod_cast Nat.sub_le m (m/2)
      _ ≤ _ := hm
  have hc0 := h 1 D E j (fun _ => 1) α β le_rfl (by exact_mod_cast hd) (by exact_mod_cast he) hj
  have ho : Finset.Ioc ⌊(1:ℝ)/2⌋₊ ⌊(1:ℝ)⌋₊ = {1} := by
    norm_num [Nat.floor_eq_iff]
    all_goals exact Nat.Ioc_succ_singleton 0
  simp only [ho, floor, Nat.floor_natCast, Finset.sum_singleton, one_mul, norm_one, one_pow,
    Real.sqrt_one, mul_one, Nat.cast_one] at hc0
  have pm {x y a b : ℝ} (hx : x ≤ P a) (hy : y ≤ P b) (hy0 : 0 ≤ y) : x*y ≤ P (a+b) := by
    exact (mul_le_mul hx hy hy0 (hP a).le).trans (Real.rpow_add hp a b).symm.le
  have pp {x a : ℝ} (b : ℝ) (hx : x ≤ P a) (hx0 : 0 ≤ x) (hb : 0 ≤ b) :
      x ^ b ≤ P (a*b) :=
    (Real.rpow_le_rpow hx0 hx hb).trans (Real.rpow_mul hp.le a b).symm.le
  have heps := pp (1/2000) (pm hs hsum (by positivity)) (by positivity) (by norm_num)
  have hsum' : (E:ℝ) + D ≤ P (502/1000) := by rw [add_comm]; exact hsum
  have hA := pm (pp (7/20) hM (by positivity) (by norm_num))
    (pp (1/4) hsum (by positivity) (by norm_num)) (by positivity)
  have hB := pm (pp (3/8) hM (by positivity) (by norm_num))
    (pp (1/8) hsum' (by positivity) (by norm_num)) (by positivity)
  have hAB := pair hA (hB.trans (expLe (by norm_num)))
  have htot := pm (pm (pm (pm (pm hc heps (by positivity)) (l2 D α hα hD)
    (by positivity)) (l2 E β hβ hE) (by positivity)) hrt (by positivity)) hAB (by positivity)
  have hfinal := hc0.trans (htot.trans (expLe (b:=985/1000) (by norm_num)))
  simp only [Int.cast_mul, Int.cast_natCast, ← mul_div_assoc, ← mul_assoc] at hfinal
  refine le_trans (le_of_eq ?_) hfinal
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Finset.sum_congr ?_ fun e _ => rfl
  ext e
  simp only [Finset.mem_filter]
