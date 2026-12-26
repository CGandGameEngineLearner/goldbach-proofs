import Conjectures.Goldbach.Ogp06SquareMobius.Shift.Tests
import Conjectures.Goldbach.Ogp06SquareMobius.Shift.Cut

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Shift.Induction.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Restore the exceptional primes one by one, with a summable majorant. -/
noncomputable section
open Finset Filter
namespace OGP.Shift

variable {W : ℕ → ℝ} {p j X H A E : ℕ} {ε δ : ℝ}

lemma budget_pos (hl : 2 ≤ Real.log H) (ε : ℝ) (A X : ℕ) : 0 ≤ budget ε A H X := by
  have h : 0 < Real.log H := by linarith
  unfold budget
  positivity

lemma small_power {b : ℕ} (hb : 0 < b) (hl : 2 ≤ Real.log H)
    (he : (b:ℝ) ≤ Real.log H ^ E) (ε : ℝ) (A X : ℕ) :
    (b:ℝ) * budget ε (A+E) H (X/b) ≤ budget ε A H X := by
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hl0 : 0 < Real.log H := by linarith
  unfold budget
  rw [mul_add,← mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left Nat.cast_div_le hb'.le).trans_eq (by field_simp)
  · refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (H:ℝ) /
      (Real.log H)^(A+E))).trans_eq ?_
    rw [pow_add]
    field_simp

lemma big_power {b : ℕ} (hb : 0 < b) (hl : 2 ≤ Real.log H) (hx : X ≤ H)
    (he : Real.log H ^ E ≤ (b:ℝ)) (ha : (A:ℝ) ≤ E * δ) (hd : 0 < δ) (ε : ℝ) :
    (b:ℝ) * ((X/b:ℕ):ℝ) ≤ (b:ℝ)^δ * budget ε A H X := by
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hl0 : 0 < Real.log H := by linarith
  have ht : Real.log H ^ A ≤ (b:ℝ)^δ := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log H) ha).trans ?_
    rw [Real.rpow_natCast_mul hl0.le]
    exact Real.rpow_le_rpow (by positivity) he hd.le
  unfold budget
  calc
    _ ≤ (b:ℝ) * ((X:ℝ)/b) := mul_le_mul_of_nonneg_left Nat.cast_div_le hb'.le
    _ = (X:ℝ) := by field_simp
    _ ≤ H := by exact_mod_cast hx
    _ = Real.log H ^ A * ((H:ℝ)/Real.log H ^ A) := by field_simp
    _ ≤ _ := mul_le_mul ht (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)

lemma piece_bound (hW : Weight W) (hp : p.Prime) (hl : 2 ≤ Real.log H) (hx : X ≤ H)
    (ha : (A:ℝ) ≤ E * δ) (hd : 0 < δ) (j : ℕ)
    {Y C D : ℝ} (hy : 0 ≤ Y) (hc : 0 < C) (hd' : 0 < D)
    (h₁ : Y ≤ C * budget ε (A+E) H (X/p^j))
    (h₂ : Y ≤ D * ((X/p^j:ℕ):ℝ)) :
    W (p^j) * Y ≤ tail p W δ j * ((C+D) * budget ε A H X) := by
  have hb : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h0 := budget_pos hl ε A X
  have hEq : W (p^j) * Y = localW p W j * (((p^j:ℕ):ℝ) * Y) := by
    rw [localW,Nat.cast_pow]
    field_simp
  rw [hEq]
  rcases le_total ((p^j:ℕ):ℝ) (Real.log H ^ E) with he|he
  · refine mul_le_mul (local_le hW hp hd j) ?_ ?_ (tail_pos hW p δ j)
    · refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul (le_add_of_nonneg_right hd'.le) (small_power (pow_pos hp.pos j) hl he ε A X)
        (mul_nonneg (Nat.cast_nonneg _) (budget_pos hl ε _ _)) (by positivity)
    · exact mul_nonneg (Nat.cast_nonneg _) (by assumption)
  · rw [tail,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hW.local_pos _ _)
    refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm, mul_left_comm (((p:ℝ)^j)^δ), ← Nat.cast_pow]
    exact mul_le_mul (le_add_of_nonneg_left hc.le)
      (big_power (pow_pos hp.pos j) hl hx he ha hd ε) (by positivity) (by positivity)

lemma split_sum (hW : Weight W) (hp : p.Prime) {s : Finset ℕ} (hs : s ⊆ Icc 1 X)
    (g : ℕ → ℂ) :
    ‖∑ n ∈ s, (W n:ℂ) * g n‖ ≤ ∑ j ∈ range (X+1), W (p^j) *
      ‖∑ m ∈ pieces X p j s, (cut p W m:ℂ) * g (p^j*m)‖ := by
  rw [piece_sum hp hs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  have hEq : (∑ m ∈ pieces X p j s, (W (p^j*m):ℂ) * g (p^j*m)) =
      (W (p^j):ℂ) * ∑ m ∈ pieces X p j s, (cut p W m:ℂ) * g (p^j*m) := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hpm := (mem_filter.mp hm).2.1
    rw [hW.mul _ _ ((hp.coprime_iff_not_dvd.mpr hpm).pow_left _),Complex.ofReal_mul,
      mul_assoc,cut,ite_eq_right hpm]
  rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hW.pos _)]

theorem restore (hW : Weight W) (hp : p.Prime) (hexp : Exponential p W)
    (ih : Uniform (cut p W)) : Uniform W := by
  intro ε he he'
  obtain ⟨η,hη,hη',h⟩ := ih ε he he'
  refine ⟨η,hη,hη',?_⟩
  intro A
  obtain ⟨D,hD,hd'⟩ := linear (cut_weight hW hp hexp)
  obtain ⟨δ,hd,ht⟩ := hexp
  obtain ⟨E,hE⟩ := exists_nat_gt ((A:ℝ) / δ)
  have ha : (A:ℝ) ≤ E * δ := ((div_lt_iff₀ hd).mp hE).le
  obtain ⟨B,_,hu⟩ := h (A+E)
  refine ⟨B+1,Nat.succ_pos _,?_⟩
  intro k
  obtain ⟨C,hC,hq⟩ := hu k
  let T := 1 + ∑' j, tail p W δ j
  have hT : 0 < T := add_pos_of_pos_of_nonneg one_pos (tsum_nonneg (tail_pos hW _ _))
  refine ⟨T * (C+D),by positivity,?_⟩
  filter_upwards [hq,log_lim.eventually_ge_atTop 2] with H hq hl
  intro X hx s hs g hg hc
  have hsum : ∑ j ∈ range (X+1), tail p W δ j ≤ T :=
    (Summable.sum_le_tsum _ (fun i _ => tail_pos hW _ _ i) ht).trans (le_add_of_nonneg_left one_pos.le)
  rw [mul_assoc]
  refine (split_sum hW hp hs g).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hsum
    (mul_nonneg (by positivity) (budget_pos hl ε _ _))))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hs' : pieces X p j s ⊆ Icc 1 (X/p^j) := filter_subset _ _
  have hg' : ∀ m : ℕ, ‖g (p^j*m)‖ ≤ 1 := fun m => hg _
  exact piece_bound hW hp hl hx ha hd j (norm_nonneg _) hC hD
    (hq _ ((Nat.div_le_self _ _).trans hx) _ hs' _ hg' (piece_tests hp hj hs hl hc))
    (hd' _ _ hs' _ hg')

theorem uniform (hW : Weight W) (he : ∀ p : ℕ, p.Prime → Exponential p W)
    (P : ℕ) (hd : ∀ p : ℕ, P ≤ p → p.Prime → ∀ n : ℕ, W (p^n) ≤ (n+1:ℝ)^2) :
    Uniform W := by
  induction P generalizing W with
  | zero => exact base hW fun p hp => hd p (Nat.zero_le _) hp
  | succ p ih =>
    by_cases hp : p.Prime
    · refine restore hW hp (he p hp) (ih (cut_weight hW hp (he p hp))
        (fun q hq => cut_exp hW p (he q hq)) ?_)
      intro q hq hpr n
      rcases eq_or_lt_of_le hq with rfl|h
      · rcases n with _|n
        · simp [cut,hpr.not_dvd_one,hW.one]
        · rw [cut,ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero _))]
          positivity
      · exact (cut_le hW p _).trans (hd q h hpr n)
    · exact ih hW he fun q hq hpr => hd q
        (lt_of_le_of_ne hq (fun h => hp (h.symm ▸ hpr))) hpr

end OGP.Shift
