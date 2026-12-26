import Conjectures.Goldbach.SurplusAffineHingeSize.ExceptionalEuler
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

noncomputable section
open Finset
namespace SASH.Rankin

set_option maxHeartbeats 2500000 in
lemma g_succ (A : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g A p (k+1) = A/p * (((k:ℝ)+2) * (1 / Real.sqrt p)^k) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hs : Real.sqrt ((p:ℝ)^k) = (Real.sqrt p)^k := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),pow_right_comm,Real.sq_sqrt hp0.le]
  have hs' : (p:ℝ)^k = (Real.sqrt p)^k * (Real.sqrt p)^k := by
    rw [← hs,Real.mul_self_sqrt (by positivity)]
  simp only [g,Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_one]
  rw [pow_succ,mul_div_cancel_right₀ _ hp0.ne',hs,hs',div_pow,one_pow]
  field_simp
  ring

set_option maxHeartbeats 2500000 in
private lemma geom (X : ℕ) (r a b : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a*r ≤ a-1) (h₂ : (a+b)*r ≤ b-2) :
    ∑ k ∈ range X, ((k:ℝ)+2) * r^k ≤ b := by
  let F (k : ℕ) := (a*k + b) * r^k
  calc
    _ ≤ ∑ k ∈ range X, (F k - F (k+1)) := by
      refine sum_le_sum fun k _ => ?_
      unfold F
      rw [pow_succ,Nat.cast_add,Nat.cast_one,
        show (a*((k:ℝ)+1)+b)*(r^k*r) = ((a*((k:ℝ)+1)+b)*r)*r^k by ring,← sub_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k)]
    _ ≤ _ := by
      rw [sum_range_sub',show F 0 = b by simp [F]]
      exact sub_le_self _ (by unfold F; positivity)

def charge (p : ℕ) : ℝ := 10 * (1/(p:ℝ)) + if p = 2 then 5 else 0

set_option maxHeartbeats 2500000 in
lemma charge_bound {p : ℕ} (hp : p.Prime) {A : ℝ} (ha : 0 ≤ A) (X : ℕ) :
    ∑ k ∈ range (X+1), g A p k ≤ Real.exp (A * charge p) := by
  rw [sum_range_succ']
  simp_rw [g_succ A hp]
  rw [← mul_sum,show g A p 0 = 1 by simp [g]]
  apply le_trans _ (Real.add_one_le_exp _)
  apply add_le_add _ le_rfl
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hs := Real.sqrt_pos_of_pos hp0
  by_cases h2 : p = 2
  · subst p
    have h : 1 / Real.sqrt 2 ≤ 3/4 := by
      have hs' := (Real.le_sqrt' (by norm_num : (0:ℝ) < 4/3)).mpr
        (by norm_num : (4/3:ℝ)^2 ≤ 2)
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine (mul_le_mul_of_nonneg_left
      (geom X _ 4 20 (by positivity) (by norm_num) (by norm_num)
        (by norm_num at h ⊢; linarith) (by norm_num at h ⊢; linarith)) (by positivity)).trans ?_
    norm_num [charge]
    linarith
  · have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from by have := hp.two_le; omega)
    have h : 1 / Real.sqrt p ≤ 3/5 := by
      have hs' := (Real.le_sqrt' (by norm_num : (0:ℝ) < 5/3)).mpr
        (show (5/3:ℝ)^2 ≤ p by linarith)
      rw [div_le_iff₀ hs]
      linarith
    refine (mul_le_mul_of_nonneg_left
      (geom X _ 3 10 (by positivity) (by norm_num) (by norm_num)
        (by linarith) (by linarith)) (by positivity)).trans ?_
    simp only [charge,h2,ite_false,add_zero]
    exact le_of_eq (by ring)

/- The upper prime reciprocal estimate follows from the Mertens formula
   formalized in Conjectures.Goldbach.BinaryShiftShortMixedEnergy. -/
open ErdosStraus.PrimeEstimates.Mertens in
set_option maxHeartbeats 2500000 in
lemma charges : ∃ K : ℝ, ∀ y : ℝ, 2 ≤ y →
    ∑ p ∈ Nat.primesLE ⌊y⌋₊, charge p ≤ 10 * Real.log (Real.log y) + K := by
  obtain ⟨C,hC,hm⟩ := mertensSecond
  refine ⟨10 * (mertensSecondConstant + C / Real.log 2) + 5,?_⟩
  intro y hy
  have h₁ := (abs_le.mp (hm y hy)).2
  have h₂ := div_le_div_of_nonneg_left hC.le (Real.log_pos (by norm_num : (1:ℝ)<2))
    (Real.log_le_log (by norm_num) hy)
  have h2 : 2 ∈ Nat.primesLE ⌊y⌋₊ :=
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (by simpa using hy),Nat.prime_two⟩
  unfold charge
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left h2]
  change 10 * primeReciprocalSum ⌊y⌋₊ + 5 ≤ _
  linarith

set_option maxHeartbeats 2500000 in
theorem mass (a : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {s : Finset ℕ} {y : ℝ},
    s ⊆ Icc 1 X → 2 ≤ y → (∀ n ∈ s, ∀ p ∈ n.primeFactors, (p:ℝ) ≤ y) →
    ∑ n ∈ s, weight a n ≤ C * (Real.log y)^(10*a) := by
  obtain ⟨K,hK⟩ := charges
  refine ⟨Real.exp ((a:ℝ)*K), Real.exp_pos _, ?_⟩
  intro X s y hs hy hP
  have hsub (n : ℕ) (hn : n ∈ s) : n.primeFactors ⊆ Nat.primesLE ⌊y⌋₊ :=
    fun p hp => Nat.mem_primesLE.mpr ⟨Nat.le_floor (hP n hn p hp),(Nat.mem_primeFactors.mp hp).1⟩
  apply (euler hs hsub (Nat.cast_nonneg a)).trans
  calc
    _ ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊, Real.exp ((a:ℝ)*charge p) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun k _ => g_nonneg (by positivity) p k)
        (fun p hp => charge_bound (Nat.mem_primesLE.mp hp).2 (by positivity) X)
    _ ≤ Real.exp ((a:ℝ)*K + ((10*a:ℕ):ℝ)*Real.log (Real.log y)) := by
      rw [← Real.exp_sum,← mul_sum,Real.exp_le_exp]
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hK y hy) (Nat.cast_nonneg a)]
    _ = _ := by
      rw [Real.exp_add,Real.exp_nat_mul _ (10*a),Real.exp_log (Real.log_pos (by linarith : 1 < y))]

end SASH.Rankin
