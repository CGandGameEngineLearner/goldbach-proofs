import Conjectures.Goldbach.SurplusAffineHingeMove.HHarmonic
import Conjectures.Goldbach.SurplusAffineHingeMove.HInv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace NianAffineMove
open Finset Filter
noncomputable section

def wtProd (f : ℕ → ℝ) (n : ℕ) := ∏ p ∈ n.primeFactors, f p

lemma wt_ok {f : ℕ → ℝ} (hf : ∀ p, Nat.Prime p → 0 ≤ f p ∧ f p ≤ 16) :
    AdmissibleEuler (wtProd f) := by
  refine ⟨by simp [wtProd],fun a b hb => prod_primeFactors_mul_of_coprime f hb,?_⟩
  intro p e hp he
  rw [wtProd,primeFactors_prime_pow hp he,prod_singleton]
  exact ⟨(hf p hp).1,(hf p hp).2.trans (le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (by norm_num)))⟩

lemma finite_euler {N : ℕ} {A : Finset ℕ} {f : ℕ → ℝ} (hN : 1 ≤ N)
    (ha : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N) (hf : ∀ p, Nat.Prime p → 0 ≤ f p ∧ f p ≤ 16) :
    ∑ n ∈ A, oddEuler n / (n:ℝ) * wtProd f n ≤
      harmonicCap * Real.exp (∑ p ∈ (Icc 1 N).filter Nat.Prime, f p/(p:ℝ)) := by
  have ee := euler_on_smooth (N:=N) (Y:=(N:ℝ)) (δ:=0)
    (by exact_mod_cast hN) le_rfl le_rfl (by norm_num) (by norm_num)
    A (fun n hn => (ha n hn).1) (fun n hn p hp => by
      exact_mod_cast (Nat.le_of_mem_primeFactors hp).trans (ha n hn).2) _ (wt_ok hf)
  have hpr : primeCost (wtProd f) N =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, f p/(p:ℝ) := by
    refine sum_congr rfl fun p hp => ?_
    rw [wtProd,(mem_filter.mp hp).2.primeFactors,prod_singleton]
  rw [hpr] at ee
  simpa only [zero_sub,Real.rpow_neg_one,div_eq_mul_inv,harmonicCap] using ee

theorem inv_all (hinv : InvInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → 1 ≤ Real.log N →
      (∑ p ∈ (Icc 1 N).filter Nat.Prime, 1/(p:ℝ)) ≤ Real.log (Real.log N)+C := by
  obtain ⟨C,hc,h⟩ := hinv
  refine ⟨C+Real.log 3,add_pos hc (Real.log_pos (by norm_num)),?_⟩
  intro N hn hL
  let T := ⌈2 * Real.log N⌉₊
  have ht : 2*Real.log N ≤ (T:ℝ) := Nat.le_ceil _
  have ht1 : (1:ℝ) ≤ T := by linarith
  have ht0 := zero_lt_one.trans_le ht1
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hl : (N:ℝ)^(1/(T:ℝ)) < 2 := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hn0 _) (by norm_num),Real.log_rpow hn0,
        one_div,inv_mul_eq_div,div_lt_iff₀ ht0]
    nlinarith only [ht, hL, mul_lt_mul_of_pos_right Real.log_two_gt_d9 ht0]
  have hsub : (Icc 1 N).filter Nat.Prime ⊆ (Ioc ⌊(N:ℝ)^(1/(T:ℝ))⌋₊ N).filter Nat.Prime := by
    intro p hp
    obtain ⟨hmem,hp⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,(mem_Icc.mp hmem).2⟩,hp⟩
    exact lt_of_lt_of_le ((Nat.floor_lt (by positivity : 0 ≤ (N:ℝ)^(1/(T:ℝ)))).mpr
      (by simpa using hl : (N:ℝ)^(1/(T:ℝ)) < ((2:ℕ):ℝ))) hp.two_le
  have hub : (T:ℝ) ≤ 3 * Real.log N := by
    have he : (T:ℝ) < 2*Real.log N+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have he := Real.log_le_log ht0 hub
  rw [Real.log_mul (by norm_num) (by linarith)] at he
  exact (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity).trans
    ((h N T hn (by exact_mod_cast ht1)).trans (by linarith only [he]))

theorem harmonic_rough (hinv : InvInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N s : ℕ) (A : Finset ℕ), 2 ≤ N → 1 ≤ s →
      (∀ v ∈ A, 1 ≤ v ∧ v ≤ N ∧ rough N s v) →
      (∑ v ∈ A, oddEuler v / (v:ℝ)) ≤ C*s := by
  obtain ⟨C,hC,h⟩ := hinv
  refine ⟨harmonicCap*4*Real.exp C,mul_pos (mul_pos harmonicCap_pos (by norm_num)) (Real.exp_pos _),?_⟩
  intro N s A hn hs ha
  let f (p : ℕ) : ℝ := if 1 ≤ 2*(s:ℝ)*u N p then 1 else 0
  have he := finite_euler (N:=N) (A:=A) (f:=f) (by omega)
    (fun n hn => ⟨(ha n hn).1,(ha n hn).2.1⟩) (fun p _ => by unfold f; split <;> norm_num)
  have eq (v : ℕ) (hv : v ∈ A) : wtProd f v = 1 :=
    prod_eq_one fun p hp => ite_eq_left ((ha v hv).2.2 p hp)
  have heq : (∑ v ∈ A, oddEuler v / (v:ℝ)) =
      ∑ v ∈ A, oddEuler v / (v:ℝ) * wtProd f v := by
    refine sum_congr rfl fun v hv => ?_
    rw [eq v hv, mul_one]
  rw [heq]
  have hL := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hsum : (∑ p ∈ (Icc 1 N).filter Nat.Prime, f p/(p:ℝ)) ≤ Real.log ((4*s:ℕ):ℝ)+C := by
    let T := ((Icc 1 N).filter Nat.Prime).filter (fun p => 1 ≤ 2*(s:ℝ)*u N p)
    have hi : (∑ p ∈ (Icc 1 N).filter Nat.Prime, f p/(p:ℝ)) = ∑ p ∈ T, 1/(p:ℝ) := by
      conv_rhs => unfold T; rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : 1 ≤ 2*(s:ℝ)*u N p <;> simp [f,hp]
    have hsub : T ⊆ (Ioc ⌊(N:ℝ)^(1/((4*s:ℕ):ℝ))⌋₊ N).filter Nat.Prime := by
      intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      obtain ⟨hb,hprime⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,(mem_Icc.mp hb).2⟩,hprime⟩
      rw [Nat.floor_lt (by positivity : 0 ≤ (N:ℝ)^(1/((4*s:ℕ):ℝ)))]
      have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hprime.pos
      rw [←Real.log_lt_log_iff (by positivity) hp0,Real.log_rpow hN]
      unfold u at hp
      rw [←mul_div_assoc,le_div_iff₀ hL] at hp
      push_cast
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : (0:ℝ)<4*s)]
      linarith only [hp,hL]
    exact hi.le.trans ((sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity).trans
      (h N _ hn (by omega)))
  apply he.trans
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) harmonicCap_pos.le).trans ?_
  rw [Real.exp_add,Real.exp_log (by positivity : (0:ℝ)<((4*s:ℕ):ℝ))]
  push_cast
  exact le_of_eq (by ring)
end
end NianAffineMove
