import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup046

-- DivCount
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

def tau (n : ℕ) := (n.divisors.card:ℝ)

lemma tau_nn (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

lemma tau_mono (hn : 0 < n) (hd : m ∣ n) : tau m ≤ tau n :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd))

lemma tau_one : tau 1 = 1 := by simp [tau]

lemma tau_lb (hn : 0 < n) : 1 ≤ tau n := tau_one.ge.trans (tau_mono hn (one_dvd _))

lemma tau_pow (hp : p.Prime) (k : ℕ) : tau (p^k) = (k:ℝ)+1 := by
  simp [tau,Nat.divisors_prime_pow hp]

lemma tau_mul (k : ℕ) : PosMul (fun n => tau n ^ k) := by
  refine ⟨fun n => pow_nonneg (tau_nn n) _,by simp [tau_one],?_⟩
  intro a b _ _ hc
  simp [tau,hc.card_divisors_mul,mul_pow]

lemma tau_cost (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ N,
    tail N 1 (fun n => tau n ^ k) p ≤ C / p := by
  let f := fun n : ℕ => (n:ℝ)^k * (1/2:ℝ)^n
  have hs : Summable (f ∘ (fun j => j+2)) :=
    (summable_pow_mul_geometric_of_norm_lt_one k (r:=(1/2:ℝ)) (by norm_num)).comp_injective
      (fun _ _ h => Nat.add_right_cancel h)
  have hn : ∀ j : ℕ, 0 ≤ f (j+2) := fun _ => by unfold f;positivity
  refine ⟨4 * ∑' j, f (j+2) + 1,by have : 0 ≤ ∑' j, f (j+2) := tsum_nonneg hn;positivity,?_⟩
  intro p hp N
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) < p := by linarith
  apply (le_div_iff₀ h0).mpr
  refine le_trans ?_ (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (range N) (fun j _ => hn j)) (by norm_num : (0:ℝ) ≤ 4)) zero_le_one)
  rw [tail,sum_mul,mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [f,tilt,tau_pow hp,Real.rpow_one,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [pow_succ,← div_div,div_mul_cancel₀ _ h0.ne',add_assoc,one_add_one_eq_two]
  refine (div_le_div_of_nonneg_left (by positivity)
    (by positivity : (0:ℝ) < (2:ℝ)^j) (pow_le_pow_left₀ (by norm_num) h2 j)).trans_eq ?_
  rw [one_div,inv_pow,pow_add]
  field_simp
  ring

lemma tau_pop (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℕ, primes P → ∀ N,
    pop (sm N P) (fun n => tau n ^ k) ≤ Real.exp (C*invs P) := by
  obtain ⟨C,hc,h⟩ := tau_cost k
  refine ⟨C,hc,fun P hp N => ?_⟩
  have he := sm_pop (tau_mul k) hp N
  rw [← cash_one (tau_mul k)] at he
  refine he.trans ((cash_cost (tau_mul k) N 1 P).trans (Real.exp_le_exp.mpr ?_))
  rw [unitCost,invs,mul_sum]
  refine sum_le_sum fun p hh => ?_
  rw [mul_one_div]
  exact h p (hp _ hh) N

lemma tau_harmonic (k : ℕ) : ∃ D : ℝ, 0 < D ∧ grow D (fun H =>
    pop (Ioc 0 H) (fun n => tau n ^ k)) := by
  obtain ⟨C,hc,h⟩ := tau_pop k
  have he : line 1 (fun H => invs (small H)) := prime_at ordinary_mass tendsto_id line_id
  refine ⟨C,hc,((he.mul C).exp.up (mul_one C).le).of_le ?_⟩
  filter_upwards with H
  have hu := h _ (small_primes H) H
  rw [sm_all] at hu
  exact ⟨pop_nn (tau_mul k) _,hu⟩

end Twin

end DM
end
