import Mathlib

open Finset
open scoped Classical
noncomputable section
namespace SASH

def v (p : ℕ) : ℝ := 1.01 * p / (((p:ℝ)-1) * ((p:ℝ)-1.01))

def CosineBounds : Prop :=
  (
    ∃ C : ℝ, 0 < C ∧ ∀ (N T : ℕ), 2 ≤ N → 1 ≤ T →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (T : ℝ))⌋₊ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (T : ℝ) + C) ∧
  (
    ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ), 2 ≤ N → 1 ≤ m →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime,
        4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) ≤
        (2 + 1 / 50 : ℝ) * Real.log (m : ℝ) + C)

namespace Energy

def z (N T : ℕ) := (N:ℝ)^(1 / (T:ℝ))
def small (N T : ℕ) := (Nat.primesLE N).filter (fun p => p ≤ ⌊z N T⌋₊)
def large (N T : ℕ) := (Ioc ⌊z N T⌋₊ N).filter Nat.Prime
def t (N T p : ℕ) := T * Real.log p / Real.log N
def u (N T p : ℕ) : ℝ := if p ≤ ⌊z N T⌋₊ then t N T p else 1.4
def w (N m p : ℕ) : ℝ := 4 * (Real.sin (Real.pi * m * Real.log p / Real.log N))^2
def Q (N T : ℕ) := min (T:ℝ) (Real.log N)

lemma w_nn (N m p : ℕ) : 0 ≤ w N m p := by unfold w; positivity

lemma w_le (N m p : ℕ) : w N m p ≤ 4 := by
  unfold w
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * m * Real.log p / Real.log N),
    sq_nonneg (Real.cos (Real.pi * m * Real.log p / Real.log N))]

lemma logN {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])

lemma logp {p : ℕ} (hp : p.Prime) : 0 < Real.log p := by
  exact Real.log_pos (by exact_mod_cast hp.one_lt)

lemma q_lower {N T : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T) : 1 ≤ Q N T :=
  le_min (by exact_mod_cast hT) (logN hN)

lemma zp (N T : ℕ) (hN : 3 ≤ N) : 0 < z N T :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _

lemma v_pos {p : ℕ} (hp : p.Prime) : 0 < v p := by
  have hh : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact div_pos (by positivity) (mul_pos (by linarith) (by linarith))

set_option maxHeartbeats 2500000 in
lemma v_le {p : ℕ} (hp : p.Prime) : v p ≤ 6/(p:ℝ) := by
  have hh : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold v
  rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith

set_option maxHeartbeats 2500000 in
lemma v_fine {p : ℕ} (hp : p.Prime) : v p ≤ 1.01/(p:ℝ) + 20/(p:ℝ)^2 := by
  have hh : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 0 < (p:ℝ)-1 := by linarith
  have hb : 0 < (p:ℝ)-1.01 := by linarith
  unfold v
  field_simp
  nlinarith

lemma t_pos {N T p : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T) (hp : p.Prime) :
    0 < t N T p :=
  div_pos (mul_pos (Nat.cast_pos.mpr hT) (logp hp)) (zero_lt_one.trans_le (logN hN))

set_option maxHeartbeats 2500000 in
lemma u_pos {N T p : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T) (hp : p.Prime) :
    0 < u N T p := by
  unfold u
  split
  · exact t_pos hN hT hp
  · norm_num

set_option maxHeartbeats 2500000 in
lemma split_sum (N T : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE N, f p = (∑ p ∈ small N T, f p) + ∑ p ∈ large N T, f p := by
  have hl : large N T = (Nat.primesLE N).filter (fun p => ¬p ≤ ⌊z N T⌋₊) := by
    ext p
    simp [large, Nat.mem_primesLE, and_comm, and_assoc, and_left_comm]
  rw [hl,small,sum_filter_add_sum_filter_not]

lemma prime_small {N T p : ℕ} (hp : p ∈ small N T) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

lemma prime_large {N T p : ℕ} (hp : p ∈ large N T) : p.Prime :=
  (mem_filter.mp hp).2

lemma u_small {N T p : ℕ} (hp : p ∈ small N T) : u N T p = t N T p :=
  ite_eq_left (mem_filter.mp hp).2

lemma u_large {N T p : ℕ} (hp : p ∈ large N T) : u N T p = 1.4 :=
  ite_eq_right (not_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).1)

end Energy
end SASH
