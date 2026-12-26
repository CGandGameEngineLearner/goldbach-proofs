import Conjectures.Oeis.A153330Goal3.Strata.Survive
import Conjectures.Oeis.A153330Goal3.Strata.GridFacts

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Drift
open Strata.Grid Strata.Term
variable {x r k w d : ℕ} {z y : ℚ}

def M : ℕ := 81*2^30
def σ : ℚ := 1001/1000
def C (r : ℕ) : ℚ := (cents r : ℚ)/100
def G (i : ℕ) : ℚ := (level i : ℚ)/H
def Z : ℚ := 67108864

theorem sigma_pos : 0 < σ := by norm_num [σ]
theorem weight_bounds (hr : UnitR r) : 7/2 ≤ C r ∧ C r ≤ 20 := by
  unfold C
  obtain ⟨hl,hh,_⟩ := cents_spec hr.1 hr.2
  have : (350:ℚ) ≤ cents r := by exact_mod_cast hl
  have : (cents r:ℚ) ≤ 1993 := by exact_mod_cast hh
  constructor <;> linarith

theorem unit_mod {x : ℕ} (hx : x % 3 ≠ 0) : UnitR (x % 81) := by
  unfold UnitR
  omega

def push (x : ℕ) (z : ℚ) : ℚ :=
  (shortcutStep x:ℚ) / x * (z + if x % 2 = 1 then 1000/1001 else 0)

def Alive : ℕ → ℕ → ℚ → Prop
  | 0, x, z => M < x ∧ x % 3 ≠ 0 ∧ C (x % 81) < z
  | k+1, x, z => M < x ∧ x % 3 ≠ 0 ∧ C (x % 81) < z ∧
      Alive k (shortcutStep x) (push x z)

theorem Alive.now (h : Alive k x z) : M < x ∧ x % 3 ≠ 0 ∧ C (x % 81) < z := by
  cases k
  · exact h
  · rw [Alive] at h; exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem Alive.low (h : Alive k x z) : 7/2 < z :=
  (weight_bounds (unit_mod h.now.2.1)).1.trans_lt h.now.2.2

theorem Alive.mono (h : Alive k x z) (hy : z ≤ y) : Alive k x y := by
  induction k generalizing x z y with
  | zero => exact ⟨h.now.1,h.now.2.1,h.now.2.2.trans_le hy⟩
  | succ k ih =>
    rw [Alive] at h ⊢
    refine ⟨h.1,h.2.1,h.2.2.1.trans_le hy,ih h.2.2.2 ?_⟩
    unfold push
    gcongr

theorem Alive.limit (h : Alive k x z) {j : ℕ} (hj : j ≤ k) : Alive j x z := by
  induction j generalizing k x z with
  | zero => exact h.now
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Alive] at h ⊢
      exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2 (by omega)⟩

theorem push_even (hx : M < x) (he : x % 2 = 0) (z : ℚ) : push x z = z/2 := by
  have hn : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have hc : 2*(shortcutStep x:ℚ) = x := by
    exact_mod_cast (show 2*shortcutStep x=x by rw [step_even he]; omega)
  rw [push,ite_eq_right (by omega : ¬x % 2=1)]
  have h : (shortcutStep x:ℚ) / x = 1/2 := by
    apply (div_eq_iff hn.ne').2
    linarith
  rw [h]
  ring

theorem push_odd (hx : M < x) (ho : x % 2 = 1) (hz : z ≤ 200000000) :
    push x z ≤ 3*(z+1)/2 := by
  have hn : (86973087744 : ℚ) < x := by exact_mod_cast hx
  have hc : 2*(shortcutStep x:ℚ) = 3*x+1 := by
    exact_mod_cast (show 2*shortcutStep x=3*x+1 by rw [step_odd ho]; omega)
  rw [push,ite_eq_left ho,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by linarith : 0 < (x:ℚ))).2
  linarith [congrArg (fun t : ℚ => t*(z+1000/1001)) hc]

theorem push_small (hx : M < x) (hz : z ≤ 200000000) (hp : 0 ≤ z) :
    push x z + 3 ≤ 3*(z+3)/2 := by
  rcases Nat.mod_two_eq_zero_or_one x with he|ho
  · rw [push_even hx he]; linarith
  · linarith [push_odd hx ho hz]

theorem Alive.initial (h : Alive k x z) (hd : 0 < d) (hw : 16*d*z ≤ w) :
    16 * cents (x % 81) * d ≤ 100*w := by
  have hx := h.now
  have h0 : (0 : ℚ) < d := by exact_mod_cast hd
  have hl : 16 * cents (x % 81) * d ≤ 100*w := by
    have hz := hx.2.2
    unfold C at hz
    have : 16 * (cents (x % 81) : ℚ) * d ≤ 100*w := by
      linarith [mul_lt_mul_of_pos_left hz h0]
    exact_mod_cast this
  exact hl

theorem Alive.transfer (h : Alive k x z) (hd : 0 < d)
    (hw : 16*d*z ≤ w) (hk : 3^k*(z+3) ≤ (2:ℚ)^k * 200000000) :
    Passed k x w d := by
  induction k generalizing d w x z with
  | zero => exact ⟨h.now.2.1,h.initial hd hw⟩
  | succ k ih =>
    have hx := h.now
    have hl := h.initial hd hw
    have h0 : (0:ℚ) < d := by exact_mod_cast hd
    have hp : 0 ≤ z := by linarith [h.low]
    have hz : z ≤ 200000000 := by
      have hh : (2:ℚ)^(k+1) ≤ 3^(k+1) := by gcongr; norm_num
      have ht : 0 < (3:ℚ)^(k+1) := by positivity
      apply le_of_mul_le_mul_left _ ht
      linarith
    have h' := push_small hx.1 hz hp
    rw [Alive] at h
    rw [Passed]
    refine ⟨hx.2.1,hl,?_⟩
    apply ih h.2.2.2 (by omega)
    · split
      next he =>
        rw [push_even hx.1 he]
        push_cast
        linarith
      next he =>
        have hh := push_odd hx.1 (by omega) hz
        push_cast
        linarith [mul_le_mul_of_nonneg_left hh h0.le]
    · rw [pow_succ,pow_succ] at hk
      linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ (3:ℚ)^k by positivity)]


theorem Alive.passed (h : Alive 24 x z) (hw : 16*z ≤ w) (hl : w ≤ 131072) :
    Passed 24 x w 1 := by
  have hu : (w : ℚ) ≤ 131072 := by exact_mod_cast hl
  exact h.transfer (by decide) (by push_cast; linarith) (by norm_num; linarith)

end Strata.Drift

namespace Strata.Drift
open Strata.Grid Strata.Term Finset

variable {s k n x r i : ℕ} {z ze zo y : ℚ}

noncomputable section
open Classical in
def win (k x : ℕ) (z : ℚ) := if Alive k x z then (1 : ℚ) else 0

def P (k n s x : ℕ) (z : ℚ) :=
  (∑ j ∈ range (2^n), win k (x+3^s*j) z) / (2:ℚ)^n

theorem win_one (h : Alive k x z) : win k x z = 1 := by rw [win,ite_eq_left h]
theorem win_zero (h : ¬ Alive k x z) : win k x z = 0 := by rw [win,ite_eq_right h]
theorem win_nonneg (k x : ℕ) (z : ℚ) : 0 ≤ win k x z := by unfold win; split <;> norm_num
theorem win_le (k x : ℕ) (z : ℚ) : win k x z ≤ 1 := by unfold win; split <;> norm_num

theorem P_nonneg (k n s x : ℕ) (z : ℚ) : 0 ≤ P k n s x z :=
  div_nonneg (sum_nonneg (fun _ _ => win_nonneg ..)) (by positivity)

theorem P_le (k n s x : ℕ) (z : ℚ) : P k n s x z ≤ 1 := by
  unfold P
  rw [div_le_iff₀ (by positivity : 0 < (2:ℚ)^n)]
  exact (sum_le_sum (g := fun _ => 1) (fun _ _ => win_le ..)).trans (by simp)

theorem P_mono {j : ℕ} (h : j ≤ k) (hz : z ≤ y) : P k n s x z ≤ P j n s x y := by
  unfold P
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a _
  by_cases hx : Alive k (x+3^s*a) z
  · rw [win_one hx,win_one ((hx.limit h).mono hz)]
  · rw [win_zero hx]
    apply win_nonneg

theorem unit_step (hs : 4 ≤ s) (x j : ℕ) : (x+3^s*j) % 81 = x % 81 := by
  have h : 81 ∣ 3^s := pow_dvd_pow 3 hs
  obtain ⟨u,he⟩ := h
  rw [he,mul_assoc,Nat.add_mul_mod_self_left]

theorem P_zero (hs : 4 ≤ s) (hr : x % 81 = r) (hz : z ≤ C r) :
    P k n s x z = 0 := by
  unfold P
  rw [sum_eq_zero,zero_div]
  intro j _
  apply win_zero
  intro h
  have hu := h.now.2.2
  rw [unit_step hs,hr] at hu
  exact (not_lt.mpr hz) hu

def ev (s x : ℕ) := if x % 2 = 0 then x else x+3^s
def od (s x : ℕ) := if x % 2 = 0 then x+3^s else x
def E (s x : ℕ) := ev s x / 2
def O (s x : ℕ) := (3*od s x+1)/2

theorem even_ev (s x : ℕ) : ev s x % 2 = 0 := by
  have h : 3^s % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  unfold ev
  split <;> omega

theorem odd_od (s x : ℕ) : od s x % 2 = 1 := by
  have h : 3^s % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  unfold od
  split <;> omega

theorem E_mod (hs : 4 ≤ s) (x : ℕ) : E s x % 81 = e (x % 81) := by
  have h : (ev s x) % 81=x % 81 := by
    unfold ev
    split
    · rfl
    · simpa using unit_step hs x 1
  exact (show rho 4 ((ev s x) % m 4) = ev s x/2 % m 4 from rho_mod _ _ (even_ev s x)).symm.trans
    (show e (ev s x % 81) = e (x % 81) by rw [h])

theorem O_mod (hs : 4 ≤ s) (x : ℕ) : O s x % 81 = o (x % 81) := by
  have h : (od s x) % 81=x % 81 := by
    unfold od
    split
    · simpa using unit_step hs x 1
    · rfl
  exact (om_mod 4 _ (odd_od s x)).symm.trans (show o (od s x % 81) = o (x % 81) by rw [h])

def Transfer (z ze zo : ℚ) : Prop :=
  ∀ x : ℕ, M < x → push x z ≤ if x % 2 = 0 then ze else zo

theorem pair_e (ht : Transfer z ze zo) (k s x j : ℕ) :
    win (k+1) (ev s x+3^s*(2*j)) z ≤ win k (E s x+3^s*j) ze := by
  by_cases hx : Alive (k+1) (ev s x+3^s*(2*j)) z
  · rw [win_one hx]
    have he : (ev s x+3^s*(2*j)) % 2 = 0 := by
      rw [mul_left_comm]
      have := even_ev s x
      omega
    have hl := ht _ hx.now.1
    rw [ite_eq_left he] at hl
    rw [Alive] at hx
    have hv := hx.2.2.2.mono hl
    rw [step_even he,show (ev s x+3^s*(2*j))/2 = E s x+3^s*j by
      unfold E; rw [mul_left_comm]; omega] at hv
    rw [win_one hv]
  · rw [win_zero hx]
    apply win_nonneg

theorem pair_o (ht : Transfer z ze zo) (k s x j : ℕ) :
    win (k+1) (od s x+3^s*(2*j)) z ≤ win k (O s x+3^(s+1)*j) zo := by
  by_cases hx : Alive (k+1) (od s x+3^s*(2*j)) z
  · rw [win_one hx]
    have ho : (od s x+3^s*(2*j)) % 2 = 1 := by
      rw [mul_left_comm]
      have := odd_od s x
      omega
    have hl := ht _ hx.now.1
    rw [ite_eq_right (by omega : ¬ (od s x+3^s*(2*j)) % 2 = 0)] at hl
    rw [Alive] at hx
    have hv := hx.2.2.2.mono hl
    rw [step_odd ho,show (3*(od s x+3^s*(2*j))+1)/2 = O s x+3^(s+1)*j by
        rw [show 3*(od s x+3^s*(2*j))+1=(3*od s x+1)+3^(s+1)*j*2 by ring]
        exact Nat.add_mul_div_right _ _ (by decide)] at hv
    rw [win_one hv]
  · rw [win_zero hx]
    apply win_nonneg

theorem pair_sum (f : ℕ → ℚ) (n : ℕ) :
    ∑ j ∈ range (n*2), f j = ∑ j ∈ range n, (f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_succ,sum_range_succ,ih,sum_range_succ,mul_comm 2 n]
    ring

theorem P_split (ht : Transfer z ze zo) (k n s x : ℕ) :
    P (k+1) (n+1) s x z ≤ (P k n s (E s x) ze + P k n (s+1) (O s x) zo)/2 := by
  unfold P
  rw [pow_succ,pair_sum,pow_succ,← add_div,div_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  have h := add_le_add (pair_e ht k s x j) (pair_o ht k s x j)
  rw [show x + 3^s*(2*j+1) = (x+3^s)+3^s*(2*j) by ring]
  unfold ev od at h
  split at h
  · exact h
  · rw [add_comm]; exact h

end
end Strata.Drift

end A153330Goal3Proof
