import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Support
import Conjectures.TriangleLogSaving.Gv06

-- Uses our verified GV06 transfer theorem for the improved admissible set.
open Finset Filter Real
open scoped Classical
noncomputable section
namespace AsymG

private lemma stepScale {n : ℕ} (r : Room n) :
    0 < modN n ∧ 32 * modN n ≤ n ∧ (n:ℝ) ≤ 32*T n^8*modN n := by
  have hr : sqrt (log n) = T n ^ 8 := by
    rw [r.logeq,show (16:ℕ) = 8*2 by decide,pow_mul]
    exact Real.sqrt_sq (pow_nonneg r.tp.le _)
  have ht : 4 ≤ T n ^ 8 :=
    (show 4 ≤ T n by linarith only [r.big]).trans (le_self_pow₀ r.t1 (by decide))
  have ht' : 0 < 8*T n ^ 8 := by linarith
  have hpow (j : ℕ) (hj : j ≤ n) (he : (2:ℝ)^j * (8*T n^8) ≤ n) :
      2^j ≤ modN n := by
    have h : (2:ℝ)^j ≤ n / (8*sqrt (log n)) := by
      rw [hr]
      exact (le_div_iff₀ ht').mpr he
    unfold modN
    apply le_trans _ (le_sup (f:=fun j : ℕ =>
      if (2:ℝ)^j ≤ (n:ℝ)/(8*sqrt (log n)) then (2:ℕ)^j else 0)
      (mem_range.mpr (Nat.lt_succ_of_le hj)))
    rw [ite_eq_left h]
  have hm : 0 < modN n := by
    have h := hpow 0 (Nat.zero_le _) (by
      rw [pow_zero, one_mul]
      calc
        _ ≤ T n * T n ^ 8 := mul_le_mul_of_nonneg_right (by linarith only [r.big])
          (by linarith only [ht])
        _ = T n ^ 9 := (pow_succ' _ 8).symm
        _ ≤ _ := (pow_le_pow_right₀ r.t1 (by decide : (9:ℕ) ≤ 500)).trans r.more)
    rw [pow_zero] at h
    exact h
  have hu : 32 * modN n ≤ n := by
    apply le_trans (Nat.mul_le_mul_left 32 (show modN n ≤ n/32 from ?_))
      (Nat.mul_div_le n 32)
    unfold modN
    apply Finset.sup_le_iff.mpr
    intro j _
    split
    next h =>
      rw [hr] at h
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
      have he := (le_div_iff₀ ht').mp h
      exact_mod_cast (show (2:ℝ)^j * 32 ≤ n from
        (mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)).trans he)
    next => exact Nat.zero_le _
  refine ⟨hm,hu,?_⟩
  · by_contra! hn
    have h (j : ℕ) (hj : j ≤ n) : 2^j ≤ modN n := by
      induction j with
      | zero => rw [pow_zero]; exact hm
      | succ j ih =>
        have h' : (2:ℝ)^j ≤ modN n := by exact_mod_cast ih (by omega)
        apply hpow _ hj
        rw [pow_succ]
        have hu := mul_le_mul_of_nonneg_right h' ht'.le
        linarith only [hn,hu, r.np]
    have hsup : modN n ≤ n := by omega
    exact (Nat.lt_two_pow_self (n:=n)).not_ge ((h n le_rfl).trans hsup)

private theorem findStep {n : ℕ} (r : Room n) : ∃ D, Step n D := by
  obtain ⟨hm,hi,hc⟩ := stepScale r
  let q := 2*modN n
  have hq : 0 < q := by unfold q; positivity
  let t := n/(16*q)
  have ht : 16*q*t ≤ n := Nat.mul_div_le n _
  have hu : n < 16*q*t + 16*q := by
    rw [mul_comm (16*q) t]
    exact Nat.lt_div_mul_add (by positivity)
  refine ⟨q*(t+1), by positivity, ?_, ?_, dvd_mul_right _ _, hm, hc⟩
  · have h : 16*q ≤ n := by unfold q; omega
    rw [mul_add,mul_one]
    nlinarith only [ht,h]
  · rw [mul_add,mul_one]
    nlinarith only [hu,ht]

theorem start : ∃ e : ℝ, 0 < e ∧ ∀ n₀ : ℕ, ∃ n D : ℕ, n₀ ≤ n ∧ Even n ∧ Step n D ∧
    ∃ C : Finset ℕ, ready n C ∧ ((A n ∩ B n).card:ℝ) + e * price n ≤ (A n ∩ C).card := by
  obtain ⟨e,he,h⟩ := Conjectures.TriangleLogSaving.Gv06
  obtain ⟨M,hM⟩ := eventually_atTop.mp room
  refine ⟨e,he,fun n₀ => ?_⟩
  obtain ⟨n,hn,_,hen,C,⟨hg,hh,ha,hx⟩,hgain,hs,hd,_⟩ := h (max M n₀)
  obtain ⟨D,hD⟩ := findStep (hM n (le_trans (le_max_left _ _) hn))
  refine ⟨n,D,le_trans (le_max_right _ _) hn,hen,hD,C,⟨⟨hg,hh,?_,hx⟩,hs,hd⟩,hgain⟩
  intro j hj
  unfold cross
  exact congrArg (fun k : ℕ => (k:ℝ)) (ha j hj)

end AsymG
