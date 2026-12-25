import Mathlib
import Conjectures.Collatz.GapUniform

namespace Shifted

private lemma step (n k : ℕ) :
    ((n+1).choose (k+1) : ℝ) =
      (n+1 : ℝ) * (n.choose k : ℝ) / (k+1 : ℝ) := by
  rw [eq_div_iff (by positivity : (k+1 : ℝ) ≠ 0)]
  exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

/-- Control an arbitrary change of the upper index by a common positive
lower bound for every factor in the denominator. -/
private lemma exp_shift (a b k : ℕ) (s d : ℝ) (hs : 0 < s) (hd : 0 ≤ d)
    (ha : s + k ≤ a) (hb : (b : ℝ) ≤ a+d) :
    (b.choose k : ℝ) ≤ Real.exp (d / s * k) * (a.choose k : ℝ) := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    cases a with
    | zero => push_cast at ha; linarith
    | succ a =>
      cases b with
      | zero => simp [Nat.choose_zero_succ]; positivity
      | succ b =>
        push_cast at ha hb
        have u := ih a b (by linarith) (by linarith)
        have e : (b:ℝ)+1 ≤ Real.exp (d/s)*((a:ℝ)+1) := by
          calc
            _ ≤ (a:ℝ)+1+d := by linarith
            _ = s*(d/s)+(a+1) := by field_simp; ring
            _ ≤ ((a:ℝ)+1)*(d/s)+(a+1) :=
              by gcongr; linarith
            _ = (d/s + 1)*(a+1) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)
        rw [step,step, Nat.cast_succ, mul_add,mul_one, Real.exp_add]
        calc
          _ ≤ _ := div_le_div_of_nonneg_right
            (mul_le_mul e u (by positivity) (by positivity)) (by positivity : 0 ≤ (k:ℝ)+1)
          _ = _ := by ring

private lemma bounds (n k X : ℕ) (hn : 4*k < n)
    (h : (n+2-3*k).choose k ≤ X ∧ X ≤ (n+2*k-1).choose k) :
    let u := (k:ℝ)^2 / ((n:ℝ)-4*k)
    Real.exp (-3*u) ≤ (X:ℝ) / n.choose k ∧
      (X:ℝ) / n.choose k ≤ Real.exp (2*u) := by
  intro u
  have t : 4*(k:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < (n:ℝ)-4*k := by linarith
  have w : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have m : ((n-3*k:ℕ):ℝ) = n - 3*(k:ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have lo := exp_shift (n-3*k) n k _ (3*k) hs (by positivity) (by rw [m]; linarith) (by rw [m]; linarith)
  have hi := exp_shift n (n+2*k) k _ (2*k) hs (by positivity) (by linarith) (by push_cast; linarith)
  have c : ((n-3*k).choose k : ℝ) ≤ X := by
    exact_mod_cast (Nat.choose_le_choose k (show n-3*k ≤ n+2-3*k by omega)).trans h.1
  have d : (X : ℝ) ≤ (n+2*k).choose k := by
    exact_mod_cast h.2.trans (Nat.choose_le_choose k (by omega : n+2*k-1 ≤ n+2*k))
  constructor
  · rw [le_div_iff₀ w,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    rw [show 3*u = 3*k/((n:ℝ)-4*k)*k by unfold u; ring]
    exact lo.trans (mul_le_mul_of_nonneg_left c (Real.exp_pos _).le)
  · rw [div_le_iff₀ w,show 2*u = 2*k/((n:ℝ)-4*k)*k by unfold u; ring]
    exact d.trans hi

open Filter Topology

private lemma ratio_limit (k : ℕ → ℕ) (c : ℝ)
    (h : Tendsto (fun n => (k n:ℝ)^2 / n) atTop (𝓝 c)) :
    (∀ᶠ n in atTop, 4*k n < n) ∧
    Tendsto (fun n => (k n:ℝ)^2 / ((n:ℝ)-4*k n)) atTop (𝓝 c) := by
  have hr : Tendsto (fun n => (k n:ℝ) / n) atTop (𝓝 0) := by
    have e := (h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt
    rw [Real.sqrt_zero] at e
    refine e.congr' (Eventually.of_forall fun n => ?_)
    change Real.sqrt (((k n:ℝ)^2/n)/n) = _
    convert Real.sqrt_sq (show 0 ≤ (k n:ℝ) / n by positivity) using 2
    ring
  have hd : Tendsto (fun n => 1 - 4*((k n:ℝ) / n)) atTop (𝓝 1) := by
    simpa using ((hr.const_mul 4).const_sub (1:ℝ))
  constructor
  · filter_upwards [hd.eventually_const_lt (show (0:ℝ) < 1 by norm_num),
      eventually_gt_atTop 0] with n h' hn
    have z : 0 < (n:ℝ) := by exact_mod_cast hn
    change 0 < 1-4*((k n:ℝ) / n) at h'
    rw [← mul_div_assoc,sub_pos,div_lt_iff₀ z,one_mul] at h'
    exact_mod_cast h'
  · have ht := h.div hd one_ne_zero
    rw [div_one] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have z : 0 < (n:ℝ) := by exact_mod_cast hn
    change (k n:ℝ)^2 / n / (1 - 4*((k n:ℝ)/n)) = _
    rw [show 1 - 4*((k n:ℝ)/n) = ((n:ℝ)-4*k n)/n by field_simp,div_div_div_cancel_right₀ z.ne']

end Shifted

theorem Conjectures.Collatz.GapCritical : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y : ℕ => ((I n).filter (fun x : ℕ => (Tn n x : ℕ) = y)).card; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ k y : ℕ → ℕ, ∀ c : ℝ, 0 ≤ c → (∀ n : ℕ, 0 < k n ∧ 3 ^ (k n) < y n ∧ y n < 2 * 3 ^ (k n) ∧ y n % 3 ≠ 0) → Filter.Tendsto (fun n : ℕ => (k n : ℝ) ^ 2 / (n : ℝ)) Filter.atTop (nhds c) → ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ n : ℕ, L ≤ n → let r : ℝ := (q (k n) : ℝ) * (N n (y n) : ℝ) / (Nat.choose n (k n) : ℝ); Real.exp (-3 * c) - ε ≤ r ∧ r ≤ Real.exp (2 * c) + ε)) := by
  intro t r i f q k y c _ hy h ε hε
  obtain ⟨ev,ht⟩ := Shifted.ratio_limit k c h
  have hl := ((ht.const_mul (-3)).rexp).eventually_const_lt
    (sub_lt_self _ hε)
  have hu := ((ht.const_mul 2).rexp).eventually_lt_const (lt_add_of_pos_right _ hε)
  apply Filter.eventually_atTop.mp
  filter_upwards [ev,hl,hu] with n hn lo hi
  obtain ⟨hk,a,b,d⟩ := hy n
  have ee := Shifted.bounds n (k n) (q (k n) * f n (y n)) hn
    (Conjectures.Collatz.GapUniform n (k n) (y n) hk a b d)
  rw [Nat.cast_mul] at ee
  exact ⟨lo.le.trans ee.1,ee.2.trans hi.le⟩
