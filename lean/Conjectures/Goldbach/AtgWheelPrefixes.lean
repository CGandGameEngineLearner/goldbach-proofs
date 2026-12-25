import Mathlib
import Conjectures.Goldbach.SiegelWalfisz1936PrimesInApLogPower

open Finset Real Filter
namespace Wheel30
noncomputable def w (x : ℕ) := if x.Prime then Real.log x else 0
noncomputable def m (x : ℕ) : ℝ := if x.Coprime 30 then 15/4 else 0
def S (u b : ℕ) := (Icc 3 u).filter (fun x => x % 30 = b)
lemma cp {x b : ℕ} (h : x % 30 = b) : x.Coprime 30 ↔ b.Coprime 30 := by
  subst b
  unfold Nat.Coprime
  rw [Nat.gcd_comm x, Nat.gcd_rec 30 x]
lemma count (u b : ℕ) (hb : b < 30) : |(S u b).card * (15/4:ℝ) - u/8| ≤ 10 := by
  have hi : (S u b).card ≤ (range (u/30+1)).card := by
    apply card_le_card_of_injOn (fun x => x/30)
    · intro x hx
      simp [S] at hx
      simp only [mem_coe, mem_range]
      omega
    · intro x hx y hy he
      simp [S] at hx hy
      dsimp at he
      omega
  have lo : (range (u/30-1)).card ≤ (S u b).card := by
    apply card_le_card_of_injOn (fun x => 30*(x+1)+b)
    · intro x hx
      simp at hx
      simp only [mem_coe,S,mem_filter,mem_Icc]
      omega
    · intro x hx y hy he
      dsimp at he
      omega
  rw [card_range] at hi lo
  have a : (u:ℝ) ≤ 30*(S u b).card + 60 := by exact_mod_cast (show u ≤ 30*(S u b).card + 60 by omega)
  have d : 30*((S u b).card:ℝ) ≤ u + 30 := by exact_mod_cast (show 30*(S u b).card ≤ u+30 by omega)
  rw [abs_le]; constructor <;> linarith

lemma budget (D : ℝ) (hd : 0 < D) : ∀ᶠ n : ℕ in atTop,
    D * √(n:ℝ) * Real.log n ^ 2 ≤ n / Real.log n ^ 4 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (14*D*14^6)), eventually_ge_atTop 3] with n hn h3
  change 14*D*14^6 ≤ Real.log n at hn
  have hn0 : 0 < (n:ℝ) := by positivity
  let t := Real.log n / 14
  have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have h1 : D*14^6 ≤ exp t := by linarith [Real.add_one_le_exp t, show t = Real.log n / 14 from rfl]
  have h2 : Real.log n ≤ 14*exp t := by linarith [Real.add_one_le_exp t, show t = Real.log n / 14 from rfl]
  have hs : D * Real.log n ^ 6 ≤ √(n:ℝ) := by
    calc
      _ ≤ D * (14*exp t)^6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h2 _) hd.le
      _ = D*14^6 * exp t ^ 6 := by ring
      _ ≤ exp t * exp t ^ 6 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = √(n:ℝ) := by
        rw [← pow_succ', ← Real.exp_nat_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0]
        congr 1; dsimp [t]; norm_num; ring
  apply (le_div_iff₀ (by positivity : 0 < Real.log n ^ 4)).2
  calc
    _ = D * Real.log n ^ 6 * √(n:ℝ) := by ring
    _ ≤ √(n:ℝ) * √(n:ℝ) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := Real.mul_self_sqrt hn0.le
end Wheel30
open Wheel30
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.AtgWheelPrefixes : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  exact Ev fun n => ∀ u ≤ n, ∀ b ∈ Finset.range 30, |∑ x ∈ (Finset.Icc 3 u).filter (fun x => x % 30 = b), err x| ≤ n / l n ^ 4) := by
  classical
  obtain ⟨C,hC,ap⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  obtain ⟨N,hN⟩ := eventually_atTop.1 (budget (4*C+1000) (by positivity))
  refine ⟨max 40003 N, le_max_left _ _, ?_⟩
  intro n hn _ u hu b hb
  change |∑ x ∈ S u b, (w x - m x)| ≤ _
  apply le_trans _ (hN n (by omega))
  have hn' : (60:ℝ) ≤ n := by exact_mod_cast (show 60 ≤ n by omega)
  have hl : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have hr : 1 ≤ √(n:ℝ) := by simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by linarith)
  have hh : Real.log n ≤ √(n:ℝ) * Real.log n ^ 2 := by
    exact le_trans (by nlinarith : Real.log n ≤ Real.log n ^ 2) (le_mul_of_one_le_left (sq_nonneg _) hr)
  have hc := mul_pos hC (show 0 < √(n:ℝ) * Real.log n ^ 2 by linarith)
  by_cases h : 3 ≤ u
  case neg =>
    have he : S u b = ∅ := by ext x; simp [S]; omega
    rw [he,sum_empty,abs_zero]; positivity
  rw [mem_range] at hb
  rw [sum_sub_distrib]
  have hm : (∑ x ∈ S u b, m x) = ∑ _x ∈ S u b, (if b.Coprime 30 then (15/4:ℝ) else 0) := by
    apply sum_congr rfl
    intro x hx
    simp only [m,cp (mem_filter.mp hx).2]
  rw [hm,sum_const,nsmul_eq_mul]
  by_cases hb' : b.Coprime 30
  · rw [if_pos hb']
    have ha := ap 30 b u (by decide) hb' (by omega)
    rw [Nat.mod_eq_of_lt hb, show Nat.totient 30 = 8 by decide] at ha
    norm_num only [Nat.cast_ofNat] at ha
    let T := (range (u+1)).filter (fun x => x % 30 = b)
    have eq : (∑ x ∈ T, w x) = ∑ x ∈ S u b, w x := by
      symm
      apply sum_subset
      · intro x hx; simp [S,T] at hx ⊢; omega
      · intro x hx hx'
        simp [S,T] at hx hx'
        have hx2 : x ≤ 2 := by omega
        have hn2 : x ≠ 2 := by
          intro e; subst x; have : b = 2 := by omega
          rw [this] at hb'; exact (by decide : ¬ Nat.Coprime 2 30) hb'
        simp [w,show ¬x.Prime from fun p => by have := p.two_le; omega]
    let R (k : ℕ) := ArithmeticFunction.vonMangoldt k - w k
    have hR (k : ℕ) : 0 ≤ R k := by
      by_cases hp : k.Prime
      · simp [R,w,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simpa [R,w,hp] using (ArithmeticFunction.vonMangoldt_nonneg (n := k))
    have hd : 0 ≤ ∑ k ∈ T, R k := sum_nonneg fun k _ => hR k
    have he : (∑ k ∈ T, R k) ≤ 2*√(n:ℝ)*Real.log n := by
      calc
        _ ≤ ∑ k ∈ range (n+1), R k := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hR k)
          intro k hk; simp [T] at hk ⊢; omega
        _ = Chebyshev.psi n - Chebyshev.theta n := by
          simp only [R,w,sum_sub_distrib,Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,
            sum_filter,Nat.floor_natCast,Nat.range_succ_eq_Icc_zero]
        _ ≤ _ := Chebyshev.psi_sub_theta_le (by linarith)
    dsimp only [R] at hd he
    rw [sum_sub_distrib,eq] at hd he
    have hu' : (u:ℝ) ≤ n := by exact_mod_cast hu
    have up : (3:ℝ) ≤ u := by exact_mod_cast h
    have hlog : Real.log (60*(u:ℝ)) ≤ 2*Real.log n := by
      rw [two_mul,← Real.log_mul (by linarith : (n:ℝ) ≠ 0) (by linarith)]
      apply Real.log_le_log (by positivity)
      exact mul_le_mul (by linarith) hu' (by positivity) (by positivity)
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 60*(u:ℝ))) hlog 2
    have hab := ha.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu') hC.le) hsq (by positivity) (by positivity))
    have hm' := abs_le.mp (count u b hb)
    have hz := mul_le_mul_of_nonneg_left (show Real.log n ≤ Real.log n ^ 2 by nlinarith) (Real.sqrt_nonneg (n:ℝ))
    unfold T at hd he
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hab).1,(abs_le.mp hab).2,hm'.1,hm'.2]
  · rw [if_neg hb',mul_zero,sub_zero]
    have hw (x : ℕ) : 0 ≤ w x := by unfold w; split; exact Real.log_natCast_nonneg _; exact le_rfl
    rw [abs_of_nonneg (sum_nonneg fun x _ => hw x)]
    calc
      _ ≤ ∑ x ∈ range 31, w x := by
        rw [← sum_filter_of_ne (s := S u b) (p := fun x => x < 31) (f := w) (by
          intro x hx hxw
          have hp : x.Prime := by by_contra hn; simp [w,hn] at hxw
          have hn : ¬ x.Coprime 30 := mt (cp (mem_filter.mp hx).2).mp hb'
          have hd := Nat.le_of_dvd (by decide : 0 < 30) (hp.coprime_iff_not_dvd.not.mp hn |> not_not.mp)
          omega)]
        apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hw x)
        exact fun x hx => mem_range.mpr (mem_filter.mp hx).2
      _ ≤ ∑ _x ∈ range 31, (31:ℝ) := by
        apply sum_le_sum
        intro x hx
        rw [mem_range] at hx
        unfold w; split
        · next hp => have := hp.pos; linarith [Real.log_le_sub_one_of_pos (show 0 < (x:ℝ) by positivity),show (x:ℝ) < 31 by exact_mod_cast hx]
        · norm_num
      _ ≤ _ := by rw [sum_const,card_range,nsmul_eq_mul]; norm_num; linarith
