import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

open Finset ArithmeticFunction Filter
set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.AtgReflectedLevel : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let l (n : ℕ) := Real.log n
  let ap (n d : ℕ) := ∑ p ∈ (W n).filter (fun p => p.Prime ∧ p % d = n % d), l p
  exact Ev fun n => (∑ d ∈ (Finset.Icc 1 (⌊(n:ℝ)^((9:ℝ)/20)⌋₊)).filter (Nat.Coprime n), |ap n d - (W n).card / (Nat.totient d:ℝ)|) ≤ n / l n ^ 5) := by
  classical
  intro Ev W l ap
  obtain ⟨C,hC,H⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  let K := 18*C+2
  have hk : 0 < K := by unfold K; positivity
  have he := (isLittleO_log_rpow_rpow_atTop (7:ℝ) (by norm_num : (0:ℝ)<1/20)).bound (show 0 < 1/K by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually he)
  refine ⟨max M 40003, le_max_right _ _, ?_⟩
  intro n hn _
  have hn' : 40003 ≤ n := by omega
  have nr : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have np : (0:ℝ) < n := by linarith
  let L := Real.log (n:ℝ)
  have hl : 1 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ (n:ℝ) by linarith [Real.exp_one_lt_d9])
  have lp : 0 < L := by linarith
  let a := n/3
  let b := (2*n-1)/3
  have ab : a ≤ b := by unfold a b; omega
  have wa : W n = Ioc a b := by
    ext p
    simp only [W,mem_filter,mem_range,mem_Ioc,a,b]; omega
  let Q := ⌊(n:ℝ)^((9:ℝ)/20)⌋₊
  let D := (Icc 1 Q).filter (Nat.Coprime n)
  have qle : (Q:ℝ) ≤ (n:ℝ)^((9:ℝ)/20) := Nat.floor_le (by positivity)
  let R := Real.sqrt n * L^2
  have rr : 0 ≤ R := by unfold R; positivity
  have each (d : ℕ) (hd : d ∈ D) : |ap n d - (W n).card / (Nat.totient d:ℝ)| ≤ K*R := by
    obtain ⟨hdq,hcop⟩ := mem_filter.mp hd
    obtain ⟨dp,dq⟩ := mem_Icc.mp hdq
    have dr : (d:ℝ) ≤ n := (Nat.cast_le.mpr dq).trans (qle.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by linarith) (show (9:ℝ)/20 ≤ 1 by norm_num)))
    let P := fun k : ℕ => k % d = n % d
    let F := fun x : ℕ => ∑ k ∈ (range (x+1)).filter P, vonMangoldt k
    have bound (x : ℕ) (hx : 2 ≤ x) (xx : x ≤ n) : |F x - (x:ℝ)/d.totient| ≤ 9*C*R := by
      have h := H d n x dp hcop hx
      have xr : (x:ℝ) ≤ n := by exact_mod_cast xx
      have u : (1:ℝ) ≤ 2*d*x := by
        have i : (1:ℝ) ≤ d := by exact_mod_cast dp
        have j : (2:ℝ) ≤ x := by exact_mod_cast hx
        nlinarith
      have v : (2:ℝ)*d*x ≤ (n:ℝ)^3 := by
        rw [pow_succ,sq]; gcongr <;> linarith
      have t := Real.log_le_log (by linarith : (0:ℝ)<2*d*x) v
      rw [Real.log_pow] at t
      push_cast at t
      refine h.trans ?_
      rw [show 9*C*R = C*Real.sqrt n*(3*L)^2 by unfold R; ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xr) hC.le)
        (pow_le_pow_left₀ (Real.log_nonneg u) t 2) (sq_nonneg _) (by positivity)
    have ha := bound a (by unfold a; omega) (by unfold a; omega)
    have hb := bound b (by unfold b; omega) (by unfold b; omega)
    let S := (W n).filter P
    have eq : F b - F a = ∑ k ∈ S, vonMangoldt k := by
      have sub : (range (a+1)).filter P ⊆ (range (b+1)).filter P :=
        filter_subset_filter _ (range_mono (by omega))
      unfold F
      rw [← sum_sdiff_eq_sub sub]
      apply sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [S,wa,mem_sdiff,mem_filter,mem_range,mem_Ioc]
      by_cases h : P k <;> simp [h] <;> omega
    let E := ∑ k ∈ S.filter (fun k => ¬ k.Prime), vonMangoldt k
    have splitE : F b - F a = ap n d + E := by
      rw [eq, ← sum_filter_add_sum_filter_not S Nat.Prime]
      congr 1
      apply sum_congr
      · ext k; simp only [S,P,mem_filter]; tauto
      · intro k hk; exact vonMangoldt_apply_prime (mem_filter.mp hk).2.1
    have en : 0 ≤ E := sum_nonneg fun _ _ => vonMangoldt_nonneg
    have eu : E ≤ 2*R := by
      have z := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ n by linarith)
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at z
      refine le_trans (b := Chebyshev.psi n - Chebyshev.theta n) ?_ ?_
      · rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
        intro k hk
        obtain ⟨hk,hp⟩ := mem_filter.mp hk
        have i := mem_Ioc.mp (wa ▸ (mem_filter.mp hk).1 : k ∈ Ioc a b)
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by unfold b at i; omega⟩,hp⟩
      · refine (Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ n by linarith)).trans ?_
        unfold R
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith) (Real.sqrt_nonneg _)) (by norm_num)
    have card : ((W n).card:ℝ) = (b:ℝ)-a := by rw [wa,Nat.card_Ioc,Nat.cast_sub ab]
    rw [card,sub_div]
    unfold K
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have dc := card_le_card (filter_subset (Nat.Coprime n) (Icc 1 Q))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at dc
  have h := hM n (by omega)
  change ‖L ^ (7:ℝ)‖ ≤ 1/K * ‖(n:ℝ)^((1:ℝ)/20)‖ at h
  rw [show (7:ℝ) = ((7:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_div,inv_mul_eq_div,le_div_iff₀ hk] at h
  change (D.card:ℝ)*(K*R) ≤ (n:ℝ)/L^5
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (D.card:ℝ)*Real.sqrt n*(L^7*K) := by unfold R; ring
    _ ≤ (n:ℝ)^((9:ℝ)/20)*Real.sqrt n*(n:ℝ)^((1:ℝ)/20) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr dc).trans qle) (Real.sqrt_nonneg _)) h (by positivity) (by positivity)
    _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_add np,← Real.rpow_add np,show (9:ℝ)/20+1/2+1/20=1 by norm_num,Real.rpow_one]
