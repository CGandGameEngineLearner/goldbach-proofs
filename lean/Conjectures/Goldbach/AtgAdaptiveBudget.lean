import Mathlib

open Finset Filter ArithmeticFunction

namespace AtgBudget

lemma length_lt_five (m : ℕ) (h : 1 < m) (t : m < m.minFac^5) :
    m.primeFactorsList.length ≤ 4 := by
  have g (l : List ℕ) (e : ∀ x ∈ l, m.minFac ≤ x) : m.minFac^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons,pow_succ',List.prod_cons]
      exact Nat.mul_le_mul (e _ (by simp)) (ih (fun x hx => e _ (by simp [hx])))
  have b := g m.primeFactorsList (fun x hx => by
    obtain ⟨p,d⟩ := (Nat.mem_primeFactorsList (by omega : m ≠ 0)).mp hx
    exact Nat.minFac_le_of_dvd p.two_le d)
  rw [Nat.prod_primeFactorsList (by omega)] at b
  by_contra! z
  exact (not_le.mpr t) ((Nat.pow_le_pow_right (Nat.minFac_prime (by omega : m ≠ 1)).pos z).trans b)

lemma basic (m : ℕ) (hm : 1 < m) (hs : m < m.minFac^5) (x : ℝ) (hx : x ≤ 1) :
    let k := m.primeFactorsList.length
    let L := (-1:ℝ)^k
    let j := m.primeFactorsList.countP fun q => decide (m.minFac*q^2 ≤ m)
    x - L*x ≤ 2*(if m.Prime then 1 else 0) + 2*(if k=3 then 1 else 0) ∧
    4*(if m.Prime then 1 else 0) - 2*(if k=3 ∧ j=3 then 1 else 0) ≤
      (2-(j:ℝ))*(1-L) := by
  intro k L j
  by_cases h : m.Prime
  · have hh : ¬m*m^2 ≤ m := by
      have a : 1 < m^2 := one_lt_pow₀ hm (by norm_num)
      exact not_le.mpr (by simpa using Nat.mul_lt_mul_of_pos_left a h.pos)
    have ke : k = 1 := by simp [k,Nat.primeFactorsList_prime h]
    have je : j = 0 := by simp [j,Nat.primeFactorsList_prime h,h.minFac_eq,hh]
    norm_num [L,ke,je,h]
    linarith
  have sz : k ≤ 4 := length_lt_five m hm hs
  have ne : k ≠ 1 := by
    intro w
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp w
    have t := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
    have prime := Nat.prime_of_mem_primeFactorsList (n:=m) (p:=p) (by simp [hp])
    rw [hp,List.prod_singleton] at t
    exact h (t ▸ prime)
  have hj : j ≤ k := List.countP_le_length
  unfold L
  interval_cases k <;> norm_num [h] at * <;> try omega
  constructor
  · linarith
  · split_ifs with e
    · rw [e]; norm_num
    · have w : (j:ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
      linarith

lemma split_three (T : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x, f x ≤ 2) :
    (T.card:ℝ) = ((T.filter (fun x => f x = 0)).card:ℝ) +
      (T.filter (fun x => f x = 1)).card + (T.filter (fun x => f x = 2)).card := by
  rw [← sum_boole,← sum_boole,← sum_boole,← sum_add_distrib,← sum_add_distrib]
  calc
    (T.card:ℝ) = ∑ _ ∈ T, (1:ℝ) := by simp
    _ = _ := sum_congr rfl (fun x _ => by have := h x; interval_cases f x <;> norm_num)

theorem rates (C : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    120*C ≤ (n:ℝ)^((1:ℝ)/3) ∧ 960 ≤ (n:ℝ)^((1:ℝ)/4) := by
  have g (r y : ℝ) (hy : 0 < y) :
      ∀ᶠ n : ℕ in atTop, r ≤ (n:ℝ)^y :=
    ((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop r)
  exact eventually_atTop.mp ((g (120*C) (1/3) (by norm_num)).and (g 960 (1/4) (by norm_num)))

lemma bounds (n C Z X : ℝ) (hn : 0 < n) (hz : 1 ≤ Z)
    (hL : 1 ≤ Real.log n) (h : 120*C ≤ n^((1:ℝ)/3)) (k : 960 ≤ n^((1:ℝ)/4))
    (he : X * Real.log n ^3 ≤ C * n^((2:ℝ)/3) * Z) :
    let U := n / (3 * Real.log n ^2) * Z
    X ≤ U/40 ∧ 2*Real.sqrt n ≤ (U/40)*Real.log n := by
  intro U
  have hl : 0 < Real.log n := by linarith
  have hzn : 0 ≤ Z := by linarith
  have hv : 120*C*n^((2:ℝ)/3) ≤ n := by
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ n^((2:ℝ)/3))).trans
    rw [← Real.rpow_add hn]
    norm_num
  have hw : 240*Real.log n ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,show (1:ℝ)/2=1/4+1/4 by norm_num,Real.rpow_add hn]
    linarith only [mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ n^((1:ℝ)/4)),
      Real.log_le_rpow_div hn.le (by norm_num : (0:ℝ)<1/4)]
  constructor
  · have hh : X*Real.log n^3 ≤ n/120 * Z := by
      exact he.trans (mul_le_mul_of_nonneg_right (by linarith only [hv]) hzn)
    apply (mul_le_mul_iff_left₀ (show 0 < Real.log n^3 by positivity)).mp
    exact hh.trans (by
      unfold U
      field_simp
      <;> nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg hn.le hzn)])
  · have a : 240*Real.log n*Real.sqrt n ≤ n := by
      apply (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)).trans
      rw [← sq,Real.sq_sqrt hn.le]
    have v : n ≤ n * Z := le_mul_of_one_le_right hn.le hz
    unfold U
    field_simp
    <;> linarith only [a,v]

end AtgBudget

theorem Conjectures.Goldbach.AtgAdaptiveBudget : (
by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let P (n : ℕ) := (R n).filter Nat.Prime
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let ad (m : ℕ) := m.primeFactorsList.countP fun q => decide (m.minFac*q^2 ≤ m)
  let wt (m : ℕ) : ℝ := (2 - (ad m:ℝ))*(1-lam m)
  let A (n : ℕ) := ∑ p ∈ P n, wt (n-p)
  let B (n : ℕ) := ∑ p ∈ P n, l p / l n
  let T (n : ℕ) := (P n).filter fun p => om (n-p) = 3
  let loss (n : ℕ) := ((T n).filter fun p => ad (n-p) = 3).card
  let band (m : ℕ) (n : ℕ) : ℕ :=
    if m.minFac^40 ≤ n^9 then 0 else if m.minFac^4 ≤ n then 1 else 2
  let tri (n j : ℕ) := ((T n).filter fun p => band (n-p) n = j).card
  let cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let v (n x : ℕ) := ∑ d ∈ x.divisors.filter (· ≤ cut n),
    (ArithmeticFunction.moebius d : ℝ) * (l (x/d) - ∑ e ∈ (x/d).divisors.filter (· ≤ cut n), ArithmeticFunction.vonMangoldt e)
  let a (n d : ℕ) := ∑ k ∈ d.divisors.filter (cut n < ·), (ArithmeticFunction.moebius k : ℝ)
  let I₁ (n : ℕ) := ∑ x ∈ R n, v n x * lam (n-x) / l n
  let I₂ (n : ℕ) := ∑ x ∈ R n, ∑ e ∈ x.divisors.filter (cut n < ·),
    a n (x/e) * ArithmeticFunction.vonMangoldt e * lam (n-x) / l n
  let pp (n : ℕ) := ∑ x ∈ (R n).filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x
  let pair (n : ℕ) := ((P n).filter fun p => (n-p).Prime).card
  let Q01 : Prop := ∃ C : ℝ, 0 < C ∧ Ev fun n => (loss n:ℝ) * l n ^ 3 ≤ C * (n:ℝ)^((2:ℝ)/3) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let Q03 : Prop := Ev fun n => (tri n 0:ℝ) ≤ 24/100 * U n
  let Q04 : Prop := Ev fun n => (tri n 1:ℝ) ≤ 17/100 * U n
  let Q05 : Prop := Ev fun n => (tri n 2:ℝ) ≤ 22/100 * U n
  let Q07 : Prop := Ev fun n => 19/10 * U n ≤ B n
  let Q08 : Prop := Ev fun n => I₁ n ≤ 3/10 * U n
  let Q09 : Prop := Ev fun n => |I₂ n| ≤ U n / 8
  let Q11 : Prop := Ev fun n => pp n ≤ 2 * Real.sqrt n
  let Q12 : Prop := ∀ n : ℕ, 40003 ≤ n → ∀ w : ℕ → ℝ, (∀ x ∈ R n, |w x| ≤ 1) → |(∑ x ∈ R n, w x * (v n x + ∑ e ∈ x.divisors.filter (cut n < ·), a n (x/e) * ArithmeticFunction.vonMangoldt e)) - ∑ x ∈ P n, w x * l x| ≤ pp n
  exact Q01 → Q03 → Q04 → Q05 → Q07 → Q08 → Q09 → Q11 → Q12 → Ev fun n => 3/10 * U n ≤ A n ∧ U n / 12 ≤ (pair n:ℝ)
) := by
  classical
  intro Ev W R P l U om lam ad wt A B T loss band tri cut v a I₁ I₂ pp pair
    Q01 Q03 Q04 Q05 Q07 Q08 Q09 Q11 Q12 h1 h3 h4 h5 h7 h8 h9 h11 h12
  obtain ⟨C,hC,N1,b1,u1⟩ := h1
  obtain ⟨N3,_,u3⟩ := h3
  obtain ⟨N4,_,u4⟩ := h4
  obtain ⟨N5,_,u5⟩ := h5
  obtain ⟨N7,_,u7⟩ := h7
  obtain ⟨N8,_,u8⟩ := h8
  obtain ⟨N9,_,u9⟩ := h9
  obtain ⟨N11,_,u11⟩ := h11
  obtain ⟨N,uN⟩ := AtgBudget.rates C
  refine ⟨N1+N3+N4+N5+N7+N8+N9+N11+N,by omega,?_⟩
  intro n hn even
  specialize uN n (by omega)
  specialize u1 n (by omega) even
  specialize u3 n (by omega) even
  specialize u4 n (by omega) even
  specialize u5 n (by omega) even
  specialize u7 n (by omega) even
  specialize u8 n (by omega) even
  specialize u9 n (by omega) even
  specialize u11 n (by omega) even
  have big : (40003:ℝ) ≤ n := by exact_mod_cast (show 40003 ≤ n by omega)
  have np : (0:ℝ) < n := by linarith only [big]
  have ll : 1 ≤ l n := (Real.le_log_iff_exp_le np).mpr
    (by linarith only [big,Real.exp_one_lt_d9])
  have lp : 0 < l n := by linarith only [ll]
  let Z := ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  have hZ : 1 ≤ Z := by
    unfold Z
    refine prod_induction _ (fun q : ℝ => 1 ≤ q) (fun _ _ u w => one_le_mul_of_one_le_of_one_le u w) le_rfl ?_
    intro i hi
    have hi' : (2:ℝ) < i := by exact_mod_cast (mem_filter.mp hi).2
    exact (one_le_div (by linarith only [hi'])).mpr (by linarith)
  have up : 0 ≤ U n := by
    change 0 ≤ n/(3*l n^2)*Z
    have : 0 < Z := zero_lt_one.trans_le hZ
    positivity
  have bounds : (loss n:ℝ) ≤ U n/40 ∧ 2*Real.sqrt n ≤ (U n/40)*l n :=
    AtgBudget.bounds n C Z (loss n) np hZ ll uN.1 uN.2 u1
  have cardT : ((T n).card:ℝ) = tri n 0 + (tri n 1:ℝ) + tri n 2 :=
    AtgBudget.split_three (T n) (fun p => band (n-p) n)
      (fun p => by unfold band; split_ifs <;> norm_num)
  have split (p : ℕ) (hp : p ∈ P n) :
      l p/l n - lam (n-p)*(l p/l n) ≤ 2*(if (n-p).Prime then 1 else 0) +
        2*(if om (n-p)=3 then 1 else 0) ∧
      4*(if (n-p).Prime then 1 else 0) - 2*(if om (n-p)=3 ∧ ad (n-p)=3 then 1 else 0) ≤
        wt (n-p) := by
    obtain ⟨hr,prime⟩ := mem_filter.mp hp
    obtain ⟨hw,hh,hmin⟩ := mem_filter.mp hr
    have hpn := mem_range.mp (mem_filter.mp hw).1
    exact AtgBudget.basic (n-p) hh (lt_of_le_of_lt (Nat.sub_le n p) hmin) _
      ((div_le_one lp).mpr (Real.log_le_log (by exact_mod_cast prime.pos)
        (by exact_mod_cast hpn.le)))
  let Y := ∑ p ∈ P n, lam (n-p)*(l p/l n)
  have mass : B n - Y ≤ 2*pair n + 2*((T n).card:ℝ) := by
    have r := sum_le_sum (fun i hi => (split i hi).1)
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole] at r
    exact r
  have floor : 4*(pair n:ℝ) - 2*(loss n:ℝ) ≤ A n := by
    have r := sum_le_sum (fun i hi => (split i hi).2)
    rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole] at r
    unfold loss T
    rw [filter_filter]
    exact r
  let w := fun x => lam (n-x)
  have hw (x : ℕ) (_ : x ∈ R n) : |w x| ≤ 1 := by simp [w,lam,abs_pow]
  have V := (abs_le.mp (h12 n (by omega) w hw)).1
  have formula : (∑ x ∈ R n, w x * (v n x +
        ∑ e ∈ x.divisors.filter (cut n < ·), a n (x/e)*vonMangoldt e)) =
      (I₁ n + I₂ n)*l n := by
    unfold I₁ I₂
    rw [← sum_add_distrib,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_add,add_mul,div_mul_cancel₀ _ lp.ne']
    apply congrArg₂ (· + ·)
    · exact mul_comm _ _
    · rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro e _
      rw [div_mul_cancel₀ _ lp.ne']
      exact mul_comm _ _
  have formula' : (∑ x ∈ P n, w x*l x) = Y*l n := by
    unfold Y
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_assoc,div_mul_cancel₀ _ lp.ne']
  rw [formula,formula'] at V
  have upper : Y ≤ I₁ n + I₂ n + U n/40 := by
    apply (mul_le_mul_iff_left₀ lp).mp
    linarith only [V,u11,bounds.2]
  constructor <;> linarith only [mass,floor,upper,cardT,up,u3,u4,u5,u7,u8,(abs_le.mp u9).2,bounds.1]
