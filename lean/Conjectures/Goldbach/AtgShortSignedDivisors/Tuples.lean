import Conjectures.Goldbach.AtgShortSignedDivisors.Distribution
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open ArithmeticFunction
variable {n B m k p q x y r a b : ℕ}

def valid (n m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → n < p^5
def pr (n a b : ℕ) := Nat.primesLE ⌊X n^b⌋₊ \ Nat.primesLE ⌊X n^a⌋₊

theorem pr_mem (h : Size n) : p ∈ pr n a b ↔ X n^a < (p:ℝ) ∧ (p:ℝ) ≤ X n^b ∧ p.Prime := by
  simp only [pr,Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff (pow_nonneg h.xp.le b), Nat.le_floor_iff (pow_nonneg h.xp.le a)]
  grind

theorem valid_of_min (hm : n < m.minFac^5) : valid n m :=
  fun _ hp hd => hm.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) _)
theorem valid.min (hv : valid n m) (hm : 1 < m) : n < m.minFac^5 :=
  hv _ (Nat.minFac_prime hm.ne') (Nat.minFac_dvd _)
theorem valid.of_dvd (hv : valid n m) (hd : k ∣ m) : valid n k :=
  fun _ hp h => hv _ hp (h.trans hd)
theorem valid.mul (ha : valid n a) (hb : valid n b) : valid n (a*b) :=
  fun p hp hd => (hp.dvd_or_dvd hd).elim (ha p hp) (hb p hp)
theorem valid_prime (hp : p.Prime) (hl : n < p^5) : valid n p := by
  apply valid_of_min
  rwa [hp.minFac_eq]

set_option maxRecDepth 8192 in
theorem fifth_iff (h : Size n) : X n^200 < (p:ℝ) ↔ n < p^5 := by
  refine ⟨fun hh => ?_,X_rough h⟩
  have he := pow_lt_pow_left₀ hh (pow_nonneg h.xp.le 200) (by decide : 5 ≠ 0)
  rw [← pow_mul,show 200*5=1000 by decide,X_pow] at he
  exact_mod_cast he

set_option maxRecDepth 8192 in
theorem pr_ok (h : Size n) (hp : p ∈ pr n 200 b) : p.Prime ∧ n < p^5 := by
  obtain ⟨hl,_,hpp⟩ := (pr_mem h).mp hp
  exact ⟨hpp,(fifth_iff h).mp hl⟩

theorem om_one : om m = 1 ↔ m.Prime := cardFactors_eq_one_iff_prime
theorem om_pos : 0 < om m ↔ 1 < m := cardFactors_pos_iff_one_lt

theorem om_div (hm : 1 ≤ m) (hp : p.Prime) (hd : p ∣ m) : om m = 1+om (m/p) := by
  have hh := om_factor hp (Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos)
  rwa [Nat.mul_div_cancel' hd] at hh

theorem min_power (hm : 1 ≤ m) : m.minFac ^ om m ≤ m := by
  have aux (l : List ℕ) (h : ∀ p ∈ l, m.minFac ≤ p) : m.minFac^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (h p (List.mem_cons_self ..)) (ih (fun _ hp => h _ (List.mem_cons_of_mem _ hp)))
  refine (aux m.primeFactorsList ?_).trans_eq (Nat.prod_primeFactorsList (Nat.ne_of_gt hm))
  intro p hp
  obtain ⟨h1,h2⟩ := (Nat.mem_primeFactorsList (Nat.ne_of_gt hm)).mp hp
  exact Nat.minFac_le_of_dvd h1.two_le h2

theorem om_le (hm : 1 < m) (hmn : m ≤ n) (hv : valid n m) : om m ≤ 4 := by
  by_contra! h5
  exact (hv.min hm).not_ge ((Nat.pow_le_pow_right (Nat.minFac_prime hm.ne').pos h5).trans
    ((min_power (by omega : 1 ≤ m)).trans hmn))

set_option maxRecDepth 8192 in
theorem prod_low (h : Size n) (hm : 1 ≤ m) (hv : valid n m) :
    X n^(200*om m) ≤ (m:ℝ) := by
  rcases eq_or_lt_of_le hm with hh|hh
  · simp [← hh,om]
  have hu := X_rough h (hv.min hh)
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg h.xp.le _) hu.le _).trans (by exact_mod_cast min_power hm)

set_option maxRecDepth 8192 in
theorem pr_contains (h : Size n) (hm : 1 < m) (hmn : m ≤ n) (hv : valid n m)
    (hc : om m = k+1) (hb : b + 200*k = 1000) : m.primeFactors ⊆ pr n 200 b := by
  intro p hp
  obtain ⟨hpp,hd,hm0⟩ := Nat.mem_primeFactors.mp hp
  refine (pr_mem h).mpr ⟨X_rough h (hv p hpp hd),?_,hpp⟩
  have hm1 : 1 ≤ m := by omega
  have ht := prod_low h (Nat.div_pos (Nat.le_of_dvd hm1 hd) hpp.pos)
    (hv.of_dvd (Nat.div_dvd_of_dvd hd))
  have he := om_div hm1 hpp hd
  rw [show om (m/p) = k by omega] at ht
  apply le_of_mul_le_mul_right _ (pow_pos h.xp (200*k))
  rw [← pow_add,hb,X_pow]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg p)).trans ?_
  rw [← Nat.cast_mul,Nat.mul_div_cancel' hd]
  exact Nat.cast_le.mpr hmn

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open ArithmeticFunction
variable {n m k p q x y r a b : ℕ}

theorem card_eq (hm : 1 ≤ m) : m.primeFactors.card = om m ↔ Squarefree m :=
  cardDistinctFactors_eq_cardFactors_iff_squarefree (Nat.ne_of_gt hm)

theorem card_le_om (m : ℕ) : m.primeFactors.card ≤ om m := by
  rw [← Nat.toFinset_factors]
  exact List.toFinset_card_le _

theorem sum_logs (hm : 1 ≤ m) (hs : Squarefree m) :
    ∑ p ∈ m.primeFactors, l p = l m := by
  have hh : (∏ p ∈ m.primeFactors, (p:ℝ)) = (m:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  have hv : ∀ p ∈ m.primeFactors, (p:ℝ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [show l m = Real.log m from rfl,← hh,Real.log_prod hv]
  rfl

theorem sum_reduce (hm : 1 ≤ m) :
    ∑ p ∈ m.primeFactors, l (m/p) =
      (m.primeFactors.card:ℝ)*l m - ∑ p ∈ m.primeFactors, l p := by
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  exact sum_congr rfl fun p hp => l_div hm (Nat.dvd_of_mem_primeFactors hp)

theorem sum_reduce_sf (hm : 1 ≤ m) (ho : om m = k+1) (hs : Squarefree m) :
    ∑ p ∈ m.primeFactors, l (m/p) = (k:ℝ)*l m := by
  rw [sum_reduce hm,sum_logs hm hs,(card_eq hm).mpr hs,ho,Nat.cast_add,Nat.cast_one]
  ring

theorem sum_reduce_ub (hm : 1 ≤ m) (ho : om m = k+1) :
    ∑ p ∈ m.primeFactors, l (m/p) ≤ (k:ℝ)*l m := by
  by_cases hs : Squarefree m
  · exact (sum_reduce_sf hm ho hs).le
  have h1 := card_le_om m
  have h2 := mt (card_eq hm).mp hs
  have he : m.primeFactors.card ≤ k := by omega
  rw [sum_reduce hm]
  exact (sub_le_self _ (sum_nonneg fun p _ => l_nn p)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (l_nn _))

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n m k p q x y r a b : ℕ}

def leaf (n m : ℕ) := if m.Prime ∧ n < m^5 then l m else 0
def tuples (n b : ℕ) : ℕ → ℕ → ℝ
  | 0, m => leaf n m
  | j+1, m => ∑ p ∈ pr n 200 b, if p ∣ m then tuples n b j (m/p) else 0

theorem leaf_nn (n m : ℕ) : 0 ≤ leaf n m := by
  unfold leaf; split; exact l_nn _; exact le_rfl

theorem tuples_nn (n b k m : ℕ) : 0 ≤ tuples n b k m := by
  induction k generalizing m with
  | zero => exact leaf_nn n m
  | succ k ih =>
    rw [tuples,← sum_filter]
    exact sum_nonneg fun p _ => ih (m/p)

theorem tuples_ne (h : Size n) (hm : 1 ≤ m) (ht : tuples n b k m ≠ 0) :
    valid n m ∧ om m = k+1 := by
  induction k generalizing m with
  | zero =>
    rw [tuples,leaf] at ht
    have hv : m.Prime ∧ n < m^5 := Classical.byContradiction fun hh => ht (ite_eq_right hh)
    exact ⟨valid_prime hv.1 hv.2,om_one.mpr hv.1⟩
  | succ k ih =>
    rw [tuples,← sum_filter] at ht
    obtain ⟨p,hp,h1⟩ := exists_ne_zero_of_sum_ne_zero ht
    obtain ⟨h2,hd⟩ := mem_filter.mp hp
    obtain ⟨hpp,h3⟩ := pr_ok h h2
    obtain ⟨hv,hu⟩ := ih (Nat.div_pos (Nat.le_of_dvd hm hd) hpp.pos) h1
    exact ⟨by simpa only [Nat.mul_div_cancel' hd] using (valid_prime hpp h3).mul hv,
      by rw [om_div hm hpp hd,hu]; omega⟩

theorem tuple_set (h : Size n) (hm : 1 ≤ m) (b : ℕ) :
    (pr n 200 b).filter (· ∣ m) ⊆ m.primeFactors := by
  intro p hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(pr_ok h h1).1,h2,Nat.ne_of_gt hm⟩

theorem tuple_step (h : Size n) (hm : 1 ≤ m) (b k : ℕ) :
    tuples n b (k+1) m ≤ ∑ p ∈ m.primeFactors, tuples n b k (m/p) := by
  rw [tuples,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (tuple_set h hm b) (fun _ _ _ => tuples_nn ..)

theorem tuple_upper (h : Size n) (hm : 1 ≤ m) (b k : ℕ) :
    tuples n b k m ≤ k.factorial * l m := by
  induction k generalizing m with
  | zero =>
    rw [tuples,leaf]
    split <;> simp [l_nn]
  | succ k ih =>
    by_cases ht : tuples n b (k+1) m = 0
    · rw [ht]
      exact mul_nonneg (Nat.cast_nonneg _) (l_nn _)
    have ho := (tuples_ne h hm ht).2
    refine (tuple_step h hm b k).trans ?_
    calc
      _ ≤ ∑ p ∈ m.primeFactors, (k.factorial:ℝ) * l (m/p) := by
        refine sum_le_sum fun p hp => ih (Nat.div_pos
          (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)) (Nat.prime_of_mem_primeFactors hp).pos)
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_reduce_ub hm ho)
          (Nat.cast_nonneg k.factorial)).trans_eq (by rw [Nat.factorial_succ,Nat.cast_mul]; ring)

theorem tuple_exact (h : Size n) (hm : 1 ≤ m) (hv : valid n m) (ho : om m = k+1)
    (hs : Squarefree m) (ha : m.primeFactors ⊆ pr n 200 b) :
    tuples n b k m = k.factorial * l m := by
  induction k generalizing m with
  | zero =>
    have hp := om_one.mp ho
    rw [tuples,leaf,ite_eq_left ⟨hp,hv m hp dvd_rfl⟩]; simp
  | succ k ih =>
    have he : (pr n 200 b).filter (· ∣ m) = m.primeFactors :=
      Subset.antisymm (tuple_set h hm b) (fun _ hp => mem_filter.mpr ⟨ha hp,Nat.dvd_of_mem_primeFactors hp⟩)
    rw [tuples,← sum_filter,he]
    calc
      _ = ∑ p ∈ m.primeFactors, (k.factorial:ℝ) * l (m/p) := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨hpp,hd,hm0⟩ := Nat.mem_primeFactors.mp hp
        have hu := Nat.div_dvd_of_dvd hd
        exact ih (Nat.div_pos (Nat.le_of_dvd hm hd) hpp.pos) (hv.of_dvd hu)
          (by have := om_div hm hpp hd; omega) (hs.squarefree_of_dvd hu)
          ((Nat.primeFactors_mono hu hm0).trans ha)
      _ = _ := by rw [← mul_sum,sum_reduce_sf hm ho hs,Nat.factorial_succ,Nat.cast_mul]; ring

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n m k p q x y r a b : ℕ}

theorem W_repeats (h : Size n) :
    (∑ m ∈ W n, repeats n m) ≤ (n:ℝ) * (2/L n^4) := by
  unfold repeats
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (repeat_tail h) (Nat.cast_nonneg n))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_boole,← Nat.cast_pow,← mul_div_assoc,mul_one]
  exact (Nat.cast_le.mpr (count_dvd (W_sub h) (j^2))).trans Nat.cast_div_le

set_option maxRecDepth 8192 in
theorem repeat_one (h : Size n) (hm : 1 ≤ m) (hmn : m ≤ n) (hv : valid n m)
    (hs : ¬Squarefree m) : 1 ≤ repeats n m := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hd⟩ := hs
  have hpm := (dvd_mul_right p p).trans hd
  have h1 : L n^4 < (p:ℝ) :=
    ((h.lpow (by decide : 4 ≤ 1000)).trans
      (le_self_pow₀ h.x1 (by decide : 200 ≠ 0))).trans_lt (X_rough h (hv _ hp hpm))
  have hl := L_pos n
  have hh : p ∈ Ioc ⌊L n^4⌋₊ n :=
    mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr h1,(Nat.le_of_dvd hm hpm).trans hmn⟩
  rw [repeats,← sum_filter]
  exact single_le_sum (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
    (mem_filter.mpr ⟨hh,by rwa [sq]⟩)

theorem tuple_even (h : Size n) (hm : 1 < m) (hmn : m ≤ n) (hv : valid n m)
    (ho : om m = k+1) (hb : b+200*k=1000) :
    (k.factorial:ℝ)*l m ≤ tuples n b k m + (k.factorial:ℝ)*(L n*repeats n m) := by
  have hp : 1 ≤ m := by omega
  have hl := L_pos n
  by_cases hs : Squarefree m
  · rw [tuple_exact h hp hv ho hs (pr_contains h hm hmn hv ho hb)]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg hl.le (repeats_nn _ _)))
  · refine le_add_of_nonneg_of_le (tuples_nn ..) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (l_le hp hmn).trans (le_mul_of_one_le_right hl.le (repeat_one h hp hmn hv hs))

theorem price_point (h : Size n) (hm : m ∈ W n) :
    F n m * l m ≤ -tuples n 800 0 m + tuples n 800 1 m - tuples n 490 2 m / 2 +
      tuples n 400 3 m / 6 + L n*repeats n m := by
  obtain ⟨hm1,hmn,_⟩ := W_info hm
  have h1 := W_gt h hm
  have he := mul_nonneg (L_pos n).le (repeats_nn n m)
  have h2 := tuples_nn n 800 1 m
  have h4 := tuples_nn n 400 3 m
  have hz0 : ¬(valid n m ∧ om m = 1) → tuples n 800 0 m = 0 :=
    fun hh => not_ne_iff.mp fun ht => hh (tuples_ne h hm1 ht)
  have hz2 : ¬(valid n m ∧ om m = 3) → tuples n 490 2 m = 0 :=
    fun hh => not_ne_iff.mp fun ht => hh (tuples_ne h hm1 ht)
  by_cases hv : valid n m
  · have h5 := om_le h1 hmn.le hv
    have h0 := om_pos.mpr h1
    rw [F,ite_eq_left ⟨h1,hv.min h1⟩,lam]
    interval_cases hx : om m
    · have hp := om_one.mp hx
      rw [hz2 (by simp [hx]),tuples,leaf,ite_eq_left ⟨hp,hv _ hp dvd_rfl⟩]
      linarith only [he,h2,h4]
    · have hh := tuple_even h h1 hmn.le hv (k := 1) hx (b := 800) (by decide)
      rw [hz0 (by simp [hx]),hz2 (by simp [hx])]
      norm_num [Nat.factorial] at hh
      linarith only [hh,h4]
    · have hh := tuple_upper h hm1 490 2
      norm_num [Nat.factorial] at hh
      rw [hz0 (by simp [hx])]
      linarith only [hh,h2,h4,he]
    · have hh := tuple_even h h1 hmn.le hv (k := 3) hx (b := 400) (by decide)
      rw [hz0 (by simp [hx]),hz2 (by simp [hx])]
      norm_num [Nat.factorial] at hh
      linarith only [hh,h2]
  · rw [F,ite_eq_right (fun hh => hv (valid_of_min hh.2)),hz0 (by simp [hv]),hz2 (by simp [hv])]
    linarith only [h2,h4,he]

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open AnalyticNumberTheory.PrimeDistribution
variable {n m k p q a b : ℕ} {y z : ℝ}

def outer (y z : ℝ) := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊

theorem mem_outer {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) {p : ℕ} :
    p ∈ outer y z ↔ y < (p:ℝ) ∧ (p:ℝ) ≤ z ∧ p.Prime := by
  simp only [outer, Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hy, Nat.le_floor_iff hz]
  grind

def mass (y z : ℝ) := ∑ p ∈ outer y z, (p:ℝ)⁻¹

theorem mass_approx {y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) :
    |mass y z - Real.log (Real.log z / Real.log y)| ≤ 4*mertensOneBound / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlz := Real.log_le_log hy0 hyz
  have hd : mass y z + (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p:ℝ)⁻¹) =
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p:ℝ)⁻¹ :=
    Finset.sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hyz))
  rw [Real.log_div (by linarith) hly.ne']
  have hB := mertensOneBound_pos
  have hz := (abs_mertens_two_sub_le (hy.trans hyz)).trans
    (div_le_div_of_nonneg_left (by positivity) hly hlz)
  have ht : 4*mertensOneBound / Real.log y =
      2*mertensOneBound / Real.log y + 2*mertensOneBound / Real.log y := by ring
  rw [ht, abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_mertens_two_sub_le hy)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hz
  constructor <;> linarith only [hd,h₁,h₂,h₃,h₄]

theorem theta_le (x : ℝ) :
    Chebyshev.theta x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, l p := by
  rw [Chebyshev.theta_eq_sum_Icc]
  refine sum_congr ?_ fun _ _ => rfl
  ext p; simp [Nat.mem_primesLE]

theorem theta_diff (hyz : y ≤ z) :
    ∑ p ∈ outer y z, l p = Chebyshev.theta z - Chebyshev.theta y := by
  rw [theta_le,theta_le,outer,sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hyz))]

def thetaGood (n : ℕ) := ∀ y : ℝ, X n^100 ≤ y →
  9999/10000*y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ 10001/10000*y

theorem theta_eventually : ∀ᶠ n : ℕ in atTop, thetaGood n := by
  obtain ⟨h1,h2⟩ := tendsto_order.mp Chebyshev.tendsto_theta_div_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((h1 (9999/10000) (by norm_num)).and (h2 (10001/10000) (by norm_num)))
  filter_upwards [sizes,X_top.eventually_ge_atTop T] with n h hv y hy
  have hu := (le_self_pow₀ h.x1 (by decide : 100 ≠ 0)).trans hy
  have hp := h.xp.trans_le hu
  obtain ⟨ha,hb⟩ := hT y (hv.trans hu)
  exact ⟨(lt_div_iff₀ hp).mp ha |>.le,(div_lt_iff₀ hp).mp hb |>.le⟩

theorem theta_upper (h : Size n) (ht : thetaGood n) (hy : X n^100 ≤ y) :
    ∑ p ∈ outer y (2*y), l p ≤ 1001/1000*y := by
  have h0 := (h.xpow_pos _).trans_le hy
  have hyz : y ≤ 2*y := by linarith
  rw [theta_diff hyz]
  linarith only [h0,(ht y hy).1,(ht (2*y) (hy.trans hyz)).2]

theorem theta_lower (h : Size n) (ht : thetaGood n) (hy : X n^100 ≤ y) :
    999/1000*y ≤ ∑ p ∈ outer y (19999/10000*y), l p := by
  have h0 := (h.xpow_pos _).trans_le hy
  have hyz : y ≤ 19999/10000*y := by linarith
  rw [theta_diff hyz]
  linarith only [h0,(ht y hy).2,(ht _ (hy.trans hyz)).1]

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open AnalyticNumberTheory.PrimeDistribution
variable {n m k p q a b : ℕ} {y z : ℝ}

def weightPr (n a b : ℕ) := ∑ p ∈ pr n a b, 1/(p:ℝ)

structure Bands (n : ℕ) : Prop where
  two : weightPr n 200 800 ≤ 1387/1000
  four : weightPr n 200 400 ≤ 694/1000
  first : 405/1000 ≤ weightPr n 200 300
  next : 485/1000 ≤ weightPr n 300 490

theorem weightPr_nn (n a b : ℕ) : 0 ≤ weightPr n a b := sum_nonneg fun _ _ => by positivity

theorem mass_limit (ha : 1 ≤ a) (hab : a ≤ b) :
    ∀ᶠ n : ℕ in atTop,
      |weightPr n a b - Real.log ((b:ℝ)/a)| ≤ 1/10000 := by
  have ht := Real.tendsto_log_atTop.comp X_top
  filter_upwards [sizes,ht.eventually_ge_atTop (40000*mertensOneBound)] with n h hh
  have h2 : 2 ≤ X n^a :=
    (show 2 ≤ X n by linarith only [h.xbig]).trans
      (le_self_pow₀ h.x1 (Nat.ne_of_gt ha))
  have hx := Real.log_pos (show 1 < X n by linarith only [h.xbig])
  have hv := Real.log_le_log h.xp (le_self_pow₀ h.x1 (Nat.ne_of_gt ha))
  have hl : 40000*mertensOneBound ≤ Real.log (X n^a) := hh.trans hv
  have hu := mass_approx h2 (pow_le_pow_right₀ h.x1 hab)
  rw [Real.log_pow,Real.log_pow,mul_div_mul_right _ _ hx.ne'] at hu
  have he : weightPr n a b = mass (X n^a) (X n^b) := by simp only [weightPr,mass,pr,outer,one_div]
  rw [he]
  refine hu.trans ?_
  rw [Real.log_pow] at hl hv
  rw [div_le_iff₀ (hx.trans_le hv)]
  linarith only [hl]

theorem log490 : (486:ℝ)/1000 ≤ Real.log (490/300) := by
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 49/45)
  rw [show (490:ℝ)/300 = 3/2 * (49/45) by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  linarith only [hh,Real.log_three_gt_d9,Real.log_two_lt_d9]

theorem bands_ev : ∀ᶠ n : ℕ in atTop, Bands n := by
  filter_upwards [mass_limit (a:=200) (b:=800) (by decide) (by decide),
    mass_limit (a:=200) (b:=400) (by decide) (by decide),
    mass_limit (a:=200) (b:=300) (by decide) (by decide),
    mass_limit (a:=300) (b:=490) (by decide) (by decide)] with n h1 h2 h3 h4
  have ha := (abs_le.mp h1).2
  have hb := (abs_le.mp h2).2
  have hc := (abs_le.mp h3).1
  have hd := (abs_le.mp h4).1
  push_cast at ha hb hc hd
  rw [show (800:ℝ)/200 = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at ha
  rw [show (400:ℝ)/200 = 2 by norm_num] at hb
  rw [show (300:ℝ)/200 = 3/2 by norm_num,Real.log_div (by norm_num) (by norm_num)] at hc
  constructor
  · linarith only [ha,Real.log_two_lt_d9]
  · linarith only [hb,Real.log_two_lt_d9]
  · linarith only [hc,Real.log_three_gt_d9,Real.log_two_lt_d9]
  · linarith only [hd,log490]

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n m d p k b : ℕ}

def part (n d : ℕ) := (n:ℝ) / (3*d)
def tailP (n d : ℕ) :=
  ((W n).filter (d ∣ ·)).filter (fun m => (m/d).Prime ∧ n < (m/d)^5)
def slice (n d : ℕ) := ∑ m ∈ tailP n d, l (m/d)

theorem part_pos (h : Size n) (hd : 1 ≤ d) : 0 < part n d :=
  div_pos h.nr (mul_pos (by norm_num) (Nat.cast_pos.mpr hd))

theorem part_size {a c : ℕ} (h : Size n) (hd : 1 ≤ d) (he : (d:ℝ) ≤ X n^a)
    (hc : c+(a+1) ≤ 1000) : X n^c ≤ part n d := by
  have hp := h.xp
  rw [part,le_div_iff₀ (by positivity)]
  have hu := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)).trans
    (h.xstep (show 3 ≤ X n by linarith only [h.xbig]) a)
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [← pow_add]
  exact h.xpow hc

theorem mul_W (hd : 1 ≤ d) :
    d*p ∈ W n ↔ part n d < p ∧ (p:ℝ) < 2*part n d := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  rw [part,← mul_div_assoc,div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  rw [mul_comm (p:ℝ),mul_assoc (3:ℝ)]
  rw [W,mem_filter,mem_range]
  norm_cast
  omega

theorem tailP_upper (h : Size n) (hd : 1 ≤ d) :
    slice n d ≤ ∑ p ∈ outer (part n d) (2*part n d), l p := by
  have hy := part_pos h hd
  refine sum_le_sum_of_injOn (fun m => m/d) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => l_nn _)
  · intro m hm r hr he
    have hm' := Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hm).1).2
    have hr' := Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hr).1).2
    exact hm'.symm.trans ((congrArg (d * ·) he).trans hr')
  · intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨hh,hp,h1⟩ := mem_filter.mp hm
    obtain ⟨hw,h2⟩ := mem_filter.mp hh
    have ht := (mul_W hd).mp (show d*(m/d) ∈ W n by rwa [Nat.mul_div_cancel' h2])
    exact (mem_outer hy.le (by positivity)).mpr ⟨ht.1,ht.2.le,hp⟩

set_option maxRecDepth 16384 in
theorem tailP_lower (h : Size n) (hd : 1 ≤ d) (hy : X n^200 ≤ part n d) :
    (∑ p ∈ outer (part n d) (19999/10000*part n d), l p) ≤ slice n d := by
  have h0 := part_pos h hd
  unfold slice
  refine sum_le_sum_of_injOn (fun p => d*p) ?_ ?_ ?_ (fun _ _ _ => l_nn _)
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  · intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2,hp⟩ := (mem_outer h0.le (by positivity)).mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mul_W hd).mpr ⟨h1,by linarith⟩,dvd_mul_right _ _⟩,?_⟩
    rw [Nat.mul_div_cancel_left _ hd]
    exact ⟨hp,(fifth_iff h).mp (hy.trans_lt h1)⟩
  · intro p _
    rw [Nat.mul_div_cancel_left _ hd]

set_option maxRecDepth 16384 in
theorem slice_upper (h : Size n) (ht : thetaGood n) (hd : 1 ≤ d) :
    slice n d ≤ 1001/1000*part n d := by
  have hp := h.xp
  have h0 := part_pos h hd
  by_cases hu : (d:ℝ) ≤ X n^800
  · exact (tailP_upper h hd).trans (theta_upper h ht (part_size h hd hu (by decide)))
  have he : tailP n d = ∅ := by
    apply eq_empty_of_forall_notMem
    intro m hm
    obtain ⟨hh,_,hr⟩ := mem_filter.mp hm
    obtain ⟨hw,h1⟩ := mem_filter.mp hh
    have hx := (W_info hw).2.1
    have h2 := mul_le_mul (le_of_not_ge hu) (X_rough h hr).le (pow_nonneg hp.le _) (Nat.cast_nonneg d)
    rw [← Nat.cast_mul,Nat.mul_div_cancel' h1,← pow_add,show 800+200=1000 by decide,X_pow] at h2
    exact hx.not_ge (Nat.cast_le.mp h2)
  rw [slice,he,sum_empty]
  positivity

theorem slice_lower (h : Size n) (ht : thetaGood n) (hd : 1 ≤ d) (hu : (d:ℝ) ≤ X n^790) :
    999/1000 * part n d ≤ slice n d :=
  (theta_lower h ht (part_size h hd hu (by decide))).trans
    (tailP_lower h hd (part_size h hd hu (by decide)))

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n m d p k b : ℕ}

def batch (n b k d : ℕ) := ∑ m ∈ (W n).filter (d ∣ ·), tuples n b k (m/d)
def total (n b k : ℕ) := ∑ m ∈ W n, tuples n b k m

theorem batch_nn (n b k d : ℕ) : 0 ≤ batch n b k d :=
  sum_nonneg (fun _ _ => tuples_nn ..)

theorem total_eq (n b k : ℕ) : total n b k = batch n b k 1 := by
  have he : (W n).filter (1 ∣ ·) = W n := filter_eq_self.mpr fun _ _ => one_dvd _
  simp only [batch,total,he,Nat.div_one]

theorem batch_zero (n b d : ℕ) : batch n b 0 d = slice n d := by
  unfold batch slice tailP
  rw [sum_filter (s := (W n).filter (d ∣ ·))]
  exact sum_congr rfl fun m _ => rfl

theorem batch_step (n b k d : ℕ) :
    batch n b (k+1) d = ∑ p ∈ pr n 200 b, batch n b k (d*p) := by
  unfold batch
  simp only [tuples]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  have he : ((W n).filter (d ∣ ·)).filter (fun m => p ∣ m/d) = (W n).filter (d*p ∣ ·) := by
    ext m
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,(Nat.dvd_div_iff_mul_dvd h.1.2).mp h.2⟩,fun h => by
      have hd := (dvd_mul_right _ _).trans h.2
      exact ⟨⟨h.1,hd⟩,(Nat.dvd_div_iff_mul_dvd hd).mpr h.2⟩⟩
  simp only [he,Nat.div_div_eq_div_mul]

theorem pr_pos (h : Size n) (hp : p ∈ pr n 200 b) : 1 ≤ p := (pr_ok h hp).1.pos

theorem part_mul (n d p : ℕ) : part n (d*p) = part n d * (1/(p:ℝ)) := by
  rw [part,part,Nat.cast_mul]
  ring

theorem batch_upper (h : Size n) (ht : thetaGood n) (b k : ℕ) (hd : 1 ≤ d) :
    batch n b k d ≤ 1001/1000 * part n d * weightPr n 200 b ^ k := by
  induction k generalizing d with
  | zero =>
    rw [batch_zero,pow_zero,mul_one]
    exact slice_upper h ht hd
  | succ k ih =>
    rw [batch_step,pow_succ,← mul_assoc]
    conv_rhs => arg 2; unfold weightPr
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    exact (ih (Nat.mul_pos hd (pr_pos h hp))).trans_eq (by rw [part_mul]; ring)

theorem first_lower (h : Size n) (ht : thetaGood n) :
    999/1000 * ((n:ℝ)/3) ≤ total n 800 0 := by
  rw [total_eq,batch_zero]
  simpa only [Nat.cast_one,part,mul_one] using slice_lower h ht (d:=1) le_rfl
    (by rw [Nat.cast_one]; exact one_le_pow₀ h.x1)

theorem total_upper (h : Size n) (ht : thetaGood n) (b k : ℕ) :
    total n b k ≤ 1001/1000 * ((n:ℝ)/3) * weightPr n 200 b ^ k := by
  rw [total_eq]
  simpa only [part,Nat.cast_one,mul_one] using batch_upper h ht b k (d:=1) le_rfl

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n m d p k b a c : ℕ}

set_option maxRecDepth 16384 in
theorem pr_split (h : Size n) (f : ℕ → ℝ) :
    (∑ p ∈ pr n 200 490, f p) =
      (∑ p ∈ pr n 200 300, f p) + ∑ p ∈ pr n 300 490, f p := by
  have hu := pow_le_pow_right₀ h.x1 (by decide : 200 ≤ 300)
  have hv := pow_le_pow_right₀ h.x1 (by decide : 300 ≤ 490)
  have hs : pr n 200 490 = pr n 200 300 ∪ pr n 300 490 := by
    ext p
    simp only [mem_union,pr_mem h]
    exact ⟨fun ⟨h1,h2,hp⟩ => (le_or_gt (p:ℝ) (X n^300)).imp
      (fun hh => ⟨h1,hh,hp⟩) (fun hh => ⟨hh,h2,hp⟩),
      fun hh => hh.elim (fun ⟨h1,h2,hp⟩ => ⟨h1,h2.trans hv,hp⟩)
        (fun ⟨h1,h2,hp⟩ => ⟨hu.trans_lt h1,h2,hp⟩)⟩
  have hd : Disjoint (pr n 200 300) (pr n 300 490) := by
    refine disjoint_left.mpr fun p h1 h2 => ?_
    exact ((pr_mem h).mp h2).1.not_ge ((pr_mem h).mp h1).2.1
  rw [hs,sum_union hd]

theorem box_low (h : Size n) (ht : thetaGood n) (hbd : b+d ≤ 790) (a c : ℕ) :
    999/1000 * ((n:ℝ)/3) * weightPr n a b * weightPr n c d ≤
      ∑ p ∈ pr n a b, ∑ q ∈ pr n c d, slice n (p*q) := by
  simp only [weightPr,mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
  obtain ⟨_,ha,hp⟩ := (pr_mem h).mp hp
  obtain ⟨_,hc,hq⟩ := (pr_mem h).mp hq
  have hu : ((p*q:ℕ):ℝ) ≤ X n^790 := by
    rw [Nat.cast_mul]
    refine (mul_le_mul ha hc (by positivity) (pow_nonneg h.xp.le _)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ h.x1 hbd
  refine le_trans ?_ (slice_lower h ht (Nat.mul_pos hp.pos hq.pos) hu)
  rw [part,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem third_lower (h : Size n) (ht : thetaGood n) :
    999/1000 * ((n:ℝ)/3) * weightPr n 200 300 * weightPr n 200 300 +
    999/1000 * ((n:ℝ)/3) * weightPr n 200 300 * weightPr n 300 490 +
    999/1000 * ((n:ℝ)/3) * weightPr n 300 490 * weightPr n 200 300 ≤ total n 490 2 := by
  rw [total_eq,batch_step]
  simp_rw [batch_step,batch_zero,one_mul]
  rw [pr_split h]
  simp_rw [pr_split h]
  rw [sum_add_distrib,sum_add_distrib]
  rw [← add_assoc]
  refine le_trans ?_ (le_add_of_nonneg_right
    (sum_nonneg (s := pr n 300 490) fun p _ => sum_nonneg (s := pr n 300 490)
      fun q _ => (show 0 ≤ slice n (p*q) by unfold slice; exact sum_nonneg fun _ _ => l_nn _)))
  exact add_le_add (add_le_add (box_low h ht (by decide) _ _) (box_low h ht (by decide) _ _))
    (box_low h ht (by decide) _ _)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n m B : ℕ}

theorem F_card (n : ℕ) : ∑ m ∈ W n, |F n m| = ((R n).card:ℝ) := by
  have hh := reflect_sum n (fun x => lam (n-x))
  have he (m : ℕ) (hm : m ∈ W n) :
      F n m * lam (n-(n-m)) = |F n m| := by
    rw [Nat.sub_sub_self (W_info hm).2.1.le]
    have hs : lam m * lam m = 1 := by rw [← sq,← sq_abs,lam_abs]; norm_num
    unfold F
    split
    · rw [hs,lam_abs]
    · simp
  have ht (x : ℕ) : lam (n-x)*lam (n-x) = 1 := by rw [← sq,← sq_abs,lam_abs]; norm_num
  rw [← sum_congr (s₁:=W n) (s₂:=W n) rfl he,← hh]
  simp [ht]

theorem R_bound (h : Size n) (hd : Denom n) : ((R n).card:ℝ) ≤ (n:ℝ)/s n := by
  have he : row n 1 = R n := by
    ext m
    simp only [row,Nat.div_one,mem_filter,mem_range,one_mul]
    exact ⟨And.right,fun hm => ⟨by have := (W_info (mem_filter.mp hm).1).2.1; omega,hm⟩⟩
  have hu : multi n 1 1 = (R n).card := by
    rw [multi,he,filter_eq_self.mpr (fun _ _ => one_dvd _)]
  have hy := sieve_single h hd (e:=1) le_rfl h.cut_one (r:=1) le_rfl
    (by rw [Nat.cast_one]; exact one_le_pow₀ h.x1)
  rw [hu,Y,Nat.cast_one,div_one,div_one,mul_one] at hy
  refine hy.trans ?_
  have hl := L_pos n
  rw [div_le_div_iff₀ hl (s_pos n),mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ (s_one n) (by decide : 2+1 ≤ 1200)).trans_eq (s_pow n)) (by positivity)

theorem log_W (h : Size n) (hm : m ∈ W n) : |l n - l m| ≤ 2 := by
  obtain ⟨hm1,hm2,hm3,_⟩ := W_info hm
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm1
  have hn := h.nr
  have hl := Real.log_le_log hm' (Nat.cast_le.mpr hm2.le)
  have hu := Real.log_le_log hn (Nat.cast_le.mpr hm3.le)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hm'.ne'] at hu
  rw [l,l,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith [Real.log_three_lt_d9]

theorem log_adjust (h : Size n) (hd : Denom n) :
    S n * l n ≤ ∑ m ∈ W n, F n m * l m + 2*((n:ℝ)/s n) := by
  rw [S,sum_mul,← sub_le_iff_le_add',← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (R_bound h hd) zero_le_two)
  rw [← F_card,mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [← mul_sub,mul_comm (2:ℝ)]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (log_W h hm) (abs_nonneg _))

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n m B : ℕ}

theorem second_num (h : Size n) (ht : thetaGood n) (hb : Bands n) :
    total n 800 1 ≤ 139/100 * ((n:ℝ)/3) := by
  have hh := total_upper h ht 800 1
  rw [pow_one] at hh
  linarith only [hh,h.nr,mul_le_mul_of_nonneg_left hb.two (Nat.cast_nonneg n)]

theorem fourth_num (h : Size n) (ht : thetaGood n) (hb : Bands n) :
    total n 400 3 / 6 ≤ 57/1000 * ((n:ℝ)/3) := by
  have hh := total_upper h ht 400 3
  have ht' := pow_le_pow_left₀ (weightPr_nn _ _ _) hb.four 3
  linarith only [hh,h.nr,mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg n)]

theorem third_num (h : Size n) (ht : thetaGood n) (hb : Bands n) :
    27/100 * ((n:ℝ)/3) ≤ total n 490 2 / 2 := by
  have hh := third_lower h ht
  have h1 := mul_le_mul hb.first hb.next (by norm_num) (weightPr_nn _ _ _)
  have h2 := pow_le_pow_left₀ (by norm_num) hb.first 2
  linarith only [hh,h.nr,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)]

theorem price_sum (h : Size n) :
    (∑ m ∈ W n, F n m * l m) ≤
      -total n 800 0 + total n 800 1 - total n 490 2 / 2 +
        total n 400 3 / 6 + L n * ((n:ℝ)*(2/L n^4)) := by
  refine (sum_le_sum (fun m hm => price_point h hm)).trans ?_
  simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← sum_div,← mul_sum,total]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (W_repeats h) (L_pos n).le)

theorem round_cost (h : Size n) :
    L n * ((n:ℝ)*(2/L n^4)) + 2*((n:ℝ)/s n) ≤ 1/1000*((n:ℝ)/3) := by
  have hl := L_pos n
  have hs := s_pos n
  have ht : 100000 ≤ L n^3 :=
    h.large.trans (le_self_pow₀ (L_one n) (by decide))
  have hh : (2:ℝ)/L n^3+2/s n ≤ 1/3000 := by
    have h1 := div_le_div_of_nonneg_left zero_le_two (by norm_num : (0:ℝ)<100000) ht
    have h2 := div_le_div_of_nonneg_left zero_le_two (by norm_num : (0:ℝ)<100000) h.more
    linarith only [h1,h2]
  calc
    _ = (n:ℝ)*(2/L n^3+2/s n) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans_eq (by ring)

theorem signed_mass (h : Size n) (hd : Denom n) (ht : thetaGood n) (hb : Bands n) :
    S n * l n ≤ 1/5 * ((n:ℝ)/3) := by
  linarith only [h.nr,log_adjust h hd,price_sum h,first_lower h ht,second_num h ht hb,
    third_num h ht hb,fourth_num h ht hb,round_cost h]

end ShortSigned
end
