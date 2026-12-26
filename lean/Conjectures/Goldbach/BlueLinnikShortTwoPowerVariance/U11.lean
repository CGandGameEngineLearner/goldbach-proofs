import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U10
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger011 for the common LinnikFiveUnconditional environment.

/- RowTail -/
section
/- Adapted from the ShiftAverage and FiberTests proofs in Conjectures.Goldbach.
   BlueLinnikSubpowerTripleVariance. Only the indicated self-contained
   arguments are used. The full package also imports the binary arc proof. -/

namespace GBLin.RowFiber
open Finset
open scoped Classical

private theorem factor_formula {q : ℕ} (hs : Squarefree q) :
    (q:ℝ) / (q.totient:ℝ)^2 =
      ∏ p ∈ q.primeFactors, (p:ℝ) / ((p-1:ℕ):ℝ)^2 := by
  have hf : ∏ p ∈ q.primeFactors, (p-1) = q.totient := by
    conv_rhs => rw [Nat.totient_eq_div_primeFactors_mul]
    rw [Nat.prod_primeFactors_of_squarefree hs, Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),
      one_mul]
  rw [prod_div_distrib, prod_pow, ← Nat.cast_prod, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hs, hf]

theorem weight_le {q : ℕ} (hs : Squarefree q) :
    (q:ℝ) / (q.totient:ℝ)^2 ≤ ∏ p ∈ q.primeFactors, 4 / (p:ℝ) := by
  rw [factor_formula hs]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  have h : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have h' : (2:ℝ) ≤ p := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, div_le_div_iff₀
    (pow_pos (by linarith : (0:ℝ) < p-1) 2) (by positivity)]
  nlinarith [sq_nonneg ((p:ℝ)-2)]

noncomputable section

def oddMod (t : Finset ℕ) : ℕ := ∏ p ∈ t.erase 2, p
def ord (d : ℕ) (t : Finset ℕ) : ℕ := orderOf ((2 : ZMod (oddMod t))^d)

theorem oddMod_coprime {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    0 < oddMod t ∧ Nat.Coprime 2 (oddMod t) := by
  refine ⟨prod_pos (fun p hp => (ht p (mem_of_mem_erase hp)).pos), ?_⟩
  exact RowOrder.Alg.coprime_two_prod _ (fun p hp =>
    ⟨ht p (mem_of_mem_erase hp), (mem_erase.mp hp).1⟩)

theorem oddMod_dvd (t : Finset ℕ) : oddMod t ∣ ∏ p ∈ t, p :=
  prod_dvd_prod_of_subset (t.erase 2) t id (erase_subset 2 t)

end
end GBLin.RowFiber

/- RowTailOrder -/
section

/-! Weighted reciprocal-order estimates for the Ramanujan tail.
This is the dyadic argument from RowFiberOrder with weight 36/p.
The majorant increases to exp(216) * (4*(k+1))^144 / 2^k. -/

namespace GBLin.RowTail
open Finset Filter
open GBLin.RowFiber (oddMod ord oddMod_dvd oddMod_coprime)
noncomputable section

def wt (t : Finset ℕ) : ℝ := ∏ p ∈ t, 36 / (p:ℝ)

theorem wt_nonneg (t : Finset ℕ) : 0 ≤ wt t :=
  prod_nonneg fun _ _ => by positivity

theorem order_pos (d : ℕ) {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    0 < ord d t := RowOrder.Alg.orderOf_two_pow_pos_of_coprime
  (oddMod_coprime ht).1.ne' (oddMod_coprime ht).2 d

private theorem product_bound {d : ℕ} (hd : 0 < d) {t : Finset ℕ}
    (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p) ≤ 2 * 2^(d * ord d t) := by
  have he : oddMod t ∣ 2^(d * ord d t) - 1 := by
    apply RowOrder.Alg.dvd_two_pow_sub_one_of_eq_one
    rw [pow_mul]
    exact pow_orderOf_eq_one _
  have hpow : 0 < 2^(d * ord d t) - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by norm_num) (Nat.mul_pos hd (order_pos d ht)).ne')
  have hv := (Nat.le_of_dvd hpow he).trans (Nat.sub_le _ _)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hv)
  by_cases h2 : 2 ∈ t
  · exact le_of_eq (by rw [mul_comm]; exact (prod_erase_mul t id h2).symm)
  · simp only [oddMod, erase_eq_of_notMem h2, two_mul, le_add_iff_nonneg_right, Nat.zero_le]

private def ratio (k : ℕ) : ℝ := Real.exp 216 * (4 * (k+1:ℝ))^144 / 2^k

private theorem ratio_summable : Summable ratio := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 144
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left (Real.exp 216 * 4^144 * 2)
  refine ht.congr fun k => ?_
  rw [ratio, pow_succ, one_div_pow, mul_pow]
  push_cast
  generalize ((k:ℝ)+1)^144 = x
  ring

private theorem euler {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {k : ℕ}
    (hc : s.card ≤ 2^(4*(k+1))) :
    (∏ p ∈ s, (1 + 36 / (p:ℝ))) / (2:ℝ)^k ≤ ratio k := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hv := RowOrder.sum_inv_prime_le_of_card_le s _ hs hc (by omega)
  have he : (∑ p ∈ s, 36 / (p:ℝ)) ≤ 216 + (144:ℕ) * Real.log (4 * (k+1:ℝ)) := by
    have hv' := mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 36)
    rw [Finset.mul_sum] at hv'
    simp only [mul_one_div] at hv'
    push_cast at hv' ⊢
    linarith
  refine le_trans ?_ ((Real.exp_le_exp.mpr he).trans_eq ?_)
  · rw [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
      rw [add_comm]
      exact Real.add_one_le_exp _
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]

theorem endpoint {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → s.card ≤ m^4 →
      (∑ t ∈ s.powerset, wt t / (m:ℝ)) ≤ ε := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ratio_summable.tendsto_atTop_zero.eventually_le_const hε)
  filter_upwards [eventually_ge_atTop (2^K)] with m hm
  intro s hs hc
  have hl : K ≤ Nat.log 2 m := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hm
  have hm' : m ≠ 0 := (lt_of_lt_of_le (by positivity) hm).ne'
  have he : s.card ≤ 2^(4*(Nat.log 2 m + 1)) := by
    rw [mul_comm 4, pow_mul]
    exact hc.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le 4)
  unfold wt
  rw [← sum_div, ← prod_one_add]
  refine le_trans ?_ ((euler hs he).trans (hK _ hl))
  exact div_le_div_of_nonneg_left (prod_nonneg (fun _ _ => by positivity))
    (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hm')

private def single (d p : ℕ) : ℕ := if p = 2 then 1 else orderOf ((2 : ZMod p)^d)

private theorem single_dvd (d : ℕ) (t : Finset ℕ) (p : ℕ) (hp : p ∈ t) :
    single d p ∣ ord d t := by
  unfold single
  split
  · exact one_dvd _
  · rename_i h
    exact RowOrder.Alg.orderOf_two_pow_dvd_of_dvd
      (dvd_prod_of_mem id (mem_erase.mpr ⟨h, hp⟩)) d

private theorem card_small {d k : ℕ} (hd : 0 < d) (hk : d ≤ k)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (s.filter (fun p => single d p ≤ 2^(k+1))).card ≤ 2^(4*(k+1)) := by
  let S := s.filter (fun p => single d p ≤ 2^(k+1))
  have hc : (S.erase 2).card ≤ d * (2^(k+1))^2 := by
    refine RowOrder.card_le_of_dvd_two_pow d _ _ hd ?_
    intro p hp
    obtain ⟨hp2,hpS⟩ := mem_erase.mp hp
    obtain ⟨hp', hh⟩ := mem_filter.mp hpS
    have hpr := hs p hp'
    rw [single, ite_eq_right hp2] at hh
    exact ⟨hpr, _, RowOrder.Alg.orderOf_two_pow_pos_of_coprime hpr.ne_zero
      ((Nat.coprime_primes Nat.prime_two hpr).mpr hp2.symm) d, hh,
      RowOrder.dvd_two_pow_mul_orderOf_sub_one d hpr hp2⟩
  have hb : S.card ≤ (S.erase 2).card + 1 := by
    by_cases h2 : 2 ∈ S
    · exact (card_erase_add_one h2).symm.le
    · rw [erase_eq_of_notMem h2]
      omega
  calc
    _ ≤ d * (2^(k+1))^2 + 1 := hb.trans (Nat.add_le_add_right hc _)
    _ ≤ 2^(k+1) * (2^(k+1))^2 := by
      have hd' : d + 1 ≤ 2^(k+1) := (Nat.succ_le_succ hk).trans Nat.lt_two_pow_self.le
      have hx := Nat.mul_le_mul_right ((2^(k+1))^2) hd'
      rw [add_mul, one_mul] at hx
      exact le_trans (Nat.add_le_add_left (by exact Nat.one_le_pow _ _ (by positivity) : 1 ≤ (2^(k+1))^2) _) hx
    _ ≤ 2^(4*(k+1)) := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem order_tail {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∑ t ∈ s.powerset.filter (fun t => Y < ∏ p ∈ t, p),
        wt t / (ord d t:ℝ)) ≤ ε := by
  obtain ⟨J,hJd,hJ⟩ := ((eventually_ge_atTop d).and
    ((tendsto_sum_nat_add ratio).eventually_le_const hε)).exists
  refine ⟨2*2^(d*2^J), by exact Nat.mul_pos (by norm_num) (by positivity), fun s hs => ?_⟩
  let T (k : ℕ) := 2^(k + J)
  let K := ord d s
  have ht (t : Finset ℕ) (h : t ⊆ s) : ∀ p ∈ t, p.Prime := fun p hp => hs p (h hp)
  have hm : Monotone T := fun i j hij =>
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hij _)
  have hK (t : Finset ℕ) (h : t ⊆ s) : ord d t ≤ T K := by
    have hh : oddMod t ∣ oddMod s :=
      prod_dvd_prod_of_subset _ _ id (erase_subset_erase 2 h)
    have hl := Nat.le_of_dvd (order_pos d hs)
      (RowOrder.Alg.orderOf_two_pow_dvd_of_dvd hh d)
    exact hl.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right K J)))
  have hu := RowOrder.tail_bound s (fun p => 36 / (p:ℝ)) (single d) (ord d) T K
    (fun _ _ => by positivity) (fun t h => order_pos d (ht t h))
    (fun t _ p hp => single_dvd d t p hp) hm (by unfold T; positivity) hK
  refine le_trans ?_ (hu.trans (le_trans ?_ hJ))
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ =>
      div_nonneg (wt_nonneg t) (Nat.cast_nonneg _))
    intro t ht'
    obtain ⟨htp, htq⟩ := mem_filter.mp ht'
    refine mem_filter.mpr ⟨htp, ?_⟩
    change 2^(0+J) < ord d t
    rw [zero_add]
    by_contra! hg
    exact (not_lt_of_ge ((product_bound hd (ht t (mem_powerset.mp htp))).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d hg))))) htq
  · refine le_trans ?_ (((summable_nat_add_iff J).mpr ratio_summable).sum_le_tsum
      (range K) (fun k _ => by unfold ratio; positivity))
    refine sum_le_sum fun k _ => ?_
    unfold T
    rw [show k+1+J = k+J+1 by omega, Nat.cast_pow, Nat.cast_ofNat]
    exact euler (fun p hp => hs p (mem_filter.mp hp).1) (card_small hd (by omega) hs)

def rate (d : ℕ) (t : Finset ℕ) : ℝ := wt t / (ord d t:ℝ)

theorem rate_nn (d : ℕ) (t : Finset ℕ) : 0 ≤ rate d t :=
  div_nonneg (wt_nonneg t) (Nat.cast_nonneg _)

theorem rate_total {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∑ t ∈ s.powerset, rate d t) ≤ C := by
  obtain ⟨Y,_,hY⟩ := order_tail hd zero_lt_one
  refine ⟨1 + ∑ t ∈ (range (Y+1)).powerset, rate d t, add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => rate_nn _ _), ?_⟩
  intro s hs
  rw [← sum_filter_add_sum_filter_not s.powerset (fun t => Y < ∏ p ∈ t, p)]
  refine add_le_add (hY s hs) (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => rate_nn _ _))
  intro t ht
  obtain ⟨htp,htq⟩ := mem_filter.mp ht
  refine mem_powerset.mpr fun p hp => mem_range.mpr (Nat.lt_succ_of_le ?_)
  exact (Nat.le_of_dvd (prod_pos (fun u hu => (hs u (mem_powerset.mp htp hu)).pos))
    (dvd_prod_of_mem id hp)).trans (le_of_not_gt htq)

theorem wt_div_le_rate (d : ℕ) {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    wt t / ((∏ p ∈ t, p : ℕ):ℝ) ≤ rate d t := by
  have : NeZero (oddMod t) := ⟨(oddMod_coprime ht).1.ne'⟩
  have he : ord d t ≤ oddMod t := by
    unfold ord
    simpa only [ZMod.card] using (orderOf_le_card_univ (x := ((2:ZMod (oddMod t))^d)))
  exact div_le_div_of_nonneg_left (wt_nonneg t) (Nat.cast_pos.mpr (order_pos d ht))
    (Nat.cast_le.mpr (he.trans (Nat.le_of_dvd (prod_pos fun p hp => (ht p hp).pos)
      (oddMod_dvd _))))

end
end GBLin.RowTail

end

/- RowTailPoint -/
section

/-! Split a squarefree modulus at the primes dividing the nonzero shift.
On the complementary set, the extra inverse product can be replaced by
an inverse multiplicative order, giving the same majorant on both sides. -/

namespace GBLin.RowTail
open Finset ShiftDisp
open GBLin.RowFiber (oddMod ord oddMod_dvd oddMod_coprime)
open scoped Classical BigOperators
noncomputable section

def terms (s : Finset ℕ) (Y : ℕ) := s.powerset.filter (fun t => Y < ∏ p ∈ t, p)

def hit (t : Finset ℕ) (z : ℤ) : ℝ :=
  wt t * if oddMod t ∣ z.natAbs then 1 else 0

theorem hit_nn (t : Finset ℕ) (z : ℤ) : 0 ≤ hit t z :=
  mul_nonneg (wt_nonneg _) (by split <;> norm_num)

private def parts (n q : ℕ) := (q.primeFactors ∩ n.primeFactors, q.primeFactors \ n.primeFactors)

private theorem parts_prod (n : ℕ) {q : ℕ} (hs : Squarefree q) :
    (∏ p ∈ (parts n q).1, p) * (∏ p ∈ (parts n q).2, p) = q := by
  unfold parts
  exact (prod_inter_mul_prod_sdiff q.primeFactors n.primeFactors id).trans
    (Nat.prod_primeFactors_of_squarefree hs)

private theorem ram_le {n q : ℕ} (hn : n ≠ 0) (hs : Squarefree q) :
    |(ramSum q n : ℝ)| ≤ ((∏ p ∈ (parts n q).1, p : ℕ):ℝ) := by
  have hμ : |(ArithmeticFunction.moebius q : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
  have hu : (parts n q).1 = (Nat.gcd q n).primeFactors :=
    (Nat.primeFactors_gcd hs.ne_zero hn).symm
  rw [← one_mul |(ramSum q n : ℝ)|, ← hμ, ← abs_mul, shiftDispRam_moebius_mul_ramSum hs,
    shiftDispRam_sum_moebius_mul_self (Nat.gcd_ne_zero_left hs.ne_zero), hu,
    Finset.abs_prod, Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem ram_term (d : ℕ) {z : ℤ} (hz : z ≠ 0) {q : ℕ} (hs : Squarefree q) :
    (9:ℝ)^q.primeFactors.card / (q.totient:ℝ)^2 * |(ramSum q z.natAbs:ℝ)| ≤
      hit (parts z.natAbs q).1 z * rate d (parts z.natAbs q).2 := by
  let t := (parts z.natAbs q).1
  let u := (parts z.natAbs q).2
  have hu : ∀ p ∈ u, p.Prime := fun _ hp =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have he : oddMod t ∣ z.natAbs := (oddMod_dvd t).trans
    ((prod_dvd_prod_of_subset t z.natAbs.primeFactors id inter_subset_right).trans
      (Nat.prod_primeFactors_dvd _))
  have hp : ((∏ p ∈ t, p : ℕ):ℝ) * ((∏ p ∈ u, p : ℕ):ℝ) = q := by
    exact_mod_cast parts_prod z.natAbs hs
  have hwt : (9:ℝ)^q.primeFactors.card * ((q:ℝ) / (q.totient:ℝ)^2) ≤ wt t * wt u := by
    refine (mul_le_mul_of_nonneg_left (RowFiber.weight_le hs) (by positivity)).trans_eq ?_
    have hh : wt t * wt u = wt q.primeFactors :=
      prod_inter_mul_prod_sdiff q.primeFactors z.natAbs.primeFactors (fun p => 36 / (p:ℝ))
    rw [hh, wt, pow_card_mul_prod]
    exact prod_congr rfl fun p _ => by ring
  rw [hit, ite_eq_left he, mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wt_div_le_rate d hu) (wt_nonneg t))
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr (prod_pos fun p hp => (hu p hp).pos))]
  refine le_trans ?_ hwt
  have hr := mul_le_mul_of_nonneg_right (ram_le (mt Int.natAbs_eq_zero.mp hz) hs)
    (show (0:ℝ) ≤ ((∏ p ∈ u, p : ℕ):ℝ) by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hr.trans_eq hp) (by positivity)).trans_eq ?_
  ring

def tail (R Y : ℕ) (z : ℤ) : ℝ :=
  if z = 0 then 0 else
    ∑ q ∈ (Icc 1 R).filter (fun q => Squarefree q ∧ Y < q),
      (9:ℝ)^q.primeFactors.card / (q.totient:ℝ)^2 * |(ramSum q z.natAbs:ℝ)|

theorem point {s : Finset ℕ} {z : ℤ} (hs : z.natAbs.primeFactors ⊆ s) (d R Y : ℕ) :
    tail R (Y^2) z ≤
    (∑ t ∈ terms s Y, hit t z) * (∑ u ∈ (Nat.primesLE R).powerset, rate d u) +
    (∑ t ∈ s.powerset, hit t z) * (∑ u ∈ terms (Nat.primesLE R) Y, rate d u) := by
  unfold tail
  split
  · exact add_nonneg (mul_nonneg (sum_nonneg fun _ _ => hit_nn _ _)
      (sum_nonneg fun _ _ => rate_nn _ _))
      (mul_nonneg (sum_nonneg fun _ _ => hit_nn _ _) (sum_nonneg fun _ _ => rate_nn _ _))
  rename_i hz
  let S := (Icc 1 R).filter (fun q => Squarefree q ∧ Y^2 < q)
  let A := terms s Y ×ˢ (Nat.primesLE R).powerset
  let B := s.powerset ×ˢ terms (Nat.primesLE R) Y
  let F := fun v : Finset ℕ × Finset ℕ => hit v.1 z * rate d v.2
  have hn (v : Finset ℕ × Finset ℕ) : 0 ≤ F v := mul_nonneg (hit_nn _ _) (rate_nn _ _)
  have hi : Set.InjOn (parts z.natAbs) S := by
    intro q hq r hr he
    have e := parts_prod z.natAbs (mem_filter.mp hq).2.1
    rw [he] at e
    exact e.symm.trans (parts_prod z.natAbs (mem_filter.mp hr).2.1)
  have sub : S.image (parts z.natAbs) ⊆ A ∪ B := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨hqr,hsq,hy⟩ := mem_filter.mp hq
    have ht : (parts z.natAbs q).1 ∈ s.powerset :=
      mem_powerset.mpr (Subset.trans inter_subset_right hs)
    have hu : (parts z.natAbs q).2 ∈ (Nat.primesLE R).powerset := by
      refine mem_powerset.mpr fun p hp => ?_
      have hp' := (mem_sdiff.mp hp).1
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Icc.mp hqr).1
        (Nat.dvd_of_mem_primeFactors hp')).trans (mem_Icc.mp hqr).2,
        Nat.prime_of_mem_primeFactors hp'⟩
    by_cases he : Y < ∏ p ∈ (parts z.natAbs q).1, p
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨ht,he⟩, hu⟩)
    refine mem_union_right _ (mem_product.mpr ⟨ht, mem_filter.mpr ⟨hu, ?_⟩⟩)
    by_contra! h
    apply hy.not_ge
    rw [← parts_prod z.natAbs hsq, sq]
    exact Nat.mul_le_mul (le_of_not_gt he) h
  have hu : (∑ v ∈ A ∪ B, F v) ≤ (∑ v ∈ A, F v) + ∑ v ∈ B, F v := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hn _)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hn _)).trans
    (hu.trans_eq ?_))
  · rw [sum_image hi]
    exact sum_le_sum fun _ hq => ram_term d hz (mem_filter.mp hq).2.1
  · simp only [A, B, F, sum_product, sum_mul_sum]

end
end GBLin.RowTail

end

end

/- RowKernel -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open GBLin.RowTail GBLin.RowFiber
variable {m d : ℕ} {c : ℤ}

/- This generalizes ShiftRamTail.finite in BlueLinnikSubpowerTripleVariance.ShiftAverage
   to any constant nonzero signed integer multiplier and any bounded offset.
   The height condition applies only to the shifted arguments. -/
private theorem hit_avg (hm : 0 < m) (d : ℕ) (hc : c ≠ 0) (b : ℤ)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {T : Finset (Finset ℕ)} (ht : T ⊆ s.powerset) :
    (𝔼 i : Fin m, ∑ t ∈ T, hit t (c*((2:ℤ)^d)^i.val+b)) ≤
      (c.natAbs:ℝ)*((∑ t ∈ T, rate d t) + ∑ t ∈ s.powerset, wt t / (m:ℝ)) := by
  rw [expect_sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ht
      (fun t _ _ => div_nonneg (wt_nonneg t) (Nat.cast_nonneg _)))) (Nat.cast_nonneg _))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun t h => ?_
  obtain ⟨hq,hu⟩ := oddMod_coprime (t := t) (fun p hp => hs p (mem_powerset.mp (ht h) hp))
  unfold hit
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (freq hm hq hu d hc b) (wt_nonneg t)).trans_eq ?_
  rw [mul_left_comm, mul_add, mul_one_div, mul_one_div]
  rfl

theorem high (hd : 0 < d) (hc : c ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ m : ℕ in atTop, ∀ b : ℤ,
      (∀ i : Fin m, (c*((2:ℤ)^d)^i.val+b).natAbs ≤ 2^(m^2)) →
      ∀ R : ℕ, (𝔼 i : Fin m, tail R Y (c*((2:ℤ)^d)^i.val+b)) ≤ ε := by
  obtain ⟨C,hC,hC'⟩ := rate_total hd
  have hc' : 0 < (c.natAbs:ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hc)
  let δ := ε / (4*C*c.natAbs)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hY'⟩ := order_tail hd hδ
  refine ⟨Y^2, Nat.one_le_pow _ _ hY, ?_⟩
  filter_upwards [eventually_ge_atTop 1, endpoint (lt_min hδ hC)] with m hm hm'
  intro b hb R
  obtain ⟨s,hs,hcard,hs'⟩ := pool (Z:=fun i : Fin m => c*((2:ℤ)^d)^i.val+b) hb hm
  have hR (p : ℕ) (hp : p ∈ Nat.primesLE R) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have he := le_min_iff.mp (hm' s hs hcard)
  have hf := (hit_avg hm d hc b hs (show terms s Y ⊆ s.powerset from filter_subset _ _)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hY' s hs) he.1) hc'.le)
  have hg := (hit_avg hm d hc b hs (Subset.refl s.powerset)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hC' s hs) he.2) hc'.le)
  refine le_trans (expect_le_expect fun j _ => point (hs' j) d R Y) ?_
  rw [expect_add_distrib, ← expect_mul, ← expect_mul]
  refine (add_le_add (mul_le_mul hf (hC' _ hR) (sum_nonneg fun _ _ => rate_nn _ _)
    (by positivity)) (mul_le_mul hg (hY' _ hR) (sum_nonneg fun _ _ => rate_nn _ _)
    (by positivity))).trans_eq ?_
  unfold δ
  field_simp
  ring


end
end Linnik2.Skew.Band.Mean

end

/- RowDiffuse -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open GBLin.RowTail
variable {m d : ℕ} {c : ℤ}

theorem diffuse (hd : 0 < d) (hc : c ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ X : ℕ in atTop, ∀ [NeZero (span d X)], ∀ R : ℕ,
      (𝔼 v : Word (span d X) 20, 𝔼 u : Word (span d X) 20,
        tail R Y (march d c 0 v - march d c 0 u)) ≤ ε := by
  obtain ⟨Y,hY,hy⟩ := high hd hc he
  refine ⟨Y,hY,?_⟩
  filter_upwards [(span_grows hd).eventually hy,
    (span_grows hd).eventually_ge_atTop (d+1+2*c.natAbs*20)] with X h hm
  intro _ R
  rw [expect_comm]
  refine expect_le univ_nonempty fun u _ => ?_
  rw [mean_lead (k:=19)]
  refine expect_le univ_nonempty fun v _ => ?_
  simp only [step_lead]
  refine h _ ?_ R
  intro i
  rw [← step_lead]
  exact little_shift (k:=20) hm _ _


end
end Linnik2.Skew.Band.Mean

end

/- RowCrt -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight GBLin.RowTail GBLin.ShiftSel.Row
variable {C : ℝ} {W : ℤ → ℝ} {T Y : ℕ}

theorem Residual.crt_le (h : Residual X Y C F) (ht : 1 ≤ T) (hm : ∀ q ∈ Icc 1 X, q ∣ T)
    (a b : ℤ) :
    (if a = b then 0 else crt T F F a b) ≤ C^2 * tail X Y (a-b) := by
  by_cases hne : a = b
  · simp [hne,tail]
  obtain ⟨s,w,hs,hw,hf⟩ := h
  have hh : ∀ q ∈ s, q ∣ T := fun _ hq => hm _ (mem_filter.mp (hs hq)).1
  have he : crt T F F a b = corr T F a b := by rw [crt,corr,one_div,div_eq_mul_inv,mul_comm]
  rw [ite_eq_right hne,he,diagonalize ht hh w hf,tail,ite_eq_right (sub_ne_zero.mpr hne),mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun q hq => ?_
  have e : w q ^ 2 ≤ (C * 3 ^ q.primeFactors.card / (q.totient:ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw q hq) 2
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg (w q))).trans
    ((mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans_eq ?_)
  rw [div_pow,mul_pow,←pow_mul, mul_comm q.primeFactors.card, pow_mul]
  norm_num
  ring

theorem period_exists (X : ℕ) : ∃ T : ℕ, 1 ≤ T ∧ (∀ q ∈ Icc 1 X, q ∣ T) :=
  ⟨X.factorial,Nat.factorial_pos _,fun _ hq =>
    Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2⟩


end
end Linnik2.Skew.Band.Mean

end

/- RowAvg -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {c : ℤ}

open GBLin.RowTail
variable {ι : Type} [Fintype ι]

def wash (a : ι → ℤ) (F : ℤ → ℝ) (n : ℤ) := 𝔼 i, F (n+a i)

def ms (X : ℕ) (F : ℤ → ℝ) := 1/(X:ℝ) * ∑ n ∈ Icc (1:ℤ) X, F n ^ 2

def atom (a : ι → ℤ) := 𝔼 i, 𝔼 j, if a i = a j then (1:ℝ) else 0

def leakage (X Y : ℕ) (a : ι → ℤ) := 𝔼 i, 𝔼 j, tail X Y (a i - a j)

theorem mean_estimate [Nonempty ι] (hx : 1 ≤ X) (ht : 1 ≤ T) (hm : ∀ q ∈ Icc 1 X, q ∣ T)
    (hw : Window w L) (he : 0 < E) (a : ι → ℤ)
    (ha : ∀ i, ((a i).natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)/2)
    (hp : Function.Periodic F (T:ℤ)) (hp' : Function.Periodic W (T:ℤ))
    (hr : Ready w X T F W (E*(X:ℝ)^(0.999999:ℝ)))
    (hb : realBulk X (trim F) + realBulk X W ≤ B * X * log X^18)
    (hg : Residual X Y C (F-W)) :
    ms X (wash a (trim F-W)) ≤
      RowWeight.mass w * (C^2 * leakage X Y a) + glitch E L B X + (2*B)*log X^18 * atom a := by
  have ha' : 2*((X:ℝ)^(0.0627:ℝ)/2) ≤ (X:ℝ)^(0.0627:ℝ) := by linarith
  have hh := average_le_cut hw hx ht a (trim F-W) (F-W) (fun i j =>
    hr.pairs hw hx ht (by positivity) (by positivity) ha' hp hp' hb _ _ (ha i) (ha j))
  refine hh.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (mass_nonneg hw))
    le_rfl) (le_of_eq ?_))
  · simp only [leakage,mul_expect]
    exact expect_le_expect fun i _ => expect_le_expect fun j _ => hg.crt_le ht hm (a i) (a j)
  · unfold atom
    congr 1
    have : 0 < (X:ℝ) := by positivity
    field_simp


end
end Linnik2.Skew.Band.Mean

end

/- RimRepeated -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {d k m : ℕ} {c : ℤ}

private lemma in_all {I : Type*} [Fintype I] [DecidableEq I] (z f : I → Fin m) {y : ℕ}
    (he : (∑ i, Wheel.Mixed.fee d 1 (f i)) = y) :
    f ∈ Wheel.Mixed.pack d (fun _ => 1) univ z y :=
  mem_filter.mpr ⟨mem_univ _,fun i hi => False.elim (hi (mem_univ i)),he⟩

lemma powers_hits (hd : 0 < d) (hc : c ≠ 0) (v : Word m k) :
    (univ.filter (fun u : Word m k => march d c 0 v = march d c 0 u)).card ≤ k.factorial^2 := by
  have h := Wheel.Mixed.count hd (fun _ : Fin k => zero_lt_one) univ v (bits (2^d) v)
  rw [card_univ,Fintype.card_fin] at h
  refine (card_le_card ?_).trans h
  intro u hu
  have he : bits (2^d) v = bits (2^d) u :=
    Int.ofNat_inj.mp (mul_left_cancel₀ hc (add_left_cancel (mem_filter.mp hu).2))
  refine in_all v u ?_
  rw [he];simp only [bits,Wheel.Mixed.fee,one_mul,pow_mul]

lemma hit_bound [NeZero m] (hd : 0 < d) (hc : c ≠ 0) :
    (𝔼 v : Word m k, 𝔼 u : Word m k,
      if march d c 0 v = march d c 0 u then (1:ℝ) else 0) ≤ (k.factorial:ℝ)^2 / (m:ℝ)^k := by
  refine expect_le univ_nonempty fun v _ => ?_
  rw [Fintype.expect_eq_sum_div_card,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast powers_hits hd hc v) (by positivity)

theorem repeated (hd : 0 < d) (hc : c ≠ 0) {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (span d X)],
      C * log X ^ 18 * (𝔼 v : Word (span d X) 20, 𝔼 u : Word (span d X) 20,
        if march d c 0 v = march d c 0 u then (1:ℝ) else 0) ≤ ε := by
  let D := ((20:ℕ).factorial:ℝ)^2
  have hp : 0 < C*D := by unfold D;positivity
  filter_upwards [atom_decay hd hp he] with X h
  intro _
  have h₀ := log_natCast_nonneg X
  refine (mul_le_mul_of_nonneg_left (hit_bound (m:=span d X) hd hc) (by positivity)).trans ?_
  calc
    _ = C * D * log X ^ 18 * (1 / (span d X:ℝ)^20) := by unfold D; ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 20)) (by positivity))
      (by have : 0 < D := by unfold D;positivity
          positivity)) h


end
end Linnik2.Skew.Band.Mean

end

/- RowWash -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {c : ℤ}

abbrev Walker (d X : ℕ) := Word (span d X) 20
def jump (d : ℕ) (c : ℤ) (X : ℕ) : Walker d X → ℤ := march d c 0

theorem wash_row (hu : Shape u) (hd : 0 < d) (hc : c ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, IsRow u X F →
        ∃ W : ℤ → ℝ, ShortPoly R D W ∧ ms X (wash (jump d c X) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := spectrum
  have hm := mass_nonneg hw
  let δ := (ε/3)/(RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := diffuse hd hc hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := diagonal R D
  obtain ⟨E,hE,h⟩ := ready hu w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1,repeated hd hc (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  have hp := hf.paired H hu
  obtain ⟨W,hw',hg⟩ := (hc' H hp).project hC (Nat.le_succ Y)
  refine ⟨W,hw',?_⟩
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (mean_estimate H.pos ht ht' hw hE (jump d c X) h₄ e e' r (h₂ hp hw') hg).trans ?_
  have hl : leakage X Y (jump d c X) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * atom (jump d c X) ≤ ε/3 := h₆
  have hh : RowWeight.mass w * (C^2 * leakage X Y (jump d c X)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith only [ha,hh,h₇]


end
end Linnik2.Skew.Band.Mean

end

/- RimCycles -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}

def rep (x : ZMod X) : ℤ := (x.val:ℤ)+1

lemma in_rep [NeZero X] (x : ZMod X) : rep x ∈ Icc (1:ℤ) X := by
  unfold rep
  have := ZMod.val_lt x
  rw [mem_Icc]
  omega

lemma rep_cast [NeZero X] (x : ZMod X) : ((rep x:ℤ):ZMod X) = x+1 := by
  simp [rep]

lemma rep_sum [NeZero X] (F : ℤ → ℝ) :
    (∑ x : ZMod X, F (rep x)) = ∑ n ∈ Icc (1:ℤ) X, F n := by
  refine sum_bij (fun x _ => rep x) (fun x _ => in_rep x) ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ h
    exact ZMod.val_injective X (Int.ofNat_inj.mp (add_right_cancel h))
  intro z hz
  obtain ⟨hl,hu⟩ := mem_Icc.mp hz
  refine ⟨(↑(z-1).toNat : ZMod X),mem_univ _,?_⟩
  rw [rep,ZMod.val_natCast_of_lt (by omega : (z-1).toNat < X)]
  omega

lemma rep_ms [NeZero X] (F : ℤ → ℝ) :
    (𝔼 x : ZMod X, F (rep x)^2) = ms X F := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,rep_sum (fun i => F i^2),ms]
  simp [div_eq_mul_inv,mul_comm]

def jumpMean (a : ι → ℤ) (g : ZMod X → ℝ) (x : ZMod X) := 𝔼 i, g (x-a i)
def rewind (a : ι → ℤ) (F : ℤ → ℝ) (x : ZMod X) :=
  𝔼 i, F (((rep x+a i:ℤ):ZMod X).val)

theorem pull_jump [NeZero X] (a : ι → ℤ) (F : ℤ → ℝ) (g : ZMod X → ℝ) :
    (𝔼 x : ZMod X, F x.val * jumpMean a g x) =
      𝔼 x : ZMod X, rewind a F x * g (x+1) := by
  simp only [jumpMean,rewind,mul_expect,expect_mul]
  rw [expect_comm,expect_comm (f:=fun (x : ZMod X) (i : ι) =>
    F (((rep x+a i:ℤ):ZMod X).val) * g (x+1))]
  refine expect_congr rfl fun i _ => ?_
  symm
  exact Fintype.expect_equiv (Equiv.addRight (1+(a i:ZMod X))) _ _ fun x => by
    simp [rep_cast]


end
end Linnik2.Skew.Band.Mean

end

/- RimBoundary -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}

def edge (X r : ℕ) := Icc (1:ℤ) r ∪ Icc ((X:ℤ)-r) X

lemma edge_card (X r : ℕ) : (edge X r).card ≤ 2*r+1 := by
  refine (card_union_le _ _).trans ?_
  rw [Int.card_Icc,Int.card_Icc]
  omega

lemma edge_avg [NeZero X] (r : ℕ) (hC : 0 ≤ C) :
    (𝔼 x : ZMod X, if rep x ∈ edge X r then C else 0) ≤ ((2*(r:ℝ)+1)*C)/X := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,
    rep_sum (fun z => if z ∈ edge X r then C else 0),←sum_filter,sum_const,nsmul_eq_mul]
  have h := card_le_card (show (Icc (1:ℤ) X).filter (· ∈ edge X r) ⊆ edge X r from
    fun _ e => (mem_filter.mp e).2)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast h.trans (edge_card X r)) hC) (by positivity)

lemma cast_interior {z : ℤ} (hl : 0 < z) (hu : z < X) :
    F (↑((z:ZMod X).val)) = trim F z := by
  have h : (z : ZMod X) = (z.toNat : ZMod X) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hl.le]
  rw [h,ZMod.val_natCast_of_lt (by omega : z.toNat < X),Int.toNat_of_nonneg hl.le,trim,
    ite_eq_right hl.ne']

lemma near [NeZero X] [Nonempty ι] (hf : ∀ z, |F z| ≤ C)
    (ha : ∀ i, (a i).natAbs ≤ r) (x : ZMod X) :
    |rewind a F x - wash a (trim F) (rep x)| ≤
      if rep x ∈ edge X r then 2*C else 0 := by
  rw [rewind,wash,←expect_sub_distrib]
  apply (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro i _
  split
  · refine (abs_sub _ _).trans ?_
    linarith only [hf (((rep x+a i:ℤ):ZMod X).val),
      (trim_abs F (rep x+a i)).trans (hf _)]
  · next hn =>
    have hi := mem_Icc.mp (in_rep x)
    simp only [edge,mem_union,mem_Icc] at hn
    have := ha i
    have hl : 0 < rep x + a i := by omega
    have hu : rep x + a i < X := by omega
    rw [cast_interior (F:=F) hl hu,sub_self,abs_zero]


end
end Linnik2.Skew.Band.Mean

end

/- RimZero -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}

variable [NeZero X]

def avgClass (T : ℕ) (g : ZMod X → ℝ) (x : ZMod X) :=
  𝔼 y : ZMod X, g (x+(T:ZMod X)*y)
def Centered (T : ℕ) (g : ZMod X → ℝ) := ∀ x, avgClass T g x = 0

lemma periodic_rep (ht : T ∣ X) (hw : Function.Periodic W (T:ℤ)) (x y : ZMod X) :
    W (rep (x+(T:ZMod X)*y)) = W (rep x) := by
  have he : ((rep (x+(T:ZMod X)*y) - rep x : ℤ):ZMod T) = 0 := by
    have hx : ((rep (x+(T:ZMod X)*y) - rep x : ℤ):ZMod X) = (T:ZMod X)*y := by
      rw [Int.cast_sub,rep_cast,rep_cast];abel
    have h := congrArg (ZMod.castHom ht (ZMod T)) hx
    simp only [map_intCast,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at h
    exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨z,hz⟩ := he
  have h : rep (x+(T:ZMod X)*y) = rep x + z*T := by
    rw [mul_comm z];exact (sub_eq_iff_eq_add'.mp hz)
  rw [h]
  exact hw.int_mul z _

lemma Centered.orth (hc : Centered T g) (ht : T ∣ X) (hw : Function.Periodic W (T:ℤ)) :
    (𝔼 x : ZMod X, W (rep x) * g (x+1)) = 0 := by
  have h (y : ZMod X) : (𝔼 x : ZMod X, W (rep x) * g (x+1+(T:ZMod X)*y)) =
      (𝔼 x : ZMod X, W (rep x) * g (x+1)) :=
    Fintype.expect_equiv (Equiv.addRight ((T:ZMod X)*y)) _ _ fun x => by
      change _ = W (rep (x+(T:ZMod X)*y)) * g (x+(T:ZMod X)*y+1)
      rw [periodic_rep ht hw,add_right_comm x ((T:ZMod X)*y)]
  have hh := congrArg (fun f : ZMod X → ℝ => 𝔼 x, f x) (funext h)
  rw [expect_const univ_nonempty,expect_comm] at hh
  rw [←hh]
  apply expect_eq_zero
  intro x _
  rw [←mul_expect,show (𝔼 y : ZMod X, g (x+1+(T:ZMod X)*y)) = 0 from hc _,mul_zero]


end
end Linnik2.Skew.Band.Mean

end

/- RimCross -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}

variable [NeZero X]

lemma ms_abs (h : ms X F ≤ ε^2) (he : 0 ≤ ε) :
    (𝔼 x : ZMod X, |F (rep x)|) ≤ ε := by
  apply le_of_sq_le_sq _ he
  have hh := expect_mul_sq_le_sq_mul_sq univ (fun x : ZMod X => |F (rep x)|) (fun _ => (1:ℝ))
  simpa only [mul_one,one_pow,sq_abs,expect_const univ_nonempty,rep_ms] using hh.trans
    (by simp only [one_pow,sq_abs,expect_const univ_nonempty,mul_one,rep_ms];exact h :
      _ ≤ ε^2)

lemma period_wash (a : ι → ℤ) (hw : Function.Periodic W (T:ℤ)) :
    Function.Periodic (wash a W) (T:ℤ) := by
  intro n
  apply expect_congr rfl
  intro i _
  rw [add_right_comm,hw _]

lemma undo_wash (a : ι → ℤ) (F W : ℤ → ℝ) (x : ℤ) :
    wash a F x - wash a W x = wash a (F-W) x := by
  simp only [wash,Pi.sub_apply,expect_sub_distrib]

lemma rim_abs [Nonempty ι] (hC : 0 ≤ C) (hf : ∀ z, |F z| ≤ C)
    (ha : ∀ i, (a i).natAbs ≤ r) (h : ms X (wash a (trim F-W)) ≤ ε^2) (he : 0 ≤ ε) :
    (𝔼 x : ZMod X, |rewind a F x - wash a W (rep x)|) ≤
      ((2*(r:ℝ)+1)*(2*C))/X + ε := by
  refine le_trans ?_ (add_le_add (edge_avg r (show 0 ≤ 2*C by positivity))
    (ms_abs h he))
  rw [←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [←undo_wash]
  exact (abs_sub_le _ (wash a (trim F) (rep x)) _).trans
    (add_le_add (near hf ha x) le_rfl)

theorem control [Nonempty ι] (hC : 0 ≤ C) (hf : ∀ z, |F z| ≤ C)
    (ha : ∀ i, (a i).natAbs ≤ r) (h : ms X (wash a (trim F-W)) ≤ ε^2) (he : 0 ≤ ε)
    (hc : Centered T g) (ht : T ∣ X) (hw : Function.Periodic W (T:ℤ))
    (hR : 0 ≤ R) (hg : ∀ x, |g x| ≤ R) :
    |𝔼 x : ZMod X, F x.val * jumpMean a g x| ≤
      (((2*(r:ℝ)+1)*(2*C))/X + ε) * R := by
  rw [pull_jump,←sub_zero (𝔼 x : ZMod X, rewind a F x * g (x+1)),←hc.orth ht (period_wash a hw),
    ←expect_sub_distrib]
  refine (abs_expect_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (rim_abs hC hf ha h he) hR))
  rw [expect_mul]
  exact expect_le_expect fun x _ => by
    rw [←sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)


end
end Linnik2.Skew.Band.Mean

end

/- RimSmall -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}

def radius (X : ℕ) := ⌊(X:ℝ)^(0.0627:ℝ)/2⌋₊
def capX (C : ℝ) (X : ℕ) := length X * (C*(X:ℝ)^(0.000001:ℝ))

lemma capX_nonneg (X : ℕ) (hC : 0 ≤ C) : 0 ≤ capX C X := by
  unfold capX
  positivity

lemma rim_small (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((2*(radius X:ℝ)+1)*(2*capX C X))/X ≤ ε := by
  have hl := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.337399)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,hl.eventually_ge_atTop (4*C/ε)] with X H h
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr H.pos
  have hu : 1 ≤ (X:ℝ)^(0.0627:ℝ) := one_le_rpow (by exact_mod_cast H.pos) (by norm_num)
  have hr : 2*(radius X:ℝ)+1 ≤ 2*(X:ℝ)^(0.0627:ℝ) := by
    have ha : (radius X:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)/2 := Nat.floor_le (by positivity)
    linarith only [hu,ha]
  have hd : 4*C ≤ (X:ℝ)^(0.337399:ℝ)*ε := (div_le_iff₀ he).mp h
  rw [div_le_iff₀ hp,capX]
  calc
    _ ≤ (2*(X:ℝ)^(0.0627:ℝ))*(2*((X:ℝ)^(0.5999:ℝ)*(C*(X:ℝ)^(0.000001:ℝ)))) := by
      have hh := H.level
      gcongr
    _ = 4*C*((X:ℝ)^(0.662601:ℝ)) := by
      rw [show (0.662601:ℝ) = 0.0627+(0.5999+0.000001) by norm_num,rpow_add hp,rpow_add hp]
      ring
    _ ≤ (X:ℝ)^(0.337399:ℝ)*ε*(X:ℝ)^(0.662601:ℝ) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by
      rw [mul_comm _ ε,mul_assoc,←rpow_add hp,show (0.337399:ℝ)+0.662601 = 1 by norm_num,rpow_one]


end
end Linnik2.Skew.Band.Mean

end

/- RimTest -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}
variable {d K : ℕ} {c : ℤ}

def covers (K T : ℕ) : Prop := ∀ q ∈ Icc 1 K, q ∣ T

theorem row_test (hu : Shape u) (hd : 0 < d)
    (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ} {F : ℤ → ℝ}
      {g : ZMod X → ℝ} {R : ℝ}, IsRow u X F → T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, F x.val * jumpMean (jump d c X) g x| ≤ ε*R := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨K,D,_,_,h⟩ := wash_row hu hd hc (pow_pos hh 2)
  obtain ⟨C,hC,hc'⟩ := coefficients
  have hp := zero_lt_one.trans_le hC
  refine ⟨K,?_⟩
  filter_upwards [large,h,hc',rim_small hp hh,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1] with X H ha h' he' hs hg
  intro _ T F g R hF ht hT h₁ hR h₂
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := ha hF
  have hf : ∀ z, |F z| ≤ capX C X := (h' F (hF.paired H hu)).eval (by positivity)
  have hj (i : Walker d X) : (jump d c X i).natAbs ≤ radius X := Nat.le_floor (hs i)
  refine (control (capX_nonneg X hp.le) hf hj hw' hh.le h₁ ht (Short_period hw hT) hR h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) hR


end
end Linnik2.Skew.Band.Mean

end

/- GramPair -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

lemma cycle_uv (A B : Finset ℕ) :
    Ram.Cycle (Ram.mass (A∪B)) (fun x => Ram.chi A x * Ram.chi B x) :=
  ((Ram.chi_cycle A).extend (Ram.mass_dvd subset_union_left)).mul
    ((Ram.chi_cycle B).extend (Ram.mass_dvd subset_union_right))

lemma cross_uv (ha : Ram.Good A) (hb : Ram.Good B) :
    Ram.avg (Ram.mass (A∪B)) (fun x => Ram.chi A x * Ram.chi B x) =
      if A = B then Ram.wt 0 A else 0 := by
  have : NeZero (Ram.mass A*Ram.mass B) := ⟨(Nat.mul_pos ha.pos hb.pos).ne'⟩
  have h : Ram.mass (A∪B) ∣ Ram.mass A * Ram.mass B := by
    rw [Ram.mass,Ram.mass,Ram.mass,←prod_union_inter]
    exact dvd_mul_right _ _
  rw [←Ram.avg_dvd (cross_good ha hb).pos (cycle_uv A B) h,←Ram.cross ha hb 0]
  have he (i : ℤ) : Ram.chi B ((0:ℕ)-i) = Ram.chi B i := by
    simp only [Nat.cast_zero,zero_sub,Ram.chi]
    exact prod_congr rfl (fun _ e => Ram.c_sign (hb _ e) _)
  simp only [he]

theorem interval_uv (ha : Ram.Good A) (hb : Ram.Good B) (X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, Ram.chi A (w+i) * Ram.chi B (w+i)) -
      X * (if A = B then Ram.wt 0 A else 0)| ≤ 2 * 2^A.card * (2:ℝ)^B.card := by
  have hp := (cross_good ha hb).pos
  have : NeZero (Ram.mass (A∪B)) := ⟨hp.ne'⟩
  have h := Ram.interval_error (cycle_uv A B) X w
  rw [cross_uv ha hb] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Ram.avg_mono _
    (fun x => cross_cap (B:=B) ha x)) (by positivity)).trans ?_)
  rw [Ram.chi_abs (cross_good ha hb),mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne'),
    mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_union_le _ _))
    (by norm_num)


end
end Linnik2.Skew.Band.Mean

end

/- GramInterval -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

lemma ram_zero (hq : Squarefree q) : Ram.wt 0 q.primeFactors = mu q := by
  rw [Ram.wt,mu,ite_eq_left hq,shiftDispRam_totient_of_squarefree hq,←inv_eq_one_div,←prod_inv_distrib]
  simp only [Ram.factor,dvd_zero,↓reduceIte,one_div]

lemma factors_eq (hq : Squarefree q) (hr : Squarefree r) :
    q.primeFactors = r.primeFactors ↔ q = r := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  rw [←Nat.prod_primeFactors_of_squarefree hq,h,Nat.prod_primeFactors_of_squarefree hr]

lemma raw_gram (q r X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, wave q (w+i) * wave r (w+i)) -
      X * (if q=r then mu q else 0)| ≤ 2 * tau q * tau r := by
  have h := tau_nonneg q
  have h' := tau_nonneg r
  by_cases hq : Squarefree q
  · by_cases hr : Squarefree r
    · have e := interval_uv (good_pf q) (good_pf r) X w
      rw [ram_zero hq] at e
      simp only [factors_eq hq hr] at e
      simp only [clean_chi hq,clean_chi hr]
      exact e.trans (mul_le_mul (mul_le_mul_of_nonneg_left (tau_pf hq) zero_le_two)
        (tau_pf hr) (by positivity) (by positivity))
    have ne : q ≠ r := by rintro rfl; exact hr hq
    simp only [wave_non hr,ne,Pi.zero_apply,mul_zero,sum_const_zero,↓reduceIte,sub_zero,abs_zero]
    positivity
  simp only [wave_non hq,Pi.zero_apply,zero_mul,sum_const_zero,mu,ite_eq_right hq,ite_self,
    mul_zero,sub_zero,abs_zero]
  positivity

lemma term_gram (f : ℕ → ℝ) (q r X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, f q * wave q (w+i) * (f r * wave r (w+i))) -
      (if q=r then X * (mu q * f q ^ 2) else 0)| ≤
      2 * (|f q| * tau q) * (|f r| * tau r) := by
  simp_rw [mul_mul_mul_comm (f q) _ (f r),←mul_sum]
  have e : (if q=r then X * (mu q * f q ^ 2) else 0) =
      f q * f r * (X * (if q=r then mu q else 0)) := by
    split
    · rename_i hh; rw [hh];ring
    · ring
  rw [e,←mul_sub,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (raw_gram q r X w) (by positivity)).trans_eq (by ring)


end
end Linnik2.Skew.Band.Mean

end

/- GramPulse -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

def worth (A : Finset ℕ) (f : ℕ → ℝ) := ∑ q ∈ A, mu q * f q
def gram (A : Finset ℕ) (f : ℕ → ℝ) := ∑ q ∈ A, mu q * f q^2

lemma pulse_gram (A : Finset ℕ) (f : ℕ → ℝ) (X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, pulse A f (w+i)^2) - X * gram A f| ≤
      2 * (∑ q ∈ A, |f q| * tau q)^2 := by
  have e (q) (hq : q ∈ A) :
      X * (mu q * f q ^ 2) = ∑ r ∈ A, if q=r then X * (mu q * f q ^ 2) else 0 := by
    simp [hq]
  rw [gram,mul_sum,sum_congr rfl e]
  simp only [pulse,sq (∑ _ ∈ _, _),sum_mul_sum]
  rw [sum_comm,←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [sum_comm,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun r _ => (term_gram f q r X w).trans_eq (mul_assoc _ _ _)

theorem pulse_calc {C : ℝ} (hs : A ⊆ Icc 1 R) (hc : 0 ≤ C) (hf : ∀ q ∈ A, |f q| ≤ C)
    (X : ℕ) (w : ℤ) :
    |(∑ i ∈ range X, pulse A f (w+i)^2) - X * gram A f| ≤
      2 * (C*(R*(1+log R)^2))^2 := by
  refine (pulse_gram _ _ _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (tau_nonneg _))) ?_ 2) zero_le_two)
  calc
    _ ≤ ∑ q ∈ A, C * tau q := sum_le_sum fun q h =>
      mul_le_mul_of_nonneg_right (hf q h) (tau_nonneg q)
    _ ≤ ∑ q ∈ Icc 1 R, C * tau q :=
      sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => mul_nonneg hc (tau_nonneg q))
    _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (by simpa using moment R 1) hc


end
end Linnik2.Skew.Band.Mean

end

/- GramProfile -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

def weight (j : ℕ) := slope (size (b j)) (size (width j))
def tick (j X q : ℕ) := tally (chosen j (log X)) (rowWt X) q
def profile : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | j+1, X, q => if q ≤ below j X then profile j X q else weight j * tick j X q
def mask (j X : ℕ) := Icc 1 (below j X)
def layer (j X : ℕ) := Ioc (below j X) (upper j X)

theorem weight_ok (j : ℕ) : 0 ≤ weight j ∧ weight j ≤ 5 := by
  have h := size_mono (show 437800 ≤ b j from Nat.le_add_right _ _)
  have hl := size_nonneg (width j)
  have he : size 437800 = 0.4378 := by norm_num [size]
  have hp : 0 < size (b j)+size (width j) := by linarith
  rw [weight,slope]
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

lemma below_first (X : ℕ) : below 0 X = firstLength X := by
  norm_num [below,firstLength,b,size]

lemma below_step (X j : ℕ) : below (j+1) X = upper j X := by
  have h : size (b (j+1)) - size 500 = size (b j) := by
    unfold b size
    push_cast
    ring
  rw [below,upper,h]

lemma mask_cut (hj : j < 75) (hx : 1 ≤ X) :
    mask (j+1) X = mask j X ∪ layer j X := by
  have h := (bounds hj hx).1
  ext q
  simp only [mask,layer,below_step,mem_union,mem_Icc,mem_Ioc]
  omega

lemma split_step (hj : j < 75) (hx : 1 ≤ X) (f : ℕ → ℝ → ℝ) :
    (∑ q ∈ mask (j+1) X, f q (profile (j+1) X q)) =
    (∑ q ∈ mask j X, f q (profile j X q)) +
    ∑ q ∈ layer j X, f q (weight j * tick j X q) := by
  have hd : Disjoint (mask j X) (layer j X) := disjoint_left.mpr fun _ h₁ h₂ =>
    (not_lt.mpr (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1
  rw [mask_cut hj hx,sum_union hd]
  congr 1
  · exact sum_congr rfl fun q h => by rw [profile,ite_eq_left (mem_Icc.mp h).2]
  · exact sum_congr rfl fun q h => by rw [profile,ite_eq_right (mem_Ioc.mp h).1.not_ge]


end
end Linnik2.Skew.Band.Mean

end

/- GramRows -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

lemma profile_abs (hj : j ≤ 75) (ht : 0 < log X) (hq : q ∈ mask j X) :
    |profile j X q| ≤ 5 := by
  induction j with
  | zero => norm_num [profile]
  | succ j ih =>
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    rw [below_step] at hu
    rw [profile]
    split
    · next h => exact ih (by omega) (mem_Icc.mpr ⟨hl,h⟩)
    · next h =>
      rw [abs_mul,abs_of_nonneg (weight_ok j).1]
      exact (mul_le_of_le_one_right (weight_ok j).1 (tally_abs hj ht
        (mem_Ioc.mpr ⟨lt_of_not_ge h,hu⟩))).trans (weight_ok j).2

lemma mask_small (H : Large X) : mask 75 X ⊆ Icc 1 (limit X) := by
  have e : below 75 X = upper 74 X := below_step X 74
  exact Icc_subset_Icc le_rfl (e.le.trans (upper_lt (by decide) H.log).le)

def carrier (j X : ℕ) := pulse (mask j X) (profile j X)
def blend (j X : ℕ) (u : ℝ → ℝ) := normalize X (tagged (carrier j X) u (smoothLength X))

lemma blend_eq (hj : j ≤ 75) (hx : 1 ≤ X) (u : ℝ → ℝ) (n : ℤ) :
    blend j X u n = normalize X (initial u X) n +
      ∑ i ∈ range j, weight i * normalize X (rowSeries u i X) n := by
  induction j with
  | zero =>
    simp only [range_zero,sum_empty,add_zero,blend,carrier,mask,below_first]
    rfl
  | succ j ih =>
    rw [sum_range_succ,←add_assoc,←ih (by omega)]
    have e := split_step hj hx (fun q a => a * wave q n)
    simp only [blend,carrier,normalize,tagged,pulse,e,rowSeries,sieve,marked,layer,tick]
    simp only [mul_assoc,← mul_sum]
    ring


end
end Linnik2.Skew.Band.Mean

end

/- RimBlend -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}
variable {d K : ℕ} {c : ℤ}

theorem triangle [NeZero X] (hx : 1 ≤ X)
    (h : ∀ F, IsRow u X F → |𝔼 x : ZMod X, F x.val * g x| ≤ C) :
    |𝔼 x : ZMod X, blend 75 X u x.val * g x| ≤ 376*C := by
  have h₀ := h _ (Or.inl rfl)
  have hs : (∑ i ∈ range 75, |weight i * (𝔼 x : ZMod X, normalize X (rowSeries u i X) x.val * g x)|)
      ≤ 375*C := by
    calc
      _ ≤ ∑ _i ∈ range 75, 5*C := sum_le_sum fun i hi => by
        rw [abs_mul,abs_of_nonneg (weight_ok i).1]
        exact mul_le_mul (weight_ok i).2 (h _ (Or.inr ⟨i,mem_range.mp hi,rfl⟩))
          (abs_nonneg _) (by norm_num)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];push_cast;ring
  have he (z : ZMod X) := blend_eq (j:=75) le_rfl hx u z.val
  simp only [he,add_mul,sum_mul,mul_assoc (weight _),expect_add_distrib,expect_sum_comm,
    ←mul_expect]
  exact (abs_add_le _ _).trans ((add_le_add h₀ ((abs_sum_le_sum_abs _ _).trans hs)).trans_eq
    (by ring))

theorem blend_test (hu : Shape u) (hd : 0 < d)
    (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, blend 75 X u x.val * jumpMean (jump d c X) g x| ≤ ε*R := by
  obtain ⟨K,h⟩ := row_test hu hd hc (by positivity : 0 < ε/376)
  refine ⟨K,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X hX hx
  intro _ T g R ht hc h₁ hR h₂
  exact (triangle hx
    (fun _ hf => hX hf ht hc h₁ hR h₂)).trans_eq (by ring)


end
end Linnik2.Skew.Band.Mean

end

/- ChainTravel -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open Wheel.Mixed
variable {d k m X : ℕ} {a : Fin k → ℕ}

def travel (d : ℕ) (a : Fin k → ℕ) (u : Word m k) : ℤ := -2*(value d a u:ℤ)

lemma travel_le (d : ℕ) (a : Fin k → ℕ) (u : Word m k) :
    (travel d a u).natAbs ≤ 2*(∑ i, a i) * 2^(d*m) := by
  rw [travel,Int.natAbs_mul,Int.natAbs_natCast,show (-2:ℤ).natAbs = 2 by decide,mul_assoc,
    value,sum_mul]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d (u i).isLt.le)))

lemma travel_little (hm : d+1+4*(∑ i, a i) ≤ m) (u v : Word m k) :
    (travel d a u - travel d a v).natAbs ≤ 2^(m^2) := by
  have hd : d+1 ≤ m := by omega
  have hc : 4*(∑ i, a i) ≤ m := by omega
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (travel_le d a u)
    (travel_le d a v)).trans ?_)
  calc
    _ = 4*(∑ i, a i)*2^(d*m) := by ring
    _ ≤ 2^m * 2^(d*m) := Nat.mul_le_mul_right _ (hc.trans m.lt_two_pow_self.le)
    _ ≤ _ := by
      rw [←pow_add,sq,show m+d*m = (d+1)*m by ring]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right _ hd)

theorem travel_size (hd : 0 < d) (a : Fin k → ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ u : Word (span d X) k,
      ((travel d a u).natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)/2 := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0127)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop (4*(↑(∑ i, a i):ℝ))] with X hx he
  intro u
  change 4*(↑(∑ i, a i):ℝ) ≤ (X:ℝ)^(0.0127:ℝ) at he
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    show (0.0627:ℝ) = 0.0127 + 0.05 by norm_num,rpow_add (by positivity)]
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (travel_le d a u)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ha
  linarith only [ha,mul_le_mul he (span_level hd hx) (by positivity) (by positivity)]


end
end Linnik2.Skew.Band.Mean

end

/- ChainRepeat -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open Wheel.Mixed
variable {d k m X : ℕ} {a : Fin k → ℕ}

private lemma same_value {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℕ) (v u : I → Fin m) (he : value d a v = value d a u) :
    u ∈ pack d a univ v (value d a v) :=
  mem_filter.mpr ⟨mem_univ _,fun i hi => False.elim (hi (mem_univ i)),he.symm⟩

lemma travel_hits (hd : 0 < d) (ha : ∀ i, 0 < a i) (v : Word m k) :
    (univ.filter (fun u : Word m k => travel d a v = travel d a u)).card ≤ k.factorial^2 := by
  have h := Wheel.Mixed.count hd ha univ v (value d a v)
  rw [card_univ,Fintype.card_fin] at h
  refine (card_le_card ?_).trans h
  intro u hu
  have he : value d a v = value d a u :=
    Int.ofNat_inj.mp (mul_left_cancel₀ (show (-2:ℤ) ≠ 0 by decide) (mem_filter.mp hu).2)
  exact same_value a v u he

lemma travel_atom [NeZero m] (hd : 0 < d) (ha : ∀ i, 0 < a i) :
    atom (travel (m:=m) d a) ≤ (k.factorial:ℝ)^2 / (m:ℝ)^k := by
  refine expect_le univ_nonempty fun v _ => ?_
  rw [Fintype.expect_eq_sum_div_card,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast travel_hits hd ha v) (by positivity)

theorem travel_rare (hd : 0 < d) (hk : 20 ≤ k) (ha : ∀ i, 0 < a i)
    {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (span d X)],
      C * log X ^ 18 * atom (travel (m:=span d X) d a) ≤ ε := by
  let D := (k.factorial:ℝ)^2
  have hp : 0 < C*D := by unfold D;positivity
  filter_upwards [atom_decay hd hp he] with X h
  intro _
  have h₀ := log_natCast_nonneg X
  have ht : (1:ℝ) ≤ span d X := by exact_mod_cast (show 1 ≤ span d X from NeZero.pos (span d X))
  have t := div_le_div_of_nonneg_left (sq_nonneg (k.factorial:ℝ)) (by positivity)
    (pow_le_pow_right₀ ht hk)
  refine (mul_le_mul_of_nonneg_left ((travel_atom hd ha).trans t) (by positivity)).trans ?_
  calc
    _ = C * D * log X ^ 18 * (1 / (span d X:ℝ)^20) := by unfold D; ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 20)) (by positivity))
      (by have : 0 < D := by unfold D;positivity
          positivity)) h


end
end Linnik2.Skew.Band.Mean

end

/- ChainDiffuse -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open Wheel.Mixed
variable {d k m X : ℕ} {a : Fin k → ℕ}
open GBLin.RowTail

lemma travel_lead (d : ℕ) (a : Fin (k+1) → ℕ) (i : Fin m) (v : Word m k) (z : ℤ) :
    travel d a (lead i v) - z = (-2*(a 0:ℤ))*((2:ℤ)^d)^i.val +
      (travel d (fun j => a j.succ) v - z) := by
  simp only [travel,value,Wheel.Mixed.fee,Fin.sum_univ_succ,lead,Fin.consEquiv_apply,
    Fin.cons_zero,Fin.cons_succ,pow_mul]
  push_cast
  ring

theorem travel_diffuse (hd : 0 < d) (hk : 0 < k) (ha : ∀ i, 0 < a i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ X : ℕ in atTop, ∀ [NeZero (span d X)], ∀ R : ℕ,
      leakage R Y (travel (m:=span d X) d a) ≤ ε := by
  cases k with
  | zero => omega
  | succ k =>
    have hc : (-2*(a 0:ℤ)) ≠ 0 := mul_ne_zero (by decide) (Int.ofNat_ne_zero.mpr (ha 0).ne')
    obtain ⟨Y,hY,hy⟩ := high hd hc he
    refine ⟨Y,hY,?_⟩
    filter_upwards [(span_grows hd).eventually hy,
      (span_grows hd).eventually_ge_atTop (d+1+4*(∑ i, a i))] with X h hm
    intro _ R
    rw [leakage,expect_comm]
    refine expect_le univ_nonempty fun u _ => ?_
    rw [mean_lead]
    refine expect_le univ_nonempty fun v _ => ?_
    simp only [travel_lead]
    refine h _ ?_ R
    intro i
    rw [← travel_lead]
    exact travel_little hm _ _


end
end Linnik2.Skew.Band.Mean

end

/- ChainWash -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {k : ℕ} {b : Fin k → ℕ}

theorem travel_wash (hu : Shape u) (hd : 0 < d) (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, IsRow u X F →
        ∃ W : ℤ → ℝ, ShortPoly R D W ∧ ms X (wash (travel (m:=span d X) d b) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := spectrum
  have hm := mass_nonneg hw
  let δ := (ε/3)/(RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := travel_diffuse hd (show 0 < k by omega) hterms hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := diagonal R D
  obtain ⟨E,hE,h⟩ := ready hu w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,travel_size hd b,
    (span_grows hd).eventually_ge_atTop 1,travel_rare hd hk hterms (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  have hp := hf.paired H hu
  obtain ⟨W,hw',hg⟩ := (hc' H hp).project hC (Nat.le_succ Y)
  refine ⟨W,hw',?_⟩
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (mean_estimate H.pos ht ht' hw hE (travel (m:=span d X) d b) h₄ e e' r (h₂ hp hw') hg).trans ?_
  have hl : leakage X Y (travel (m:=span d X) d b) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * atom (travel (m:=span d X) d b) ≤ ε/3 := h₆
  have hh : RowWeight.mass w * (C^2 * leakage X Y (travel (m:=span d X) d b)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith only [ha,hh,h₇]


end
end Linnik2.Skew.Band.Mean

end

/- ChainTest -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}
variable {d K : ℕ} {k : ℕ} {b : Fin k → ℕ}


theorem travel_test (hu : Shape u) (hd : 0 < d)
    (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ} {F : ℤ → ℝ}
      {g : ZMod X → ℝ} {R : ℝ}, IsRow u X F → T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, F x.val * jumpMean (travel (m:=span d X) d b) g x| ≤ ε*R := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨K,D,_,_,h⟩ := travel_wash hu hd hk hterms (pow_pos hh 2)
  obtain ⟨C,hC,hc'⟩ := coefficients
  have hp := zero_lt_one.trans_le hC
  refine ⟨K,?_⟩
  filter_upwards [large,h,hc',rim_small hp hh,travel_size hd b,
    (span_grows hd).eventually_ge_atTop 1] with X H ha h' he' hs hg
  intro _ T F g R hF ht hT h₁ hR h₂
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := ha hF
  have hf : ∀ z, |F z| ≤ capX C X := (h' F (hF.paired H hu)).eval (by positivity)
  have hj (i : Word (span d X) k) : (travel (m:=span d X) d b i).natAbs ≤ radius X := Nat.le_floor (hs i)
  refine (control (capX_nonneg X hp.le) hf hj hw' hh.le h₁ ht (Short_period hw hT) hR h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) hR


end
end Linnik2.Skew.Band.Mean

end

/- ChainBlend -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}
variable {d K : ℕ} {k : ℕ} {b : Fin k → ℕ}


theorem travel_blend (hu : Shape u) (hd : 0 < d)
    (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, blend 75 X u x.val * jumpMean (travel (m:=span d X) d b) g x| ≤ ε*R := by
  obtain ⟨K,h⟩ := travel_test hu hd hk hterms (by positivity : 0 < ε/376)
  refine ⟨K,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X hX hx
  intro _ T g R ht hc h₁ hR h₂
  exact (triangle hx
    (fun _ hf => hX hf ht hc h₁ hR h₂)).trans_eq (by ring)


end
end Linnik2.Skew.Band.Mean

end

/- DisMean -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

lemma prod_average (u : I → J → ℝ) :
    (∏ i, 𝔼 j, u i j) = 𝔼 z : I → J, ∏ i, u i (z i) := by
  simp only [expect_eq_sum_div_card,prod_div_distrib,prod_const,card_univ,
    Fintype.prod_sum,Fintype.card_fun,Nat.cast_pow]

omit [DecidableEq I] in
lemma pair_average (u : I × J → ℝ) :
    (𝔼 z, u z) = 𝔼 i, 𝔼 j, u (i,j) := by
  simpa only [univ_product_univ] using expect_product univ univ u

def bundle (B M m : ℕ) : WordSpace B m × WordSpace M m ≃ WordSpace (M*B) m :=
  (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin B) (fun _ => Fin M)).symm.trans
    (Equiv.piCongrRight fun _ => (Equiv.prodComm _ _).trans finProdFinEquiv)

lemma bundle_at (j : WordSpace B m) (l : WordSpace M m) (i : Fin m) :
    (bundle B M m (j,l) i).val = (j i).val + B*(l i).val := rfl

lemma interleave (u : WordSpace (M*B) m → ℝ) :
    (𝔼 z, u z) = 𝔼 j : WordSpace B m, 𝔼 l : WordSpace M m, u (bundle B M m (j,l)) := by
  rw [←pair_average (fun p => u (bundle B M m p))]
  exact (Fintype.expect_equiv (bundle B M m) _ _ (fun _ => rfl)).symm


end
end Linnik2.Cubes.Full

end

/- DisClass -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

def embed (W r : ℕ) (x : ZMod N) : ZMod (W*N) := ↑(r+W*x.val)

lemma embed_add (W r : ℕ) (x : ZMod N) (a : ℕ) :
    embed W r (x+(a:ZMod N)) = embed W r x + (↑(W*a) : ZMod (W*N)) := by
  rw [embed,←ZMod.natCast_zmod_val x,←Nat.cast_add,ZMod.val_natCast]
  have g := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (((Nat.mod_modEq (x.val+a) N).mul_left' W).add_left r)
  rw [g,ZMod.natCast_zmod_val,embed,mul_add,←add_assoc,Nat.cast_add (r+_)]

lemma embed_lt (hr : r < W) (x : ZMod N) :
    r + W*x.val < W*N := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left W x.val_lt : W*(x.val+1) ≤ W*N)
  rw [Nat.mul_succ,add_comm]
  exact Nat.add_lt_add_left hr _

lemma embed_id (hr : r < W) (x : ZMod N) :
    (embed W r x).val = r + W*x.val := ZMod.val_natCast_of_lt (embed_lt hr x)

def classes (W N : ℕ) [NeZero N] [NeZero W] : Fin W × ZMod N ≃ ZMod (W*N) :=
  Equiv.ofBijective (fun z => embed W z.1.val z.2) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [ZMod.card]⟩
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have v := congrArg ZMod.val h
    change (embed W i.val x).val = (embed W j.val y).val at v
    rw [embed_id i.isLt,embed_id j.isLt] at v
    have f := congrArg (· % W) v
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at f
    have a : i = j := Fin.ext f
    subst j
    have e := Nat.eq_of_mul_eq_mul_left (NeZero.pos W) (Nat.add_left_cancel v)
    exact Prod.ext rfl (ZMod.val_injective N e))

lemma classes_avg [NeZero W] (u : ZMod (W*N) → ℝ) :
    (𝔼 t, u t) = 𝔼 j : Fin W, 𝔼 x : ZMod N, u (embed W j.val x) := by
  refine Eq.trans ?_ (pair_average (fun p => u (classes W N p)))
  exact (Fintype.expect_equiv (classes W N) _ _ (fun _ => rfl)).symm


end
end Linnik2.Cubes.Full

end

/- DisMix -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

def batch (M B : ℕ) (d : J → Fin m → ℕ) (u : ZMod N → ℝ) (x : ZMod N) :=
  𝔼 j : J, 𝔼 l : WordSpace M m, u (x + (Mixed.value B (d j) l:ZMod N))

def pull (r : ℕ) (d : Fin m → ℕ) (u : ZMod (W*N) → ℝ) (x : ZMod N) :=
  u (embed W r x + ↑(∑ i, d i))

lemma batch_embed (M : ℕ) (d : J → Fin m → ℕ) (hd : ∀ j i, 2 ∣ d j i)
    (u : ZMod (wheel B*N) → ℝ) (x : ZMod N) :
    batch M B d u (embed (wheel B) r x) =
      𝔼 j, probe M m B (d j) (pull r (d j) u) x := by
  unfold batch
  apply expect_congr rfl
  intro j _
  rw [probe_at]
  apply expect_congr rfl
  intro l _
  rw [pull,embed_add,add_assoc,←Nat.cast_add,step_eq B (hd j)]


end
end Linnik2.Cubes.Full

end

/- DisTransfer -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

def Valid (B C : ℕ) (d : I → J → Fin m → ℕ) :=
  ∀ z : I → J, Forms B C (fun i => d i (z i))

theorem class_test [Nonempty I] [Nonempty J]
    (h : Available I B M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Fits I B M m N y C)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, (X B y r x-1) *
      ∏ i, batch M B (d i) (u i) (embed (wheel B) r x)| ≤
      R^Fintype.card I * σ := by
  have ev (i : I) (j : J) (k : Fin m) : 2 ∣ d i j k := (hd (fun _ => j)).even i k
  simp only [batch_embed _ _ (ev _),prod_average,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro z _
  exact h.test hs hR g _ (hd z) (fun i => pull r (d i (z i)) (u i))
    (fun i _ => hu i _) r


end
end Linnik2.Cubes.Full

end

/- DisMass -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
open Sieve.Shell

lemma totient_euler (W : ℕ) : (W.totient:ℝ) * euler W.primeFactors = W := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors W)
  push_cast at h
  rw [h,Sieve.Shell.euler,mul_assoc,←prod_mul_distrib]
  have p : (∏ q ∈ W.primeFactors, (1-(q:ℝ)⁻¹)*factor q) = 1 := by
    exact prod_eq_one fun q hq => by
      rw [mul_comm,←one_div]
      exact (factor_bounds (Nat.prime_of_mem_primeFactors hq).two_le).2.2
  rw [p,mul_one]

def scale (B r : ℕ) := if (wheel B).Coprime r then residueMass B else 0

lemma scale_nn (B r : ℕ) : 0 ≤ scale B r := by
  unfold scale
  split
  · exact zero_le_one.trans (residue_ge _)
  exact le_rfl

lemma mean_scale (hb : 0 < B) : (𝔼 j : Fin (wheel B), scale B j.val) = 1 := by
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  unfold scale
  rw [←sum_filter,sum_const,nsmul_eq_mul,←Nat.totient_eq_card_coprime,residueMass,
    totient_euler,div_self (Nat.cast_ne_zero.mpr (wheel_pos hb).ne')]


end
end Linnik2.Cubes.Full

end

/- DisReassemble -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

def lift (W : ℕ) (f : ℕ → ZMod N → ℝ) (t : ZMod (W*N)) :=
  f (t.val % W) (↑(t.val / W))

lemma lift_embed (f : ℕ → ZMod N → ℝ) (hr : r < W) (x : ZMod N) :
    lift W f (embed W r x) = f r x := by
  have hp : 0 < W := (Nat.zero_le _).trans_lt hr
  rw [lift,embed_id hr x,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,zero_add,ZMod.natCast_zmod_val]

def U (B y : ℕ) : ZMod (wheel B*N) → ℝ :=
  lift (wheel B) (fun r x => scale B r * X B y r x)

def omegaW (B : ℕ) : ZMod (wheel B*N) → ℝ :=
  lift (wheel B) (fun r _ => scale B r)

def prime (y : ℕ) (x : ZMod N) :=
  if x.val.Prime ∧ y < x.val then log x.val else 0

lemma local_prime (g : Good B y) (hr : r < wheel B) (x : ZMod N) :
    prime y (embed (wheel B) r x) = scale B r * P B y r x := by
  rw [prime,embed_id hr x,P]
  split
  next h =>
    have z : (wheel B).Coprime (r+wheel B*x.val) :=
      (h.1.coprime_iff_not_dvd.mpr
        (fun d => (g.2.1.trans_lt h.2).not_ge (Nat.le_of_dvd (wheel_pos g.1) d))).symm
    have v : (wheel B).Coprime r := by simpa using z
    rw [scale,ite_eq_left v,mul_div_cancel₀ _ (zero_lt_one.trans_le (residue_ge _)).ne']
  rw [mul_zero]


end
end Linnik2.Cubes.Full

end

/- DisGlobal -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

omit [DecidableEq I] in
theorem cover (h : Good B y) (g : Fits I B M m N y C) (x : ZMod (wheel B*N)) :
    0 ≤ U B y x ∧ prime y x ≤ costFactor (logLevel I) * U B y x := by
  have : NeZero (wheel B) := ⟨(wheel_pos h.1).ne'⟩
  obtain ⟨⟨r,t⟩,rfl⟩ := (classes (wheel B) N).surjective x
  change 0 ≤ U B y (embed (wheel B) r.val t) ∧
    prime y (embed (wheel B) r.val t) ≤ costFactor (logLevel I) * U B y (embed (wheel B) r.val t)
  rw [U,lift_embed _ r.isLt,local_prime h r.isLt,mul_left_comm (costFactor _)]
  exact ⟨mul_nonneg (scale_nn _ _) (X_nn _ _ _ _ h.2.2.1),
    mul_le_mul_of_nonneg_left (g.cover h r.isLt t) (scale_nn _ _)⟩

lemma globalize [NeZero (wheel B)] (hb : 0 < B) (f : ZMod (wheel B*N) → ℝ) (D : ℝ)
    (h : ∀ r : Fin (wheel B),
      |𝔼 x : ZMod N, (X B y r.val x-1) * f (embed (wheel B) r.val x)| ≤ D) :
    |𝔼 x, (U B y x-omegaW B x) * f x| ≤ D := by
  rw [classes_avg]
  apply (abs_expect_le _ _).trans
  have e : (𝔼 r : Fin (wheel B), scale B r.val * D) = D := by
    rw [←expect_mul,mean_scale hb,one_mul]
  refine le_trans (expect_le_expect ?_) e.le
  intro r _
  simp only [U,omegaW,lift_embed _ r.isLt,←mul_sub_one,mul_assoc,←mul_expect,abs_mul,
    abs_of_nonneg (scale_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h r) (scale_nn _ _)


end
end Linnik2.Cubes.Full

end

/- DisMany -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

variable [NeZero (wheel B)] [Nonempty I] [Nonempty J]

theorem periodic_test
    (h : Available I B M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Fits I B M m N y C)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel B, |v r| ≤ 1) :
    |𝔼 x, (U B y x-omegaW B x) * (v (x.val % wheel B) *
      ∏ i, batch M B (d i) (u i) x)| ≤ R^Fintype.card I * σ := by
  apply globalize h.1.1
  intro r
  simp only [embed_id r.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt,
    mul_left_comm _ (v _),←mul_expect,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv _ r.isLt)).trans
    (class_test h hs hR g d hd u hu r.val)


end
end Linnik2.Cubes.Full

end

/- DisLabels -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

def labels (a : Fin m → ℕ) (z : WordSpace B m) (i : Fin m) :=
  a i * 2^((z i).val+1)

def dyads (L : ℕ) (a : Fin m → ℕ) (u : ZMod N → ℝ) (x : ZMod N) :=
  𝔼 e : WordSpace L m, u (x+(↑(∑ i, a i*2^((e i).val+1) : ℕ):ZMod N))

lemma label_id (a : Fin m → ℕ) (j : WordSpace B m) (l : WordSpace M m) :
    ∑ i, a i*2^((bundle B M m (j,l) i).val+1) =
      Mixed.value B (labels a j) l := by
  apply sum_congr rfl
  intro i _
  rw [bundle_at,fee,labels,add_right_comm _ (B*_),pow_add,mul_assoc]

omit [NeZero N] in
theorem decompose (M B : ℕ) (a : Fin m → ℕ) (u : ZMod N → ℝ) (x : ZMod N) :
    dyads (M*B) a u x = batch M B (labels (B:=B) a) u x := by
  rw [dyads,interleave]
  simp only [batch,label_id]


end
end Linnik2.Cubes.Full

end

/- DisValid -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

lemma wheel_dvd {q : ℕ} (hq : q.Prime) (h : q ≤ n) : q ∣ wheel n.factorial := by
  by_cases t : q ∣ 2
  · exact dvd_mul_of_dvd_left t _
  have : Fact q.Prime := ⟨hq⟩
  have a : (2:ZMod q) ≠ 0 := by simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp t
  have := hq.two_le
  exact dvd_mul_of_dvd_right ((mersenne_iff q _).mpr
    ((ZMod.orderOf_dvd_card_sub_one a).trans (Nat.dvd_factorial (by omega) (by omega)))) _

omit [Fintype I] [DecidableEq I] in
lemma valid_labels (a : I → Fin m → ℕ) (ha : ∀ i k, 0 < a i k)
    (hu : ∀ i k, a i k ≤ n) :
    Valid n.factorial (n*2^n.factorial) (fun i => labels (B:=n.factorial) (a i)) := by
  intro z
  refine ⟨fun i j => Nat.mul_pos (ha i j) (by positivity),fun i j => ?_,
    fun i j => dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _,?_⟩
  · exact Nat.mul_le_mul (hu i j) (Nat.pow_le_pow_right (by decide) (z i j).isLt)
  intro i j q hq h
  rcases hq.dvd_mul.mp h with g|g
  · exact wheel_dvd hq ((Nat.le_of_dvd (ha i j) g).trans (hu i j))
  exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow g) _


end
end Linnik2.Cubes.Full

end

/- DisFull -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

instance nozero (n : ℕ) : NeZero (wheel n.factorial) := ⟨(wheel_pos (Nat.factorial_pos n)).ne'⟩

/-- Full cyclic estimate with all exponents in 1,…,M n!, including repeats.
The coefficient and periodic cutoff are held fixed when the exponents are averaged. -/
theorem dyad_test [Nonempty I]
    (h : Available I n.factorial M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Fits I n.factorial M m N y (n*2^n.factorial))
    (a : I → Fin m → ℕ) (ha : ∀ i k, 0 < a i k) (hc : ∀ i k, a i k ≤ n)
    (u : I → ZMod (wheel n.factorial*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel n.factorial, |v r| ≤ 1) :
    |𝔼 x, (U n.factorial y x-omegaW n.factorial x) * (v (x.val % wheel n.factorial) *
      ∏ i, dyads (M*n.factorial) (a i) (u i) x)| ≤ R^Fintype.card I * σ := by
  have : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  simp only [decompose]
  exact periodic_test h hs hR g _ (valid_labels a ha hc) u hu v hv

theorem setup (I : Type*) [Fintype I] [DecidableEq I] (hm : 2*Sieve.Shell.exponent (Vertex I) < m)
    (hs : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ᶠ y : ℕ in atTop,
      Available I n.factorial M m y (σ^(2^Fintype.card I)) :=
  available I hm (pow_pos hs _)


end
end Linnik2.Cubes.Full

end

/- JointKernel -/
section
namespace Linnik2.Coupling
open Finset Model
open scoped BigOperators
noncomputable section

variable {G J : Type*} [AddCommGroup G] [Fintype G] [Fintype J]
variable {a b : J → G} {p f g s t : G → ℝ} {R A D δ ε : ℝ}

def joint (p : G → ℝ) (a b : J → G) (f g : G → ℝ) :=
  𝔼 x, 𝔼 i, p x * (f (x+a i) * g (x+b i))

def kernel (p : G → ℝ) (a b : J → G) (f : G → ℝ) (z : G) :=
  𝔼 i, p (z+(-b) i) * f (z+(-b) i+a i)

lemma move (p : G → ℝ) (a b : J → G) (f g : G → ℝ) :
    joint p a b f g = pair (kernel p a b f) g := by
  simp only [joint,pair,kernel,expect_mul]
  rw [expect_comm,expect_comm (f:=fun z i => p (z+(-b) i) * f (z+(-b) i+a i)*g z)]
  refine expect_congr rfl fun i _ => ?_
  exact Fintype.expect_equiv (Equiv.addRight (b i)) _ _ fun x => by simp [mul_assoc]

lemma marginal (p : G → ℝ) (a : J → G) (f : G → ℝ) :
    (𝔼 x, 𝔼 i, p x * f (x+a i)) = pair (shift (-a) p) f := by
  simpa only [joint,pair,kernel,Pi.one_apply,mul_one,one_mul,shift_at] using
    move p a a 1 f

lemma swap (p : G → ℝ) (a b : J → G) (f g : G → ℝ) :
    joint p a b f g = joint p b a g f := by
  simp only [joint,mul_comm (f _)]


end
end Linnik2.Coupling

end

/- JointWeight -/
section
namespace Linnik2.Coupling
open Finset Model
open scoped BigOperators
noncomputable section

variable {G J : Type*} [AddCommGroup G] [Fintype G] [Fintype J]
variable {a b : J → G} {p f g s t : G → ℝ} {R A D δ ε : ℝ}

omit [AddCommGroup G] in
lemma weighted_double (p : G × J → ℝ) (f g : G × J → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (𝔼 x : G, 𝔼 i : J, p (x,i) * (f (x,i) * g (x,i)))^2 ≤
      (𝔼 x : G, 𝔼 i : J, p (x,i) * f (x,i)^2) *
      (𝔼 x : G, 𝔼 i : J, p (x,i) * g (x,i)^2) := by
  have c := expect_mul_sq_le_sq_mul_sq univ
    (fun z => Real.sqrt (p z) * f z) (fun z => Real.sqrt (p z) * g z)
  simp only [mul_mul_mul_comm (Real.sqrt _) (f _),Real.mul_self_sqrt (hp _),
    mul_pow,Real.sq_sqrt (hp _),←univ_product_univ,expect_product] at c
  exact c

lemma joint_sq (a b : J → G) (f g : G → ℝ) (hp : ∀ x, 0 ≤ p x) :
    joint p a b f g ^ 2 ≤ pair (shift (-a) p) (fun x => f x^2) *
      pair (shift (-b) p) (fun x => g x^2) := by
  rw [←marginal,←marginal]
  exact weighted_double (fun z => p z.1) (fun z => f (z.1+a z.2))
    (fun z => g (z.1+b z.2)) (fun _ => hp _)

lemma kernel_sq (a b : J → G) (f : G → ℝ) (hp : ∀ x, 0 ≤ p x) :
    size (kernel p a b f) ≤ joint p a b (fun x => f x^2) (shift (-b) p) := by
  rw [move,pair_symm]
  apply expect_le_expect
  intro z _
  have c := weighted (fun i => p (z+(-b) i)) (fun i => f (z+(-b) i+a i))
  simp only [abs_of_nonneg (hp _)] at c
  exact c


end
end Linnik2.Coupling

end

/- JointMoment -/
section
namespace Linnik2.Coupling
open Finset Model
open scoped BigOperators
noncomputable section

variable {G J : Type*} [AddCommGroup G] [Fintype G] [Fintype J]
variable {a b : J → G} {p f g s t : G → ℝ} {R A D δ ε : ℝ}

theorem kernel_moment (a b : J → G) (f : G → ℝ) (hp : ∀ x, 0 ≤ p x) :
    size (kernel p a b f) ^ 4 ≤
      size (shift (-a) p) * (𝔼 x, f x ^ 8) * (𝔼 x, (shift (-b) p x) ^ 3)^2 := by
  have h := (pow_le_pow_left₀ (size_nn _) (kernel_sq a b f hp) 2).trans
    (joint_sq _ _ _ _ hp)
  rw [show 4 = 2*2 by rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
  rw [mul_pow]
  apply mul_le_mul _ _ (sq_nonneg _) (mul_nonneg (size_nn _) (expect_nonneg fun _ _ => by positivity))
  · unfold pair size
    simp only [←pow_mul]
    have l := expect_mul_sq_le_sq_mul_sq univ (shift (-a) p) (fun x => f x^4)
    simpa only [←pow_mul] using l
  · unfold pair
    simp only [←pow_succ',le_refl]


end
end Linnik2.Coupling

end

/- JointError -/
section
namespace Linnik2.Coupling
open Finset Model
open scoped BigOperators
noncomputable section

variable {G J : Type*} [AddCommGroup G] [Fintype G] [Fintype J]
variable {a b : J → G} {p f g s t : G → ℝ} {R A D δ ε : ℝ}

def Price (p : G → ℝ) (a b : J → G) (f : G → ℝ) :=
  size (shift (-a) p) * (𝔼 x, f x ^ 8) * (𝔼 x, (shift (-b) p x) ^ 3)^2

lemma norm_control (hp : ∀ x, 0 ≤ p x)
    (h : Price p a b f ≤ A^8) :
    size (kernel p a b f) ≤ A^2 := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (sq_nonneg A)
  rw [←pow_mul]
  exact (kernel_moment a b f hp).trans h

lemma joint_small (hp : ∀ x, 0 ≤ p x) (ha : 0 ≤ A) (hd : 0 ≤ δ)
    (h : Price p a b f ≤ A^8) (hg : size g ≤ δ^2) :
    |joint p a b f g| ≤ A * δ := by
  rw [move]
  apply le_of_sq_le_sq _ (mul_nonneg ha hd)
  rw [sq_abs,mul_pow]
  exact (expect_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (norm_control hp h) hg (size_nn _) (sq_nonneg _))


end
end Linnik2.Coupling

end

/- JointDepend -/
section
namespace Linnik2.Coupling
open Finset Model
open scoped BigOperators
noncomputable section

variable {G J : Type*} [AddCommGroup G] [Fintype G] [Fintype J]
variable {a b : J → G} {p f g s t : G → ℝ} {R A D δ ε : ℝ}
variable {η : ℝ} {q : G → ℝ}

lemma difference (p : G → ℝ) (a b : J → G) (f g s t : G → ℝ) :
    joint p a b f g - joint p a b s t = joint p a b f (g-t) + joint p b a t (f-s) := by
  rw [swap p b a]
  simp only [joint,Pi.sub_apply,mul_sub,sub_mul,expect_sub_distrib]
  ring

structure Controlled (p : G → ℝ) (a b : J → G) (f t : G → ℝ) (A D : ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  at_f : Price p a b f ≤ A^8
  at_t : Price p b a t ≤ D^8

lemma Controlled.diff (h : Controlled p a b f t A D)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hf : size (f-s) ≤ η^2) (hg : size (g-t) ≤ δ^2) :
    |joint p a b f g - joint p a b s t| ≤ A*δ + D*η := by
  rw [difference]
  exact (abs_add_le _ _).trans (add_le_add
    (joint_small h.nn ha hδ h.at_f hg) (joint_small h.nn hd hη h.at_t hf))

lemma transfer (hp : Controlled p a b f t A D) (hq : Controlled q a b f t A D)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hf : size (f-s) ≤ η^2) (hg : size (g-t) ≤ δ^2)
    (h : |joint p a b s t - joint q a b s t| ≤ ε) :
    |joint p a b f g - joint q a b f g| ≤ 2*(A*δ + D*η) + ε := by
  have r := abs_le.mp (hp.diff ha hd hδ hη hf hg)
  have v := abs_le.mp (hq.diff ha hd hδ hη hf hg)
  rw [abs_le] at *
  constructor <;> linarith only [r,v,h]


end
end Linnik2.Coupling

end

/- JointGate -/
section
namespace Linnik2.Coupling
open Finset Model
open scoped BigOperators
noncomputable section

variable {G J : Type*} [AddCommGroup G] [Fintype G] [Fintype J]
variable {a b : J → G} {p f g s t : G → ℝ} {R A D δ ε : ℝ}
variable {θ e M : ℝ}
open Fusion

lemma barrier (a b : J → G) (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (θ : ℝ) :
    θ * pair p (shift b g) ≤ joint p a b (gate θ ∘ f) g + joint p a b f g := by
  simp only [joint,pair,shift_at,mul_expect,←expect_add_distrib,Function.comp_apply]
  refine expect_le_expect fun x _ => expect_le_expect fun i _ => ?_
  have h : θ ≤ gate θ (f (x+a i)) + f (x+a i) := by
    rw [gate,←min_add_add_right]
    exact le_min (le_add_of_nonneg_right (hf _))
      (sub_le_iff_le_add.mp (le_max_left _ _))
  rw [mul_left_comm θ,←mul_add,←add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (hg _)) (hp x)

lemma guarded [Nonempty J] (hp : ∀ x, 0 ≤ p x) (hθ : 0 ≤ θ)
    (hgate : pair (shift (-a) p-f) (gate θ ∘ f) ≤ e) :
    pair (shift (-a) p) (fun x => (gate θ (f x))^2) ≤ θ*(θ^2/4+e) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (gate_mean hθ hgate) hθ)
  unfold pair
  rw [mul_expect]
  refine expect_le_expect fun x _ => ?_
  simp only [Function.comp_apply,sq]
  rw [mul_left_comm θ]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (gate_nn hθ _)) (expect_nonneg fun _ _ => hp _)

theorem margin [Nonempty J] (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (hθ : 0 ≤ θ)
    (hgate : pair (shift (-a) p-f) (gate θ ∘ f) ≤ e)
    (hm : pair (shift (-b) p) (fun x => (g x)^2) ≤ M) :
    θ * pair p (shift b g) ≤ Real.sqrt (θ*(θ^2/4+e)*M) + joint p a b f g := by
  apply (barrier a b hp hf hg θ).trans
  apply add_le_add_left
  apply Real.le_sqrt_of_sq_le
  apply (joint_sq a b _ g hp).trans
  have nn (c : J → G) (s : G → ℝ) : 0 ≤ pair (shift (-c) p) (fun x => (s x)^2) := by
    simp only [pair,shift_at]
    exact expect_nonneg fun _ _ => mul_nonneg (expect_nonneg fun _ _ => hp _) (sq_nonneg _)
  exact mul_le_mul (guarded hp hθ hgate) hm (nn b g)
    ((nn a (gate θ ∘ f)).trans (guarded hp hθ hgate))


end
end Linnik2.Coupling

end

/- JointDominate -/
section
namespace Linnik2.Coupling
open Finset Model
open scoped BigOperators
noncomputable section

variable {G J : Type*} [AddCommGroup G] [Fintype G] [Fintype J]
variable {a b : J → G} {p f g s t : G → ℝ} {R A D δ ε : ℝ}
variable {q : G → ℝ}

lemma dominate (a b : J → G) (hp : ∀ x, p x ≤ D*q x)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    joint p a b f g ≤ D * joint q a b f g := by
  simp only [joint,mul_expect]
  apply expect_le_expect
  intro x _
  apply expect_le_expect
  intro i _
  rw [←mul_assoc D]
  exact mul_le_mul_of_nonneg_right (hp x) (mul_nonneg (hf _) (hg _))

theorem flat (a b : J → G) (f g : G → ℝ) :
    joint 1 a b f g = pair f (shift (b-a) g) := by
  simp only [joint,pair,shift_at,mul_expect,Pi.one_apply,one_mul]
  rw [expect_comm,expect_comm (f:=fun x i => f x*g (x+(b-a) i))]
  refine expect_congr rfl fun i _ => ?_
  exact Fintype.expect_equiv (Equiv.addRight (a i)) _ _ fun x => by
    simp [add_assoc,add_sub_cancel]

lemma cap (a b : J → G) (hq : ∀ x, q x ≤ R)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    joint q a b f g ≤ R * pair f (shift (b-a) g) := by
  rw [←flat]
  exact dominate a b (fun x => by simpa using hq x) hf hg


end
end Linnik2.Coupling

end

/- JointFuse -/
section
namespace Linnik2.Coupling
open Finset Model
open scoped BigOperators
noncomputable section

variable {G J : Type*} [AddCommGroup G] [Fintype G] [Fintype J]
variable {a b : J → G} {p f g s t : G → ℝ} {R A D δ ε : ℝ}
variable {θ e M : ℝ}
open Fusion

variable {X w : G → ℝ} {U η : ℝ}

/-- A one-sided comparison for a correlated pair of shifts.
Both approximations only cost L², with an asymmetric moment condition. -/
theorem fuse [Nonempty J] (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (hθ : 0 ≤ θ)
    (hgate : pair (shift (-a) p-f) (gate θ ∘ f) ≤ e)
    (hm : pair (shift (-b) p) (fun x => (g x)^2) ≤ M)
    (hU : 0 ≤ U) (hX : ∀ x, p x ≤ U*X x) (hw : ∀ x, w x ≤ R)
    (h₁ : Controlled X a b f t A D) (h₂ : Controlled w a b f t A D)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hs : size (f-s) ≤ η^2) (ht : size (g-t) ≤ δ^2)
    (h : |joint X a b s t - joint w a b s t| ≤ ε) :
    θ * pair p (shift b g) ≤ Real.sqrt (θ*(θ^2/4+e)*M) +
      U*(R*pair f (shift (b-a) g) + (2*(A*δ+D*η) + ε)) := by
  apply (margin hp hf hg hθ hgate hm).trans
  apply add_le_add le_rfl
  apply (dominate a b hX hf hg).trans
  apply mul_le_mul_of_nonneg_left _ hU
  have v := le_of_abs_le (transfer h₁ h₂ ha hd hδ hη hs ht h)
  exact (sub_le_iff_le_add'.mp v).trans (add_le_add (cap a b hw hf hg) le_rfl)


end
end Linnik2.Coupling

end

/- DisMove -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

def translate (d : ZMod N) (u : ZMod N → ℝ) (x : ZMod N) := u (x+d)

omit [NeZero N] in
lemma shift_dyads (L : ℕ) (a : Fin m → ℕ) (u : ZMod N → ℝ) (x t : ZMod N) :
    dyads L a u (x+t) = dyads L a (translate t u) x := by
  simp only [dyads,translate,add_right_comm x t]

omit [NeZero N] in
lemma prod_two {α β : Type*} (f : α → β → ℝ)
    (d e : α) (u v : β) :
    (∏ i : Bool, f (if i then e else d) (if i then v else u)) = f d u * f e v := by
  simp only [Fintype.prod_bool,↓reduceIte,mul_comm,Bool.false_eq_true]


end
end Linnik2.Cubes.Full

end

/- DisDuo -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
open Coupling

abbrev Dom (n N : ℕ) := ZMod (wheel n.factorial*N)

structure Input (n N m : ℕ) (R : ℝ) where
  a : Fin m → ℕ
  pos : ∀ k, 0 < a k
  cap : ∀ k, a k ≤ n
  u : Dom n N → ℝ
  bnd : ∀ x, |u x| ≤ R

def Input.run (t : Input n N m R) (M : ℕ) := dyads (M*n.factorial) t.a t.u

theorem duo (h : Available Bool n.factorial M m y (σ^(2^Fintype.card Bool)))
    (hs : 0 ≤ σ) (hR : 0 < R)
    (g : Fits Bool n.factorial M m N y (n*2^n.factorial))
    (s t : Input n N m R) (a b : Dom n N) :
    |𝔼 x, (U n.factorial y x - omegaW n.factorial x) *
      (s.run M (x+a) * t.run M (x+b))| ≤ R^2 * σ := by
  let d := fun i : Bool => if i then t.a else s.a
  let u := fun i : Bool => if i then translate b t.u else translate a s.u
  have p : ∀ i k, 0 < d i k := by intro i k;unfold d;split;exact t.pos k;exact s.pos k
  have c : ∀ i k, d i k ≤ n := by intro i k;unfold d;split;exact t.cap k;exact s.cap k
  have q : ∀ i x, |u i x| ≤ R := by intro i x;unfold u;split;exact t.bnd _;exact s.bnd _
  have l := dyad_test h hs hR g d p c u q (fun _ => 1) (fun _ _ => by simp)
  simp only [one_mul,d,u,Fintype.card_bool] at l
  simp only [Input.run,shift_dyads]
  exact (show _ by
    simpa only [Fintype.prod_bool,↓reduceIte,Bool.false_eq_true,mul_comm] using l)


end
end Linnik2.Cubes.Full

end

/- DisCorrelated -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
open Coupling
variable [Nonempty J] {a b : J → Dom n N} {s t : Input n N m R}

theorem correlated (h : Available Bool n.factorial M m y (σ^(2^Fintype.card Bool)))
    (hs : 0 ≤ σ) (hR : 0 < R)
    (g : Fits Bool n.factorial M m N y (n*2^n.factorial))
    (s t : Input n N m R) (a b : J → Dom n N) :
    |joint (U n.factorial y) a b (s.run M) (t.run M) -
      joint (omegaW n.factorial) a b (s.run M) (t.run M)| ≤ R^2 * σ := by
  simp only [joint,←expect_sub_distrib,←sub_mul]
  rw [expect_comm]
  exact (abs_expect_le _ _).trans
    (expect_le univ_nonempty fun i _ => duo h hs hR g s t (a i) (b i))

omit [NeZero N] in
lemma omegaW_cap (B : ℕ) (x : ZMod (wheel B*N)) : omegaW B x ≤ residueMass B := by
  simp only [omegaW,lift,scale]
  split
  · exact le_rfl
  exact zero_le_one.trans (residue_ge B)


end
end Linnik2.Cubes.Full

end

/- DisFusion -/
section
namespace Linnik2.Cubes.Full
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
open Coupling
variable [Nonempty J] {a b : J → Dom n N} {s t : Input n N m R}
open Model
variable {f g : Dom n N → ℝ} {θ e L A D δ η : ℝ}

/-- Fusion with exact arithmetic weights and two independent-word approximants.
The marginal bounds and the gate error are explicit hypotheses. -/
theorem comparison (h : Available Bool n.factorial M m y (σ^(2^Fintype.card Bool)))
    (hσ : 0 ≤ σ) (hR : 0 < R) (q : Fits Bool n.factorial M m N y (n*2^n.factorial))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hθ : 0 ≤ θ)
    (hgate : pair (shift (-a) (prime y)-f) (Fusion.gate θ ∘ f) ≤ e)
    (hm : pair (shift (-b) (prime y)) (fun x => (g x)^2) ≤ L)
    (h₁ : Controlled (U n.factorial y) a b f (t.run M) A D)
    (h₂ : Controlled (omegaW n.factorial) a b f (t.run M) A D)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hs : size (f-s.run M) ≤ η^2) (ht : size (g-t.run M) ≤ δ^2) :
    θ * pair (prime y) (shift b g) ≤ sqrt (θ*(θ^2/4+e)*L) +
      costFactor (logLevel Bool)*(residueMass n.factorial * pair f (shift (b-a) g) +
        (2*(A*δ+D*η) + R^2*σ)) := by
  have hp (x : Dom n N) : 0 ≤ prime y x := by
    unfold prime
    split
    · exact log_natCast_nonneg _
    exact le_rfl
  exact Coupling.fuse hp hf hg hθ hgate hm (factor_pos _) (fun x => (cover h.1 q x).2)
    (omegaW_cap _) h₁ h₂ ha hd hδ hη hs ht (correlated h hσ hR q s t a b)


end
end Linnik2.Cubes.Full

end

/- QuadGlobal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

def sharp (B y : ℕ) : ZMod (wheel B*N) → ℝ :=
  lift (wheel B) (fun r x => scale B r * steep B y r x)

theorem steep_test [Nonempty I] (h : Words.Strong I B M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Room I B M m N y C)
    (d : I → Fin m → ℕ) (hd : Forms B C d)
    (u : I → ZMod N → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, (steep B y r x-1) * ∏ i, probe M m B (d i) (u i) x| ≤
      R^Fintype.card I * σ := by
  have : NeZero M := ⟨by have := h.1; omega⟩
  exact GridCS.test hs hR (h.2 N C g d hd r) u hu

theorem class_bound [Nonempty I] [Nonempty J]
    (h : Words.Strong I B M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Room I B M m N y C)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R) (r : ℕ) :
    |𝔼 x : ZMod N, (steep B y r x-1) *
      ∏ i, batch M B (d i) (u i) (embed (wheel B) r x)| ≤
      R^Fintype.card I * σ := by
  have ev (i : I) (j : J) (k : Fin m) : 2 ∣ d i j k := (hd (fun _ => j)).even i k
  simp only [batch_embed _ _ (ev _),prod_average,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro z _
  exact steep_test h hs hR g _ (hd z) (fun i => pull r (d i (z i)) (u i))
    (fun i _ => hu i _) r

lemma global_bound [NeZero (wheel B)] (hb : 0 < B) (f : ZMod (wheel B*N) → ℝ) (D : ℝ)
    (h : ∀ r : Fin (wheel B),
      |𝔼 x : ZMod N, (steep B y r.val x-1) * f (embed (wheel B) r.val x)| ≤ D) :
    |𝔼 x, (sharp B y x-omegaW B x) * f x| ≤ D := by
  rw [classes_avg]
  apply (abs_expect_le _ _).trans
  have e : (𝔼 r : Fin (wheel B), scale B r.val * D) = D := by
    rw [←expect_mul,mean_scale hb,one_mul]
  refine le_trans (expect_le_expect ?_) e.le
  intro r _
  simp only [sharp,omegaW,lift_embed _ r.isLt,←mul_sub_one,mul_assoc,←mul_expect,abs_mul,
    abs_of_nonneg (scale_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h r) (scale_nn _ _)

variable [NeZero (wheel B)] [Nonempty I] [Nonempty J]

theorem period_test (hb : 0 < B)
    (h : Words.Strong I B M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Room I B M m N y C)
    (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel B, |v r| ≤ 1) :
    |𝔼 x, (sharp B y x-omegaW B x) * (v (x.val % wheel B) *
      ∏ i, batch M B (d i) (u i) x)| ≤ R^Fintype.card I * σ := by
  apply global_bound hb
  intro r
  simp only [embed_id r.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt,
    mul_left_comm _ (v _),←mul_expect,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv _ r.isLt)).trans
    (class_bound h hs hR g d hd u hu r.val)


theorem deep_test
    (h : Words.Strong I n.factorial M m y (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hR : 0 < R) (g : Room I n.factorial M m N y (n*2^n.factorial))
    (a : I → Fin m → ℕ) (ha : ∀ i k, 0 < a i k) (hc : ∀ i k, a i k ≤ n)
    (u : I → ZMod (wheel n.factorial*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (v : ℕ → ℝ) (hv : ∀ r < wheel n.factorial, |v r| ≤ 1) :
    |𝔼 x, (sharp n.factorial y x-omegaW n.factorial x) * (v (x.val % wheel n.factorial) *
      ∏ i, dyads (M*n.factorial) (a i) (u i) x)| ≤ R^Fintype.card I * σ := by
  have : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  simp only [decompose]
  exact period_test (Nat.factorial_pos n) h hs hR g _ (valid_labels a ha hc) u hu v hv


end
end Linnik2.Cubes.Full.Half

end

/- QuadLengths -/
section
namespace Linnik2.Cubes.Full.Half
open Finset Function Real Filter
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (smoothLength cutoff_size size a smooth_low)

theorem dilation (hW : 1 ≤ W) : Tendsto (fun N : ℕ => W*N) atTop atTop :=
  tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hW) tendsto_id

lemma power_fit (K : ℝ) {s t : ℝ} (hst : s < t) :
    ∀ᶠ N : ℕ in atTop, K*((↑(W*N:ℕ):ℝ)^s) < (N:ℝ)^t := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hst)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_gt_atTop (K*(W:ℝ)^s)] with N hn h
  have hp : 0 < (N:ℝ) := by positivity
  rw [Nat.cast_mul,mul_rpow (by positivity) hp.le,←mul_assoc]
  exact (mul_lt_mul_of_pos_right h (rpow_pos_of_pos hp s)).trans_eq
    ((rpow_add hp (t-s) s).symm.trans (by rw [sub_add_cancel]))

lemma span_capacity (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, 2*X ≤ 2^(span B X^2) := by
  filter_upwards [eventually_ge_atTop 1,(span_grows hb).eventually_ge_atTop 1,
    (span_grows hb).eventually_ge_atTop (6000000*B)] with X hx hm h
  have h₁ := span_lower B X hb hm
  have h₂ : 6000000*(B:ℝ) ≤ span B X := by exact_mod_cast h
  have h₃ : 2 ≤ (span B X:ℝ) := by exact_mod_cast (show 2 ≤ span B X by omega)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (span B X))
  have h₅ := mul_le_mul_of_nonneg_left log_two_gt_d9.le (sq_nonneg (span B X:ℝ))
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_pow]
  nlinarith only [h₁,h₄,h₅,log_two_lt_d9,h₃]


end
end Linnik2.Cubes.Full.Half

end

/- QuadFit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (smoothLength cutoff_size size a smooth_low)

lemma smooth_grows : Tendsto smoothLength atTop atTop := by
  have h : 0 < size a := by norm_num [size,a]
  exact tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop h))

lemma slot_count : Fintype.card (Slot (Vertex Bool)) = 8 := by
  simp only [Slot,Vertex,Fintype.card_prod,Fintype.card_coe,card_powerset,card_univ,
    Fintype.card_bool]
  norm_num

lemma deep_count : 2*exponent (Vertex Bool) = 16384 := by
  simp only [exponent,Fintype.card_finset,Fintype.card_prod,Vertex,
    Fintype.card_coe,card_powerset,card_univ,Fintype.card_bool]
  norm_num

theorem fits (hW : 1 ≤ W) (hB : 0 < B) (C m : ℕ) :
    ∀ᶠ N : ℕ in atTop, Room Bool B (span B (W*N)) m N (smoothLength (W*N)) C := by
  let k := 2*((m+1)*C)
  have u := power_fit (W:=W) (k:ℝ) (by norm_num : (0.05:ℝ) < 1)
  have v := power_fit (W:=W) 1 (by norm_num : (0.99992:ℝ) < 0.99994)
  filter_upwards [(dilation hW).eventually (span_capacity hB),eventually_ge_atTop 1,u,v]
    with N h hn h₁ h₂
  have hx : 1 ≤ W*N := Nat.mul_pos hW hn
  refine ⟨(Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hW)).trans h,?_,?_⟩
  · rw [Fintype.card_bool,← mul_assoc (m+1),← mul_assoc]
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [rpow_one] at h₁
    exact (mul_le_mul_of_nonneg_left (span_level hB hx) (Nat.cast_nonneg k)).trans_lt h₁
  · rw [works,slot_count]
    have H := pow_le_pow_left₀ (Nat.cast_nonneg _) (cutoff_size hx (size a)) 8
    rw [← rpow_mul_natCast (Nat.cast_nonneg _),
      show size a * ((8:ℕ):ℝ) = 0.99992 by norm_num [size,a] ] at H
    rw [one_mul] at h₂
    exact H.trans h₂.le


end
end Linnik2.Cubes.Full.Half

end

/- QuadAsymptotic -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (smoothLength cutoff_size size a smooth_low)

def depth (n N : ℕ) := span n.factorial (wheel n.factorial*N)*n.factorial
def cutoffX (n N : ℕ) := smoothLength (wheel n.factorial*N)

theorem two_tests (hm : 16384 < m) (hs : 0 < σ) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : Bool → Fin m → ℕ, (∀ i k, 0 < a i k) → (∀ i k, a i k ≤ n) →
    ∀ u : Bool → ZMod (wheel n.factorial*N) → ℝ, (∀ i x, |u i x| ≤ R) →
    ∀ v : ℕ → ℝ, (∀ r < wheel n.factorial, |v r| ≤ 1) →
    |𝔼 x, (sharp n.factorial (cutoffX n N) x-omegaW n.factorial x) * (v (x.val % wheel n.factorial) *
      ∏ i, dyads (depth n N) (a i) (u i) x)| ≤ R^2 * σ := by
  have e : 2*exponent (Vertex Bool) < m := deep_count.trans_lt hm
  filter_upwards [strong Bool e (pow_pos hs (2^Fintype.card Bool))] with n h
  obtain ⟨M₀,y₀,hh⟩ := h
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have hl := dilation hw
  filter_upwards [fits hw hb (n*2^n.factorial) m,
    hl.eventually ((span_grows hb).eventually_ge_atTop M₀),
    hl.eventually (smooth_grows.eventually_ge_atTop y₀)] with N hN h₁ h₂
  intro _ a ha hc u hu v hv
  exact deep_test (hh _ h₁ _ h₂) hs.le hR hN a ha hc u hu v hv


end
end Linnik2.Cubes.Full.Half

end

/- SiftStack -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

def blockMean (M k h : ℕ) (f : ZMod X → ℝ) := dyads M (fun _ : Fin k => h) f
def stepMean (M h : ℕ) (f : ZMod X → ℝ) (x : ZMod X) :=
  𝔼 i : Fin M, f (x+((h * 2^(i.val+1) : ℕ):ZMod X))

lemma block_succ (M k h : ℕ) (f : ZMod X → ℝ) :
    blockMean M (k+1) h f = blockMean M k h (stepMean M h f) := by
  funext x
  rw [blockMean,dyads,mean_lead,blockMean,dyads]
  refine expect_congr rfl fun v _ => ?_
  refine expect_congr rfl fun i _ => ?_
  simp only [lead,Fin.sum_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,Nat.cast_add]
  rw [add_comm (↑(h*2^(i.val+1):ℕ) : ZMod X),←add_assoc]

lemma block_zero (M h : ℕ) (f : ZMod X → ℝ) : blockMean M 0 h f = f := by
  funext x
  simp only [blockMean,dyads,Finset.sum_of_isEmpty,Nat.cast_zero,add_zero,
    expect_const univ_nonempty]

lemma block_add (M k m h : ℕ) (f : ZMod X → ℝ) :
    blockMean M (k+m) h f = blockMean M k h (blockMean M m h f) := by
  induction m generalizing f with
  | zero => rw [add_zero,block_zero]
  | succ m ih => rw [←add_assoc,block_succ,ih,block_succ M m]

lemma block_bound [NeZero M] (k h : ℕ) (hf : ∀ x, |f x| ≤ R) (x : ZMod X) :
    |blockMean M k h f x| ≤ R :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hf _)


end
end Linnik2.Cubes.Full.Half

end

/- SiftTrim -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

lemma prefix_eq [NeZero M] (f : ℕ → ℝ) :
    (M:ℝ) * (𝔼 i : Fin M, f i.val) = ∑ j ∈ range M, f j := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range f,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]

lemma prefix_delta [NeZero M] [NeZero m] (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ R)
    (h : m ≤ M) (ha : 2 * (↑(M-m:ℕ):ℝ) * R ≤ ε * M) :
    |(𝔼 i : Fin M, f i.val) - (𝔼 i : Fin m, f i.val)| ≤ ε := by
  let A := 𝔼 i : Fin m, f i.val
  have hc : |A| ≤ R := (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hf _)
  have ht : (M:ℝ) = (m:ℝ) + ↑(M-m:ℕ) := by exact_mod_cast (Nat.add_sub_of_le h).symm
  have hr : (M:ℝ) * ((𝔼 i : Fin M, f i.val)-A) =
      ∑ j ∈ range (M-m), (f (m+j)-A) := by
    rw [mul_sub,prefix_eq,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    have e := sum_range_add f m (M-m)
    rw [Nat.add_sub_of_le h,←prefix_eq (M:=m)] at e
    rw [e,ht]
    unfold A
    ring
  have he : |∑ j ∈ range (M-m), (f (m+j)-A)| ≤ 2*↑(M-m:ℕ)*R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range (M-m), (R+R) :=
        sum_le_sum fun j _ => (abs_sub _ _).trans (add_le_add (hf _) hc)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];ring
  rw [←hr,abs_mul,abs_of_nonneg (Nat.cast_nonneg M)] at he
  exact le_of_mul_le_mul_left (he.trans (ha.trans_eq (mul_comm _ _))) (Nat.cast_pos.mpr (NeZero.pos M))

lemma step_bound [NeZero M] (h : ℕ) (hf : ∀ x, |f x| ≤ R) (x : ZMod X) :
    |stepMean M h f x| ≤ R :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hf _)


end
end Linnik2.Cubes.Full.Half

end

/- SiftLipschitz -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

lemma block_change [NeZero M] (k h : ℕ) (hfg : ∀ x, |f x-g x| ≤ ε) (x : ZMod X) :
    |blockMean M k h f x - blockMean M k h g x| ≤ ε := by
  rw [blockMean,blockMean,dyads,dyads,←expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hfg _)

lemma block_delta [NeZero M] [NeZero m] (h k : ℕ) (hf : ∀ i, |f i| ≤ R)
    (hm : m ≤ M) (ha : 2 * (↑(M-m:ℕ):ℝ) * R ≤ ε * M) (x : ZMod X) :
    |blockMean M k h f x - blockMean m k h f x| ≤ k*ε := by
  induction k generalizing f with
  | zero => simp only [block_zero,sub_self,abs_zero,Nat.cast_zero,zero_mul,le_refl]
  | succ k ih =>
    have h₁ (y : ZMod X) : |stepMean M h f y - stepMean m h f y| ≤ ε :=
      prefix_delta (fun i => f (y+((h * 2^(i+1) : ℕ):ZMod X))) (fun _ => hf _) hm ha
    rw [block_succ,block_succ]
    exact (abs_sub_le _ (blockMean m k h (stepMean M h f) x) _).trans
      ((add_le_add (ih (step_bound h hf)) (block_change k h h₁ x)).trans_eq
        (by rw [Nat.cast_succ,add_mul,one_mul]))

lemma span_compare (hb : 0 < B) (X : ℕ) :
    span B X * B ≤ span 1 X ∧ span 1 X - span B X * B ≤ B := by
  rw [span_exact,span_exact,Nat.div_one]
  exact ⟨Nat.div_mul_le_self _ _,by
    have h := Nat.mod_add_div (Nat.log 2 X / 20) B
    rw [mul_comm B] at h
    have he := Nat.mod_lt (Nat.log 2 X / 20) hb
    omega⟩


end
end Linnik2.Cubes.Full.Half

end

/- QuadPulse -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators Topology
noncomputable section

variable {B z N y W : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
variable {r : ℕ}

lemma basis_eq (A : Finset (band B y).Idx) (x : ZMod N) :
    basis (band B y).muler (target B y r) (sample (band B y).num x) A =
      wave (modOf (band B y) A) (r+wheel B*x.val:ℕ) := by
  rw [basis,clean_chi (modOf_free _ _),Ram.chi,prime_factors,
    prod_image (show Set.InjOn (band B y).num A from fun _ _ _ _ e => Subtype.ext e)]
  exact prod_congr rfl fun p _ => column_eq p x

def clear (B y : ℕ) := pulse (cleanSet B y) (fun _ => 1)

theorem polynomial_eq (x : ZMod N) :
    poly (band B y).muler (divisors (band B y).num y)
      (target B y r) (sample (band B y).num x) = clear B y (r+wheel B*x.val:ℕ) := by
  rw [poly,clear,pulse,←image_mod,sum_image (modOf_inj _).injOn]
  simp only [one_mul,basis_eq]

theorem steep_eq (x : ZMod N) :
    Words.steep B y r x = clear B y (r+wheel B*x.val:ℕ)^2 / TZPS.sqfHarmonic (wheel B) y := by
  rw [Words.steep,Band.tilt,squareWeight,polynomial_eq,mass_id]


end
end Linnik2.Cubes.AP

end

/- QuadHub -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators Topology
noncomputable section

variable {B z N y W : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
variable {r d q : ℕ}

def hub (W : ℕ) := W.primeFactors.powerset.image Ram.mass

lemma hub_iff (hw : 0 < W) : d ∈ hub W ↔ Squarefree d ∧ d ∣ W := by
  constructor
  · intro h
    obtain ⟨A,e,rfl⟩ := mem_image.mp h
    have hh := mem_powerset.mp e
    have he := (good_pf W).sub hh
    have g : (Ram.mass A).primeFactors = A := Nat.primeFactors_prod he
    have a := Nat.squarefree_prod_primeFactors (Ram.mass A)
    rw [g] at a
    exact ⟨a,(Ram.mass_dvd hh).trans (Nat.prod_primeFactors_dvd W)⟩
  rintro ⟨h,hd⟩
  refine mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr ?_,Nat.prod_primeFactors_of_squarefree h⟩
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.dvd_of_mem_primeFactors hp).trans hd,hw.ne'⟩

lemma hub_sum (W n : ℕ) : pulse (hub W) (fun _ => 1) n =
    ∏ p ∈ W.primeFactors, (1 + Ram.c p n) := by
  have e : Set.InjOn Ram.mass W.primeFactors.powerset :=
    fun _ he _ hf => Ram.good_inj ((good_pf W).sub (mem_powerset.mp he))
      ((good_pf W).sub (mem_powerset.mp hf))
  rw [pulse,hub,sum_image e,prod_one_add]
  refine sum_congr rfl fun A hA => ?_
  have hh : (Ram.mass A).primeFactors = A :=
    Nat.primeFactors_prod ((good_pf W).sub (mem_powerset.mp hA))
  have a := Nat.squarefree_prod_primeFactors (Ram.mass A)
  rw [hh] at a
  rw [one_mul,clean_chi (show Squarefree (Ram.mass A) from a),hh]
  rfl


end
end Linnik2.Cubes.AP

end

/- QuadExtend -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators Topology
noncomputable section

variable {B z N y W : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
variable {r d q : ℕ}

def join (a : ℕ × ℕ) := a.1*a.2
def enlarged (B y : ℕ) := (hub (wheel B) ×ˢ cleanSet B y).image join

lemma pair_coprime (hb : 0 < B) (hd : d ∈ hub (wheel B)) (hq : q ∈ cleanSet B y) :
    d.Coprime q :=
  Nat.Coprime.of_dvd_left ((hub_iff (wheel_pos hb)).mp hd).2 (mem_filter.mp hq).2.2.symm

lemma join_inj (hb : 0 < B) :
    Set.InjOn join (hub (wheel B) ×ˢ cleanSet B y : Finset (ℕ × ℕ)) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
  change a*b = c*d at e
  obtain ⟨ha,hb'⟩ := mem_product.mp ha
  obtain ⟨hc,hd⟩ := mem_product.mp hc
  have e₁ : a ∣ c := (pair_coprime hb ha hd).dvd_of_dvd_mul_right (e ▸ dvd_mul_right a b)
  have e₂ : c ∣ a := (pair_coprime hb hc hb').dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right c d)
  have h := Nat.dvd_antisymm e₁ e₂
  have t := ((hub_iff (wheel_pos hb)).mp ha).1.ne_zero
  exact Prod.ext h (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero t) (e.trans (by rw [h])))

lemma extended_eq (hb : 0 < B) (n : ℕ) :
    pulse (enlarged B y) (fun _ => 1) n =
      pulse (hub (wheel B)) (fun _ => 1) n * clear B y n := by
  rw [enlarged,clear,pulse,pulse,pulse,sum_image (join_inj hb),sum_product,sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b h => ?_
  simp only [one_mul,join,wave_mul (pair_coprime hb ha h),Pi.mul_apply]


end
end Linnik2.Cubes.AP

end

/- QuadRange -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators Topology
noncomputable section

variable {B z N y W : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
variable {r d q : ℕ}

def fullSet (y : ℕ) := (Icc 1 y).filter Squarefree
def rim (B y : ℕ) := enlarged B y \ fullSet y

lemma expand_inside (hb : 0 < B) : fullSet y ⊆ enlarged B y := by
  intro d hd
  obtain ⟨e,h⟩ := mem_filter.mp hd
  let W := wheel B
  have ha := Nat.gcd_dvd_left d W
  have he := Nat.div_dvd_of_dvd ha
  have h' : Squarefree (d/d.gcd W) := h.squarefree_of_dvd he
  refine mem_image.mpr ⟨(d.gcd W,d/d.gcd W),mem_product.mpr ⟨?_,?_⟩,Nat.mul_div_cancel' ha⟩
  · exact (hub_iff (wheel_pos hb)).mpr ⟨h.squarefree_of_dvd ha,Nat.gcd_dvd_right _ _⟩
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero h'.ne_zero,
      (Nat.div_le_self ..).trans (mem_Icc.mp e).2⟩,h',Nat.coprime_div_gcd_of_squarefree h⟩

lemma expand_outside (hb : 0 < B) : enlarged B y ⊆ fullSet (wheel B*y) := by
  intro d hd
  obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hd
  obtain ⟨hu,hv⟩ := mem_product.mp h
  have e := (hub_iff (wheel_pos hb)).mp hu
  have a := mem_filter.mp hv
  have b : Squarefree (u*v) := (Nat.squarefree_mul (pair_coprime hb hu hv)).mpr ⟨e.1,a.2.1⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero b.ne_zero,
    Nat.mul_le_mul (Nat.le_of_dvd (wheel_pos hb) e.2) (mem_Icc.mp a.1).2⟩,b⟩

lemma thin (hb : 0 < B) : rim B y ⊆ Ioc y (wheel B*y) := by
  intro d hd
  obtain ⟨he,h⟩ := mem_sdiff.mp hd
  obtain ⟨a,b⟩ := mem_filter.mp (expand_outside hb he)
  obtain ⟨hl,hu⟩ := mem_Icc.mp a
  exact mem_Ioc.mpr ⟨lt_of_not_ge fun e => h (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,e⟩,b⟩),hu⟩


end
end Linnik2.Cubes.AP

end

/- QuadHubMass -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators Topology
noncomputable section

variable {B z N y W : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
variable {r d q : ℕ}

lemma hub_unit (n W : ℕ) (hc : W.Coprime n) :
    pulse (hub W) (fun _ => 1) n = Shell.euler W.primeFactors := by
  rw [hub_sum,Shell.euler]
  apply prod_congr rfl
  intro p hp
  have hd := Nat.prime_of_mem_primeFactors hp
  have he := hd.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) hc)
  rw [Ram.c_val hd,Int.cast_natCast]
  simp only [ZMod.natCast_eq_zero_iff,he,↓reduceIte]
  have ha : 2 ≤ (p:ℝ) := by exact_mod_cast hd.two_le
  have ht : (p:ℝ) - 1 ≠ 0 := by linarith
  have hp' : (p:ℝ) ≠ 0 := by linarith
  unfold Shell.factor
  field_simp
  ring

lemma hub_zero (n W : ℕ) (hw : 0 < W) (hc : ¬W.Coprime n) :
    pulse (hub W) (fun _ => 1) n = 0 := by
  rw [hub_sum]
  obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  apply prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hd,hw.ne'⟩)
  simp only [Ram.c_val hp,Int.cast_natCast,ZMod.natCast_eq_zero_iff,he,↓reduceIte,add_neg_cancel]

lemma hub_value (hb : 0 < B) (n : ℕ) :
    pulse (hub (wheel B)) (fun _ => 1) n = Full.scale B n := by
  rw [Full.scale]
  split
  · next h => exact hub_unit _ _ h
  · next h => exact hub_zero _ _ (wheel_pos hb) h


end
end Linnik2.Cubes.AP

end

/- GramTiny -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

def rounding (C : ℝ) (R : ℕ) := 2 * (C*((R:ℝ)*(1+log R)^2))^2

lemma log_small : ∀ᶠ X : ℕ in atTop, (log X)^4 ≤ (X:ℝ)^(0.05:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.05)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hh.eventually_lt_const zero_lt_one] with X hx h
  simp only [Function.comp_apply, Real.rpow_natCast] at h
  exact ((div_lt_one (by positivity)).mp h).le

theorem tiny (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, rounding C (limit X) ≤ ε * X := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00038)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,log_small,h.eventually_ge_atTop (32*C^2/ε)] with X H hl hm
  have hp : 0 < (X:ℝ) := by exact_mod_cast H.pos
  have hr : 0 < (limit X:ℝ) := by exact_mod_cast (by have := H.lower;omega : 0 < limit X)
  have ha := log_le_log hr (Nat.cast_le.mpr (H.lengths.2.1.trans H.length_le))
  have hh : (1+log (limit X))^4 ≤ 16 * (log X)^4 :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg _))
      (by linarith [H.log] : 1+log (limit X) ≤ 2*log X) 4).trans_eq (by ring)
  have hb : (limit X:ℝ) ≤ (X:ℝ)^(0.47481:ℝ) := by
    rw [show (0.47481:ℝ) = 0.4748 + 0.00001 by norm_num]
    exact ceiling_size H.pos H.log (by norm_num)
  have hc : 32*C^2 ≤ ε * (X:ℝ)^(0.00038:ℝ) := by
    rw [mul_comm ε];exact (div_le_iff₀ he).mp hm
  calc
    _ = 2*C^2*(limit X:ℝ)^2*(1+log (limit X))^4 := by unfold rounding;ring
    _ ≤ 2*C^2*((X:ℝ)^(0.47481:ℝ))^2*(16*(X:ℝ)^(0.05:ℝ)) := by
      apply mul_le_mul _ (hh.trans (mul_le_mul_of_nonneg_left hl (by norm_num))) (by positivity)
        (by positivity)
      gcongr
    _ = 32*C^2*((X:ℝ)^(0.99962:ℝ)) := by
      rw [← rpow_mul_natCast hp.le,show (0.99962:ℝ) = 0.47481*((2:ℕ):ℝ)+0.05 by norm_num,
        rpow_add hp]
      ring
    _ ≤ ε * (X:ℝ)^(0.00038:ℝ) * (X:ℝ)^(0.99962:ℝ) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [mul_assoc,← rpow_add hp,show (0.00038:ℝ)+0.99962 = 1 by norm_num,rpow_one]


end
end Linnik2.Skew.Band.Mean

end

/- GramProfit -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

lemma tick_eq (j X q : ℕ) : weight j * tick j X q =
    (weight j / log X) * score (chosen j (log X)) q := by
  rw [div_mul_eq_mul_div,mul_div_assoc]
  unfold tick tally score rowWt
  rw [sum_div]
  congr 1
  exact sum_congr rfl fun p _ => by split <;> simp

def reward (q : ℕ) (a : ℝ) := mu q * (2*a - a^2)

theorem reward_eq (hj : j ≤ 75) (hx : 1 ≤ X) :
    (∑ q ∈ mask j X, reward q (profile j X q)) / log X =
    baseGain (log X) + ∑ i ∈ range j, bandGain i (log X) := by
  induction j with
  | zero =>
    change (∑ q ∈ mask 0 X, reward q 1) / log X = _
    have e (q : ℕ) : reward q 1 = mu q := by unfold reward; ring
    simp only [mask,below_first,e,range_zero,sum_empty,add_zero]
    rfl
  | succ j ih =>
    rw [split_step hj hx,add_div,ih (by omega),sum_range_succ,←add_assoc]
    congr 1
    simp only [reward,tick_eq]
    rfl

theorem profile_gain (hx : 1 ≤ X) :
    (2*worth (mask 75 X) (profile 75 X) - gram (mask 75 X) (profile 75 X))/log X =
      totalGain (log X) := by
  rw [totalGain,←reward_eq le_rfl hx,worth,gram,mul_sum,←sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun q _ => by unfold reward; ring


end
end Linnik2.Skew.Band.Mean

end
