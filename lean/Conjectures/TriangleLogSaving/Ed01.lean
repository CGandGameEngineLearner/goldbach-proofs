import Conjectures.TriangleLogSaving.Ed04

-- SPDX-License-Identifier: Apache-2.0
-- Uses the verified sieve estimates of rtchou67 (Dg03) and the
-- binomial identities and interval definitions of liusongtang98 (Ed04).
-- See sub_478a831c9fd7d209545df047d258f009 and sub_55f99318454cb997e65324dfe548eb14.

namespace FixedOccupancy
open Dg03 Finset Filter
open scoped Classical
noncomputable section

/-! A reduction with uniform losses. The large sieve input, the upper
sieve, and the asymptotic scale come from the verified Dg03 modules.
The short central interval and the totient estimate are from Ed04. -/

lemma middle_le {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ} (s : Setup N J ν) :
    8 * (scale J / (R N : ℝ)^103) ≤
      ((primes J.card).card : ℝ) * (4 * (4 * (N:ℝ) / (W N:ℝ))) := by
  have hr := s.rp
  have hl := s.lp
  have hw : (0:ℝ) < W N := by
    rw [W, Nat.cast_mul, Nat.cast_pow]
    positivity
  have hm : 8 * ((J.card : ℝ) / (R N : ℝ)^103) ≤ 4 * (4 * (N:ℝ) / (W N:ℝ)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hw, W]
    push_cast
    calc
      _ = 8 * R N * ((J.card:ℝ) * (L N:ℝ)^2) := by ring
      _ ≤ 8 * R N * (2 * N * (R N:ℝ)^100) :=
        mul_le_mul_of_nonneg_left s.Mbound (by positivity)
      _ = 4 * (4 * (N:ℝ)) * (R N : ℝ)^101 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [s.r]) (by decide : (101:ℕ) ≤ 103))
        (by positivity)
  calc
    _ = ((primes J.card).card : ℝ) * (8 * ((J.card:ℝ) / (R N : ℝ)^103)) := by
      unfold scale
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

lemma estimates (E : Finset ℕ → ℕ → ℝ) (t : ℕ)
    (hs : ∀ (J : Finset ℕ) p, p ∈ primes J.card → E J p ≤ 4 * J.card)
    (hd : ∀ {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}, Setup N J ν → Mixing N ν → t ≤ K N →
      (∑ p ∈ primes J.card, E J p) ≤ 8 * (scale J / (R N : ℝ)^103)) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (∑ p ∈ primes (Ed04.JJ N).card, E (Ed04.JJ N) p) ≤
       ε * (primes (Ed04.JJ N).card).card * ((N:ℝ)/(Real.log N)^2) *
        ((N:ℝ)/Nat.totient N) := by
  intro ε hε
  obtain ⟨n₁, h₁⟩ := Dg03.brun
  obtain ⟨n₂, h₂⟩ := Dg03.mix
  obtain ⟨m₀, hp⟩ := prime_mass
  obtain ⟨r, hr⟩ := exists_nat_gt (64 / ε)
  obtain ⟨T, ht⟩ := eventually_atTop.mp large_eventually
  obtain ⟨V, hv⟩ := eventually_atTop.mp (R_top.eventually (eventually_ge_atTop r))
  obtain ⟨Z, hz⟩ := eventually_atTop.mp (K_top.eventually (eventually_ge_atTop t))
  refine ⟨8+n₁+n₂+m₀^2+T+V+Z, by omega, ?_⟩
  intro N hN _
  let J := Ed04.JJ N
  have u := ht N (by omega)
  have he : 64 ≤ ε * (R N : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hr).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hv N (by omega))) hε.le)
  have hmain : (∑ p ∈ primes J.card, E J p) ≤
      ((primes J.card).card : ℝ) * (4 * (4 * (N:ℝ) / (W N:ℝ))) := by
    by_cases big : N ≤ J.card * W N
    · obtain ⟨ν, hν, hrough⟩ := h₁ N (by omega)
      have hsub : J ⊆ X N := by
        intro x hx
        obtain ⟨ha,hb,_⟩ := Ed04.mem_JJ_iff.mp hx
        exact mem_Icc.mpr ⟨ha,by omega⟩
      have hlow : ∀ x ∈ J, 1 ≤ dens N * ν x := by
        intro x hx
        obtain ⟨ha, hb, _, _, hc, hd'⟩ := Ed04.mem_JJ_iff.mp hx
        have hνx := hrough x (mem_Icc.mpr ⟨ha,hb⟩) hc hd'
        have := u.rp
        have := u.lp
        rw [Dg03.dens, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
        exact (div_le_iff₀ (by positivity)).mp hνx |>.trans (mul_comm _ _).le
      have s := Setup_of_pool u hν hsub hlow big (hp J.card (u.sqrt_le big (by omega)))
      exact (hd s (h₂ N (by omega) ν hν) (hz N (by omega))).trans (middle_le s)
    · have hw : (0:ℝ) < W N := by
        rw [W, Nat.cast_mul, Nat.cast_pow]
        exact mul_pos u.rp (pow_pos u.lp _)
      have hM : (J.card:ℝ) ≤ (N:ℝ) / (W N:ℝ) := by
        rw [le_div_iff₀ hw]
        exact_mod_cast (not_le.mp big).le
      calc
        _ ≤ ∑ _p ∈ primes J.card, 4 * (J.card:ℝ) := sum_le_sum (hs J)
        _ = ((primes J.card).card:ℝ) * (4 * J.card) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [mul_div_assoc]
          linarith [div_nonneg u.np.le hw.le]
  calc
    _ ≤ _ := hmain
    _ ≤ ((primes J.card).card:ℝ) * (ε * N / Real.log N ^ 2) :=
      mul_le_mul_of_nonneg_left (log_finish u hε he) (Nat.cast_nonneg _)
    _ = ε * (primes J.card).card * ((N:ℝ)/(Real.log N)^2) := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Ed04.totient_ratio_ge_one (by omega : 1 ≤ N))

/-! The alternating binomial sum detects zero. Keeping k terms
introduces at most the first omitted binomial coefficient. -/

lemma detect_zero (n k : ℕ) (hk : 1 ≤ k) :
    |(if n = 0 then (1:ℝ) else 0) -
      ∑ i ∈ range k, (-1:ℝ)^i * (n.choose i:ℝ)| ≤ (n.choose k:ℝ) := by
  rcases n with _ | n
  · have hz : (∑ i ∈ range k, (-1:ℝ)^i * ((0:ℕ).choose i:ℝ)) = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hk)]
      · simp
      · intro i _ hi
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
    rw [hz]
    simp
  · rw [ite_eq_right (Nat.succ_ne_zero _), zero_sub, abs_neg,
       Ed04.alt_choose_real (by omega) hk, abs_mul, abs_pow, abs_neg, abs_one,
       one_pow, one_mul, Nat.abs_cast]
    apply Nat.cast_le.mpr
    obtain _ | k := k
    · omega
    · simp only [Nat.succ_sub_one, Nat.choose_succ_succ]
      omega

variable {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}

set_option maxRecDepth 4096 in
lemma factorial_tail (s : Setup N J ν) :
    (3:ℝ)^(K N) * scale J / ((K N).factorial : ℝ) ≤ scale J / (R N : ℝ)^110 := by
  rw [div_le_div_iff₀ (by positivity) (pow_pos s.rp _)]
  calc
    _ = scale J * ((R N:ℝ)^110 * 3^(K N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s.fac s.scale_pos.le

lemma coefficient_budget (s : Setup N J ν) {w : ℝ}
    (hw : w ≤ (R N:ℝ)^4) :
    w * (scale J / C N) ≤ scale J / (R N:ℝ)^110 := by
  have hr := s.rp
  rw [← mul_div_assoc, div_le_div_iff₀ s.cp (pow_pos hr _)]
  have hu : w * (R N:ℝ)^110 ≤ C N := by
    apply (mul_le_mul_of_nonneg_right hw (by positivity : (0:ℝ) ≤ (R N:ℝ)^110)).trans
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by linarith [s.r]) (by decide : 4+110 ≤ (1000:ℕ))).trans s.cbig
  calc
    _ = scale J * (w * (R N:ℝ)^110) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu s.scale_pos.le

set_option maxRecDepth 4096 in
lemma release_bound (s : Setup N J ν) :
    scale J / (R N:ℝ)^110 ≤ scale J / (R N:ℝ)^103 :=
  div_le_div_of_nonneg_left s.scale_pos.le (pow_pos s.rp 103)
    (pow_le_pow_right₀ (by linarith [s.r]) (by decide : (103:ℕ) ≤ 110))

/-! A nonnegative periodic sum over the ambient interval differs
from the expected number of periods by at most one complete period. -/

lemma one_period {p : ℕ} (f : ℕ → ℝ) (hp : 0 < p)
    (hn : ∀ a, 0 ≤ f a) (per : ∀ a, f (p+a) = f a) (v : ℕ) :
    |(∑ x ∈ X v, f x) - (v:ℝ) / p * ∑ a ∈ range p, f a| ≤ ∑ a ∈ range p, f a := by
  let T (n : ℕ) := ∑ i ∈ range n, f (i+1)
  have ht : (∑ x ∈ X v, f x) = T v := by
    symm
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (by intros; rfl)
    · intro i hi
      exact mem_Icc.mpr ⟨by omega, mem_range.mp hi⟩
    · intro i _ j _ he
      omega
    · intro i hi
      have hi' := mem_Icc.mp hi
      exact ⟨i-1, mem_range.mpr (by omega), by omega⟩
  have hcyc : (∑ a ∈ range p, f a) = T p := by
    have h := sum_range_succ' f p
    rw [sum_range_succ, show f p = f 0 by simpa using per 0] at h
    exact add_right_cancel h
  rw [ht, hcyc]
  have hnn (n : ℕ) : 0 ≤ T n := sum_nonneg fun _ _ => hn _
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  clear ht
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hv : v < p
    · have hu : T v ≤ T p := sum_le_sum_of_subset_of_nonneg
        (range_mono hv.le) fun _ _ _ => hn _
      have hd : (v:ℝ) / p ≤ 1 := (div_le_one hp').mpr (by exact_mod_cast hv.le)
      have he := mul_le_of_le_one_left (hnn p) hd
      have hz : 0 ≤ (v:ℝ) / p * T p := mul_nonneg (by positivity) (hnn p)
      rw [abs_le]
      constructor <;> linarith [hnn v]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hv)
      have hT : T (p+r) = T p + T r := by
        unfold T
        rw [sum_range_add]
        simp only [add_assoc, per]
      rw [hT, Nat.cast_add, add_div, div_self hp'.ne',
        show T p + T r - (1 + (r:ℝ) / p) * T p = T r - (r:ℝ) / p * T p by ring]
      exact ih r (by omega)

def aSum (J : Finset ℕ) (p j : ℕ) :=
  ∑ a ∈ range p, D j (m J p a)

lemma aSum_zero (J : Finset ℕ) (p : ℕ) : aSum J p 0 = (p:ℝ) := by
  simp [aSum, D_zero]

lemma aSum_nonneg (J : Finset ℕ) (p j : ℕ) : 0 ≤ aSum J p j :=
  sum_nonneg fun _ _ => D_nonneg _ _

lemma aSum_succ (J : Finset ℕ) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    aSum J p (j+1) = ∑ x ∈ J, D j (U J p x).card := by
  unfold aSum
  simp only [full_mass, H, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (x % p) (mem_range.mpr (Nat.mod_lt x hp))]
  · simp
  · intro a ha ne
    rw [Nat.mod_eq_of_lt (mem_range.mp ha), ite_eq_right (Ne.symm ne)]

lemma aSum_one (J : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    aSum J p 1 = (J.card:ℝ) := by
  rw [aSum_succ J hp 0]
  simp [D_zero]

lemma aSum_mass (s : Setup N J ν) (j : ℕ) :
    (∑ p ∈ primes J.card, aSum J p (j+1)) = mass J j :=
  sum_congr rfl fun _ hp => aSum_succ J (s.prime hp).2.2.pos j

/-! Counting with a distinguished point from the whole interval
has two corrections. The last period may be incomplete and every
point of J deletes itself from its own class. -/

def pool (J : Finset ℕ) (N p j : ℕ) :=
  ∑ x ∈ X N, D j (U J p x).card

lemma delete_ambient (hs : J ⊆ X N) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    (∑ x ∈ X N, D (j+1) (m J p x)) = pool J N p (j+1) +
      ((j:ℝ)+1) * aSum J p (j+1) := by
  have he (x : ℕ) : D (j+1) (m J p x) - D (j+1) (U J p x).card =
      if x ∈ J then ((j:ℝ)+1) * D j (U J p x).card else 0 := by
    by_cases hx : x ∈ J
    · rw [ite_eq_left hx, U_card hx p, D_succ_arg, Ed04.D_succ_eq]
      ring
    · have hx' : x ∉ H J p x := fun h => hx (Hsub _ _ _ h)
      rw [ite_eq_right hx, U, erase_eq_of_notMem hx', m, sub_self]
  have hf : (X N).filter (· ∈ J) = J := by
    ext x
    exact mem_filter.trans ⟨And.right, fun hx => ⟨hs hx,hx⟩⟩
  rw [← sub_eq_iff_eq_add', pool, ← sum_sub_distrib]
  simp_rw [he]
  rw [← sum_filter, hf, ← mul_sum, aSum_succ J hp j]

lemma ambient_error (hs : J ⊆ X N) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    |pool J N p (j+1) - (N:ℝ) / p * aSum J p (j+1)| ≤
      ((j:ℝ)+2) * aSum J p (j+1) := by
  have hf (x : ℕ) : D (j+1) (m J p (p+x)) = D (j+1) (m J p x) := by
    simp [m, H]
  have hv := one_period (fun x => D (j+1) (m J p x)) hp (fun _ => D_nonneg _ _) hf N
  rw [delete_ambient hs hp] at hv
  change |pool J N p (j+1) + ((j:ℝ)+1) * aSum J p (j+1) -
    (N:ℝ) / p * aSum J p (j+1)| ≤ aSum J p (j+1) at hv
  have ht := mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (aSum_nonneg J p (j+1))
  rw [abs_le] at hv ⊢
  constructor <;> linarith

lemma sum_shift (s : Setup N J ν) (hmix : Mixing N ν) {j : ℕ} (hj : j+1 ≤ K N) :
    (∑ p ∈ primes J.card,
      |aSum J p (j+2) - (J.card:ℝ) * (pool J N p (j+1) / N)|) ≤ scale J / C N := by
  let e (p : ℕ) := aSum J p (j+2) - (J.card:ℝ) * (pool J N p (j+1) / N)
  let w (p : ℕ) : ℝ := if 0 ≤ e p then 1 else -1
  let g := total J j (fun _ => 1) w
  have hw : bounded (primes J.card) w := by intro p _; unfold w; split <;> norm_num
  have hg : (∑ p ∈ primes J.card, w p * aSum J p (j+2)) = ∑ x ∈ J, g x := by
    simp only [g, total, row_one]
    rw [sum_comm (s := J)]
    refine sum_congr rfl fun p hp => ?_
    rw [aSum_succ J (s.prime hp).2.2.pos (j+1), mul_sum]
  have ha : (∑ p ∈ primes J.card, w p * (pool J N p (j+1) / N)) = avg N g := by
    simp only [g, avg, total, row_one, pool, ← mul_div_assoc, ← Finset.sum_div, mul_sum]
    rw [sum_comm (s := X N)]
  calc
    _ = ∑ p ∈ primes J.card, w p * e p := by
      refine sum_congr rfl fun p _ => ?_
      change |e p| = w p * e p
      unfold w
      split
      · next h => rw [abs_of_nonneg h, one_mul]
      · next h => rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
    _ = ∑ x ∈ J, ctr N g x := by
      simp only [e, mul_sub, mul_left_comm (w _) (J.card:ℝ), sum_sub_distrib,
        ← mul_sum, hg, ha, ctr, sum_const, nsmul_eq_mul]
    _ ≤ _ := (sum_le_sum fun x _ => le_abs_self (ctr N g x)).trans
        (centering s hmix hj (a := fun _ => 1) (fun _ _ => by norm_num) hw)

/-! A recurrence with an absolute error summed over the primes.
The test signs are allowed to depend on the prime, even when two
successive moments come from very different residue classes. -/

lemma three_le (u : Large N) {j : ℕ} (hj : j ≤ K N) :
    (3:ℝ)^j ≤ C N := by
  unfold C
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by linarith [u.r] : (3:ℝ) ≤ R N) j).trans
    (pow_le_pow_right₀ (by linarith [u.r]) (by omega))

set_option maxRecDepth 4096 in
lemma mesh (s : Setup N J ν) {j : ℕ} (hj : j+1 ≤ K N) :
    (J.card:ℝ) / N * ((j:ℝ)+2) * (3^j * scale J) ≤ scale J / C N := by
  have hc := s.cp
  have hl := s.lp
  have hn := s.np
  have hr := s.rp
  have hjr : (j:ℝ)+2 ≤ R N := by
    exact_mod_cast (show j+2 ≤ R N by have := s.kg; omega)
  have hg : (2:ℝ) * (R N : ℝ)^100 * ((j:ℝ)+2) * 3^j * C N ≤ (L N:ℝ)^2 := by
    have hr' : (R N:ℝ)^100 ≤ C N :=
      (pow_le_pow_right₀ (by linarith [s.r]) (by decide : (100:ℕ) ≤ 1000)).trans s.cbig
    have hj' := hjr.trans s.rc
    have h3 := three_le s.toLarge (show j ≤ K N by omega)
    have h2 : (2:ℝ) ≤ C N := by linarith [s.c]
    calc
      _ ≤ C N * C N * C N * C N * C N := by gcongr
      _ = C N ^ 5 := by ring
      _ ≤ C N ^ 100 := pow_le_pow_right₀ (by linarith [s.c]) (by decide)
      _ ≤ _ := s.cg.trans (le_self_pow₀ (by linarith [s.l]) (by decide : (2:ℕ) ≠ 0))
  have hmid : (J.card:ℝ) * ((j:ℝ)+2) * 3^j * C N ≤ N := by
    apply le_of_mul_le_mul_right _ (pow_pos hl 2)
    calc
      _ = ((J.card:ℝ) * (L N:ℝ)^2) * (((j:ℝ)+2)*3^j*C N) := by ring
      _ ≤ (2*N*(R N:ℝ)^100) * (((j:ℝ)+2)*3^j*C N) :=
        mul_le_mul_of_nonneg_right s.Mbound (by positivity)
      _ = (N:ℝ) * (2 * (R N : ℝ)^100 * ((j:ℝ)+2) * 3^j * C N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hn.le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hn hc]
  calc
    _ = scale J * ((J.card:ℝ) * ((j:ℝ)+2) * 3^j * C N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmid s.scale_pos.le

def rate (J : Finset ℕ) (p : ℕ) := (J.card:ℝ) / p

lemma step (s : Setup N J ν) (hmix : Mixing N ν) {j : ℕ} (hj : j+1 ≤ K N) :
    (∑ p ∈ primes J.card,
      |aSum J p (j+2) - rate J p * aSum J p (j+1)|) ≤ 2 * (scale J / C N) := by
  let w : ℝ := (J.card:ℝ) / N
  have hw : 0 ≤ w := by unfold w; positivity
  have hn := s.np
  have h (p : ℕ) (hp : p ∈ primes J.card) :
      |aSum J p (j+2) - rate J p * aSum J p (j+1)| ≤
        |aSum J p (j+2) - (J.card:ℝ) * (pool J N p (j+1) / N)| +
        w * ((j:ℝ)+2) * aSum J p (j+1) := by
    have hp' := (s.prime hp).2.2.pos
    apply (abs_sub_le _ ((J.card:ℝ) * (pool J N p (j+1) / N)) _).trans
    apply add_le_add le_rfl
    have he : (J.card:ℝ) * (pool J N p (j+1) / N) - rate J p * aSum J p (j+1) =
        w * (pool J N p (j+1) - (N:ℝ) / p * aSum J p (j+1)) := by
      unfold rate w
      have : (0:ℝ) < p := by exact_mod_cast hp'
      field_simp
    rw [he, abs_mul, abs_of_nonneg hw, mul_assoc w]
    exact mul_le_mul_of_nonneg_left (ambient_error s.sub hp' j) hw
  apply (sum_le_sum h).trans
  rw [sum_add_distrib, ← mul_sum, aSum_mass s, two_mul]
  exact add_le_add (sum_shift s hmix hj)
    ((mul_le_mul_of_nonneg_left (mass_bound s hmix (by omega : j ≤ K N))
      (by positivity : 0 ≤ w * ((j:ℝ)+2))).trans (mesh s hj))

/-! The target factorial moments satisfy the same recurrence
without the remainder. Its multiplier is between zero and one. -/

lemma rate_bounds (J : Finset ℕ) {p : ℕ} (hp : p ∈ primes J.card) :
    0 ≤ rate J p ∧ rate J p ≤ 1 := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  have hp' : (0:ℝ) < p := by exact_mod_cast h2.pos
  exact ⟨by unfold rate; positivity, (div_le_one hp').mpr (by exact_mod_cast (mem_Ico.mp h1).1)⟩

def target (J : Finset ℕ) (p j : ℕ) := (p:ℝ) * rate J p ^ j

lemma approx (s : Setup N J ν) (hmix : Mixing N ν)
    {j : ℕ} (hj : j ≤ K N) :
    (∑ p ∈ primes J.card, |aSum J p j - target J p j|) ≤
      j * (2 * (scale J / C N)) := by
  have hgo (r : ℕ) (hr : r ≤ K N) :
      (∑ p ∈ primes J.card, |aSum J p (r+1) - target J p (r+1)|) ≤
        r * (2 * (scale J / C N)) := by
    induction r with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      apply sum_nonpos
      intro p hp
      have hp' := (s.prime hp).2.2.pos
      have : (0:ℝ) < p := by exact_mod_cast hp'
      rw [aSum_one J hp', target, pow_one, rate, mul_div_cancel₀ _ this.ne', sub_self, abs_zero]
    | succ r ih =>
      have hstep := step s hmix hr
      have e (p : ℕ) (hp : p ∈ primes J.card) :
          |aSum J p (r+2) - target J p (r+2)| ≤
          |aSum J p (r+2) - rate J p * aSum J p (r+1)| +
            |aSum J p (r+1) - target J p (r+1)| := by
        have hstep' : target J p (r+2) = rate J p * target J p (r+1) := by
          unfold target
          rw [pow_succ _ (r+1)]
          ring
        rw [hstep']
        apply (abs_sub_le _ (rate J p * aSum J p (r+1)) _).trans
        apply add_le_add le_rfl
        have h := rate_bounds J hp
        rw [← mul_sub, abs_mul, abs_of_nonneg h.1]
        exact mul_le_of_le_one_left (abs_nonneg _) h.2
      apply (sum_le_sum e).trans
      rw [sum_add_distrib, Nat.cast_succ, add_mul, one_mul, add_comm _ (2 * _)]
      exact add_le_add hstep (ih (by omega))
  rcases j with _ | j
  · simp [aSum_zero, target]
  · have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (div_nonneg s.scale_pos.le s.cp.le)
    exact (hgo j (by omega)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.le_succ) h0)

lemma final_term (s : Setup N J ν) (hmix : Mixing N ν) :
    (∑ p ∈ primes J.card, aSum J p (K N)) ≤ (3:ℝ)^(K N) * scale J := by
  let k := K N - 1
  have e : K N = k + 1 := (Nat.sub_add_cancel s.k1).symm
  rw [e, aSum_mass s]
  exact (mass_bound s hmix (show k ≤ K N by omega)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) k.le_succ) s.scale_pos.le)

/-! Binomial inversion, truncated after t terms. Each coefficient
is bounded by one, and the error involves only the first omitted
factorial moment. -/

def weight (j r : ℕ) : ℝ := (-1:ℝ)^r / ((j.factorial:ℝ) * r.factorial)

lemma weight_le (j r : ℕ) : |weight j r| ≤ 1 := by
  have h : (1:ℝ) ≤ (j.factorial:ℝ) * r.factorial :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos _))
      (Nat.one_le_cast.mpr (Nat.factorial_pos _))
  rw [weight, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by linarith :
    (0:ℝ) < (j.factorial:ℝ) * r.factorial), div_le_one (by linarith)]
  exact h

lemma factorial_separate (j t : ℕ) :
    ((j+t).factorial:ℝ) = ((j+t).choose j:ℝ) * j.factorial * t.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j t)
  rw [Nat.add_sub_cancel_left] at h
  exact_mod_cast h.symm

lemma isolate (n j r : ℕ) :
    D (j+r) n / ((j.factorial:ℝ)*r.factorial) =
      (n.choose j:ℝ) * ((n-j).choose r:ℝ) := by
  have h := Nat.choose_mul (n := n) (Nat.le_add_right j r)
  rw [Nat.add_sub_cancel_left] at h
  rw [Ed04.D_eq, factorial_separate]
  calc
    _ = (n.choose (j+r):ℝ) * ((j+r).choose j:ℝ) := by
      have : (j.factorial:ℝ) ≠ 0 := by positivity
      have : (r.factorial:ℝ) ≠ 0 := by positivity
      field_simp
    _ = _ := by exact_mod_cast h

lemma invert (n j t : ℕ) (ht : 1 ≤ t) :
    |(if n = j then (1:ℝ) else 0) -
      (∑ r ∈ range t, weight j r * D (j+r) n)| ≤
      D (j+t) n / ((j.factorial:ℝ)*t.factorial) := by
  have hi : (if n = j then (1:ℝ) else 0) =
      (n.choose j:ℝ) * (if n-j = 0 then 1 else 0) := by
    rcases lt_trichotomy n j with h|h|h
    · simp [h.ne, Nat.choose_eq_zero_of_lt h]
    · simp [h]
    · simp [h.ne', Nat.ne_of_gt (Nat.sub_pos_of_lt h)]
  have hw (r : ℕ) : weight j r * D (j+r) n =
      (n.choose j:ℝ) * ((-1:ℝ)^r * ((n-j).choose r:ℝ)) := by
    rw [weight, div_mul_eq_mul_div, mul_div_assoc, isolate]
    ring
  simp_rw [hw]
  rw [hi, isolate, ← mul_sum, ← mul_sub, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (detect_zero _ _ ht) (Nat.cast_nonneg _)

/-! The corresponding inversion for the comparison moments is
the exponential series, evaluated on the negative unit interval. -/

lemma truncation {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (t : ℕ) (ht : 1 ≤ t) :
    |Real.exp (-u) - ∑ r ∈ range t, (-u)^r / r.factorial| ≤ 2 / (t.factorial:ℝ) := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu' : |-u| ≤ 1 := by rw [abs_neg, abs_of_nonneg hu]; exact hv
  apply (Real.exp_bound hu' ht).trans
  apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hu')).trans
  rw [Nat.cast_succ]
  calc
    _ ≤ (2 * t : ℝ) / ((t.factorial:ℝ) * t) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

lemma ideal_series (p j t : ℕ) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (ht : 1 ≤ t) :
    |(∑ r ∈ range t, weight j r * ((p:ℝ) * u ^ (j+r))) -
      p * Real.exp (-u) * u^j / j.factorial| ≤
      2 * p / ((j.factorial:ℝ)*t.factorial) := by
  have h : (∑ r ∈ range t, weight j r * ((p:ℝ) * u ^ (j+r))) =
      (p * u^j / j.factorial) * (∑ r ∈ range t, (-u)^r / r.factorial) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [weight, pow_add, neg_eq_neg_one_mul u, mul_pow]
    ring
  rw [h, show p * Real.exp (-u) * u^j / j.factorial =
        (p * u^j / j.factorial) * Real.exp (-u) by ring,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ p * u^j / j.factorial),
      abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left (truncation hu hv t ht) (by positivity :
    0 ≤ (p:ℝ) * u^j / j.factorial)).trans
  calc
    _ ≤ ((p:ℝ) * 1 / j.factorial) * (2 / t.factorial) := by
      have h1 := pow_le_one₀ hu hv (n := j)
      gcongr
    _ = _ := by ring

/-! Compare the actual histogram to the Poisson histogram one
prime at a time, then sum the absolute moment errors. -/

def bucket (J : Finset ℕ) (p j : ℕ) :=
  (range p).filter fun a => m J p a = j

def model (J : Finset ℕ) (p j : ℕ) :=
  (p:ℝ) * Real.exp (-rate J p) * rate J p ^ j / j.factorial

def error (j : ℕ) (J : Finset ℕ) (p : ℕ) :=
  |((bucket J p j).card:ℝ) - model J p j|

lemma crude (j : ℕ) (J : Finset ℕ) (p : ℕ) (hp : p ∈ primes J.card) :
    error j J p ≤ 4 * J.card := by
  obtain ⟨hu,hv⟩ := rate_bounds J hp
  have hp' : (p:ℝ) < 2 * J.card := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).2
  have ha : ((bucket J p j).card:ℝ) ≤ p :=
    Nat.cast_le.mpr ((card_filter_le _ _).trans (card_range _).le)
  have hm : 0 ≤ model J p j := by unfold model; positivity
  have hm' : model J p j ≤ p := by
    apply (div_le_self (by positivity : 0 ≤ (p:ℝ)*Real.exp (-rate J p)*rate J p^j)
      (Nat.one_le_cast.mpr (Nat.factorial_pos j))).trans
    apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu hv)).trans
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  rw [error, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (bucket J p j).card]

lemma bucket_series (J : Finset ℕ) (p j t : ℕ) (ht : 1 ≤ t) :
    |((bucket J p j).card:ℝ) - (∑ i ∈ range t, weight j i * aSum J p (j+i))| ≤
      aSum J p (j+t) / ((j.factorial:ℝ)*t.factorial) := by
  have ha : ((bucket J p j).card:ℝ) =
      ∑ a ∈ range p, if m J p a = j then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [ha]
  simp only [aSum, mul_sum]
  rw [sum_comm (s := range t), ← sum_sub_distrib, Finset.sum_div]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => invert _ _ _ ht)

lemma row_error (J : Finset ℕ) {p : ℕ} (hp : p ∈ primes J.card)
    (j t : ℕ) (ht : 1 ≤ t) :
    error j J p ≤
      (aSum J p (j+t) + 2 * p) / ((j.factorial:ℝ)*t.factorial) +
        ∑ i ∈ range t, |aSum J p (j+i) - target J p (j+i)| := by
  let A := ∑ i ∈ range t, weight j i * aSum J p (j+i)
  let B := ∑ i ∈ range t, weight j i * target J p (j+i)
  have hf : |((bucket J p j).card:ℝ) - A| ≤
      aSum J p (j+t) / ((j.factorial:ℝ)*t.factorial) := bucket_series J p j t ht
  have hm : |B - model J p j| ≤ 2 * p / ((j.factorial:ℝ)*t.factorial) :=
    ideal_series p j t (rate_bounds J hp).1 (rate_bounds J hp).2 ht
  have hc : |A - B| ≤ ∑ i ∈ range t, |aSum J p (j+i) - target J p (j+i)| := by
    unfold A B
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (weight_le _ _)
  rw [error, add_div]
  linarith [abs_sub_le ((bucket J p j).card:ℝ) A (model J p j),
    abs_sub_le A B (model J p j)]

set_option maxRecDepth 4096 in
lemma discrepancy (s : Setup N J ν) (hmix : Mixing N ν)
    {j t : ℕ} (hjt : j+t = K N) :
    (∑ p ∈ primes J.card, ∑ i ∈ range t, |aSum J p (j+i) - target J p (j+i)|) ≤
      scale J / (R N:ℝ)^110 := by
  have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (div_nonneg s.scale_pos.le s.cp.le)
  have ht : (t:ℝ) ≤ R N := Nat.cast_le.mpr ((show t ≤ K N by omega).trans (kR N))
  have hk : (K N:ℝ) ≤ R N := Nat.cast_le.mpr (kR N)
  have hr := s.rp
  have h2 : (2:ℝ) ≤ R N := by linarith [s.r]
  have hbig : (t:ℝ) * K N * 2 ≤ (R N:ℝ)^4 := by
    calc
      _ ≤ (R N:ℝ) * R N * R N := by gcongr
      _ = (R N:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range t, (K N:ℝ) * (2 * (scale J / C N)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have h : j+i ≤ K N := by omega
      exact (approx s hmix h).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) h0)
    _ = (t:ℝ) * K N * 2 * (scale J / C N) := by
      rw [sum_const, nsmul_eq_mul, card_range]
      ring
    _ ≤ _ := coefficient_budget s hbig

lemma tail_sum (s : Setup N J ν) (hmix : Mixing N ν) :
    (∑ p ∈ primes J.card, (aSum J p (K N) + 2 * p)) ≤
      5 * ((3:ℝ)^K N * scale J) := by
  have ht := final_term s hmix
  have hg : (∑ p ∈ primes J.card, 2 * (p:ℝ)) ≤ 4 * scale J := by
    calc
      _ ≤ ∑ _p ∈ primes J.card, 4 * (J.card:ℝ) := by
        apply sum_le_sum
        intro p hp
        exact_mod_cast (show 2 * p ≤ 4 * J.card by have := (s.prime hp).2.1; omega)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, scale]
        ring
  have h1 := le_mul_of_one_le_left s.scale_pos.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := K N))
  rw [sum_add_distrib]
  linarith

set_option maxRecDepth 4096 in
lemma factorial_diff (s : Setup N J ν) (hmix : Mixing N ν) {j t : ℕ}
    (hjt : j+t = K N) :
    (∑ p ∈ primes J.card, (aSum J p (j+t) + 2 * p) /
      ((j.factorial:ℝ)*t.factorial)) ≤ 5 * (scale J / (R N:ℝ)^103) := by
  have hfac : 0 < (j.factorial:ℝ) * t.factorial := by positivity
  have hfac' : 0 < ((K N).factorial:ℝ) := by positivity
  have hf := factorial_separate j t
  rw [hjt] at hf
  have hm : ((K N).choose j:ℝ) ≤ R N := by
    exact_mod_cast (Nat.choose_le_two_pow (K N) j).trans
      (Nat.pow_log_le_self 2 (show R N ≠ 0 by have := s.r10; omega))
  have hr := s.rp
  have hr1 : (1:ℝ) ≤ R N := by linarith [s.r]
  have hb : (R N:ℝ) * (scale J / (R N:ℝ)^110) ≤ scale J / (R N:ℝ)^103 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = scale J * (R N:ℝ)^(103+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr1 (by decide : (103:ℕ)+1 ≤ 110)) s.scale_pos.le
  rw [← Finset.sum_div, hjt]
  calc
    _ ≤ 5 * ((3:ℝ)^K N * scale J) / ((j.factorial:ℝ)*t.factorial) :=
      div_le_div_of_nonneg_right (tail_sum s hmix) hfac.le
    _ = 5 * (((K N).choose j:ℝ) * (3^K N * scale J / ((K N).factorial:ℝ))) := by
      field_simp
      rw [hf]
      ring
    _ ≤ 5 * ((R N:ℝ) * (scale J / (R N:ℝ)^110)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hm (factorial_tail s)
        (div_nonneg (mul_nonneg (by positivity) s.scale_pos.le) hfac'.le) hr.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

set_option maxRecDepth 4096 in
lemma strong (j : ℕ) (s : Setup N J ν) (hmix : Mixing N ν) (hj : j+1 ≤ K N) :
    (∑ p ∈ primes J.card, error j J p) ≤ 8 * (scale J / (R N : ℝ)^103) := by
  let t := K N - j
  have ht : 1 ≤ t := by unfold t; omega
  have hjt : j+t = K N := by unfold t; omega
  apply (sum_le_sum fun _ hp => row_error J hp j t ht).trans
  rw [sum_add_distrib]
  apply (add_le_add (factorial_diff s hmix hjt) (discrepancy s hmix hjt)).trans
  have hp := div_nonneg s.scale_pos.le (pow_pos s.rp 103).le
  linarith [release_bound s]

end
end FixedOccupancy

theorem Conjectures.TriangleLogSaving.Ed01 : open scoped Classical in
let rough := fun n x : ℕ => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
 let T := (N:ℝ)/(Real.log N)^2
 let R := (N:ℝ)/Nat.totient N
 let J := (Finset.Icc 1 (N-1)).filter fun x =>
   N ≤ 3*x ∧ 3*x ≤ 2*N ∧ rough N x ∧ rough N (N-x)
 let S := (Finset.Ico J.card (2*J.card)).filter Nat.Prime
 let M := J.card
 let m := fun p a : ℕ => (J.filter fun y => y % p = a % p).card
 let err := fun p : ℕ =>
  let u := (M:ℝ)/p
  let B := (Finset.range p).filter fun a => m p a = j
  |(B.card:ℝ) - p*Real.exp (-u)*u^j/(Nat.factorial j:ℝ)|
 (∑ p ∈ S, err p) ≤ ε*S.card*T*R := by
  intro rough j ε hε
  obtain ⟨Y,hY,hh⟩ := FixedOccupancy.estimates (FixedOccupancy.error j) (j+1)
    (FixedOccupancy.crude j) (FixedOccupancy.strong j) ε hε
  refine ⟨Y,hY,?_⟩
  intro N hN hev T R J S M m err
  have he : J = Ed04.JJ N := by
    ext x
    rw [Ed04.mem_JJ_iff]
    constructor
    · intro hx
      obtain ⟨hi,hl,hu,hx,hx'⟩ := Finset.mem_filter.mp hx
      exact ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,hl,hu,hx,hx'⟩
    · rintro ⟨ha,hb,hc,hd,he,hf⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha,hb⟩,hc,hd,he,hf⟩
  change (∑ p ∈ Dg03.primes J.card, FixedOccupancy.error j J p) ≤
    ε * (Dg03.primes J.card).card * T * R
  rw [he]
  exact hh N hN hev
