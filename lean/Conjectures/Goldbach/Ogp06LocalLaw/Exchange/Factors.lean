import Conjectures.Goldbach.Ogp06LocalLaw.Column.Growth

section
/-! Removal of one or two prime factors. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def omega (r : ℕ) := r.primeFactorsList.length

variable {p q r t : ℕ} {S : Finset ℕ} {z : ℂ}

lemma omega_mul (hp : p.Prime) (ht : 0 < t) : omega (p*t) = 1 + omega t := by
  rw [omega,omega,(Nat.perm_primeFactorsList_mul hp.ne_zero ht.ne').length_eq,
    List.length_append,Nat.primeFactorsList_prime hp,List.length_singleton]

lemma remove (z : ℂ) (hr : 0 < r) (hp : p.Prime) (hd : p ∣ r) :
    z*z^omega (r/p) = z^omega r := by
  have ht := Nat.div_pos (Nat.le_of_dvd hr hd) hp.pos
  have he := omega_mul hp ht
  rw [Nat.mul_div_cancel' hd] at he
  rw [he,pow_add,pow_one]

lemma remove_two (z : ℂ) (hr : 0 < r) (hq : q.Prime) (hp : p.Prime) (hd : q*p ∣ r) :
    z^2*z^omega (r/(q*p)) = z^omega r := by
  have ht := Nat.div_pos (Nat.le_of_dvd hr hd) (Nat.mul_pos hq.pos hp.pos)
  have he := omega_mul hq (Nat.mul_pos hp.pos ht)
  rw [← mul_assoc,Nat.mul_div_cancel' hd,omega_mul hp ht] at he
  rw [he,pow_add,pow_one,pow_add,pow_one,sq,mul_assoc]

lemma hits_mul (hS : ∀ q ∈ S, Nat.Prime q) (hp : p.Prime) (t : ℕ) :
    hits S (p*t) = if p ∈ S then insert p (hits S t) else hits S t := by
  ext q
  by_cases hq : q ∈ S
  · rw [mem_hits,(hS q hq).dvd_mul,Nat.prime_dvd_prime_iff_eq (hS q hq) hp]
    split
    · simp [mem_hits,hq]
    next hn =>
      have hne : q ≠ p := by rintro rfl; contradiction
      simp [mem_hits,hq,hne]
  · split
    next h =>
      have hne : q ≠ p := by rintro rfl; contradiction
      simp [mem_hits,hq,hne]
    · simp [mem_hits,hq]

lemma count_mul (hS : ∀ q ∈ S, Nat.Prime q) (hp : p.Prime) (hn : p ∉ S) (t : ℕ) :
    count S (p*t) = count S t := by rw [count,count,hits_mul hS hp,ite_eq_right hn]

lemma count_div (hS : ∀ q ∈ S, Nat.Prime q) (hp : p.Prime) (hn : p ∉ S) (hd : p ∣ r) :
    count S (r/p) = count S r := by
  simpa only [Nat.mul_div_cancel' hd] using (count_mul hS hp hn (r/p)).symm

lemma count_step (hS : ∀ q ∈ S, Nat.Prime q) (hp : p.Prime) (hd : p ∣ r) :
    |count S (r/p) - count S r| ≤ 1 := by
  have he := hits_mul hS hp (r/p)
  rw [Nat.mul_div_cancel' hd] at he
  rw [count,count,he]
  split
  · have hl := card_le_card (subset_insert p (hits S (r/p)))
    have hu := card_insert_le p (hits S (r/p))
    rw [abs_le]
    have hl' := (Nat.cast_le (α := ℝ)).mpr hl
    have hu' := (Nat.cast_le (α := ℝ)).mpr hu
    push_cast at hu'
    constructor <;> linarith only [hl',hu']
  · simp

lemma count_exact (hS : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S) (hd : p ∣ r) (h2 : ¬ p^2 ∣ r) :
    count S (r/p)+1 = count S r := by
  have he := hits_mul hS (hS _ hp) (r/p)
  rw [Nat.mul_div_cancel' hd,ite_eq_left hp] at he
  have hn : p ∉ hits S (r/p) := by
    intro h
    apply h2
    rw [sq]
    exact (Nat.dvd_div_iff_mul_dvd hd).mp (mem_hits.mp h).2
  rw [count,count,he,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]

lemma count_one (hp : p ∈ hits S r) : 1 ≤ count S r := by
  have h := card_pos.mpr (show (hits S r).Nonempty from ⟨_,hp⟩)
  unfold count
  exact_mod_cast (show 1 ≤ (hits S r).card from h)

end OGP.Gain.Pairs
end
end

section
/-! The harmonic masses and the logarithmic separation of factors. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

structure Regime (η : ℝ) (H : ℕ) : Prop extends Config η H where
  bigY : 200 ≤ center H
  lower : center H / 200 ≤ mass (inserts H)
  upper : 5 * mass (inserts H) ≤ center H
  carrier : η/128 * center H ≤ mass (carriers η H)
  cost : center H ≤ envelope H
  logsep : center H ≤ Real.log H ^ (1/64:ℝ)

variable {η : ℝ} {H q p : ℕ}

theorem regime (he : 0 < η) (h1 : η < 1) : ∀ᶠ H : ℕ in atTop, Regime η H := by
  filter_upwards [config he h1,centers.eventually_ge_atTop 200,
    centers.eventually_ge_atTop (128/η),insert_mass,carrier_mass he h1,
    slow (show (0:ℝ)<3/50 by norm_num) 1,slow (show (0:ℝ)<1/64 by norm_num) 1]
    with H c hy hy' hi hp hu hv
  rw [Real.rpow_one] at hu hv
  rw [div_le_iff₀ he] at hy'
  have hi' := abs_le.mp hi
  have hp' := abs_le.mp hp
  refine ⟨c,hy,?_,?_,?_,hu,hv⟩ <;> linarith only [hy,hy',hi'.1,hi'.2,hp'.1]

lemma Regime.pos (e : Regime η H) : 0 < center H := by linarith only [e.bigY]

def core (η : ℝ) (H : ℕ) := band (start η H) (stop η H / hi H)

lemma mem_core : p ∈ core η H ↔ p.Prime ∧ start η H < (p:ℝ) ∧ (p:ℝ) ≤ stop η H / hi H :=
  mem_band (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

lemma core_sub (c : Config η H) : core η H ⊆ carriers η H := by
  intro p hp
  obtain ⟨hp,hl,hu⟩ := mem_core.mp hp
  exact mem_carriers.mpr ⟨hp,hl,hu.trans (div_le_self (Real.exp_pos _).le (by linarith [c.bigger]))⟩

lemma core_product (hq : q ∈ inserts H) (hp : p ∈ core η H) :
    q*p ∈ window (start η H) (stop η H) := by
  obtain ⟨hpr,_,hu⟩ := mem_inserts.mp hq
  obtain ⟨_,hl,hp⟩ := mem_core.mp hp
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hpr.one_lt.le
  rw [in_range,Nat.cast_mul]
  refine ⟨hl.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg p) h1),?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg p)).trans ((le_div_iff₀ (Real.exp_pos _)).mp hp)

lemma log_ratio (e : Regime η H) (hq : q ∈ inserts H) (hp : p ∈ core η H) :
    (1 - ratio q p) * center H ≤ 1 := by
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (band_prime hp).pos
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr (band_prime hq).pos
  have ha : 1 < (q:ℝ) := by exact_mod_cast (band_prime hq).one_lt
  have hb : 1 < (p:ℝ) := by exact_mod_cast (band_prime hp).one_lt
  have hL : 1 ≤ Real.log H := by linarith only [e.large]
  have hl := zero_lt_one.trans_le hL
  have hq1 := Real.log_le_log hq0 (mem_inserts.mp hq).2.2
  have hp1 := Real.log_le_log (show 0 < start η H from Real.exp_pos _) (mem_core.mp hp).2.1.le
  rw [hi,sizeAt,Real.log_exp] at hq1
  rw [start,sizeAt,Real.log_exp] at hp1
  have hq' := Real.log_pos ha
  have hp' := Real.log_pos hb
  have h : Real.log q * center H ≤ Real.log p := by
    refine (mul_le_mul hq1 e.logsep e.pos.le (by positivity)).trans ?_
    rw [← Real.rpow_add hl]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith only [e.small] :
      19/20+1/64 ≤ 1-η/32)).trans hp1
  rw [ratio,Nat.cast_mul,Real.log_mul hq0.ne' hp0.ne']
  field_simp
  linarith only [h,hq']

end OGP.Gain.Pairs
end
end

section
/-!
Use a single truncated affine test on the number of insertions in the
cofactor. Truncation keeps the loss proportional to the second moment.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def affine (z : ℂ) (u d : ℝ) : ℂ := (2-z)*u - min d (2*u)

def test (z : ℂ) (H r : ℕ) := affine z (mass (inserts H)) (count (inserts H) r)

def ray (z : ℂ) (H r : ℕ) := z ^ omega r * test z H r

def beta (z : ℂ) (η : ℝ) (H r : ℕ) : ℂ := ray z H r / (↑(count (carriers η H) r) + 1)

variable {η u d : ℝ} {H r q p : ℕ} {z : ℂ}

lemma affine_bound (hz : ‖z‖ = 1) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    ‖affine z u d‖ ≤ 5*u := by
  have hm : 0 ≤ min d (2*u) := le_min hd (by positivity)
  have ht : ‖2-z‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hz]
    norm_num
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hu,abs_of_nonneg hm]
  linarith only [mul_le_mul_of_nonneg_right ht hu,min_le_right d (2*u)]

lemma affine_change (z : ℂ) (u d d' : ℝ) :
    ‖affine z u d - affine z u d'‖ ≤ |d-d'| := by
  rw [affine,affine,sub_sub_sub_cancel_left,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (d-d')),abs_sub_comm d' d] using
    abs_min_sub_min_le_max d' (2*u) d (2*u)

lemma test_bound (e : Regime η H) (hz : ‖z‖ = 1) (r : ℕ) : ‖test z H r‖ ≤ center H :=
  (affine_bound hz (mass_nonneg _) (count_nonneg _ _)).trans e.upper

lemma ray_bound (e : Regime η H) (hz : ‖z‖ = 1) (r : ℕ) : ‖ray z H r‖ ≤ center H := by
  rw [ray,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact test_bound e hz _

lemma denom (S : Finset ℕ) (r : ℕ) : ‖(count S r:ℂ) + 1‖ = count S r + 1 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (count_nonneg _ _) zero_le_one)]

lemma beta_bound (e : Regime η H) (hz : ‖z‖ = 1) (r : ℕ) : ‖beta z η H r‖ ≤ center H := by
  rw [beta,norm_div,denom]
  exact (div_le_self (norm_nonneg _) (le_add_of_nonneg_left (count_nonneg _ _))).trans
    (ray_bound e hz _)

lemma beta_ok (e : Regime η H) (hz : ‖z‖ = 1) : ∀ r ∈ Ioc 0 H, ‖beta z η H r‖ ≤ envelope H :=
  fun r _ => (beta_bound e hz r).trans e.cost

lemma affine_id (z : ℂ) (u d : ℝ) :
    ((2-z)*u - d) * ((d:ℂ)-z*u) = (u:ℂ)^2*(1-z)^2 - ((d:ℂ)-u)^2 := by ring

lemma truncation (hz : ‖z‖ = 1) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    ‖affine z u d * ((d:ℂ)-z*u) - (u:ℂ)^2*(1-z)^2‖ ≤ 4*(d-u)^2 := by
  have hs : ‖((d:ℂ)-u)^2‖ = (d-u)^2 := by
    rw [← Complex.ofReal_sub,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have he : affine z u d * ((d:ℂ)-z*u) - (u:ℂ)^2*(1-z)^2 =
      (↑(d - min d (2*u)) : ℂ) * ((d:ℂ)-z*u) - ((d:ℂ)-u)^2 := by
    rw [affine,Complex.ofReal_sub]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [hs,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total d (2*u) with he|he
  · rw [min_eq_left he,sub_self,abs_zero,zero_mul]
    nlinarith only [sq_nonneg (d-u)]
  rw [min_eq_right he,abs_of_nonneg (sub_nonneg.mpr he)]
  have h₁ : ‖(d:ℂ)-z*u‖ ≤ 3*(d-u) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,hz,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hd,abs_of_nonneg hu]
    linarith
  have hm := mul_le_mul (show d-2*u ≤ d-u by linarith) h₁ (norm_nonneg _) (by linarith)
  linarith only [hm]

end OGP.Gain.Pairs
end
end

section
/-! Count and phase bookkeeping for an individual prime and an individual pair. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def share (z : ℂ) (η : ℝ) (H r : ℕ) : ℂ := ray z H r / count (carriers η H) r

def qpart (z : ℂ) (η : ℝ) (H r : ℕ) : ℂ :=
  if 0 < count (carriers η H) r then ray z H r else 0

variable {η : ℝ} {H p q r : ℕ} {z : ℂ}

lemma total_share (z : ℂ) (η : ℝ) (H r : ℕ) :
    ∑ _ ∈ hits (carriers η H) r, share z η H r = qpart z η H r := by
  rw [sum_const,nsmul_eq_mul,share,qpart]
  have he : ((hits (carriers η H) r).card:ℂ) = count (carriers η H) r := by
    rw [count,Complex.ofReal_natCast]
  rw [he]
  split
  next h => exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')
  next h =>
    have he' := le_antisymm (le_of_not_gt h) (count_nonneg _ _)
    rw [he',Complex.ofReal_zero,zero_mul]

lemma share_bound (e : Regime η H) (hz : ‖z‖ = 1) (hp : p ∈ hits (carriers η H) r) :
    ‖share z η H r‖ ≤ center H := by
  rw [share,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (count_nonneg _ _)]
  exact (div_le_self (norm_nonneg _) (count_one hp)).trans (ray_bound e hz r)

lemma no_insert (c : Config η H) (hp : p ∈ carriers η H) : p ∉ inserts H := by
  intro h
  exact (c.distinct h (c.carriers_wide hp)).false

lemma no_carrier (c : Config η H) (hq : q ∈ inserts H) : q ∉ carriers η H :=
  fun h => no_insert c h hq

lemma single_eq (z : ℂ) (c : Config η H) (hr : 0 < r)
    (hp : p ∈ hits (carriers η H) r) (h2 : ¬ p^2 ∣ r) :
    z * beta z η H (r/p) = share z η H r := by
  obtain ⟨hp,hd⟩ := mem_hits.mp hp
  have hP := band_prime hp
  have hc := count_exact (S := carriers η H) (fun _ h => band_prime h) hp hd h2
  have hq := count_div (S := inserts H) (fun _ h => band_prime h) hP (no_insert c hp) hd
  rw [beta,share,← Complex.ofReal_one,← Complex.ofReal_add,hc,← mul_div_assoc,
    ray,ray,← mul_assoc,remove z hr hP hd,test,test,hq]

lemma after_pair (c : Config η H) (hp : p ∈ hits (carriers η H) r)
    (hq : q ∈ hits (inserts H) r) (h2 : ¬ p^2 ∣ r) :
    count (carriers η H) (r/(q*p))+1 = count (carriers η H) r ∧
    |count (inserts H) (r/(q*p)) - count (inserts H) r| ≤ 1 := by
  have hd := product_dvd c hq (hits_mono c.carriers_wide r hp)
  obtain ⟨hp,hdp⟩ := mem_hits.mp hp
  obtain ⟨hq,hdq⟩ := mem_hits.mp hq
  have hq' := band_prime hq
  have hp' := band_prime hp
  have ht : q ∣ r/p := (Nat.dvd_div_iff_mul_dvd hdp).mpr (by rwa [mul_comm])
  rw [mul_comm q,← Nat.div_div_eq_div_mul]
  constructor
  · rw [count_div (S := carriers η H) (fun _ h => band_prime h) hq' (no_carrier c hq) ht]
    exact count_exact (S := carriers η H) (fun _ h => band_prime h) hp hdp h2
  · have hx := count_step (S := inserts H) (fun _ h => band_prime h) hq' ht
    have he := count_div (S := inserts H) (fun _ h => band_prime h) hp' (no_insert c hp) hdp
    rwa [he] at hx

lemma pair_eq (z : ℂ) (c : Config η H) (hr : 0 < r) (hp : p ∈ hits (carriers η H) r)
    (hq : q ∈ hits (inserts H) r) (hc : p ∈ core η H) (h2 : ¬ p^2 ∣ r) :
    z^2 * pay η H (beta z η H) r q p =
      (z^omega r * (ratio q p * test z H (r/(q*p)))) / count (carriers η H) r := by
  have hd := product_dvd c hq (hits_mono c.carriers_wide r hp)
  have hq' := (mem_hits.mp hq).1
  have hp' := (mem_hits.mp hp).1
  have he := (after_pair c hp hq h2).1
  have ho := remove_two z hr (band_prime hq') (band_prime hp') hd
  rw [pay,ite_eq_left (core_product hq' hc),beta,← Complex.ofReal_one,← Complex.ofReal_add,
    he,ray,← ho]
  ring

end OGP.Gain.Pairs
end
end

section
/-! Prices of the two boundary bands, repeated carrier primes and the weight ratio. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def defect (η : ℝ) (H r p : ℕ) : ℝ :=
  if p ∈ core η H ∧ ¬ p^2 ∣ r then 0 else 1

def loss (η : ℝ) (H r : ℕ) := ∑ p ∈ hits (wide η H) r, defect η H r p

variable {η : ℝ} {H p q r : ℕ} {z : ℂ}

lemma defect_nn (η : ℝ) (H r p : ℕ) : 0 ≤ defect η H r p := by
  unfold defect
  split <;> norm_num

lemma loss_nn (η : ℝ) (H r : ℕ) : 0 ≤ loss η H r := sum_nonneg fun _ _ => defect_nn _ _ _ _

lemma prime_error (e : Regime η H) (hz : ‖z‖ = 1) (hr : 0 < r)
    (hp : p ∈ hits (carriers η H) r) :
    ‖z * beta z η H (r/p) - share z η H r‖ ≤ 2 * center H * defect η H r p := by
  unfold defect
  split
  next h =>
    rw [single_eq z e.toConfig hr hp h.2,sub_self,norm_zero,mul_zero]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,hz,one_mul,mul_one]
    exact (add_le_add (beta_bound e hz _) (share_bound e hz hp)).trans_eq (two_mul _).symm

lemma ratio_error (e : Regime η H) (hz : ‖z‖ = 1) (hp : p ∈ hits (carriers η H) r)
    (hq : q ∈ hits (inserts H) r) (hc : p ∈ core η H) (h2 : ¬ p^2 ∣ r) :
    ‖ratio q p * test z H (r/(q*p)) - test z H r‖ ≤ 2 := by
  let t := r/(q*p)
  have hq' := (mem_hits.mp hq).1
  have hu := (ratio_range (band_prime hq').pos (band_prime hc)).2
  have hstep : ‖test z H t - test z H r‖ ≤ 1 :=
    (affine_change _ _ _ _).trans (after_pair e.toConfig hp hq h2).2
  have hw : ‖((ratio q p:ℂ)-1) * test z H t‖ ≤ 1 := by
    rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (mul_le_mul_of_nonneg_left (test_bound e hz _) (sub_nonneg.mpr hu)).trans
      (log_ratio e hq' hc)
  have he : ratio q p * test z H t - test z H r =
      ((ratio q p:ℂ)-1) * test z H t + (test z H t - test z H r) := by ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hw hstep).trans (by norm_num))

lemma good_error (e : Regime η H) (hz : ‖z‖ = 1) (hr : 0 < r)
    (hp : p ∈ hits (carriers η H) r) (hq : q ∈ hits (inserts H) r)
    (hc : p ∈ core η H) (h2 : ¬ p^2 ∣ r) :
    ‖z^2 * pay η H (beta z η H) r q p - share z η H r‖ ≤ 2 / count (carriers η H) r := by
  rw [pair_eq z e.toConfig hr hp hq hc h2,share,ray,← sub_div,← mul_sub,norm_div,norm_mul,
    norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (count_nonneg _ _)]
  exact div_le_div_of_nonneg_right (ratio_error e hz hp hq hc h2) (count_nonneg _ _)

lemma pay_bd (e : Regime η H) (hz : ‖z‖ = 1)
    (hp : p ∈ hits (wide η H) r) (hq : q ∈ hits (inserts H) r) :
    ‖z^2 * pay η H (beta z η H) r q p‖ ≤ center H := by
  rw [norm_mul,norm_pow,hz,one_pow,one_mul]
  unfold pay
  split
  · have ht := ratio_range (band_prime (mem_hits.mp hq).1).pos (band_prime (mem_hits.mp hp).1)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (beta_bound e hz _)
  · rw [norm_zero]; exact e.pos.le

lemma pair_error (e : Regime η H) (hz : ‖z‖ = 1) (hr : 0 < r)
    (hp : p ∈ hits (wide η H) r) (hq : q ∈ hits (inserts H) r) :
    ‖z^2 * pay η H (beta z η H) r q p - (if p ∈ carriers η H then share z η H r else 0)‖ ≤
      2 * center H * defect η H r p + (if p ∈ carriers η H then 2 / count (carriers η H) r else 0) := by
  unfold defect
  by_cases h : p ∈ core η H ∧ ¬ p^2 ∣ r
  · rw [ite_eq_left h]
    have hp' := core_sub e.toConfig h.1
    rw [ite_eq_left hp',ite_eq_left hp',mul_zero,zero_add]
    exact good_error e hz hr (mem_hits.mpr ⟨hp',(mem_hits.mp hp).2⟩) hq h.1 h.2
  · rw [ite_eq_right h,mul_one]
    by_cases hu : p ∈ carriers η H
    · rw [ite_eq_left hu,ite_eq_left hu]
      have hb := share_bound e hz (mem_hits.mpr ⟨hu,(mem_hits.mp hp).2⟩)
      refine (norm_sub_le _ _).trans ((add_le_add (pay_bd e hz hp hq) hb).trans ?_)
      rw [← two_mul]
      exact le_add_of_nonneg_right (div_nonneg (by norm_num) (count_nonneg _ _))
    · rw [ite_eq_right hu,ite_eq_right hu,sub_zero,add_zero]
      exact (pay_bd e hz hp hq).trans (by linarith [e.pos])

end OGP.Gain.Pairs
end
end

section
/-! Summing the deletion estimates, first over the larger primes. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

variable {η : ℝ} {H p q r : ℕ} {z : ℂ}

lemma restrict_wide {A : Type} [AddCommMonoid A] (c : Config η H) (r : ℕ) (x : A) :
    (∑ p ∈ hits (wide η H) r, if p ∈ carriers η H then x else 0) =
    ∑ _p ∈ hits (carriers η H) r, x := by
  rw [← sum_filter]
  congr 1
  ext p
  rw [mem_filter,mem_hits,mem_hits]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨c.carriers_wide h.1,h.2⟩,h.1⟩⟩

lemma sum_price (c : Config η H) (r : ℕ) :
    (∑ p ∈ hits (wide η H) r, if p ∈ carriers η H then 2 / count (carriers η H) r else 0) ≤ 2 := by
  rw [restrict_wide c,sum_const,nsmul_eq_mul]
  change count (carriers η H) r * (2 / count (carriers η H) r) ≤ 2
  by_cases h : count (carriers η H) r = 0
  · rw [h,zero_mul]; norm_num
  rw [mul_div_cancel₀ _ h]

lemma singles_error (e : Regime η H) (hz : ‖z‖ = 1) (hr : 0 < r) :
    ‖z * singles η H (beta z η H) r - qpart z η H r‖ ≤ 2 * center H * loss η H r := by
  rw [singles,← total_share,mul_sum,← sum_sub_distrib,loss,mul_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun p hp => prime_error e hz hr hp).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (hits_mono (e.toConfig.carriers_wide) r)
    (fun i _ _ => mul_nonneg (mul_nonneg (by norm_num) e.pos.le) (defect_nn _ _ _ _))

lemma row_error (e : Regime η H) (hz : ‖z‖ = 1) (hr : 0 < r)
    (hq : q ∈ hits (inserts H) r) :
    ‖z^2 * (∑ p ∈ hits (wide η H) r, pay η H (beta z η H) r q p) - qpart z η H r‖ ≤
      2 * center H * loss η H r + 2 := by
  rw [← total_share,← restrict_wide e.toConfig,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun p hp => pair_error e hz hr hp hq).trans ?_)
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (sum_price e.toConfig _)

lemma pairs_error (e : Regime η H) (hz : ‖z‖ = 1) (hr : 0 < r) :
    ‖z^2 * pairs η H (beta z η H) r - count (inserts H) r * qpart z η H r‖ ≤
      count (inserts H) r * (2 * center H * loss η H r + 2) := by
  have he : (count (inserts H) r:ℂ) * qpart z η H r = ∑ _ ∈ hits (inserts H) r, qpart z η H r := by
    rw [sum_const,nsmul_eq_mul,count,Complex.ofReal_natCast]
  rw [he,pairs,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul,count] using (sum_le_sum (s := hits (inserts H) r)
    (fun q hq => row_error e hz hr hq))

def baseline (z : ℂ) (η : ℝ) (H r : ℕ) : ℂ :=
  qpart z η H r * (count (inserts H) r - z * mass (inserts H))

def surcharge (η : ℝ) (H r : ℕ) : ℝ :=
  2*count (inserts H) r + 2*center H*(count (inserts H) r + mass (inserts H))*loss η H r

theorem exchange (e : Regime η H) (hz : ‖z‖ = 1) (hr : 0 < r) :
    ‖z^2 * convSum (kernel η H) (beta z η H) r - baseline z η H r‖ ≤ surcharge η H r := by
  rw [expand e.toConfig hr]
  have he : z^2 * (pairs η H (beta z η H) r - ↑(mass (inserts H)) * singles η H (beta z η H) r)
      - baseline z η H r =
      (z^2 * pairs η H (beta z η H) r - count (inserts H) r * qpart z η H r)
        - z * mass (inserts H) * (z * singles η H (beta z η H) r - qpart z η H r) := by
    unfold baseline
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul (z * _),norm_mul z,hz,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mass_nonneg _)]
  refine (add_le_add (pairs_error e hz hr)
    (mul_le_mul_of_nonneg_left (singles_error e hz hr) (mass_nonneg _))).trans_eq ?_
  unfold surcharge
  ring

end OGP.Gain.Pairs
end
end

section
/-! The second difference on the unit circle, with a pointwise second-moment error. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def squareDev (S : Finset ℕ) (r : ℕ) : ℝ := (count S r - mass S)^2

def varianceCost (η : ℝ) (H r : ℕ) :=
  4*squareDev (inserts H) r + (128/η)^2 * squareDev (carriers η H) r

def priceAt (η : ℝ) (H r : ℕ) := surcharge η H r + varianceCost η H r

def multiplier (z : ℂ) (H : ℕ) : ℂ := (mass (inserts H):ℂ)^2 * (1-z)^2

variable {η : ℝ} {H p q r : ℕ} {z : ℂ}

lemma squareDev_nn (S : Finset ℕ) (r : ℕ) : 0 ≤ squareDev S r := sq_nonneg _

lemma priceAt_nn (e : Regime η H) (r : ℕ) : 0 ≤ priceAt η H r := by
  unfold priceAt surcharge varianceCost
  have h1 := count_nonneg (inserts H) r
  have h2 := e.pos
  have h3 := mass_nonneg (inserts H)
  have h4 := loss_nn η H r
  have h5 := squareDev_nn (inserts H) r
  have h6 := squareDev_nn (carriers η H) r
  positivity

lemma multiplier_norm (z : ℂ) (H : ℕ) :
    ‖multiplier z H‖ = mass (inserts H)^2 * ‖1-z‖^2 := by
  rw [multiplier,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma empty_cost (e : Regime η H) (hz : ‖z‖ = 1) (hc : count (carriers η H) r = 0) :
    ‖multiplier z H‖ ≤ (128/η)^2 * squareDev (carriers η H) r := by
  have h1 : ‖1-z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,hz]; norm_num)
  have h2 : mass (inserts H) * ‖1-z‖ ≤ center H := by
    have h0 := mass_nonneg (inserts H)
    linarith only [mul_le_mul_of_nonneg_left h1 h0,h0,e.upper]
  have he := e.eta
  have h3 : center H ≤ 128/η * mass (carriers η H) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    linarith only [e.carrier]
  rw [multiplier_norm,squareDev,hc,zero_sub,neg_sq,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (mass_nonneg _) (norm_nonneg _)) (h2.trans h3) _

lemma main_term (e : Regime η H) (hz : ‖z‖ = 1) (r : ℕ) :
    ‖baseline z η H r - multiplier z H * z^omega r‖ ≤ varianceCost η H r := by
  rw [baseline,qpart,varianceCost]
  split
  next h =>
    rw [ray,mul_assoc,mul_comm (multiplier z H),← mul_sub,norm_mul,norm_pow,hz,one_pow,one_mul]
    exact (truncation hz (mass_nonneg _) (count_nonneg _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (squareDev_nn _ _)))
  next h =>
    have hc := le_antisymm (le_of_not_gt h) (count_nonneg _ _)
    rw [zero_mul,zero_sub,norm_neg,norm_mul,norm_pow,hz,one_pow,mul_one]
    exact (empty_cost e hz hc).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (squareDev_nn _ _)))

theorem second_difference (e : Regime η H) (hz : ‖z‖ = 1) (hr : 0 < r) :
    ‖z^2 * convSum (kernel η H) (beta z η H) r - multiplier z H * z^omega r‖ ≤ priceAt η H r :=
  (norm_sub_le_norm_sub_add_norm_sub _ (baseline z η H r) _).trans
    (add_le_add (exchange e hz hr) (main_term e hz r))

end OGP.Gain.Pairs
end
end
