import Conjectures.Goldbach.Ogp06LocalLaw.Mellin.Prime

section
/-!
Two bands of primes. The larger band is used for the short factor of
the bilinear sum. Its logarithmic scale dominates the one for insertions.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def sizeAt (s : ℝ) (H : ℕ) := Real.exp (Real.log H ^ s)

def lo (H : ℕ) := sizeAt (47/50) H
def hi (H : ℕ) := sizeAt (19/20) H
def start (η : ℝ) (H : ℕ) := sizeAt (1-η/32) H
def stop (η : ℝ) (H : ℕ) := sizeAt (1-η/64) H

theorem compare_power (C : ℝ) {s t : ℝ} (hst : s < t) :
    ∀ᶠ H : ℕ in atTop, C * Real.log H ^ s ≤ Real.log H ^ t := by
  filter_upwards [logs.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (sub_pos.mpr hst)).comp logs).eventually_ge_atTop C]
    with H hL h
  change C ≤ Real.log H ^ (t-s) at h
  rw [Real.rpow_sub hL] at h
  exact (le_div_iff₀ (by positivity)).mp h

theorem compare_exp (C B : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∀ᶠ H : ℕ in atTop, C * Real.exp (B * Real.log H ^ s) ≤ sizeAt t H := by
  filter_upwards [compare_power (B+1) hst,((tendsto_rpow_atTop hs).comp logs).eventually_ge_atTop C]
    with H h hC
  change C ≤ Real.log H ^ s at hC
  have hle : C ≤ Real.exp (Real.log H ^ s) := by linarith [Real.add_one_le_exp (Real.log H ^ s)]
  refine (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,sizeAt,Real.exp_le_exp]
  linarith only [h]

lemma size_below {t : ℝ} (ht : t < 1) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ H : ℕ in atTop, sizeAt t H ≤ (H:ℝ)^d := by
  filter_upwards [compare_power (1/d) ht,eventually_gt_atTop 0] with H h hH
  rw [Real.rpow_one,div_mul_eq_mul_div,one_mul,div_le_iff₀ hd] at h
  rwa [sizeAt,Real.rpow_def_of_pos (Nat.cast_pos.mpr hH),Real.exp_le_exp]

lemma grow_short {η : ℝ} (he : 0 < η) (h1 : η < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, start η H ≤ 2*(M:ℝ) → (M:ℝ) ≤ stop η H →
      SmallSide η H M := by
  have ht : 0 < 1-η/16 := by linarith
  have ht' := ((tendsto_rpow_atTop ht).comp logs).eventually_ge_atTop 100
  filter_upwards [ht',logs.eventually_ge_atTop 1, floor_big 1,
    compare_exp 2 1 ht (show 1-η/16 < 1-η/32 by linarith),
    compare_power (20*50000) (show 1-η/8 < 1-η/16 by linarith),
    compare_power 2 (show 1/2-η/8 < 1-η/16 by linarith),
    size_below (show 1-η/64 < 1 by linarith) (show (0:ℝ)<1/100 by norm_num)]
    with H ht1 hL hfloor ha hg hr hb M hM hM'
  let x := Real.log H ^ (1-η/16)
  change 100 ≤ x at ht1
  change 2 * Real.exp (1*x) ≤ start η H at ha
  rw [one_mul] at ha
  have hlow : Real.exp x ≤ M := by linarith only [ha,hM]
  have hm : 16 ≤ (M:ℝ) := by linarith only [Real.add_one_le_exp x,hlow,ht1]
  have hp : 0 < (M:ℝ) := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hlow
  rw [Real.log_exp] at hlog
  refine ⟨hm,?_,?_,?_,?_,hM'.trans hb⟩
  · rw [Real.rpow_def_of_pos hp]
    linarith only [ht1,hlog,Real.add_one_le_exp (Real.log M * (1/50))]
  · rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
    change _ ≤ x at hg
    linarith only [hg,hlog]
  · exact (Real.exp_le_exp.mpr hr).trans hlow
  · rw [Real.rpow_one] at hfloor
    exact hfloor.trans ((Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith : 1/2 ≤ 1-η/16))).trans hlow)

end OGP.Gain.Pairs
end
end

section
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

structure Config (η : ℝ) (H : ℕ) : Prop where
  eta : 0 < η
  small : η < 1
  large : 2 ≤ Real.log H
  floor : Real.log H ≤ floorSize H
  low : floorSize H ≤ lo H
  mid : lo H ≤ hi H
  gap : 4 * hi H ^ 2 ≤ start η H
  high : start η H ≤ stop η H
  max : 2 * stop η H ≤ H
  dyad : ∀ M : ℕ, start η H ≤ 2*(M:ℝ) → (M:ℝ) ≤ stop η H → SmallSide η H M

variable {η : ℝ} {H : ℕ}

lemma config (he : 0 < η) (h1 : η < 1) : ∀ᶠ H : ℕ in atTop, Config η H := by
  filter_upwards [logs.eventually_ge_atTop 2,floor_big 1,log_slack 1,
    compare_exp 4 2 (show (0:ℝ)<19/20 by norm_num) (show 19/20 < 1-η/32 by linarith),
    size_below (show 1-η/64 < 1 by linarith) (show (0:ℝ)<1/2 by norm_num),
    grow_short he h1] with H hL hf hsl hg hs ht
  have hl : 1 ≤ Real.log H := by linarith
  rw [Real.rpow_one] at hf hsl
  refine ⟨he,h1,hL,hf,?_,?_,?_,?_,?_,ht⟩
  · exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1/2:ℝ) ≤ 47/50))
  · exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (47/50:ℝ) ≤ 19/20))
  · rwa [two_mul,Real.exp_add,← sq] at hg
  · exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hl (by linarith : 1-η/32 ≤ 1-η/64))
  · rw [le_div_iff₀ (by linarith)] at hsl
    have hp : 0 < stop η H := Real.exp_pos _
    rw [mul_comm]
    exact (mul_le_mul hs hL (by norm_num) (by positivity)).trans hsl

namespace Config

lemma big (c : Config η H) : 2 ≤ lo H := c.large.trans (c.floor.trans c.low)
lemma bigger (c : Config η H) : 2 ≤ hi H := c.big.trans c.mid
lemma width (c : Config η H) : hi H < start η H := by
  nlinarith only [c.bigger,c.gap,sq_nonneg (hi H - 1)]
lemma cap (c : Config η H) : lo H ≤ start η H := c.mid.trans c.width.le
lemma threshold (c : Config η H) :
    Real.exp (Real.log H ^ (1/2-η/16)) ≤ lo H := by
  apply le_trans _ c.low
  exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith [c.large])
    (by linarith [c.eta] : 1/2-η/16 ≤ 1/2))

lemma quotient (c : Config η H) {q M : ℕ} (hq : 0 < q) (hu : (q:ℝ) ≤ hi H)
    (hm : start η H ≤ 2*(M:ℝ)) : hi H < ((M/q:ℕ):ℝ) := by
  have hl := c.bigger
  have hh : 2 * hi H ≤ (M:ℝ)/q := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 2 * hi H)).trans ?_
    nlinarith only [hm,c.gap]
  have ht := Nat.lt_floor_add_one ((M:ℝ)/q)
  rw [Nat.floor_div_eq_div] at ht
  linarith only [ht,hh,hl]

end Config
end OGP.Gain.Pairs
end
end

section
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def window (a b : ℝ) := Ioc ⌊a⌋₊ ⌊b⌋₊
def band (a b : ℝ) := (window a b).filter Nat.Prime
def inserts (H : ℕ) := band (lo H) (hi H)
def carriers (η : ℝ) (H : ℕ) := band (start η H) (stop η H)
def wide (η : ℝ) (H : ℕ) := band (start η H / hi H) (stop η H)

variable {a b η : ℝ} {H p q m : ℕ}

lemma mem_window (ha : 0 ≤ a) (hb : 0 ≤ b) :
    m ∈ window a b ↔ a < (m:ℝ) ∧ (m:ℝ) ≤ b := by
  rw [window,mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb]

lemma mem_band (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p ∈ band a b ↔ p.Prime ∧ a < (p:ℝ) ∧ (p:ℝ) ≤ b := by
  rw [band,mem_filter,mem_window ha hb,and_comm]

lemma band_prime (hp : p ∈ band a b) : p.Prime := (mem_filter.mp hp).2

lemma in_range : m ∈ window (start η H) (stop η H) ↔
    start η H < (m:ℝ) ∧ (m:ℝ) ≤ stop η H :=
  mem_window (Real.exp_pos _).le (Real.exp_pos _).le

lemma mem_inserts : q ∈ inserts H ↔ q.Prime ∧ lo H < (q:ℝ) ∧ (q:ℝ) ≤ hi H :=
  mem_band (Real.exp_pos _).le (Real.exp_pos _).le

lemma mem_carriers : p ∈ carriers η H ↔ p.Prime ∧ start η H < (p:ℝ) ∧ (p:ℝ) ≤ stop η H :=
  mem_band (Real.exp_pos _).le (Real.exp_pos _).le

lemma mem_wide : p ∈ wide η H ↔ p.Prime ∧ start η H / hi H < (p:ℝ) ∧ (p:ℝ) ≤ stop η H :=
  mem_band (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le

lemma Config.spread (c : Config η H) : hi H < start η H / hi H := by
  rw [lt_div_iff₀ (show 0 < hi H from Real.exp_pos _)]
  nlinarith only [c.gap, c.bigger,sq_nonneg (hi H - 1)]

lemma Config.large_factor (c : Config η H) (hq : q ∈ inserts H)
    (hm : m ∈ window (start η H) (stop η H)) : hi H < ((m/q:ℕ):ℝ) := by
  obtain ⟨hq,_,hu⟩ := mem_inserts.mp hq
  exact c.quotient hq.pos hu (by linarith [(in_range.mp hm).1,Nat.cast_nonneg (α := ℝ) m])

lemma Config.distinct (c : Config η H) (hq : q ∈ inserts H) (hp : p ∈ wide η H) :
    q < p := by
  exact Nat.cast_lt.mp (((mem_inserts.mp hq).2.2.trans_lt c.spread).trans (mem_wide.mp hp).2.1)

lemma wide_of_product (hq : q ∈ inserts H) (hp : p.Prime)
    (hm : q*p ∈ window (start η H) (stop η H)) : p ∈ wide η H := by
  obtain ⟨hl,hu⟩ := in_range.mp hm
  rw [Nat.cast_mul] at hl hu
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast (band_prime hq).one_lt.le
  refine mem_wide.mpr ⟨hp,(div_lt_iff₀ (Real.exp_pos _)).mpr ?_,?_⟩
  · rw [mul_comm]
    exact hl.trans_le (mul_le_mul_of_nonneg_right (mem_inserts.mp hq).2.2 (Nat.cast_nonneg _))
  · exact (le_mul_of_one_le_left (Nat.cast_nonneg p) hq1).trans hu

lemma Config.carriers_wide (c : Config η H) : carriers η H ⊆ wide η H := by
  intro p hp
  obtain ⟨hp,hl,hu⟩ := mem_carriers.mp hp
  exact mem_wide.mpr ⟨hp,(div_le_self (Real.exp_pos _).le (by linarith [c.bigger])).trans_lt hl,hu⟩

lemma sem_support (hne : sem q m ≠ 0) : q ∣ m ∧ (m/q).Prime := by
  have hd : q ∣ m := of_not_not (fun h => hne (ite_eq_right h))
  exact ⟨hd,of_not_not (fun h => hne (by simp [sem,hd,pl,h]))⟩

lemma Config.unique (c : Config η H) (hm : m ∈ window (start η H) (stop η H))
    {r : ℕ} (hq : q ∈ inserts H) (hr : r ∈ inserts H)
    (hd : sem q m ≠ 0) (hd' : r ∣ m) : r = q := by
  have hq' := band_prime hq
  have hr' := band_prime hr
  obtain ⟨hu,hp⟩ := sem_support hd
  have hlt := Nat.cast_lt.mp ((mem_inserts.mp hr).2.2.trans_lt (c.large_factor hq hm))
  rw [← Nat.mul_div_cancel' hu,hr'.dvd_mul,Nat.prime_dvd_prime_iff_eq hr' hq',
    Nat.prime_dvd_prime_iff_eq hr' hp] at hd'
  exact hd'.resolve_right hlt.ne

end OGP.Gain.Pairs
end
end

section
/-! Normalization and support of the prime-pair difference. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def ratio (q p : ℕ) : ℝ := Real.log p / Real.log (↑(q*p) : ℝ)

lemma mass_nonneg (S : Finset ℕ) : 0 ≤ mass S :=
  sum_nonneg fun _ _ => by positivity

lemma pl_norm (m : ℕ) : pl m * invlog m = if m.Prime then 1 else 0 := by
  unfold pl invlog
  split
  next hp =>
    have h : 0 < Real.log m := Real.log_pos (by exact_mod_cast hp.one_lt)
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')
  · simp

lemma decompose (S : Finset ℕ) (m : ℕ) :
    raw S m = (∑ q ∈ S, sem q m * invlog m) -
      if m.Prime then (mass S : ℂ) else 0 := by
  have he : (if m.Prime then (mass S : ℂ) else 0) = mass S * (pl m * invlog m) := by
    rw [pl_norm]; split <;> simp
  rw [he,raw,mass,Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [diff,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  ring

variable {q p m H : ℕ} {η : ℝ}

lemma sem_weight (hq : 0 < q) (hp : p.Prime) :
    sem q (q*p) * invlog (q*p) = ratio q p := by
  simp [sem,pl,hp,Nat.mul_div_cancel_left _ hq,invlog,ratio,div_eq_mul_inv]

lemma ratio_range (hq : 0 < q) (hp : p.Prime) : ratio q p ∈ Set.Icc (0:ℝ) 1 := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h2 : (p:ℝ) ≤ ((q*p:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left p hq
  have h := Real.log_pos h1
  have hl := Real.log_le_log (by linarith : 0 < (p:ℝ)) h2
  exact ⟨div_nonneg h.le (h.le.trans hl),div_le_one_of_le₀ hl (h.le.trans hl)⟩

lemma sem_bound (hq : 0 < q) (m : ℕ) : ‖sem q m * invlog m‖ ≤ 1 := by
  by_cases hn : sem q m = 0
  · simp [hn]
  obtain ⟨hd,hp⟩ := sem_support hn
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  rw [sem_weight hq hp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ratio_range hq hp).1]
  exact (ratio_range hq hp).2

lemma Config.raw_bound (c : Config η H) (hm : m ∈ window (start η H) (stop η H)) :
    ‖raw (inserts H) m‖ ≤ 1 + mass (inserts H) := by
  rw [decompose]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hx : ∃ q ∈ inserts H, sem q m ≠ 0
    · obtain ⟨q,hq,hd⟩ := hx
      rw [sum_eq_single_of_mem q hq (fun r hr hrq => ?_)]
      · exact sem_bound (band_prime hq).pos m
      have he : sem r m = 0 := by
        by_contra hn
        exact hrq (c.unique hm hq hr hd (sem_support hn).1)
      rw [he,zero_mul]
    push Not at hx
    rw [sum_eq_zero (fun q hq => by rw [hx _ hq,zero_mul]),norm_zero]
    exact zero_le_one
  · split
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _)]
    · rw [norm_zero]; exact mass_nonneg _

lemma Config.raw_primes (c : Config η H) (hm : m ∈ window (start η H) (stop η H))
    (hr : raw (inserts H) m ≠ 0) (hp : p.Prime) (hd : p ∣ m) : lo H < (p:ℝ) := by
  by_cases h : m.Prime
  · rw [(Nat.prime_dvd_prime_iff_eq hp h).mp hd]
    exact c.cap.trans_lt (in_range.mp hm).1
  rw [decompose,ite_eq_right h,sub_zero] at hr
  obtain ⟨q,hq,hne⟩ := exists_ne_zero_of_sum_ne_zero hr
  obtain ⟨hdq,hpp⟩ := sem_support (left_ne_zero_of_mul hne)
  rw [← Nat.mul_div_cancel' hdq,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp (band_prime hq),
    Nat.prime_dvd_prime_iff_eq hp hpp] at hd
  rcases hd with he|he
  · rw [he]; exact (mem_inserts.mp hq).2.1
  · rw [he]; exact c.mid.trans_lt (c.large_factor hq hm)

end OGP.Gain.Pairs
end
end

section
/-! Verification of all the short-variable conditions, including truncations. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def kernel (η : ℝ) (H m : ℕ) : ℂ :=
  if m ∈ window (start η H) (stop η H) then raw (inserts H) m else 0

def factor (H : ℕ) := 1 + mass (inserts H)

lemma factor_pos (H : ℕ) : 0 < factor H := add_pos_of_pos_of_nonneg one_pos (mass_nonneg _)

variable {η : ℝ} {H M m h : ℕ}

def column (c : Config η H) : Column :=
  ⟨fun m => kernel η H m / factor H,fun m => by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos _)]
    refine div_le_one_of_le₀ ?_ (factor_pos _).le
    unfold kernel
    split
    next hm => exact c.raw_bound hm
    · rw [norm_zero]; exact (factor_pos _).le⟩

lemma support {c : Config η H} (hn : (column c).value m ≠ 0) :
    m ∈ window (start η H) (stop η H) ∧ raw (inserts H) m ≠ 0 := by
  by_cases hm : m ∈ window (start η H) (stop η H)
  · refine ⟨hm,fun he => hn ?_⟩
    simp [column,kernel,hm,he]
  · simp [column,kernel,hm] at hn

lemma coprime {c : Config η H} (hh : 1 ≤ h) (hl : (h:ℝ) ≤ Real.log H)
    (hn : (column c).value m ≠ 0) : m.Coprime h := by
  obtain ⟨hm,hne⟩ := support hn
  refine Nat.coprime_of_dvd fun p hp hd => Nat.not_dvd_of_pos_of_lt hh ?_
  exact Nat.cast_lt.mp ((hl.trans (c.floor.trans c.low)).trans_lt (c.raw_primes hm hne hp hd))

lemma rough (c : Config η H) (M : ℕ) : Rough η H M (column c) := by
  intro m _ hn p hp
  obtain ⟨hm,hne⟩ := support hn
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact (Nat.floor_lt (Real.exp_pos _).le).mpr (c.threshold.trans_lt (c.raw_primes hm hne hp hd))

lemma clipped (c : Config η H) (hh : 1 ≤ h) (hl : (h:ℝ) ≤ Real.log H)
    (hM : 1 ≤ M) (hlo : start η H ≤ 2*(M:ℝ)) (hhi : (M:ℝ) ≤ stop η H) (u : ℕ) :
    slice H h M (clip (column c) u) := by
  let a := max M ⌊start η H⌋₊
  let b := min (2*M) (min u ⌊stop η H⌋₊)
  have hc : 2*M ≤ H := by
    have hu := (mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 2)).trans c.max
    exact_mod_cast hu
  refine ⟨inserts H,a,b,factor H,factor_pos _,le_add_of_nonneg_left zero_le_one,
    le_max_left _ _,min_le_left _ _,hc,hM,?_,?_⟩
  · intro q hq
    obtain ⟨hp,hq1,hq2⟩ := mem_inserts.mp hq
    exact ⟨hp,c.low.trans hq1.le,(c.low.trans c.mid).trans (c.quotient hp.pos hq2 hlo).le⟩
  intro m hm
  have he : coeff h (clip (column c) u) m =
      if m ≤ u then (column c).value m else 0 := by
    by_cases hz : (column c).value m = 0
    · simp [coeff,clip,hz]
    · have hx : m.Coprime h := coprime hh hl hz
      rw [coeff,ite_eq_left hx,one_mul]
      rfl
  have he' : m ∈ Ioc a b ↔ m ≤ u ∧ m ∈ window (start η H) (stop η H) := by
    simp only [a,b,window,mem_Ioc,max_lt_iff,le_min_iff,(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2,
      true_and]
    tauto
  rw [he,if_congr he' rfl rfl]
  by_cases hu : m ≤ u <;> by_cases ht : m ∈ window (start η H) (stop η H) <;>
    simp [hu,ht,column,kernel]

theorem fits (c : Config η H) : Fits slice η H (column c) := by
  refine ⟨fun h hh _ hl => ⟨?_,?_⟩,fun h hh hl _ hn => coprime hh hl hn⟩
  · by_contra hn
    have hm := (in_range.mp (support hn).1).1
    rw [Nat.cast_one] at hm
    linarith only [hm,c.cap,c.big]
  intro M hM hne
  obtain ⟨m,hm,hn⟩ := hne
  obtain ⟨hlo,hhi⟩ := in_range.mp (support hn).1
  have hlow : start η H ≤ 2*(M:ℝ) := hlo.le.trans (by exact_mod_cast (mem_Ioc.mp hm).2)
  have hu : (M:ℝ) ≤ stop η H := (Nat.cast_le.mpr (mem_Ioc.mp hm).1.le).trans hhi
  exact ⟨c.dyad M hlow hu,clipped c hh hl hM hlow hu,rough c _⟩

end OGP.Gain.Pairs
end
end

section
/-! Counts of distinct prime factors from prescribed sets. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def hits (S : Finset ℕ) (r : ℕ) := S.filter (· ∣ r)

def count (S : Finset ℕ) (r : ℕ) : ℝ := (hits S r).card

def envelope (H : ℕ) := Real.log H ^ (3/50:ℝ)

variable {S T : Finset ℕ} {r p H : ℕ} {η : ℝ}

lemma mem_hits : p ∈ hits S r ↔ p ∈ S ∧ p ∣ r := mem_filter

lemma count_nonneg (S : Finset ℕ) (r : ℕ) : 0 ≤ count S r := Nat.cast_nonneg _

lemma hits_mono (h : S ⊆ T) (r : ℕ) : hits S r ⊆ hits T r :=
  filter_subset_filter _ h

lemma count_mono (h : S ⊆ T) (r : ℕ) : count S r ≤ count T r :=
  Nat.cast_le.mpr (card_le_card (hits_mono h r))

lemma count_log (hr : 0 < r) {d : ℝ} (hS : ∀ p ∈ S, Nat.Prime p ∧ d ≤ Real.log p) :
    count S r * d ≤ Real.log r := by
  have ht (p) (hp : p ∈ hits S r) := hS p (mem_hits.mp hp).1
  have hsub : hits S r ⊆ r.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(ht _ hp).1,(mem_hits.mp hp).2,hr.ne'⟩
  have hle := Nat.le_of_dvd hr ((prod_dvd_prod_of_subset _ _ id hsub).trans
    (Nat.prod_primeFactors_dvd r))
  have hpos (p) (hp : p ∈ hits S r) : 0 < (p:ℝ) := Nat.cast_pos.mpr (ht _ hp).1.pos
  have hupper : ∏ p ∈ hits S r, (p:ℝ) ≤ (r:ℝ) := by
    simpa only [Nat.cast_prod,id_eq] using (Nat.cast_le (α := ℝ)).mpr hle
  calc
    _ = ∑ _p ∈ hits S r, d := by rw [sum_const,nsmul_eq_mul]; rfl
    _ ≤ ∑ p ∈ hits S r, Real.log p := sum_le_sum fun p hp => (ht p hp).2
    _ = Real.log (∏ p ∈ hits S r, (p:ℝ)) := (Real.log_prod fun p hp => (hpos p hp).ne').symm
    _ ≤ Real.log r := Real.log_le_log (prod_pos hpos) hupper

lemma count_le (c : Config η H) (hr : r ∈ Ioc 0 H)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ lo H ≤ p) : count S r ≤ envelope H := by
  have hl : 0 < Real.log H := by linarith [c.large]
  obtain ⟨hr0,hrH⟩ := mem_Ioc.mp hr
  have he : envelope H * Real.log H ^ (47/50:ℝ) = Real.log H := by
    rw [envelope,← Real.rpow_add hl,show (3/50:ℝ)+47/50=1 by norm_num,Real.rpow_one]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.log H ^ (47/50:ℝ))
  rw [he]
  refine (count_log hr0 ?_).trans (Real.log_le_log (Nat.cast_pos.mpr hr0) (Nat.cast_le.mpr hrH))
  intro p hp
  have ha := Real.log_le_log (show 0 < lo H from Real.exp_pos _) (hS p hp).2
  rw [lo,sizeAt,Real.log_exp] at ha
  exact ⟨(hS p hp).1,ha⟩

lemma inserts_le (c : Config η H) (hr : r ∈ Ioc 0 H) : count (inserts H) r ≤ envelope H :=
  count_le c hr fun _ hp => ⟨band_prime hp,(mem_inserts.mp hp).2.1.le⟩

lemma wide_le (c : Config η H) (hr : r ∈ Ioc 0 H) : count (wide η H) r ≤ envelope H :=
  count_le c hr fun _ hp =>
    ⟨band_prime hp,(c.mid.trans c.spread.le).trans (mem_wide.mp hp).2.1.le⟩

lemma carriers_le (c : Config η H) (hr : r ∈ Ioc 0 H) : count (carriers η H) r ≤ envelope H :=
  (count_mono c.carriers_wide r).trans (wide_le c hr)

lemma envelope_one (c : Config η H) : 1 ≤ envelope H :=
  Real.one_le_rpow (by linarith [c.large] : 1 ≤ Real.log H) (by norm_num)

end OGP.Gain.Pairs
end
end

section
/-!
Expanding the short column on the divisor side. The larger prime ranges
over a slightly wider band because it is the product that is cut off.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def pay (η : ℝ) (H : ℕ) (β : ℕ → ℂ) (r q p : ℕ) : ℂ :=
  if q*p ∈ window (start η H) (stop η H) then ratio q p * β (r/(q*p)) else 0

def pairs (η : ℝ) (H : ℕ) (β : ℕ → ℂ) (r : ℕ) :=
  ∑ q ∈ hits (inserts H) r, ∑ p ∈ hits (wide η H) r, pay η H β r q p

def singles (η : ℝ) (H : ℕ) (β : ℕ → ℂ) (r : ℕ) :=
  ∑ p ∈ hits (carriers η H) r, β (r/p)

variable {η : ℝ} {H q p r : ℕ}

lemma product_dvd (c : Config η H) (hq : q ∈ hits (inserts H) r)
    (hp : p ∈ hits (wide η H) r) : q*p ∣ r := by
  obtain ⟨hq,hdq⟩ := mem_hits.mp hq
  obtain ⟨hp,hdp⟩ := mem_hits.mp hp
  have hc := prime_large (band_prime hp) (c.distinct hq hp) (band_prime hq).pos
  exact hc.symm.mul_dvd_of_dvd_of_dvd hdq hdp

lemma expand_pair (c : Config η H) (hr : 0 < r) (hq : q ∈ hits (inserts H) r)
    (β : ℕ → ℂ) :
    (∑ m ∈ r.divisors.filter (· ∈ window (start η H) (stop η H)),
      sem q m * invlog m * β (r/m)) = ∑ p ∈ hits (wide η H) r, pay η H β r q p := by
  let s := r.divisors.filter (· ∈ window (start η H) (stop η H))
  have hq' := (mem_hits.mp hq).1
  have hq0 := (band_prime hq').pos
  have hs : s.filter (fun m => q ∣ m ∧ (m/q).Prime) ⊆ s := filter_subset _ _
  rw [← sum_subset hs (fun m hm hn => ?_)]
  swap
  · have hz : sem q m = 0 := by
      by_contra he
      exact hn (mem_filter.mpr ⟨hm,sem_support he⟩)
    rw [hz,zero_mul,zero_mul]
  simp only [pay,← sum_filter]
  refine sum_nbij' (· / q) (q * ·) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,hd,hp⟩ := mem_filter.mp hm
    obtain ⟨hm,hW⟩ := mem_filter.mp hm
    have he : q*(m/q) ∈ window (start η H) (stop η H) := by rwa [Nat.mul_div_cancel' hd]
    exact mem_filter.mpr ⟨mem_hits.mpr ⟨wide_of_product hq' hp he,
      (Nat.div_dvd_of_dvd hd).trans (Nat.mem_divisors.mp hm).1⟩,he⟩
  · intro p hp
    obtain ⟨hp,hw⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨product_dvd c hq hp,hr.ne'⟩,hw⟩,
      dvd_mul_right _ _,?_⟩
    rw [Nat.mul_div_cancel_left _ hq0]
    exact band_prime (mem_hits.mp hp).1
  · exact fun m hm => Nat.mul_div_cancel' (mem_filter.mp hm).2.1
  · exact fun p _ => Nat.mul_div_cancel_left p hq0
  · intro m hm
    obtain ⟨hd,hp⟩ := (mem_filter.mp hm).2
    rw [← sem_weight hq0 hp,Nat.mul_div_cancel' hd]

lemma expand (c : Config η H) (hr : 0 < r) (β : ℕ → ℂ) :
    convSum (kernel η H) β r =
      pairs η H β r - mass (inserts H) * singles η H β r := by
  simp only [convSum,kernel,ite_mul,zero_mul,← sum_filter,decompose,sub_mul,
    sum_sub_distrib,sum_mul]
  congr 1
  · rw [sum_comm]
    unfold pairs
    have hs : hits (inserts H) r ⊆ inserts H := filter_subset _ _
    rw [← sum_subset hs (fun q hq hn => ?_)]
    · exact sum_congr rfl fun q hq => expand_pair c hr hq β
    refine sum_eq_zero fun m hm => ?_
    have hz : sem q m = 0 := by
      by_contra he
      exact hn (mem_hits.mpr ⟨hq,(sem_support he).1.trans
        (Nat.mem_divisors.mp (mem_filter.mp hm).1).1⟩)
    rw [hz,zero_mul,zero_mul]
  · rw [singles,mul_sum]
    congr 1
    ext p
    simp only [hits,carriers,band,mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.1.2,h.2⟩,h.1.1.1⟩,fun h => ⟨⟨⟨h.2,hr.ne'⟩,h.1.1⟩,h.1.2⟩⟩

end OGP.Gain.Pairs
end
end

section
/-! A deterministic bound on the convolution, including all atypical integers. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

variable {η : ℝ} {H r q p : ℕ} {β : ℕ → ℂ}

lemma div_in (hr : r ∈ Ioc 0 H) (hd : p ∣ r) : r/p ∈ Ioc 0 H := by
  obtain ⟨hr0,hrH⟩ := mem_Ioc.mp hr
  exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr0 hd) (Nat.pos_of_dvd_of_pos hd hr0),
    (Nat.div_le_self _ _).trans hrH⟩

lemma pair_norm (c : Config η H) (hr : r ∈ Ioc 0 H)
    (hb : ∀ t ∈ Ioc 0 H, ‖β t‖ ≤ envelope H)
    (hq : q ∈ hits (inserts H) r) (hp : p ∈ hits (wide η H) r) :
    ‖pay η H β r q p‖ ≤ envelope H := by
  unfold pay
  split
  · have ht := ratio_range (band_prime (mem_hits.mp hq).1).pos (band_prime (mem_hits.mp hp).1)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hb _ (div_in hr (product_dvd c hq hp)))
  · rw [norm_zero]; exact zero_le_one.trans (envelope_one c)

lemma sum_bound {S : Finset ℕ} {f : ℕ → ℂ} {B B' : ℝ} (hb : 0 ≤ B)
    (hc : count S r ≤ B') (hf : ∀ p ∈ hits S r, ‖f p‖ ≤ B) :
    ‖∑ p ∈ hits S r, f p‖ ≤ B'*B := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hf).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hb

lemma conv_kernel (c : Config η H) (β : ℕ → ℂ) (r : ℕ) :
    convSum (column c).value β r = convSum (kernel η H) β r / factor H := by
  rw [convSum,convSum,sum_div]
  refine sum_congr rfl fun m _ => ?_
  change kernel η H m / (factor H:ℂ) * β _ = _
  ring

lemma conv_norm (c : Config η H) (hb : ∀ t ∈ Ioc 0 H, ‖β t‖ ≤ envelope H)
    (r : ℕ) (hr : r ∈ Ioc 0 H) :
    ‖convSum (column c).value β r‖ ≤ envelope H ^ 3 := by
  rw [conv_kernel,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos _),
    div_le_iff₀ (factor_pos _),expand c (mem_Ioc.mp hr).1]
  have he := envelope_one c
  have hp : 0 < envelope H := zero_lt_one.trans_le he
  have h₁ : ‖pairs η H β r‖ ≤ envelope H ^ 3 := by
    rw [show envelope H ^ 3 = envelope H * (envelope H * envelope H) by ring]
    exact sum_bound (by positivity) (inserts_le c hr) (fun q hq =>
      sum_bound hp.le (wide_le c hr) (fun p hp' => pair_norm c hr hb hq hp'))
  have h₂ : ‖singles η H β r‖ ≤ envelope H ^ 3 := by
    refine (sum_bound hp.le (carriers_le c hr)
      (fun _ hd => hb _ (div_in hr (mem_hits.mp hd).2))).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ he (by decide)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _)]
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (mass_nonneg _))).trans_eq (by unfold factor; ring)

end OGP.Gain.Pairs
end
end

section
/-! Prime harmonic masses on the two logarithmic scales. -/
noncomputable section
open Finset Filter ErdosStraus.PrimeEstimates.Mertens
open scoped Classical
namespace OGP.Gain.Pairs

def center (X : ℝ) := Real.log (Real.log X)

lemma centers : Tendsto (fun H : ℕ => center H) atTop atTop :=
  Real.tendsto_log_atTop.comp logs

lemma slow {s : ℝ} (hs : 0 < s) (r : ℝ) :
    ∀ᶠ H : ℕ in atTop, center H ^ r ≤ Real.log H ^ s := by
  filter_upwards [logs.eventually (isLittleO_log_rpow_rpow_atTop r hs).eventuallyLE,
    logs.eventually_ge_atTop 1,centers.eventually_ge_atTop 0] with H h hL hy
  have hL0 : 0 ≤ Real.log H := zero_le_one.trans hL
  change ‖center H ^ r‖ ≤ ‖Real.log H ^ s‖ at h
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hy _),
    abs_of_nonneg (Real.rpow_nonneg hL0 _)] using h

lemma mass_band {a b : ℝ} (hab : a ≤ b) :
    mass (band a b) = primeReciprocalSum ⌊b⌋₊ - primeReciprocalSum ⌊a⌋₊ := by
  have he : band a b = primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊ := by
    ext p
    rw [band,window,mem_filter,mem_Ioc,Finset.mem_sdiff,mem_primesUpTo,mem_primesUpTo,← not_le]
    tauto
  have hs : primesUpTo ⌊a⌋₊ ⊆ primesUpTo ⌊b⌋₊ := by
    intro p hp
    obtain ⟨hp,ha⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨hp,ha.trans (Nat.floor_mono hab)⟩
  rw [he,mass,sum_sdiff_eq_sub hs]
  rfl

theorem harmonic : ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 2 ≤ a → a ≤ b →
    |mass (band a b) - (center b - center a)| ≤ C / Real.log a := by
  obtain ⟨C,hC,h⟩ := mertensSecond
  refine ⟨2*C,by positivity,fun a b ha hab => ?_⟩
  have hl : 0 < Real.log a := Real.log_pos (by linarith)
  have hb := (h b (ha.trans hab)).trans
    (div_le_div_of_nonneg_left hC.le hl (Real.log_le_log (by linarith) hab))
  rw [mass_band hab,center,center,two_mul,add_div]
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb.1,hb.2,(abs_le.mp (h a ha)).1,(abs_le.mp (h a ha)).2]

lemma center_size {H : ℕ} (hl : 0 < Real.log H) (s : ℝ) :
    center (sizeAt s H) = s * center H := by
  rw [center,sizeAt,Real.log_exp,Real.log_rpow hl,center]

lemma band_mass {s t : ℝ} (hs : 0 < s) (ht : s < t) :
    ∀ᶠ H : ℕ in atTop,
      |mass (band (sizeAt s H) (sizeAt t H)) - (t-s)*center H| ≤ 1 := by
  obtain ⟨C,hC,hh⟩ := harmonic
  filter_upwards [logs.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hs).comp logs).eventually_ge_atTop C] with H hL hC'
  have hp := zero_lt_one.trans_le hL
  have ha : 2 ≤ sizeAt s H := by
    unfold sizeAt
    linarith only [Real.one_le_rpow hL hs.le, Real.add_one_le_exp (Real.log H ^ s)]
  have hab : sizeAt s H ≤ sizeAt t H :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL ht.le)
  have hx := hh _ _ ha hab
  rw [center_size hp,center_size hp,← sub_mul] at hx
  refine hx.trans ?_
  rw [sizeAt,Real.log_exp]
  exact div_le_one_of_le₀ hC' (by positivity)

lemma insert_mass :
    ∀ᶠ H : ℕ in atTop, |mass (inserts H) - (1/100)*center H| ≤ 1 := by
  simpa only [inserts,lo,hi,show (19/20:ℝ)-47/50=1/100 by norm_num] using
    band_mass (show (0:ℝ) < 47/50 by norm_num) (show (47/50:ℝ)<19/20 by norm_num)

lemma carrier_mass {η : ℝ} (he : 0 < η) (h1 : η < 1) :
    ∀ᶠ H : ℕ in atTop, |mass (carriers η H) - (η/64)*center H| ≤ 1 := by
  simpa only [carriers,start,stop,show 1-η/64-(1-η/32) = η/64 by ring] using
    band_mass (show 0 < 1-η/32 by linarith) (show 1-η/32 < 1-η/64 by linarith)

lemma factor_le : ∀ᶠ H : ℕ in atTop, factor H ≤ envelope H := by
  filter_upwards [insert_mass,centers.eventually_ge_atTop 10,
    slow (show (0:ℝ)<3/50 by norm_num) 1] with H h hy hL
  rw [Real.rpow_one] at hL
  unfold factor envelope
  linarith only [(abs_le.mp h).2,hy,hL]

end OGP.Gain.Pairs
end
end

section
/-!
Cancellation in the prime-pair difference. The test on the complementary
factor may reach the full deterministic bound for a count of insertions.
-/
noncomputable section
open Finset Filter OGP.Shift
open scoped Classical
namespace OGP.Gain.Pairs

def Cancel (W : ℕ → ℝ) (η : ℝ) (H : ℕ) : Prop :=
  ∀ (X : ℕ) (h : ℤ), h ≠ 0 → 4*(1+X+h.natAbs) < H → h.natAbs ∣ H →
    (h.natAbs:ℝ) ≤ Real.log H → ∀ β : ℕ → ℂ, (∀ t ∈ Ioc 0 H, ‖β t‖ ≤ envelope H) →
    ‖∑ n ∈ indices h X, (W n:ℂ)*shifted (convSum (kernel η H) β) h n‖ ≤
      (H:ℝ)/(Real.log H)^(1/8:ℝ)

lemma release_cost (D : ℝ) :
    ∀ᶠ H : ℕ in atTop, D*H*(Real.log H)^(-1/2+(1:ℝ)/8)*envelope H ^ 3 * factor H ≤
      (H:ℝ)/(Real.log H)^(1/8:ℝ) := by
  filter_upwards [factor_le,logs.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (show (0:ℝ)<1/100 by norm_num)).comp logs).eventually_ge_atTop D]
    with H hf hl hd'
  have hp : 0 < Real.log H := zero_lt_one.trans_le hl
  have he : 0 < envelope H := Real.rpow_pos_of_pos hp _
  have hff := factor_pos H
  change D ≤ (Real.log H)^(1/100:ℝ) at hd'
  calc
    _ ≤ (Real.log H)^(1/100:ℝ)*H*(Real.log H)^(-1/2+(1:ℝ)/8)*envelope H ^ 3 * envelope H := by
      gcongr
    _ = (H:ℝ)*((Real.log H)^(1/100:ℝ)*(Real.log H)^(-1/2+(1:ℝ)/8)*
        (Real.log H)^((3/50:ℝ)*4)) := by
      rw [Real.rpow_mul hp.le,Real.rpow_ofNat]
      unfold envelope
      ring
    _ = _ := by
      rw [← Real.rpow_add hp,← Real.rpow_add hp,show (1/100:ℝ)+(-1/2+1/8)+3/50*4=-(1/8) by norm_num,
        Real.rpow_neg hp.le]
      rw [div_eq_mul_inv (H:ℝ)]

theorem release {W : ℕ → ℝ} (hw : Uniform W) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ᶠ H : ℕ in atTop, Cancel W η H := by
  obtain ⟨η,he,h1,ht⟩ := transfer_weight hw (show (0:ℝ)<1/8 by norm_num) (by norm_num)
  obtain ⟨D,_,hs⟩ := ht slice saves
  refine ⟨η,he,h1,?_⟩
  filter_upwards [hs,config he h1,release_cost D] with H hest c hcost
  intro X h hh hx hdiv hL β hb
  have he1 := envelope_one c
  have he0 := zero_lt_one.trans_le he1
  have hbe (t) (ht : t ∈ Ioc 0 H) : ‖β t‖ ≤ envelope H ^ 3 :=
    (hb _ ht).trans (le_self_pow₀ he1 (by decide))
  have hh' := hest X h hh hx hdiv hL _ (fits c) β _ (by positivity : 0 < envelope H ^ 3)
    hbe (conv_norm c hb)
  have hi := mul_le_mul_of_nonneg_right hh' (factor_pos H).le
  refine le_of_eq_of_le ?_ (hi.trans hcost)
  have ho : ‖(factor H:ℂ)‖ = factor H := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos _)]
  have hne : (factor H:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factor_pos H).ne'
  conv_rhs =>
    arg 2
    rw [← ho]
  rw [← norm_mul,sum_mul]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [shifted,shifted,conv_kernel,mul_assoc,div_mul_cancel₀ _ hne]

end OGP.Gain.Pairs
end
end
