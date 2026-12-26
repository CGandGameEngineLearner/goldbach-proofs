import Conjectures.TriangleLogSaving.Fb08.Smooth

noncomputable section
namespace FB08
open Filter Finset
open Real (log)
open scoped Classical

private def bmValue (n : ℕ) : ℝ := if n.Prime then log n else 0
private def bmSum (n : ℕ) : ℝ := ∑ i ∈ Ioc 0 n, bmValue i
private def bmAvg (n : ℕ) : ℝ := bmSum n / n

private lemma bm_avg : ∀ᶠ n : ℕ in atTop, 1/2 ≤ bmAvg n ∧ bmAvg n ≤ 2 := by
  have h : Tendsto bmAvg atTop (nhds 1) := by
    unfold bmAvg bmSum bmValue
    simpa only [Function.comp_def, Chebyshev.theta, Nat.floor_natCast, sum_filter,
      bmValue, bmAvg, bmSum] using Chebyshev.tendsto_theta_div_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (h.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num)).and
      (h.eventually_lt_const (show (1:ℝ) < 2 by norm_num)) |>.mono fun _ ha =>
        ⟨ha.1.le, ha.2.le⟩

private lemma bm_log_gap {x : ℝ} (h : 1 ≤ x) {u : ℝ} (hu : 1/2 ≤ u ∧ u ≤ 2) :
    (log (x+1) - log x) / 4 ≤ u / (x+1) ∧
    u / (x+1) ≤ 4 * (log (x+1) - log x) := by
  have hp : 0 < x := by linarith
  have hq : 0 < x+1 := by linarith
  have l := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have r := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hp.ne' hq.ne'] at l
  rw [Real.log_div hq.ne' hp.ne'] at r
  have le : 1 / (x+1) ≤ log (x+1) - log x := by
    rw [show 1 / (x+1) = 1 - x/(x+1) by field_simp; ring]
    linarith only [l]
  have ge : log (x+1) - log x ≤ 1 / x := by
    rw [show 1 / x = (x+1)/x - 1 by field_simp; ring]
    exact r
  constructor
  · refine le_trans (div_le_div_of_nonneg_right ge (by norm_num)) ?_
    rw [div_div, div_le_div_iff₀ (by positivity) hq]
    linarith only [h, mul_le_mul_of_nonneg_left hu.1 hp.le]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by norm_num))
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by linarith [hu.2]) hq.le

private lemma bm_step {n : ℕ} (hn : 1 ≤ n) :
    bmValue (n+1) / ((n:ℝ)+1) - bmAvg (n+1) + bmAvg n = bmAvg n / ((n:ℝ)+1) := by
  have hp : 0 < (n:ℝ) := by positivity
  have h : bmSum (n+1) = bmSum n + bmValue (n+1) := by
    unfold bmSum
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
  rw [bmAvg, bmAvg, h, Nat.cast_succ]
  field_simp
  ring

private lemma bm_partial {N M : ℕ} (hN : 1 ≤ N) (hm : N ≤ M)
    (ht : ∀ t, N ≤ t → 1/2 ≤ bmAvg t ∧ bmAvg t ≤ 2) :
    (log M - log N) / 4 ≤ (∑ i ∈ Ioc N M, bmValue i / i) - bmAvg M + bmAvg N ∧
    (∑ i ∈ Ioc N M, bmValue i / i) - bmAvg M + bmAvg N ≤ 4 * (log M - log N) := by
  induction M, hm using Nat.le_induction with
  | base => simp
  | succ t ht' ih =>
    have hx : 1 ≤ (t:ℝ) := by exact_mod_cast hN.trans ht'
    have hs := bm_step (hN.trans ht')
    obtain ⟨hl, hr⟩ := bm_log_gap hx (ht t ht')
    rw [sum_Ioc_succ_top ht', Nat.cast_succ]
    constructor
    · linarith only [hs, hl, ih.1]
    · linarith only [hs, hr, ih.2]


private lemma bm_floor_log {x : ℝ} (hx : 1 ≤ x) :
    log x - 1 ≤ log ⌊x⌋₊ ∧ log ⌊x⌋₊ ≤ log x := by
  have h1 : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast (Nat.one_le_floor_iff _).mpr hx
  have hpos := zero_lt_one.trans_le h1
  have hx' := zero_lt_one.trans_le hx
  refine ⟨?_, Real.log_le_log hpos (Nat.floor_le hx'.le)⟩
  have hi : x / (⌊x⌋₊:ℝ) ≤ 2 := (div_le_iff₀ hpos).mpr
    (by linarith only [h1, Nat.lt_floor_add_one x])
  have hl := Real.log_le_sub_one_of_pos (div_pos hx' hpos)
  rw [Real.log_div hx'.ne' hpos.ne'] at hl
  linarith only [hl, hi]

private lemma bm_log_sum :
    ∀ᶠ X : ℕ in atTop,
      log X / 500 ≤ (∑ p ∈ band X, log p / p) ∧
      (∑ p ∈ band X, log p / p) ≤ log X / 10 := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp bm_avg
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(42/100:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 42/100)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (n:ℝ)),
    hl.eventually (eventually_ge_atTop 10000)] with X hX hx hL
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hpos := zero_lt_one.trans_le h1
  let a : ℝ := (X:ℝ)^(42/100:ℝ)
  let b : ℝ := (X:ℝ)^(43/100:ℝ)
  have ha : 1 ≤ a := Real.one_le_rpow h1 (by norm_num)
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have ha' : 1 ≤ ⌊a⌋₊ := (Nat.one_le_floor_iff _).mpr ha
  have hab' : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hna : n ≤ ⌊a⌋₊ := (Nat.le_floor_iff (zero_le_one.trans ha)).mpr hx
  have heq : (∑ p ∈ band X, log p / p) =
      ∑ i ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, bmValue i / i := by
    rw [band, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [bmValue, ite_div, zero_div]
  have ht' : ∀ t, ⌊a⌋₊ ≤ t → 1 / 2 ≤ bmAvg t ∧ bmAvg t ≤ 2 :=
    fun t h => hn t (hna.trans h)
  obtain ⟨hlow,hhigh⟩ := bm_partial ha' hab' ht'
  have hla := bm_floor_log ha
  have hlb := bm_floor_log (ha.trans hab)
  have la : log a = 42/100 * log X := Real.log_rpow hpos _
  have lb : log b = 43/100 * log X := Real.log_rpow hpos _
  rw [heq]
  constructor
  · linarith only [hlow, hla.2, hlb.1, la, lb, hL, (ht' _ le_rfl).2, (ht' _ hab').1]
  · linarith only [hhigh, hla.1, hlb.2, la, lb, hL, (ht' _ le_rfl).1, (ht' _ hab').2]

theorem bias_band_log {X p : ℕ} (hX : 0 < X) (hp : p ∈ band X) :
    (42/100:ℝ) * log X ≤ log p ∧ log p ≤ (43/100:ℝ) * log X := by
  obtain ⟨hi, hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have hx : 0 < (X:ℝ) := by positivity
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
  rw [← Real.log_rpow hx, ← Real.log_rpow hx]
  exact ⟨Real.log_le_log (by positivity) (Nat.lt_of_floor_lt hl).le,
    Real.log_le_log hp' ((Nat.le_floor_iff (by positivity)).mp hu)⟩

theorem bias_band_mass :
    ∀ᶠ X : ℕ in atTop, 1/1000 ≤ (∑ p ∈ band X, 1/(p:ℝ)) ∧
      (∑ p ∈ band X, 1/(p:ℝ)) ≤ 1 := by
  filter_upwards [eventually_gt_atTop 1, bm_log_sum] with X hX hh
  have hlog := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  have h1 : (42/100 * log X) * ∑ p ∈ band X, 1/(p:ℝ) ≤
      ∑ p ∈ band X, log p / p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (bias_band_log (by omega) hp).1 (by positivity)
  have h2 : (∑ p ∈ band X, log p / p) ≤
      (43/100 * log X) * ∑ p ∈ band X, 1/(p:ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (bias_band_log (by omega) hp).2 (by positivity)
  constructor
  · apply le_of_mul_le_mul_left _ hlog
    linarith only [hlog, hh.1, h2]
  · apply le_of_mul_le_mul_left _ hlog
    linarith only [hlog, hh.2, h1]

private lemma bp_amp {X x : ℕ} (hX : 0 < X) (hl : 100 ≤ log X)
    (hm : 1/1000 ≤ (∑ p ∈ band X, 1/(p:ℝ)) ∧ (∑ p ∈ band X, 1/(p:ℝ)) ≤ 1)
    (hx : (X:ℝ)/16 ≤ x) : 1/1000 ≤ amp X x ∧ amp X x ≤ 2 := by
  constructor
  · exact hm.1.trans (sum_le_sum fun p hp =>
      div_le_div_of_nonneg_right (sm_ratio_bounds hX hl hp hx).1 (Nat.cast_nonneg p))
  calc
    amp X x ≤ ∑ p ∈ band X, 2/(p:ℝ) :=
      sum_le_sum fun p hp =>
        div_le_div_of_nonneg_right (sm_ratio_bounds hX hl hp hx).2 (Nat.cast_nonneg p)
    _ = 2 * (∑ p ∈ band X, 1/(p:ℝ)) := by simp only [mul_sum,mul_one_div]
    _ ≤ 2 := by linarith only [hm.2]

private def bpFactors (X x : ℕ) : Finset ℕ :=
  (band X).filter fun p => p ∣ x ∧ Nat.Prime (x/p)

private lemma bp_neg_eq (X x : ℕ) : neg X x = ((bpFactors X x).card:ℝ) := by
  rw [neg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, bpFactors]

private lemma bp_which {X x p q : ℕ} (hp : p ∈ bpFactors X x)
    (hq : q.Prime) (hd : q ∣ x) : q = p ∨ q = x/p := by
  obtain ⟨hp, hdiv, hpr⟩ := mem_filter.mp hp
  have eq : p * (x/p) = x := Nat.mul_div_cancel' hdiv
  have h : q ∣ p * (x/p) := by rwa [eq]
  rcases hq.dvd_mul.mp h with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (mem_filter.mp hp).2).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hpr).mp h)

private lemma bp_neg_le (X x : ℕ) : 0 ≤ neg X x ∧ neg X x ≤ 2 := by
  rw [bp_neg_eq]
  refine ⟨by positivity, ?_⟩
  suffices (bpFactors X x).card ≤ 2 by exact_mod_cast this
  rcases (bpFactors X x).eq_empty_or_nonempty with hempty|⟨p,hp⟩
  · rw [hempty,card_empty]
    decide
  have hsub : bpFactors X x ⊆ {p,x/p} := by
    intro q hq
    obtain ⟨hb, hd, _⟩ := mem_filter.mp hq
    rw [mem_insert, mem_singleton]
    exact bp_which hp (mem_filter.mp hb).2 hd
  exact (card_le_card hsub).trans card_le_two

private lemma bp_neg_prime (X : ℕ) {x : ℕ} (hx : x.Prime) : neg X x = 0 := by
  have h : bpFactors X x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hb, hd, hy⟩ := mem_filter.mp hp
    have he : p = x := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp hb).2 hx).mp hd
    rw [he, Nat.div_self hx.pos] at hy
    exact Nat.not_prime_one hy
  rw [bp_neg_eq, h, card_empty, Nat.cast_zero]

private lemma bp_abs {X : ℕ} (hX : 0 < X) (hl : 100 ≤ log X)
    (hm : 1/1000 ≤ (∑ p ∈ band X, 1/(p:ℝ)) ∧ (∑ p ∈ band X, 1/(p:ℝ)) ≤ 1)
    (x : ℕ) : |f X x| ≤ 2 := by
  rw [f, abs_mul, abs_of_nonneg (sm_W_mem _).1]
  by_cases hx : (x:ℝ)/X ≤ 1/8
  · rw [sm_W_zero (Or.inl hx), zero_mul]
    norm_num
  have hxp : 0 < (X:ℝ) := by positivity
  have h : (X:ℝ) / 16 ≤ x := by
    have hv := (lt_div_iff₀ hxp).mp (not_le.mp hx)
    linarith only [hv, hxp]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (sm_W_mem _).2) ?_
  have ha := bp_amp hX hl hm h
  have hn := bp_neg_le X x
  split_ifs <;> exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma bp_window {X n q : ℕ} (hX : 0 < X) (hn : n ∈ E X) (hq : q ∈ Q n) :
    (X:ℝ)/4 ≤ ((n-q:ℕ):ℝ) ∧ W (((n-q:ℕ):ℝ)/X) = 1 := by
  have hn' := mem_Ico.mp (mem_filter.mp hn).1
  have hq' := (mem_filter.mp (mem_filter.mp hq).1).2
  have ht : (X:ℝ) ≤ 4 * ((n-q:ℕ):ℝ) := by
    exact_mod_cast (show X ≤ 4 * (n-q) by omega)
  have hv : ((n-q:ℕ):ℝ) ≤ X := by exact_mod_cast (show n-q ≤ X by omega)
  have hx : 0 < (X:ℝ) := by positivity
  have hm : 1/4 ≤ ((n-q:ℕ):ℝ)/X := (le_div_iff₀ hx).mpr (by linarith only [ht])
  have hu : ((n-q:ℕ):ℝ)/X ≤ 1 := (div_le_one hx).mpr hv
  refine ⟨by linarith only [ht], ?_⟩
  exact le_antisymm (sm_W_mem _).2
    (le_max_of_le_right (le_min le_rfl (le_min (by linarith only [hm]) (by linarith only [hu]))))


private lemma bp_large_factor {X x r : ℕ} (hX : 0 < X) (hl : 100 ≤ log X)
    (hx : (X:ℝ)/4 ≤ x) (hf : f X x ≠ 0) (hr : r.Prime) (hd : r ∣ x) :
    42/100 * log X ≤ log r := by
  have hx0 : 0 < (X:ℝ) / 4 := by positivity
  have hx1 : log X - 3 ≤ log x := by
    have hx' := Real.log_le_log hx0 hx
    rw [Real.log_div (by positivity) (by norm_num)] at hx'
    linarith only [hx',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  by_cases hu : x.Prime
  · rw [(Nat.prime_dvd_prime_iff_eq hr hu).mp hd]
    linarith only [hx1, hl]
  have hne : (bpFactors X x).Nonempty := by
    by_contra hn
    rw [f, ite_eq_right hu, bp_neg_eq, not_nonempty_iff_eq_empty.mp hn, card_empty,
      Nat.cast_zero, sub_zero, mul_zero] at hf
    exact hf rfl
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hb,hdv,hpr⟩ := mem_filter.mp hp
  have hpb := bias_band_log hX hb
  rcases bp_which hp hr hd with hh|hh
  · exact hh.symm ▸ hpb.1
  rw [hh]
  have hmp : (p:ℝ) * ((x/p:ℕ):ℝ) = (x:ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdv
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hb).2.pos
  have hq0 : 0 < ((x/p:ℕ):ℝ) := Nat.cast_pos.mpr hpr.pos
  have hh' := Real.log_mul hp0.ne' hq0.ne'
  rw [hmp] at hh'
  linarith only [hpb.2, hx1, hl, hh']

private lemma bp_exclusion {X n r : ℕ} (hX : 0 < X) (hl : 100 ≤ log X)
    (hn : n ∈ E X) (hr : r.Prime) (ht : 42/100 * log X ≤ log r) :
    n < r^3 ∧ n^2 < r^5 := by
  obtain ⟨hnl,hnu⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr.pos
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (hX.trans_le hnl)
  have hn' : log n ≤ log X + 1 := by
    have hk : (n:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hnu.le
    have hk' := Real.log_le_log hn0 hk
    rw [Real.log_mul (by norm_num) (by positivity)] at hk'
    linarith only [hk', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · suffices (n:ℝ) < (r:ℝ)^3 by exact_mod_cast this
    rw [← Real.log_lt_log_iff hn0 (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith only [hn', ht, hl]
  · suffices (n:ℝ)^2 < (r:ℝ)^5 by exact_mod_cast this
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith only [hn', ht, hl]

private lemma bp_support {X n q : ℕ} (hX : 0 < X) (hl : 100 ≤ log X)
    (hn : n ∈ E X) (hq : q ∈ Q n) (hf : f X (n-q) ≠ 0) : q ∈ R n \ A n := by
  have hv (r : ℕ) (hr : r.Prime) (hd : r ∣ n-q) : n < r^3 ∧ n^2 < r^5 :=
    bp_exclusion hX hl hn hr (bp_large_factor hX hl (bp_window hX hn hq).1 hf hr hd)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2, ?_⟩, ?_⟩
  · intro p _ hp hle hd
    exact (hv p hp hd).1.not_ge hle
  · intro h
    obtain ⟨p, _, hp, _, hle, hd⟩ := (mem_filter.mp h).2
    exact (hv p hp hd).2.not_ge hle

theorem bias_physical : ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧
    ∀ᶠ X : ℕ in atTop, (∀ x, |f X x| ≤ C) ∧ f X 0 = 0 ∧
      (∀ n ∈ E X, (∀ q ∈ Q n, q ∉ R n \ A n → f X (n-q) = 0) ∧
        ∀ q ∈ G n, γ ≤ f X (n-q)) := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨2, 1/1000, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 100),
    bias_band_mass] with X hX hl hm
  refine ⟨bp_abs hX hl hm, ?_, ?_⟩
  · rw [f, Nat.cast_zero, zero_div, sm_W_zero (Or.inl (by norm_num)), zero_mul]
  intro n hn
  constructor
  · intro q hq h
    exact by_contra fun hf => h (bp_support hX hl hn hq hf)
  intro q hq
  obtain ⟨hr,hp⟩ := mem_filter.mp hq
  have hu : q ∈ Q n := mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩
  obtain ⟨hx, hw⟩ := bp_window hX hn hu
  rw [f, hw, ite_eq_left hp, bp_neg_prime X hp, sub_zero, one_mul]
  exact (bp_amp hX hl hm (by linarith only [hx,Nat.cast_nonneg (α := ℝ) X])).1

end FB08
end
