import Conjectures.TwinPrimes.Bgp212BilinearBombieriVinogradov.Parameters

/-!
Extract individual progression bounds from Bombieri–Vinogradov. For the larger moduli
the elementary inequality q ≤ τ(q) φ(q) suffices. The boundedness argument for the
supremum follows the corresponding lemma of SurplusAffinePrimeBv.Interval.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace SAPB

def li (y : ℝ) := ∫ t in (2:ℝ)..y, (Real.log t)⁻¹
def progression (y : ℝ) (q a : ℕ) := (Icc 1 ⌊y⌋₊).filter (fun p => p.Prime ∧ Nat.ModEq q p a)
def swErr (x : ℝ) (q : ℕ) := sSup {z : ℝ | ∃ y ∈ Set.Icc (2 : ℝ) x, ∃ a : ℕ,
  a.Coprime q ∧ z = |((progression y q a).card : ℝ) - li y / (q.totient : ℝ)|}

def BV : Prop := ∀ A : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q →
  Q ≤ Real.sqrt x / (Real.log x) ^ B →
  (Icc 1 ⌊Q⌋₊).sum (swErr x) ≤ C * x / (Real.log x) ^ A

theorem integrable_li {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hx]
  have hc : ContinuousOn Real.log (Set.Icc 2 x) :=
    Real.continuousOn_log.mono fun _ ht => (zero_lt_two.trans_le ht.1).ne'
  exact hc.inv₀ fun _ ht => (Real.log_pos (one_lt_two.trans_le ht.1)).ne'

private lemma err_bound {x y : ℝ} (hy : y ∈ Set.Icc 2 x) {q a : ℕ} (ha : a.Coprime q) :
    |((progression y q a).card : ℝ) - li y / (q.totient : ℝ)| ≤ swErr x q := by
  refine le_csSup ?_ ⟨y,hy,a,ha,rfl⟩
  refine ⟨⌊x⌋₊ + ((x-2) * (Real.log 2)⁻¹ / (q.totient : ℝ)), ?_⟩
  rintro z ⟨t,ht,b,_,rfl⟩
  have hpi : ((progression t q b).card : ℝ) ≤ ⌊x⌋₊ := by
    have hs := card_le_card (filter_subset (fun p => p.Prime ∧ Nat.ModEq q p b) (Icc 1 ⌊t⌋₊))
    rw [Nat.card_Icc] at hs
    have hh : (progression t q b).card ≤ ⌊t⌋₊ := by simpa [progression] using hs
    exact_mod_cast hh.trans (Nat.floor_mono ht.2)
  have hli : 0 ≤ li t := by
    apply intervalIntegral.integral_nonneg ht.1
    intro y hy
    exact inv_nonneg.mpr (Real.log_nonneg (one_lt_two.le.trans hy.1))
  have hli' : li t ≤ (x-2) * (Real.log 2)⁻¹ := by
    have hh := intervalIntegral.integral_mono_on ht.1 (integrable_li ht.1)
      (intervalIntegrable_const (c := (Real.log 2)⁻¹)) (fun s hs =>
        inv_anti₀ (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hs.1)
        )
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (sub_le_sub ht.2 le_rfl)
      (inv_nonneg.mpr (Real.log_pos one_lt_two).le))
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (div_nonneg hli (Nat.cast_nonneg _))]
  exact add_le_add hpi (div_le_div_of_nonneg_right hli' (Nat.cast_nonneg _))

private lemma totient_lower (q : ℕ) (hq : 1 ≤ q) :
    (q:ℝ) ≤ (q.totient:ℝ) * TB.tau q := by
  have h : q ≤ q.totient * q.divisors.card := calc
    q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient _).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp [mul_comm]
  unfold TB.tau
  exact_mod_cast h

private lemma ap_count {x y : ℝ} (hy : y ∈ Set.Icc 2 x) {q : ℕ}
    (hq : 1 ≤ q) (a : ℕ) :
    ((progression y q a).card : ℝ) ≤ x / q + 1 := by
  have h := card_le_card_of_injOn (s := progression y q a) (t := range (⌊y⌋₊/q+1))
    (fun p => p / q) (by
      intro p hp
      have h := (mem_Icc.mp (mem_filter.mp hp).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))) (by
      intro i hi j hj hij
      have hm : i % q = j % q :=
        ((mem_filter.mp hi).2.2.trans (mem_filter.mp hj).2.2.symm)
      change i / q = j / q at hij
      calc
        i = i % q + q*(i/q) := (Nat.mod_add_div i q).symm
        _ = j % q + q*(j/q) := by rw [hm,hij]
        _ = j := Nat.mod_add_div j q)
  rw [card_range] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  apply add_le_add_left
  apply (le_div_iff₀ (show 0 < (q:ℝ) by exact_mod_cast hq)).mpr
  rw [← Nat.cast_mul]
  exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans
    ((Nat.floor_le (zero_le_two.trans hy.1)).trans hy.2)

private lemma ap_large {x y Q : ℝ} (hy : y ∈ Set.Icc 2 x) {q : ℕ} (hq : 1 ≤ q)
    (hQ : 1 ≤ Q) (hQx : Q ≤ x) (h : Q ≤ q) (a : ℕ) :
    |((progression y q a).card : ℝ) - li y / (q.totient : ℝ)| ≤
      (2 + (Real.log 2)⁻¹) * TB.tau q * (x / Q) := by
  have hx : 0 ≤ x := by linarith
  have hQ0 : 0 < Q := by linarith
  have ht := TB.tau_one_le hq
  have hp := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  have hpos := div_nonneg hx hQ0.le
  have hcount := (ap_count hy hq a).trans (add_le_add_left
    (div_le_div_of_nonneg_left hx hQ0 h) 1)
  have hbuf : 1 ≤ x / Q := (one_le_div hQ0).mpr hQx
  have hmin : 0 ≤ li y := by
    apply intervalIntegral.integral_nonneg hy.1
    intro t ht
    exact inv_nonneg.mpr (Real.log_nonneg (one_lt_two.le.trans ht.1))
  have hmax : li y ≤ (Real.log 2)⁻¹ * x := by
    have hh := intervalIntegral.integral_mono_on hy.1 (integrable_li hy.1)
      (intervalIntegrable_const (c := (Real.log 2)⁻¹)) (fun s hs =>
        inv_anti₀ (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hs.1))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hp)
  have hphi : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (div_nonneg hmin hphi.le),
    right_distrib, right_distrib]
  apply add_le_add
  · have h1 := mul_le_mul_of_nonneg_right ht hpos
    linarith only [hcount,hbuf,h1]
  · refine (div_le_div_of_nonneg_right hmax hphi.le).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ hphi hQ0]
    exact (mul_le_mul_of_nonneg_left (h.trans (totient_lower q hq))
      (mul_nonneg hp hx)).trans_eq (by ring)

private lemma ap_small {x y Q C : ℝ} (hy : y ∈ Set.Icc 2 x) {q a : ℕ} (hq : 1 ≤ q)
    (ha : a.Coprime q) (_hQ : 1 ≤ Q) (h : (q:ℝ) ≤ Q)
    (hbv : (Icc 1 ⌊Q⌋₊).sum (swErr x) ≤ C * x / Q) :
    |((progression y q a).card : ℝ) - li y / (q.totient : ℝ)| ≤ C * (x / Q) := by
  rw [← mul_div_assoc]
  apply (err_bound hy ha).trans
  refine le_trans ?_ hbv
  exact single_le_sum (f := swErr x) (fun d _ =>
    (abs_nonneg _).trans (err_bound hy (Nat.coprime_one_left d)))
    (mem_Icc.mpr ⟨hq, Nat.le_floor h⟩)

private lemma sw_threshold (A B : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ 1 ≤ Real.log T ∧
    ∀ x : ℝ, T ≤ x → (Real.log x) ^ (A+B) ≤ Real.sqrt x := by
  have h : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A+B) ≤ Real.sqrt x := by
    filter_upwards [eventually_ge_atTop (1:ℝ),
      (isLittleO_log_rpow_rpow_atTop (A+B) (show 0 < (1:ℝ)/2 by positivity)).eventuallyLE]
      with x hx he
    have h0 : 0 ≤ x := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
      Real.norm_of_nonneg (Real.rpow_nonneg h0 _), ← Real.sqrt_eq_rpow] at he
    exact he
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  obtain ⟨u,hu,hu',hut⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and (eventually_ge_atTop T))).exists
  exact ⟨u,hu,hu',fun x hx => hT x (hut.trans hx)⟩

theorem progression_count (hbv : BV) (A : ℝ) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 1 ≤ M →
      1 ≤ K*M/(1+Real.log M)^A ∧
      ∀ y ∈ Set.Icc (2:ℝ) (2*M), ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
      |((progression y q a).card : ℝ) - li y / (q.totient : ℝ)| ≤
        TB.tau q * (K*M/(1+Real.log M)^A) := by
  obtain ⟨B,hb,C,hc,hbv'⟩ := hbv A
  obtain ⟨T,hT,ht,htop⟩ := sw_threshold A B
  let K := C + 2 + (Real.log 2)⁻¹
  have hp := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  have hk : 1 ≤ K := by unfold K; linarith
  have hk0 : 0 < K := by linarith
  have ht0 : 0 < T := by linarith
  refine ⟨K*T,by positivity,?_⟩
  intro M hm
  have hm0 : 0 < M := by linarith
  let x := T*M
  have hx : T ≤ x := le_mul_of_one_le_right ht0.le hm
  have hx' : 2*M ≤ x := mul_le_mul_of_nonneg_right hT hm0.le
  have hx0 : 0 < x := ht0.trans_le hx
  have hl : 1 + Real.log M ≤ Real.log x := by
    rw [show x = T*M from rfl,Real.log_mul ht0.ne' hm0.ne']
    linarith
  have hl0 := Real.log_nonneg hm
  have hl1 : 1 ≤ Real.log x := by linarith
  have hl2 : 0 < Real.log x := by linarith
  let Q := (Real.log x)^A
  have hQ : 1 ≤ Q := Real.one_le_rpow hl1 ha.le
  have hQ0 : 0 < Q := by linarith
  have hchain : Q * (Real.log x)^B ≤ Real.sqrt x := by
    unfold Q
    rw [← Real.rpow_add hl2]
    exact htop x hx
  have hQx : Q ≤ x := by
    have hh := le_mul_of_one_le_right hQ0.le (Real.one_le_rpow hl1 hb)
    exact hh.trans (hchain.trans (by apply Real.sqrt_le_iff.mpr; exact ⟨hx0.le,by nlinarith⟩))
  have hbd : K * (x/Q) ≤ K*T*M/(1+Real.log M)^A := by
    rw [← mul_div_assoc,mul_assoc K T M]
    exact div_le_div_of_nonneg_left (mul_nonneg hk0.le hx0.le)
      (by positivity) (Real.rpow_le_rpow (by linarith) hl ha.le)
  constructor
  · exact (one_le_mul_of_one_le_of_one_le hk ((one_le_div hQ0).mpr hQx)).trans hbd
  intro y hy q a hq ha'
  have hy' : y ∈ Set.Icc (2:ℝ) x := ⟨hy.1,hy.2.trans hx'⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hbd (TB.tau_nonneg q))
  rw [← mul_assoc, mul_comm (TB.tau q)]
  rcases le_total (q:ℝ) Q with h|h
  · have hv := hbv' x Q (hT.trans hx) hQ
      ((le_div_iff₀ (by positivity)).mpr hchain)
    apply (ap_small hy' hq ha' hQ h hv).trans
    exact mul_le_mul_of_nonneg_right ((show C ≤ K by unfold K; linarith).trans
      (le_mul_of_one_le_right hk0.le (TB.tau_one_le hq))) (div_nonneg hx0.le hQ0.le)
  · exact (ap_large hy' hq hQ hQx h a).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by unfold K; linarith) (TB.tau_nonneg q))
        (div_nonneg hx0.le hQ0.le))

lemma progression_one (x : ℝ) : progression x 1 1 = Nat.primesLE ⌊x⌋₊ := by
  ext p
  simp only [progression,mem_filter,mem_Icc,Nat.mem_primesLE]
  have h : Nat.ModEq 1 p 1 := by simp [Nat.ModEq,Nat.mod_one]
  exact ⟨fun hp => ⟨hp.1.2,hp.2.1⟩,fun hp => ⟨⟨hp.2.pos,hp.1⟩,hp.2,h⟩⟩

theorem count_primes (hbv : BV) (A : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((Nat.primesLE ⌊x⌋₊).card : ℝ) - li x| ≤ C * x / (1 + Real.log x)^A := by
  obtain ⟨K,hK,h⟩ := progression_count hbv A ha
  refine ⟨K,hK,fun x hx => ?_⟩
  have hh := (h x (by linarith)).2 x ⟨hx,by linarith⟩ 1 1 le_rfl (Nat.coprime_one_left _)
  simpa [progression_one, TB.tau] using hh

end SAPB
