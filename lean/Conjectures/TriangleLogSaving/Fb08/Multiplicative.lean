import Conjectures.TriangleLogSaving.Fb08.Foundation

noncomputable section
namespace FB08
open Finset
open scoped Classical ComplexConjugate

namespace CharacterTransfer
variable {q : ℕ} [NeZero q]

lemma e_norm (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, show (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma e_add_integer (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  unfold e
  rw [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add,
    mul_comm _ (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma phase_val (a : ℤ) (n : ℕ) :
    e (((a:ℝ)/q) * ((n : ZMod q).val : ℝ)) = e (((a:ℝ)/q) * n) := by
  rw [ZMod.val_natCast]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let k : ℕ := n/q
  have hn : ((n % q : ℕ) : ℝ) + (q:ℝ) * k = n := by
    exact_mod_cast (show n % q + q * k = n from Nat.mod_add_div n q)
  have hk : ((a:ℝ)/q) * n = ((a:ℝ)/q) * ((n % q : ℕ) : ℝ) + ((a * (k : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp
    linear_combination - (a:ℝ) * hn
  rw [hk, e_add_integer]

omit [NeZero q] in
private lemma unit_conj (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    conj (χ u) = χ (u : ZMod q)⁻¹ := by
  rw [← Complex.inv_eq_conj (χ.unit_norm_eq_one u)]
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, ZMod.mul_inv_of_unit _ u.isUnit, map_one]

private def coef (b : (ZMod q)ˣ → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ x : (ZMod q)ˣ, b x * conj (χ x)

private lemma expansion (b : (ZMod q)ˣ → ℂ) (y : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, coef b χ * χ y) = (q.totient : ℂ) * b y := by
  simp only [coef, Finset.sum_mul, mul_assoc, unit_conj]
  rw [sum_comm]
  simp only [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ
    (Units.isUnit _), Units.val_inj, mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq', mul_comm]

private lemma coef_energy (b : (ZMod q)ˣ → ℂ) (hb : ∀ u, ‖b u‖ = 1) :
    (∑ χ : DirichletCharacter ℂ q, ‖coef b χ‖ ^ 2) = (q.totient : ℝ) ^ 2 := by
  have hc (χ : DirichletCharacter ℂ q) :
      conj (coef b χ) = ∑ y : (ZMod q)ˣ, χ y * conj (b y) := by
    simp only [coef, map_sum, map_mul, Complex.conj_conj, mul_comm]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, hc, Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← Finset.sum_mul, expansion]
  simp only [mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hb, Complex.ofReal_one, mul_one,
    sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_natCast, sq]

private lemma coef_norm_sum (b : (ZMod q)ˣ → ℂ) (hb : ∀ u, ‖b u‖ = 1) :
    (∑ χ : DirichletCharacter ℂ q, ‖coef b χ‖) ≤ Real.sqrt q * (q.totient : ℝ) := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : DirichletCharacter ℂ q => 1)
    (fun χ => ‖coef b χ‖)
  simp only [one_mul, one_pow, sum_const, card_univ, hc, nsmul_eq_mul,
    mul_one, coef_energy b hb, Real.sqrt_sq (Nat.cast_nonneg _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.totient_le q))) (Nat.cast_nonneg _))

private lemma coef_norm (b : (ZMod q)ˣ → ℂ) (hb : ∀ u, ‖b u‖ = 1)
    (χ : DirichletCharacter ℂ q) : ‖coef b χ‖ ≤ (q.totient : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, hb, RCLike.norm_conj, DirichletCharacter.unit_norm_eq_one,
    mul_one, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, le_refl]

private lemma invert_unit (a : ℤ) (s : Finset ℕ) (h : ℕ → ℂ) :
    let b : (ZMod q)ˣ → ℂ := fun x => e (((a:ℝ)/q) * (x : ZMod q).val)
    (∑ χ : DirichletCharacter ℂ q, coef b χ * (∑ n ∈ s, χ (n : ZMod q) * h n)) =
    (q.totient : ℂ) * ∑ n ∈ s.filter (fun n => n.Coprime q), h n * e (((a:ℝ)/q) * n) := by
  intro b
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl ?_
  intro n _
  rw [← Finset.sum_mul]
  split_ifs with hn
  · have he := expansion b (ZMod.unitOfCoprime n hn)
    rw [ZMod.coe_unitOfCoprime] at he
    rw [he, show b (ZMod.unitOfCoprime n hn) = e (((a:ℝ)/q) * n) by
      exact phase_val a n]
    ring
  · have hnu := mt (ZMod.isUnit_iff_coprime n q).mp hn
    simp only [MulChar.map_nonunit _ hnu, mul_zero, sum_const_zero, zero_mul]

private lemma unit_estimate (a : ℤ) (s : Finset ℕ) (h : ℕ → ℂ)
    (U V : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hc : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ s, χ (n : ZMod q) * h n‖ ≤ U + if χ = 1 then V else 0) :
    ‖∑ n ∈ s.filter (fun n => n.Coprime q), h n * e (((a:ℝ)/q) * n)‖ ≤
      Real.sqrt q * U + V := by
  let b : (ZMod q)ˣ → ℂ := fun x => e (((a:ℝ)/q) * (x : ZMod q).val)
  have hb (x) : ‖b x‖ = 1 := e_norm _
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  apply le_of_mul_le_mul_left _ hφ
  rw [← Complex.norm_natCast, ← norm_mul, ← invert_unit a s h]
  rw [Complex.norm_natCast]
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖coef b χ‖ * (U + if χ = 1 then V else 0) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro χ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hc χ) (norm_nonneg _)
    _ = (∑ χ : DirichletCharacter ℂ q, ‖coef b χ‖) * U + ‖coef b 1‖ * V := by
      simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, ← Finset.sum_mul,
        Fintype.sum_ite_eq']
    _ ≤ Real.sqrt q * q.totient * U + q.totient * V := add_le_add (mul_le_mul_of_nonneg_right (coef_norm_sum b hb) hu)
        (mul_le_mul_of_nonneg_right (coef_norm b hb _) hv)
    _ = (q.totient:ℝ) * (Real.sqrt q * U + V) := by ring

end CharacterTransfer

theorem char_transfer {q : ℕ} [NeZero q] (a : ℤ) (s : Finset ℕ) (h : ℕ → ℂ)
    (U V Z : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V) (_hz : 0 ≤ Z)
    (hunit : (∑ n ∈ s.filter (fun n => ¬ n.Coprime q), ‖h n‖) ≤ Z)
    (hc : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ s, χ (n : ZMod q) * h n‖ ≤ U + if χ = 1 then V else 0) :
    ‖∑ n ∈ s, h n * e (((a:ℝ) / q) * n)‖ ≤ Real.sqrt q * U + V + Z := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n => n.Coprime q)]
  refine (norm_add_le _ _).trans
    (add_le_add (CharacterTransfer.unit_estimate a s h U V hu hv hc) ?_)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, CharacterTransfer.e_norm, mul_one]
  exact hunit

end FB08
end

noncomputable section
namespace FB08
open Finset Filter
open scoped Classical

private lemma cc_band {X p : ℕ} (hp : p ∈ band X) :
    p.Prime ∧ (X : ℝ)^(42/100:ℝ) < p ∧ (p:ℝ) ≤ (X:ℝ)^(43/100:ℝ) := by
  obtain ⟨hi,hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact ⟨hpr, Nat.lt_of_floor_lt hl, (Nat.le_floor_iff (by positivity)).mp hu⟩

private lemma cc_event :
    ∀ᶠ X : ℕ in atTop, 1 ≤ (X:ℝ) ∧ 32 ≤ (X:ℝ)^(7/100:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7 / 100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 32)] with X hX hpow
  exact ⟨hX,hpow⟩

private lemma cc_band_lower {X q : ℕ} (hX : 1 ≤ (X : ℝ))
    (hpow : 32 ≤ (X:ℝ)^(7/100:ℝ)) (hq : (q:ℝ) ≤ 4 * Real.sqrt X) :
    (q : ℝ) ≤ (X : ℝ)^(42/100:ℝ) * (X : ℝ)^(42/100:ℝ) := by
  have hx : 0 < (X : ℝ) := lt_of_lt_of_le zero_lt_one hX
  calc
    (q:ℝ) ≤ 4 * Real.sqrt X := hq
    _ ≤ (X:ℝ)^(7/100:ℝ) * Real.sqrt X :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) hpow) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, ← Real.rpow_add hx]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)

theorem band_bad_card : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 1 ≤ q →
    (q:ℝ) ≤ 4 * Real.sqrt X → ((band X).filter fun p => ¬ p.Coprime q).card ≤ 1 := by
  filter_upwards [cc_event] with X hX q hq hu
  refine Finset.card_le_one.mpr ?_
  intro p hp r hr
  obtain ⟨hp,hpc⟩ := mem_filter.mp hp
  obtain ⟨hr,hrc⟩ := mem_filter.mp hr
  obtain ⟨pp,pl,_⟩ := cc_band hp
  obtain ⟨pr,rl,_⟩ := cc_band hr
  by_contra hne
  have hpd : p ∣ q := not_not.mp (mt pp.coprime_iff_not_dvd.mpr hpc)
  have hrd : r ∣ q := not_not.mp (mt pr.coprime_iff_not_dvd.mpr hrc)
  have hdiv : p * r ∣ q := (Nat.coprime_primes pp pr |>.mpr hne).mul_dvd_of_dvd_of_dvd hpd hrd
  have hle : (p:ℝ) * (r:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hdiv
  have hl : 0 < (X:ℝ)^(42/100:ℝ) := by
    have : 0 < (X:ℝ) := lt_of_lt_of_le zero_lt_one hX.1
    positivity
  exact (not_lt.mpr (hle.trans (cc_band_lower hX.1 hX.2 hu)))
    (mul_lt_mul_of_pos pl rl hl (hl.trans rl))

private lemma cc_size {X q : ℕ} (hX : 1 ≤ (X:ℝ)) (hpow : 32 ≤ (X:ℝ)^(7/100:ℝ))
    (hq : (q:ℝ) ≤ 4 * Real.sqrt X) :
    (X:ℝ)^(43/100:ℝ) * q ≤ (X:ℝ) / 8 := by
  have hx : 0 < (X:ℝ) := lt_of_lt_of_le zero_lt_one hX
  calc
    _ ≤ (X:ℝ)^(43/100:ℝ) * (4 * Real.sqrt X) := by gcongr
    _ = (32 * ((X:ℝ)^(43/100:ℝ) * Real.sqrt X)) / 8 := by ring
    _ ≤ ((X:ℝ)^(7/100:ℝ) * ((X:ℝ)^(43/100:ℝ) * Real.sqrt X)) / 8 := by gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, ← Real.rpow_add hx,
        show (7/100:ℝ)+(43/100+1/2) = 1 by norm_num, Real.rpow_one]

private lemma cc_count {X p : ℕ} (hX : 1 ≤ (X:ℝ)) (hpow : 32 ≤ (X:ℝ)^(7/100:ℝ))
    (hp : p ∈ band X) :
    (((2*X) / p : ℕ) : ℝ) ≤ (X:ℝ)^(715/1000:ℝ) := by
  obtain ⟨pp, pl, _⟩ := cc_band hp
  have hx : 0 < (X:ℝ) := lt_of_lt_of_le zero_lt_one hX
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pp.pos : 0 < (p:ℝ))
  calc
    _ ≤ 2 * (X:ℝ) := by exact_mod_cast Nat.mul_div_le (2 * X) p
    _ ≤ (X:ℝ)^(7/100:ℝ) * X := by
      exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 32).trans hpow) hx.le
    _ ≤ (X:ℝ)^(42/100:ℝ) * (X:ℝ)^(715/1000:ℝ) := by
      rw [← Real.rpow_add_one hx.ne', ← Real.rpow_add hx]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    _ ≤ _ := by gcongr

private lemma cc_divisor {X n p q : ℕ} (hq : 1 ≤ q)
    (hsize : (X:ℝ)^(43/100:ℝ) * q ≤ (X:ℝ) / 8)
    (hn : ¬ n.Coprime q) (hbig : (X:ℝ) / 8 < n) (hp : p ∈ band X)
    (hd : p ∣ n) (hpr : (n / p).Prime) : ¬ p.Coprime q := by
  have hpq : p * q < n := by
    have h := (mul_le_mul_of_nonneg_right (cc_band hp).2.2
      (Nat.cast_nonneg q : (0:ℝ) ≤ q)).trans (hsize)
    exact_mod_cast h.trans_lt hbig
  have hh : q < n / p := by
    by_contra! h
    exact hpq.not_ge ((Nat.mul_div_cancel' hd).symm.le.trans (Nat.mul_le_mul_left _ h))
  have hl : (n / p).Coprime q :=
    hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hh)
  intro h
  exact hn ((Nat.mul_div_cancel' hd) ▸ (Nat.coprime_mul_iff_left.mpr ⟨h,hl⟩))

private lemma cc_bound {X n q : ℕ} (hX : 1 ≤ (X:ℝ))
    (hq : 1 ≤ q) (hsize : (X:ℝ)^(43/100:ℝ) * q ≤ (X:ℝ) / 8)
    (hn : ¬ n.Coprime q) :
    |f X n| ≤ ∑ p ∈ (band X).filter (fun p => ¬ p.Coprime q),
      if p ∣ n then (1:ℝ) else 0 := by
  have h0 : 0 < (X:ℝ) := lt_of_lt_of_le zero_lt_one hX
  by_cases hbig : (X:ℝ)/8 < n
  · have hnq : q < n := by
      have h : (q:ℝ) ≤ (X:ℝ)^(43/100:ℝ) * q :=
        le_mul_of_one_le_left (Nat.cast_nonneg q) (Real.one_le_rpow hX (by norm_num))
      exact_mod_cast (h.trans hsize).trans_lt hbig
    have hp : ¬ n.Prime := fun hn' =>
      hn (hn'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hnq))
    have hw : 0 ≤ W ((n:ℝ) / X) := le_max_left _ _
    have hw' : W ((n:ℝ) / X) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hneg : 0 ≤ neg X n := by
      unfold neg
      exact sum_nonneg (fun _ _ => by split <;> norm_num)
    rw [f, ite_eq_right hp, zero_sub, abs_mul, abs_neg, abs_of_nonneg hw, abs_of_nonneg hneg]
    refine (mul_le_of_le_one_left hneg hw').trans ?_
    rw [neg, sum_filter]
    refine sum_le_sum ?_
    intro p hmem
    split_ifs with h h' h''
    all_goals norm_num
    all_goals exact False.elim (by
      have hn' := cc_divisor hq hsize hn hbig hmem h.1 h.2
      tauto)
  · have hw : W ((n:ℝ) / X) = 0 := by
      have h : (n:ℝ) / X ≤ 1/8 := (div_le_iff₀ h0).mpr (by linarith)
      unfold W
      apply max_eq_left
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    rw [f, hw, zero_mul, abs_zero]
    exact sum_nonneg (fun _ _ => by split <;> norm_num)

theorem nonunit_cost : ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) (β : ℝ),
    1 ≤ q → (q:ℝ) ≤ 4*Real.sqrt X →
    (∑ n ∈ (Finset.Icc 1 (2*X)).filter (fun n => ¬ n.Coprime q),
      ‖(f X n : ℂ) * e (β * n)‖) ≤ (X:ℝ)^(715/1000:ℝ) := by
  filter_upwards [cc_event,band_bad_card] with X hX hc q β hq hu
  have hs := cc_size hX.1 hX.2 hu
  simp only [norm_mul, CharacterTransfer.e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  let T := (Finset.Icc 1 (2*X)).filter (fun n => ¬ n.Coprime q)
  let P := (band X).filter (fun p => ¬ p.Coprime q)
  calc
    _ ≤ ∑ n ∈ T, ∑ p ∈ P, if p ∣ n then (1:ℝ) else 0 :=
      sum_le_sum (fun _ hn => cc_bound hX.1 hq hs (mem_filter.mp hn).2)
    _ = ∑ p ∈ P, ∑ n ∈ T, if p ∣ n then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ _p ∈ P, (X:ℝ)^(715/1000:ℝ) := by
      refine sum_le_sum ?_
      intro p hp
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      refine le_trans ?_ (cc_count hX.1 hX.2 (mem_filter.mp hp).1)
      apply Nat.cast_le.mpr
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      refine card_le_card ?_
      intro n hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      have hI := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hI.1,hI.2⟩,hd⟩
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_of_le_one_left (by positivity) ?_
      exact_mod_cast hc q hq hu

end FB08
end
