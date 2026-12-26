import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Basic
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Moment

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

def sqfFactor (m : ℕ) (c : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if m = 0 then 0 else if n = 1 then 1 else if n = m then c else 0, by
    by_cases hm : m = 0 <;> simp [hm, Ne.symm]⟩

lemma sqfFactor_apply {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (n : ℕ) :
    sqfFactor m c n = if n = 1 then 1 else if n = m then c else 0 := by
  change (if m = 0 then (0 : ℝ) else if n = 1 then 1 else if n = m then c else 0) = _
  rw [ite_eq_right (by omega)]

lemma muAF_eq_sqfFactor {p : ℕ} (hp : 2 ≤ p) : muAF p = sqfFactor p (-1) := by
  ext n; by_cases hn0 : n = 0
  · subst hn0; simp [sqfFactor, show p ≠ 0 by omega, show ¬(0 = p) by omega]
  · rw [muAF_apply p n hn0, sqfFactor_apply (by omega)]

lemma geoAF_eq_sqfFactor_mul {a : ℕ} (ha : 2 ≤ a) :
    geoAF a = sqfFactor a 1 * geoAF (a ^ 2) := by
  ext n; by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [ArithmeticFunction.mul_apply, geoAF_apply]
    have h1_mem : (1, n) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn0⟩
    have ha_eq : ∑ p ∈ n.divisorsAntidiagonal, sqfFactor a 1 p.1 * geoAF (a ^ 2) p.2 =
        geoAF (a ^ 2) n + (if a ∣ n then geoAF (a ^ 2) (n / a) else 0) := by
      have hterm : ∀ p ∈ n.divisorsAntidiagonal,
          sqfFactor a 1 p.1 * geoAF (a ^ 2) p.2 =
            (if p = (1, n) then geoAF (a ^ 2) n else 0) +
            (if p = (a, n / a) ∧ a ∣ n then geoAF (a ^ 2) (n / a) else 0) := fun p hp => by
        have ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        rw [sqfFactor_apply (by omega)]
        by_cases h1 : p.1 = 1
        · have hp2 : p.2 = n := by rw [h1, one_mul] at hmul; exact hmul
          have hpeq : p = (1, n) := Prod.ext h1 hp2
          have hne_a : p ≠ (a, n / a) := fun h => by have := congrArg Prod.fst h; omega
          rw [ite_eq_left h1, one_mul, ite_eq_left hpeq, ite_eq_right (fun h => hne_a h.1), add_zero, hp2]
        · by_cases h2 : p.1 = a
          · have hdvd : a ∣ n := ⟨p.2, by rw [← h2, hmul]⟩
            have hp2 : p.2 = n / a := by
              rw [← hmul, h2, Nat.mul_div_cancel_left _ (by omega)]
            have hpeq : p = (a, n / a) := Prod.ext h2 hp2
            have hne_1 : p ≠ (1, n) := fun h => h1 (congrArg Prod.fst h)
            rw [ite_eq_right h1, ite_eq_left h2, one_mul, ite_eq_right hne_1,
              ite_eq_left ⟨hpeq, hdvd⟩, zero_add, hp2]
          · have hne1 : p ≠ (1, n) := fun h => h1 (congrArg Prod.fst h)
            have hne2 : p ≠ (a, n / a) := fun h => h2 (congrArg Prod.fst h)
            simp [h1, h2, hne1, hne2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · simp [h1_mem]
      · by_cases hd : a ∣ n
        · have hmem : (a, n / a) ∈ n.divisorsAntidiagonal :=
            Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd, hn0⟩
          simp [hd, hmem]
        · simp [hd]
    rw [ha_eq]
    by_cases hpow : ∃ k : ℕ, a ^ k = n
    · obtain ⟨k, hk⟩ := hpow
      rw [ite_eq_left ⟨hn0, k, hk⟩]
      by_cases hk_even : Even k
      · obtain ⟨j, hj⟩ := hk_even
        have hg1 : geoAF (a ^ 2) n = 1 := by
          rw [geoAF_apply, ite_eq_left ⟨hn0, j, by rw [← hk, hj, ← pow_mul]; ring_nf⟩]
        have hg2 : (if a ∣ n then geoAF (a ^ 2) (n / a) else 0) = 0 := by
          split_ifs with hd
          · rw [geoAF_apply, ite_eq_right]
            rintro ⟨_, j', hj'⟩
            have hne0 : k ≠ 0 := fun h0 => by
              rw [h0, pow_zero] at hk; subst hk
              have := Nat.le_of_dvd one_pos hd; omega
            have hdiv : n / a = a ^ (k - 1) := by
              conv_lhs => rw [← hk, show k = (k - 1) + 1 by omega, pow_succ]
              exact Nat.mul_div_cancel _ (by omega)
            rw [hdiv, ← pow_mul] at hj'
            have := Nat.pow_right_injective (by omega : 1 < a) hj'
            omega
          · rfl
        rw [hg1, hg2, add_zero]
      · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
        obtain ⟨j, hj⟩ := hk_odd
        have hg1 : geoAF (a ^ 2) n = 0 := by
          rw [geoAF_apply, ite_eq_right]
          rintro ⟨_, j', hj'⟩
          rw [← hk, hj, ← pow_mul] at hj'
          have := Nat.pow_right_injective (by omega : 1 < a) hj'
          omega
        have hd : a ∣ n := ⟨a ^ (2 * j), by rw [← hk, hj, pow_succ, mul_comm]⟩
        have hdiv : n / a = (a ^ 2) ^ j := by
          rw [← hk, hj, pow_succ, Nat.mul_div_cancel _ (by omega), ← pow_mul]
        have hne_d : n / a ≠ 0 := by rw [hdiv]; exact pow_ne_zero j (by nlinarith)
        have hg2 : (if a ∣ n then geoAF (a ^ 2) (n / a) else 0) = 1 := by
          rw [ite_eq_left hd, geoAF_apply, ite_eq_left ⟨hne_d, j, hdiv.symm⟩]
        rw [hg1, hg2, zero_add]
    · rw [ite_eq_right (fun h => hpow h.2)]
      have hg1 : geoAF (a ^ 2) n = 0 := by
        rw [geoAF_apply, ite_eq_right]; rintro ⟨_, j, hj⟩; exact hpow ⟨2 * j, by rwa [pow_mul]⟩
      have hg2 : (if a ∣ n then geoAF (a ^ 2) (n / a) else 0) = 0 := by
        split_ifs with hd
        · rw [geoAF_apply, ite_eq_right]; rintro ⟨_, j, hj⟩
          exact hpow ⟨2 * j + 1, by rw [pow_succ, pow_mul, hj, Nat.div_mul_cancel hd]⟩
        · rfl
      rw [hg1, hg2, add_zero]

def elemSym {E : Type*} (m : E → ℕ) (sgn q : E → ℝ) (S : Finset E) (r : ℕ) (s : ℂ) : ℂ :=
  ∑ I ∈ S.powersetCard r, ∏ e ∈ I, ((q e * sgn e : ℝ) : ℂ) * (m e : ℂ) ^ (-s)

def elemSymR {E : Type*} (m : E → ℕ) (sgn q : E → ℝ) (S : Finset E) (r : ℕ) : ℝ :=
  ∑ I ∈ S.powersetCard r, ∏ e ∈ I, (q e * sgn e / (m e : ℝ))

lemma elemSym_one_eq_ofReal {E : Type*} (m : E → ℕ) (sgn q : E → ℝ) (S : Finset E) (r : ℕ) :
    elemSym m sgn q S r 1 = (elemSymR m sgn q S r : ℂ) := by
  unfold elemSym elemSymR; push_cast
  refine Finset.sum_congr rfl fun I _ => Finset.prod_congr rfl fun e _ => ?_
  rw [Complex.cpow_neg_one, div_eq_mul_inv]

lemma norm_one_add_le_exp_re_add_sq (u : ℂ) :
    ‖1 + u‖ ≤ Real.exp (u.re + ‖u‖ ^ 2 / 2) := by
  have hsq : ‖1 + u‖ ^ 2 = 1 + 2 * u.re + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  have hle : ‖1 + u‖ ^ 2 ≤ (Real.exp (u.re + ‖u‖ ^ 2 / 2)) ^ 2 := by
    rw [hsq, ← Real.exp_nat_mul]
    have h1 := Real.add_one_le_exp (2 * u.re + ‖u‖ ^ 2)
    have h2 : (2 : ℕ) * (u.re + ‖u‖ ^ 2 / 2) = 2 * u.re + ‖u‖ ^ 2 := by push_cast; ring
    rw [h2]; linarith
  nlinarith [norm_nonneg (1 + u), Real.exp_pos (u.re + ‖u‖ ^ 2 / 2)]

lemma elemSym_trivial_bound {E : Type*} (m : E → ℕ) (sgn q : E → ℝ) (S : Finset E) (r : ℕ) (s : ℂ) :
    ‖elemSym m sgn q S r s‖ ≤
      (∑ e ∈ S, ‖((q e * sgn e : ℝ) : ℂ) * (m e : ℂ) ^ (-s)‖) ^ r / (r.factorial : ℝ) := by
  unfold elemSym
  refine (norm_sum_le _ _).trans ?_
  calc ∑ I ∈ S.powersetCard r, ‖∏ e ∈ I, ((q e * sgn e : ℝ) : ℂ) * (m e : ℂ) ^ (-s)‖
      = ∑ I ∈ S.powersetCard r, ∏ e ∈ I, ‖((q e * sgn e : ℝ) : ℂ) * (m e : ℂ) ^ (-s)‖ :=
        Finset.sum_congr rfl fun _ _ => norm_prod _ _
    _ ≤ _ := sum_prod_le_pow_div_fact S (fun e => ‖((q e * sgn e : ℝ) : ℂ) * (m e : ℂ) ^ (-s)‖)
        (fun _ => norm_nonneg _) r

lemma elemSym_cauchy_bound {E : Type*} (m : E → ℕ) (sgn q : E → ℝ) (S : Finset E) (r : ℕ) (s : ℂ)
    {R : ℝ} (hR : 0 < R) :
    let a : E → ℂ := fun e => ((q e * sgn e : ℝ) : ℂ) * (m e : ℂ) ^ (-s)
    ‖elemSym m sgn q S r s‖ ≤
      (R ^ r)⁻¹ * Real.exp (R * ‖∑ e ∈ S, a e‖ + R ^ 2 * (∑ e ∈ S, ‖a e‖ ^ 2) / 2) := by
  intro a
  let g : ℝ → ℂ := fun θ =>
    (∏ e ∈ S, (1 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * a e)) *
      Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)
  have hint_exp : ∀ k : ℤ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
        if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := fun k => by
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ite_eq_right hk]
      have hkc : (k : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) / ((k : ℂ) * Complex.I))
        (f' := fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
        (fun θ _ => by
          have hl : HasDerivAt (fun u : ℝ => (k : ℂ) * (u : ℂ) * Complex.I) ((k : ℂ) * Complex.I) θ := by
            have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
            exact ((hu.const_mul (k : ℂ)).mul_const Complex.I).congr_deriv (by ring)
          exact (hl.cexp.div_const _).congr_deriv (by field_simp))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [hftc]
      have h2pi : Complex.exp ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [show (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      have h2pi' : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using h2pi
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, h2pi']
      simp [h2pi']
  have hval : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ((2 * Real.pi : ℝ) : ℂ) * (R : ℂ) ^ r * elemSym m sgn q S r s := by
    have hexp : ∀ θ : ℝ, g θ =
        ∑ T ∈ S.powerset, ((R : ℂ) ^ T.card * ∏ e ∈ T, a e) *
          Complex.exp ((((T.card : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := fun θ => by
      dsimp only [g]
      rw [show (fun e => 1 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * a e) =
        (fun e => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * a e + 1) by ext e; ring,
        Finset.prod_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, mul_pow,
        ← Complex.exp_nat_mul]
      have he : Complex.exp ((T.card : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp ((((T.card : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((R : ℂ) ^ T.card * ∏ e ∈ T, a e) * he
    simp_rw [hexp]
    have hsum_int : ∀ (U : Finset (Finset E)),
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ T ∈ U, ((R : ℂ) ^ T.card * ∏ e ∈ T, a e) *
          Complex.exp ((((T.card : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        ∑ T ∈ U, ∫ θ in (0 : ℝ)..(2 * Real.pi), ((R : ℂ) ^ T.card * ∏ e ∈ T, a e) *
          Complex.exp ((((T.card : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := fun U => by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert T U hT ih =>
        simp_rw [Finset.sum_insert hT]
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), ih]
    rw [hsum_int S.powerset]
    have hpull : ∀ T ∈ S.powerset,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((R : ℂ) ^ T.card * ∏ e ∈ T, a e) *
          Complex.exp ((((T.card : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        if T.card = r then ((2 * Real.pi : ℝ) : ℂ) * (R : ℂ) ^ r * ∏ e ∈ T, a e else 0 := fun T _ => by
      rw [intervalIntegral.integral_const_mul, hint_exp]
      by_cases hc : T.card = r
      · rw [ite_eq_left (by omega), ite_eq_left hc, hc]; ring
      · rw [ite_eq_right (by omega), ite_eq_right hc, mul_zero]
    rw [Finset.sum_congr rfl hpull, ← Finset.sum_filter]
    have hf : S.powerset.filter (fun T => T.card = r) = S.powersetCard r := by
      ext T; simp [Finset.mem_powersetCard]
    rw [hf, ← Finset.mul_sum]; rfl
  have hnorm_g : ∀ θ : ℝ, ‖g θ‖ ≤
      Real.exp (R * ‖∑ e ∈ S, a e‖ + R ^ 2 * (∑ e ∈ S, ‖a e‖ ^ 2) / 2) := fun θ => by
    dsimp only [g]
    set w : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hw_norm : ‖w‖ = R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Complex.norm_exp, show ((θ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one]
    have hre_e : ‖Complex.exp (-(r : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp, show (-(r : ℂ) * (θ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero]
    rw [norm_mul, hre_e, mul_one, norm_prod]
    calc ∏ e ∈ S, ‖1 + w * a e‖
        ≤ ∏ e ∈ S, Real.exp ((w * a e).re + ‖w * a e‖ ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun e _ => norm_one_add_le_exp_re_add_sq _)
      _ = Real.exp (∑ e ∈ S, ((w * a e).re + ‖w * a e‖ ^ 2 / 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (R * ‖∑ e ∈ S, a e‖ + R ^ 2 * (∑ e ∈ S, ‖a e‖ ^ 2) / 2) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_add_distrib]
          have h1 : ∑ e ∈ S, (w * a e).re ≤ R * ‖∑ e ∈ S, a e‖ := by
            rw [← Complex.re_sum, ← Finset.mul_sum]
            refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, hw_norm]
          have h2 : ∑ e ∈ S, ‖w * a e‖ ^ 2 / 2 = R ^ 2 * (∑ e ∈ S, ‖a e‖ ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun e _ => ?_
            rw [norm_mul, hw_norm, mul_pow]
          linarith
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
    (fun θ _ => hnorm_g θ)
  rw [hval, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, sub_zero,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hbd
  have h1 : R ^ r * ‖elemSym m sgn q S r s‖ ≤
      Real.exp (R * ‖∑ e ∈ S, a e‖ + R ^ 2 * (∑ e ∈ S, ‖a e‖ ^ 2) / 2) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  rw [inv_mul_eq_div, le_div_iff₀' (by positivity)]
  exact h1

def mkDelta (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if k ≠ 0 ∧ n = k then 1 else 0, by
    by_cases hk : k = 0 <;> simp [hk, Ne.symm]⟩

lemma mkDelta_one : mkDelta 1 = 1 := by
  ext n; change (if 1 ≠ 0 ∧ n = 1 then (1:ℝ) else 0) = (1 : ArithmeticFunction ℝ) n
  rw [ArithmeticFunction.one_apply]; simp

lemma mkDelta_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    mkDelta a * mkDelta b = mkDelta (a * b) := by
  ext n; rw [ArithmeticFunction.mul_apply]
  change (∑ p ∈ n.divisorsAntidiagonal, (if a ≠ 0 ∧ p.1 = a then (1:ℝ) else 0) *
    (if b ≠ 0 ∧ p.2 = b then (1:ℝ) else 0)) = if a * b ≠ 0 ∧ n = a * b then 1 else 0
  have hab : a * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  by_cases hn : n = a * b
  · subst hn
    have hmem : (a, b) ∈ (a * b).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hab⟩
    rw [Finset.sum_eq_single (a, b) (fun p _ hp => by
      by_cases h1 : p.1 = a
      · by_cases h2 : p.2 = b
        · exact absurd (Prod.ext h1 h2) hp
        · simp [h2]
      · simp [h1]) (fun h => absurd hmem h)]
    simp [show a ≠ 0 by omega, show b ≠ 0 by omega, hab]
  · rw [ite_eq_right (fun h => hn h.2)]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
    by_cases h1 : p.1 = a
    · by_cases h2 : p.2 = b
      · exfalso; exact hn (by rw [← hmul, h1, h2])
      · simp [h2]
    · simp [h1]

lemma prod_mkDelta {E : Type*} (S : Finset E) {m : E → ℕ} (hm : ∀ e ∈ S, 1 ≤ m e) :
    S.prod (fun e => mkDelta (m e)) = mkDelta (S.prod m) := by
  induction S using Finset.induction_on with
  | empty => simp [mkDelta_one]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun e he => hm e (Finset.mem_insert_of_mem he)),
      mkDelta_mul (hm a (Finset.mem_insert_self a S))
        (Nat.succ_le_of_lt (Finset.prod_pos fun e he => hm e (Finset.mem_insert_of_mem he)))]

lemma sqfFactor_eq_one_add_of_two {m : ℕ} (hm : 2 ≤ m) (c : ℝ) :
    sqfFactor m c = 1 + c • mkDelta m := by
  ext n; rw [sqfFactor_apply (by omega), add_apply]
  change _ = (1 : ArithmeticFunction ℝ) n + c * (if m ≠ 0 ∧ n = m then (1 : ℝ) else 0)
  rw [ArithmeticFunction.one_apply]
  by_cases h1 : n = 1
  · subst h1; simp [show m ≠ 0 by omega, show (1:ℕ) ≠ m by omega]
  · simp [h1, show m ≠ 0 by omega]

def hSqf {E : Type*} [Fintype E] (m : E → ℕ) (sgn : E → ℝ) (ω : E → Bool) : ArithmeticFunction ℝ :=
  ∏ e : E, sqfFactor (m e) (if ω e then sgn e else 0)

def R_EJ {E : Type*} [Fintype E] [DecidableEq E] (m : E → ℕ) (sgn q : E → ℝ)
    (J : Finset E) (r : ℕ) (z : ℝ) : ℝ :=
  (∑ I ∈ (Finset.univ \ J).powersetCard r,
    (∏ e ∈ I, (q e * sgn e)) * (⌊z / ((I.prod m : ℕ) : ℝ)⌋₊ : ℝ)) -
  z * elemSymR m sgn q (Finset.univ \ J) r

def B_lr {E : Type*} [Fintype E] [DecidableEq E] (m : E → ℕ) (sgn q : E → ℝ)
    (ω : E → Bool) (l r : ℕ) (y : ℝ) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
    (∏ e ∈ J, (etaE q e ω * sgn e)) * R_EJ m sgn q J r (y / ((J.prod m : ℕ) : ℝ))

lemma hSqf_prod_expansion {E : Type*} (S : Finset E) {m : E → ℕ} (hm : ∀ e ∈ S, 2 ≤ m e)
    (c : E → ℝ) :
    S.prod (fun e => sqfFactor (m e) (c e)) =
      ∑ T ∈ S.powerset, (T.prod c) • mkDelta (T.prod m) := by
  have heq : S.prod (fun e => sqfFactor (m e) (c e)) =
      S.prod (fun e => 1 + c e • mkDelta (m e)) :=
    Finset.prod_congr rfl fun e he => sqfFactor_eq_one_add_of_two (hm e he) (c e)
  rw [heq, show (fun e => 1 + c e • mkDelta (m e)) = (fun e => c e • mkDelta (m e) + 1) by
    ext e; exact add_comm _ _, Finset.prod_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have h1 : (S \ T).prod (fun _ => (1 : ArithmeticFunction ℝ)) = 1 := Finset.prod_const_one
  rw [h1, mul_one]
  have h2 : T.prod (fun e => c e • mkDelta (m e)) = (T.prod c) • T.prod (fun e => mkDelta (m e)) := by
    have hsmul_mul : ∀ (x y : ℝ) (f g : ArithmeticFunction ℝ), (x • f) * (y • g) = (x * y) • (f * g) :=
      fun x y f g => by
        ext n
        rw [ArithmeticFunction.mul_apply, show ((x * y) • (f * g)) n = (x * y) * (f * g) n from rfl,
          ArithmeticFunction.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by change (x * _) * (y * _) = _; ring
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
        ih (Finset.mem_powerset.mpr ((Finset.subset_insert a U).trans (Finset.mem_powerset.mp hT))) Finset.prod_const_one,
        hsmul_mul]
  rw [h2, prod_mkDelta T fun e he => by have := hm e (Finset.mem_powerset.mp hT he); omega]

lemma LSeries_hSqf {E : Type*} [Fintype E] {m : E → ℕ} (hm : ∀ e, 2 ≤ m e)
    (sgn : E → ℝ) (ω : E → Bool) (s : ℂ) :
    LSeriesSummable (fun n => (hSqf m sgn ω n : ℂ)) s ∧
    LSeries (fun n => (hSqf m sgn ω n : ℂ)) s =
      ∏ e : E, (1 + ((if ω e then sgn e else 0 : ℝ) : ℂ) * (m e : ℂ) ^ (-s)) := by
  have hexp := hSqf_prod_expansion Finset.univ (fun e _ => hm e) (fun e => if ω e then sgn e else 0)
  have hfin : ∀ (S : Finset E),
      LSeriesSummable (fun n => ((S.prod (fun e => sqfFactor (m e) (if ω e then sgn e else 0))) n : ℂ)) s ∧
      LSeries (fun n => ((S.prod (fun e => sqfFactor (m e) (if ω e then sgn e else 0))) n : ℂ)) s =
        S.prod (fun e => 1 + ((if ω e then sgn e else 0 : ℝ) : ℂ) * (m e : ℂ) ^ (-s)) := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) →
          LSeries.term (fun n => ((1 : ArithmeticFunction ℝ) n : ℂ)) s n = 0 := fun n hn => by
        simp only [Finset.mem_singleton] at hn
        by_cases hn0 : n = 0
        · subst hn0; simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hn0, ArithmeticFunction.one_apply_ne hn]; simp
      exact ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans (by simp)⟩
    | @insert a U ha ih =>
      have hsq_L : LSeriesSummable (fun n => (sqfFactor (m a) (if ω a then sgn a else 0) n : ℂ)) s ∧
          LSeries (fun n => (sqfFactor (m a) (if ω a then sgn a else 0) n : ℂ)) s =
            1 + ((if ω a then sgn a else 0 : ℝ) : ℂ) * (m a : ℂ) ^ (-s) := by
        have hm0 : m a ≠ 0 := by have := hm a; omega
        have hm1 : m a ≠ 1 := by have := hm a; omega
        have hsupp : ∀ n : ℕ, n ∉ ({1, m a} : Finset ℕ) →
            LSeries.term (fun n => (sqfFactor (m a) (if ω a then sgn a else 0) n : ℂ)) s n = 0 := fun n hn => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          by_cases hn0 : n = 0
          · subst hn0; simp [LSeries.term]
          · rw [LSeries.term_of_ne_zero hn0, sqfFactor_apply (by omega), ite_eq_right hn.1, ite_eq_right hn.2]; simp
        refine ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans ?_⟩
        rw [Finset.sum_pair hm1.symm, LSeries.term_of_ne_zero one_ne_zero, LSeries.term_of_ne_zero hm0,
          sqfFactor_apply (by omega), sqfFactor_apply (by omega), ite_eq_left rfl, ite_eq_right hm1, ite_eq_left rfl]
        simp [Complex.cpow_neg, div_eq_mul_inv]
      have hconv : LSeries.convolution (fun n => (sqfFactor (m a) (if ω a then sgn a else 0) n : ℂ))
          (fun n => ((U.prod (fun e => sqfFactor (m e) (if ω e then sgn e else 0))) n : ℂ)) =
          (fun n => (((insert a U).prod (fun e => sqfFactor (m e) (if ω e then sgn e else 0))) n : ℂ)) := by
        ext n; rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, LSeries.convolution_def]
        push_cast; rfl
      exact ⟨by rw [← hconv]; exact hsq_L.1.convolution ih.1,
        by rw [← hconv, LSeries_convolution' hsq_L.1 ih.1, hsq_L.2, ih.2, Finset.prod_insert ha]⟩
  exact hfin Finset.univ

lemma hSqf_sum_floor_sub_eq {E : Type*} [Fintype E] [DecidableEq E]
    {m : E → ℕ} (hm : ∀ e, 2 ≤ m e) (sgn q : E → ℝ) (ω : E → Bool) {y : ℝ} (hy : 0 ≤ y) :
    (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, hSqf m sgn ω n * (⌊y / (n : ℝ)⌋₊ : ℝ)) -
      y * (∏ e : E, (1 + (if ω e then sgn e else 0) / (m e : ℝ))) =
    ∑ l ∈ Finset.range (Fintype.card E + 1),
      ∑ r ∈ Finset.range (Fintype.card E + 1 - l), B_lr m sgn q ω l r y := by
  have hexp := hSqf_prod_expansion Finset.univ (fun e _ => hm e) (fun e => if ω e then sgn e else 0)
  have hfl : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, hSqf m sgn ω n * (⌊y / (n : ℝ)⌋₊ : ℝ) =
      ∑ T : Finset E, (∏ e ∈ T, (if ω e then sgn e else 0)) * (⌊y / ((T.prod m : ℕ) : ℝ)⌋₊ : ℝ) := by
    rw [show hSqf m sgn ω = ∑ T ∈ (Finset.univ : Finset E).powerset,
      (∏ e ∈ T, (if ω e then sgn e else 0)) • mkDelta (T.prod m) from hexp]
    rw [show (Finset.univ : Finset E).powerset = Finset.univ by ext T; simp]
    have hsum_ap : ∀ (U : Finset (Finset E)) (f : Finset E → ArithmeticFunction ℝ) (n : ℕ),
        (∑ T ∈ U, f T) n = ∑ T ∈ U, f T n := fun U f n => by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    have hsm_ap : ∀ (r : ℝ) (f : ArithmeticFunction ℝ) (n : ℕ), (r • f) n = r * f n := fun _ _ _ => rfl
    simp_rw [hsum_ap, hsm_ap, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    have hTp : 1 ≤ T.prod m := Finset.prod_pos fun e _ => lt_of_lt_of_le (by norm_num) (hm e)
    have hTp_pos : (0 : ℝ) < (T.prod m : ℕ) := by exact_mod_cast hTp
    by_cases hle : T.prod m ≤ ⌊y⌋₊
    · have hmem : T.prod m ∈ Finset.Icc 1 ⌊y⌋₊ := Finset.mem_Icc.mpr ⟨hTp, hle⟩
      rw [Finset.sum_eq_single (T.prod m) (fun n _ hn => by
        change (if T.prod m ≠ 0 ∧ n = T.prod m then (1:ℝ) else 0) * _ = 0; simp [hn])
        (fun h => absurd hmem h)]
      change (if T.prod m ≠ 0 ∧ T.prod m = T.prod m then (1:ℝ) else 0) * _ = _
      simp [show T.prod m ≠ 0 by omega]
    · have hy_lt : y < ((T.prod m : ℕ) : ℝ) := by
        by_contra hge; push Not at hge; exact hle (Nat.le_floor hge)
      have hfl0 : ⌊y / ((T.prod m : ℕ) : ℝ)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr ((div_lt_one hTp_pos).mpr hy_lt)
      rw [hfl0, Nat.cast_zero]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hne : n ≠ T.prod m := fun h => hle (h ▸ (Finset.mem_Icc.mp hn).2)
      change (if T.prod m ≠ 0 ∧ n = T.prod m then (1:ℝ) else 0) * _ = 0; simp [hne]
  have hprod_exp : y * (∏ e : E, (1 + (if ω e then sgn e else 0) / (m e : ℝ))) =
      ∑ T : Finset E, (∏ e ∈ T, (if ω e then sgn e else 0)) * (y / ((T.prod m : ℕ) : ℝ)) := by
    rw [show (fun e : E => 1 + (if ω e then sgn e else 0) / (m e : ℝ)) =
      (fun e => (if ω e then sgn e else 0) / (m e : ℝ) + 1) by ext e; exact add_comm _ _,
      Finset.prod_add, Finset.mul_sum]
    rw [show (Finset.univ : Finset E).powerset = Finset.univ by ext T; simp]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_div_distrib, Nat.cast_prod]
    ring
  rw [hfl, hprod_exp, ← Finset.sum_sub_distrib]
  have hsplit : ∀ T : Finset E,
      (∏ e ∈ T, (if ω e then sgn e else 0)) * ((⌊y / ((T.prod m : ℕ) : ℝ)⌋₊ : ℝ) - y / ((T.prod m : ℕ) : ℝ)) =
      ∑ J ∈ T.powerset,
        (∏ e ∈ J, (etaE q e ω * sgn e)) * (∏ e ∈ T \ J, (q e * sgn e)) *
        ((⌊y / ((J.prod m : ℕ) : ℝ) / (((T \ J).prod m : ℕ) : ℝ)⌋₊ : ℝ) -
          y / ((J.prod m : ℕ) : ℝ) / (((T \ J).prod m : ℕ) : ℝ)) := fun T => by
    have hcoeff : ∏ e ∈ T, (if ω e then sgn e else 0) =
        ∑ J ∈ T.powerset, (∏ e ∈ J, (etaE q e ω * sgn e)) * (∏ e ∈ T \ J, (q e * sgn e)) := by
      have h1 : ∀ e, (if ω e then sgn e else 0) = etaE q e ω * sgn e + q e * sgn e := fun e => by
        unfold etaE; cases ω e <;> simp <;> ring
      simp_rw [h1]
      rw [Finset.prod_add]
    rw [hcoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hmul : ((J.prod m : ℕ) : ℝ) * (((T \ J).prod m : ℕ) : ℝ) = ((T.prod m : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hJ)]
    rw [div_div, hmul]
  calc ∑ T : Finset E, ((∏ e ∈ T, (if ω e then sgn e else 0)) * (⌊y / ((T.prod m : ℕ) : ℝ)⌋₊ : ℝ) -
          (∏ e ∈ T, (if ω e then sgn e else 0)) * (y / ((T.prod m : ℕ) : ℝ)))
      = ∑ T : Finset E, ∑ J ∈ T.powerset,
          (∏ e ∈ J, (etaE q e ω * sgn e)) * (∏ e ∈ T \ J, (q e * sgn e)) *
          ((⌊y / ((J.prod m : ℕ) : ℝ) / (((T \ J).prod m : ℕ) : ℝ)⌋₊ : ℝ) -
            y / ((J.prod m : ℕ) : ℝ) / (((T \ J).prod m : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun T _ => by rw [← mul_sub, hsplit T]
    _ = ∑ J : Finset E, ∑ I ∈ (Finset.univ \ J).powerset,
          (∏ e ∈ J, (etaE q e ω * sgn e)) * (∏ e ∈ I, (q e * sgn e)) *
          ((⌊y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)⌋₊ : ℝ) -
            y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨T, J⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp ⊢
          exact Finset.sdiff_subset_sdiff (Finset.subset_univ T) (subset_refl J)
        · intro ⟨T1, J1⟩ hp1 ⟨T2, J2⟩ hp2 heq
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp1 hp2
          have hJ : J1 = J2 := congrArg Sigma.fst heq
          have hI : T1 \ J1 = T2 \ J2 := eq_of_heq (Sigma.mk.inj heq).2
          have hT : T1 = T2 := by
            rw [← Finset.union_sdiff_of_subset hp1, ← Finset.union_sdiff_of_subset hp2, hI, hJ]
          exact Sigma.ext hT (heq_of_eq hJ)
        · intro ⟨J, I⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp
          have hdisj : Disjoint J I := Finset.disjoint_of_subset_right hp disjoint_sdiff_self_right
          refine ⟨⟨J ∪ I, J⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and]
            exact Finset.subset_union_left
          · exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
        · intro ⟨T, J⟩ _; rfl
    _ = ∑ J : Finset E, ∑ r ∈ Finset.range (Fintype.card E + 1 - J.card),
          (∏ e ∈ J, (etaE q e ω * sgn e)) * R_EJ m sgn q J r (y / ((J.prod m : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun J _ => ?_
        have hpart : (Finset.univ \ J).powerset =
            (Finset.range (Fintype.card E + 1 - J.card)).biUnion (fun r => (Finset.univ \ J).powersetCard r) := by
          ext I; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
          constructor
          · intro hI; refine ⟨I.card, ?_, hI, rfl⟩
            have hc := Finset.card_le_card hI
            have hJu : J.card ≤ Fintype.card E := Finset.card_le_univ J
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ] at hc; omega
          · rintro ⟨_, _, hI, _⟩; exact hI
        rw [hpart, Finset.sum_biUnion (fun r1 _ r2 _ hne => Finset.disjoint_left.mpr fun I h1 h2 =>
          hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold R_EJ elemSymR
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]; ring
    _ = ∑ l ∈ Finset.range (Fintype.card E + 1),
          ∑ r ∈ Finset.range (Fintype.card E + 1 - l), B_lr m sgn q ω l r y := by
        have hpart : (Finset.univ : Finset (Finset E)) =
            (Finset.range (Fintype.card E + 1)).biUnion (fun l => (Finset.univ : Finset E).powersetCard l) := by
          ext J; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, true_iff]
          exact ⟨J.card, Nat.lt_succ_of_le (Finset.card_le_univ J), Finset.subset_univ J, rfl⟩
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion (fun l1 _ l2 _ hne => Finset.disjoint_left.mpr fun J h1 h2 =>
          hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
        refine Finset.sum_congr rfl fun l _ => ?_
        unfold B_lr
        have hcongr : ∀ J ∈ (Finset.univ : Finset E).powersetCard l,
            ∑ r ∈ Finset.range (Fintype.card E + 1 - J.card),
              (∏ e ∈ J, (etaE q e ω * sgn e)) * R_EJ m sgn q J r (y / ((J.prod m : ℕ) : ℝ)) =
            ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
              (∏ e ∈ J, (etaE q e ω * sgn e)) * R_EJ m sgn q J r (y / ((J.prod m : ℕ) : ℝ)) :=
          fun J hJ => by rw [(Finset.mem_powersetCard.mp hJ).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]

lemma abs_floor_sub_le_rpow {u : ℝ} (hu : 0 ≤ u) :
    |(⌊u⌋₊ : ℝ) - u| ≤ u ^ ((1:ℝ)/100) := by
  by_cases h1 : u ≤ 1
  · by_cases heq : u = 1
    · subst heq; simp
    · have hfl : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_le_of_ne h1 heq)
      rw [hfl, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hu]
      by_cases hu0 : u = 0
      · subst hu0; norm_num
      · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos h1 (by norm_num : (1:ℝ)/100 ≤ 1)
  · push Not at h1
    have hfl_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
    have hlt_fl : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    have hab : |(⌊u⌋₊ : ℝ) - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact hab.trans (Real.one_le_rpow h1.le (by norm_num))

lemma B_lr_tail_bound {E : Type*} [Fintype E] [DecidableEq E]
    {m : E → ℕ} {sgn q : E → ℝ} {ω : E → Bool} {N0 M y : ℝ} {D0 : ℕ}
    (hN0 : 1 ≤ N0) (hm : ∀ e, N0 ≤ (m e : ℝ)) (hsgn : ∀ e, |sgn e| = 1)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hM_nn : 0 ≤ M)
    (hcard_ω : ((Finset.univ.filter (fun e => ω e = true)).card : ℝ) ≤ 3 * M)
    (hsum_q : ∑ e : E, q e ≤ 3 * M)
    (hD0 : 72 * M / N0 ^ ((1:ℝ)/100) ≤ (D0 : ℝ) / 4)
    (hy : 0 ≤ y) :
    |∑ l ∈ Finset.range (Fintype.card E + 1),
      ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
        if D0 ≤ l + r then B_lr m sgn q ω l r y else 0| ≤
      2 * y ^ ((1:ℝ)/100) * (1 / 4 : ℝ) ^ D0 := by
  have hN0_pos : 0 < N0 := by linarith
  have hwt_sum : ∑ e : E, (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/100) ≤
      9 * M / N0 ^ ((1:ℝ)/100) := by
    have hpt : ∀ e : E, (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/100) ≤
        ((if ω e then (1:ℝ) else 0) + 2 * q e) / N0 ^ ((1:ℝ)/100) := fun e => by
      have hnum : |etaE q e ω| + q e ≤ (if ω e then (1:ℝ) else 0) + 2 * q e := by
        unfold etaE; cases ω e
        · simp [abs_of_nonneg (hq e).1]; linarith
        · simp [abs_of_nonneg (by linarith [(hq e).2] : 0 ≤ 1 - q e)]; linarith [(hq e).1]
      have hden : N0 ^ ((1:ℝ)/100) ≤ (m e : ℝ) ^ ((1:ℝ)/100) :=
        Real.rpow_le_rpow hN0_pos.le (hm e) (by norm_num)
      have hnn_n : 0 ≤ (if ω e then (1:ℝ) else 0) + 2 * q e := by
        cases ω e <;> simp <;> linarith [(hq e).1]
      exact div_le_div₀ hnn_n hnum (by positivity) hden
    calc ∑ e : E, (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/100)
        ≤ ∑ e : E, ((if ω e then (1:ℝ) else 0) + 2 * q e) / N0 ^ ((1:ℝ)/100) := Finset.sum_le_sum fun e _ => hpt e
      _ = ((∑ e : E, if ω e then (1:ℝ) else 0) + 2 * ∑ e : E, q e) / N0 ^ ((1:ℝ)/100) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (3 * M + 2 * (3 * M)) / N0 ^ ((1:ℝ)/100) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hc : ∑ e : E, (if ω e then (1:ℝ) else 0) = ((Finset.univ.filter (fun e => ω e = true)).card : ℝ) := by
            simp [Finset.sum_boole]
          linarith
      _ = 9 * M / N0 ^ ((1:ℝ)/100) := by ring
  have hB_abs : ∀ l r : ℕ, |B_lr m sgn q ω l r y| ≤
      y ^ ((1:ℝ)/100) * ∑ T ∈ (Finset.univ : Finset E).powersetCard (l + r),
        ∏ e ∈ T, ((|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/100)) := fun l r => by
    unfold B_lr R_EJ elemSymR
    have h1 : ∀ J ∈ (Finset.univ : Finset E).powersetCard l,
        |(∏ e ∈ J, (etaE q e ω * sgn e)) *
          ((∑ I ∈ (Finset.univ \ J).powersetCard r,
            (∏ e ∈ I, (q e * sgn e)) * (⌊y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)⌋₊ : ℝ)) -
          (y / ((J.prod m : ℕ) : ℝ)) * ∑ I ∈ (Finset.univ \ J).powersetCard r,
            ∏ e ∈ I, (q e * sgn e / (m e : ℝ)))| ≤
        y ^ ((1:ℝ)/100) * ∑ I ∈ (Finset.univ \ J).powersetCard r,
          (∏ e ∈ J, (|etaE q e ω| / (m e : ℝ) ^ ((1:ℝ)/100))) *
          (∏ e ∈ I, (q e / (m e : ℝ) ^ ((1:ℝ)/100))) := fun J _ => by
      have heq : (∏ e ∈ J, (etaE q e ω * sgn e)) *
            ((∑ I ∈ (Finset.univ \ J).powersetCard r,
              (∏ e ∈ I, (q e * sgn e)) * (⌊y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)⌋₊ : ℝ)) -
            (y / ((J.prod m : ℕ) : ℝ)) * ∑ I ∈ (Finset.univ \ J).powersetCard r,
              ∏ e ∈ I, (q e * sgn e / (m e : ℝ))) =
          ∑ I ∈ (Finset.univ \ J).powersetCard r,
            (∏ e ∈ J, (etaE q e ω * sgn e)) * (∏ e ∈ I, (q e * sgn e)) *
            ((⌊y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)⌋₊ : ℝ) -
              y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
        field_simp
      rw [heq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
      rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have hJ_s : ∏ e ∈ J, |etaE q e ω * sgn e| = ∏ e ∈ J, |etaE q e ω| :=
        Finset.prod_congr rfl fun e _ => by rw [abs_mul, hsgn e, mul_one]
      have hI_s : ∏ e ∈ I, |q e * sgn e| = ∏ e ∈ I, q e :=
        Finset.prod_congr rfl fun e _ => by rw [abs_mul, hsgn e, mul_one, abs_of_nonneg (hq e).1]
      rw [hJ_s, hI_s]
      have hfl := abs_floor_sub_le_rpow (u := y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)) (by positivity)
      have hprod_rpow : ∀ (U : Finset E), (((U.prod m : ℕ) : ℝ)) ^ ((1:ℝ)/100) = ∏ e ∈ U, (m e : ℝ) ^ ((1:ℝ)/100) := fun U => by
        induction U using Finset.induction_on with
        | empty => simp
        | @insert a U ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
      have hdiv_rpow : (y / ((J.prod m : ℕ) : ℝ) / ((I.prod m : ℕ) : ℝ)) ^ ((1:ℝ)/100) =
          y ^ ((1:ℝ)/100) * (∏ e ∈ J, ((m e : ℝ) ^ ((1:ℝ)/100))⁻¹) * (∏ e ∈ I, ((m e : ℝ) ^ ((1:ℝ)/100))⁻¹) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow hy (by positivity),
          hprod_rpow J, hprod_rpow I, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
        ring
      refine (mul_le_mul_of_nonneg_left hfl (mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (Finset.prod_nonneg fun e _ => (hq e).1))).trans_eq ?_
      rw [hdiv_rpow, Finset.prod_div_distrib, Finset.prod_div_distrib,
        Finset.prod_inv_distrib, Finset.prod_inv_distrib]
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let w1 : E → ℝ := fun e => |etaE q e ω| / (m e : ℝ) ^ ((1:ℝ)/100)
    let w2 : E → ℝ := fun e => q e / (m e : ℝ) ^ ((1:ℝ)/100)
    have hprod_eq : ∀ T ∈ (Finset.univ : Finset E).powersetCard (l + r),
        ∑ J ∈ T.powerset, (∏ e ∈ J, w1 e) * (∏ e ∈ T \ J, w2 e) =
        ∏ e ∈ T, ((|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/100)) := fun T _ => by
      have : (fun e => (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/100)) = (fun e => w1 e + w2 e) := by
        ext e; simp [w1, w2]; ring
      rw [this, Finset.prod_add]
    rw [← Finset.sum_congr rfl hprod_eq, Finset.sum_sigma', Finset.sum_sigma']
    have hinj : ∑ p ∈ (Finset.univ : Finset E).powersetCard l |>.sigma (fun J => (Finset.univ \ J).powersetCard r),
          (∏ e ∈ p.1, w1 e) * (∏ e ∈ p.2, w2 e) =
        ∑ p ∈ ((Finset.univ : Finset E).powersetCard (l + r) |>.sigma (fun T => T.powerset)).filter
            (fun p => p.2.card = l),
          (∏ e ∈ p.2, w1 e) * (∏ e ∈ p.1 \ p.2, w2 e) := by
      refine Finset.sum_bij (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨J, I⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_powerset, Finset.subset_univ, true_and] at hp ⊢
        have hdisj : Disjoint J I := Finset.disjoint_of_subset_right hp.2.1 disjoint_sdiff_self_right
        refine ⟨⟨by rw [Finset.card_union_of_disjoint hdisj, hp.1, hp.2.2], Finset.subset_union_left⟩, hp.1⟩
      · intro ⟨J1, I1⟩ hp1 ⟨J2, I2⟩ hp2 heq
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp1 hp2
        have hJ : J1 = J2 := eq_of_heq (Sigma.mk.inj heq).2
        have hU : J1 ∪ I1 = J2 ∪ I2 := congrArg Sigma.fst heq
        have hd1 : Disjoint J1 I1 := Finset.disjoint_of_subset_right hp1.2.1 disjoint_sdiff_self_right
        have hd2 : Disjoint J2 I2 := Finset.disjoint_of_subset_right hp2.2.1 disjoint_sdiff_self_right
        have hI : I1 = I2 := by
          rw [← Finset.union_sdiff_cancel_left hd1, hU, hJ, Finset.union_sdiff_cancel_left hd2]
        exact Sigma.ext hJ (heq_of_eq hI)
      · intro ⟨T, J⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_powerset, Finset.subset_univ, true_and] at hp ⊢
        refine ⟨⟨J, T \ J⟩, ⟨hp.2, Finset.sdiff_subset_sdiff (Finset.subset_univ T) (subset_refl J), ?_⟩, ?_⟩
        · rw [Finset.card_sdiff_of_subset hp.1.2, hp.1.1, hp.2]; omega
        · exact Sigma.ext (Finset.union_sdiff_of_subset hp.1.2) (heq_of_eq rfl)
      · intro ⟨J, I⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
        have hdisj : Disjoint J I := Finset.disjoint_of_subset_right hp.2.1 disjoint_sdiff_self_right
        dsimp only; rw [Finset.union_sdiff_cancel_left hdisj]
    calc _ = ∑ p ∈ ((Finset.univ : Finset E).powersetCard (l + r) |>.sigma (fun T => T.powerset)).filter
            (fun p => p.2.card = l), (∏ e ∈ p.2, w1 e) * (∏ e ∈ p.1 \ p.2, w2 e) := hinj
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (abs_nonneg _) (by positivity))
            (Finset.prod_nonneg fun e _ => div_nonneg (hq e).1 (by positivity))
  have hsum_k : ∀ k : ℕ, D0 ≤ k →
      ∑ T ∈ (Finset.univ : Finset E).powersetCard k,
        ∏ e ∈ T, ((|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/100)) ≤
      (1 / 8 : ℝ) ^ k := fun k hk => by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hs := sum_prod_le_pow_div_fact (Finset.univ : Finset E)
        (fun e => (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/100))
        (fun e => div_nonneg (add_nonneg (abs_nonneg _) (hq e).1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) k
      have hfac : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
        have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
            ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j / (j.factorial : ℝ) :=
          Finset.single_le_sum (f := fun j : ℕ => (k : ℝ) ^ j / (j.factorial : ℝ))
            (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
        exact hterm.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
      have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hinv_fac : 1 / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
        rw [div_pow, ← Real.exp_nat_mul, mul_one,
          div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k) (pow_pos hkpos k)]
        rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)] at hfac; linarith
      refine hs.trans ?_
      calc (∑ e : E, (|etaE q e ω| + q e) / (m e : ℝ) ^ ((1:ℝ)/100)) ^ k / (k.factorial : ℝ)
          ≤ (9 * M / N0 ^ ((1:ℝ)/100)) ^ k * (1 / (k.factorial : ℝ)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (add_nonneg (abs_nonneg _) (hq _).1) (by positivity)) hwt_sum k)
              (by positivity)
        _ ≤ (9 * M / N0 ^ ((1:ℝ)/100)) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left hinv_fac (by positivity)
        _ = (Real.exp 1 * (9 * M / N0 ^ ((1:ℝ)/100)) / (k : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring
        _ ≤ (1 / 8 : ℝ) ^ k := by
            refine pow_le_pow_left₀ (by positivity) ?_ k
            have hDk : (D0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            rw [div_le_iff₀ hkpos]
            have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
            have hM9 : 0 ≤ 9 * M / N0 ^ ((1:ℝ)/100) := by positivity
            have hA : Real.exp 1 * (9 * M / N0 ^ ((1:ℝ)/100)) ≤ 36 * M / N0 ^ ((1:ℝ)/100) := by
              calc _ ≤ 4 * (9 * M / N0 ^ ((1:ℝ)/100)) := mul_le_mul_of_nonneg_right he4 hM9
                _ = _ := by ring
            have hB : 36 * M / N0 ^ ((1:ℝ)/100) ≤ (D0 : ℝ) / 8 := by
              rw [show 36 * M / N0 ^ ((1:ℝ)/100) = (72 * M / N0 ^ ((1:ℝ)/100)) / 2 by ring]; linarith
            linarith
  have hreidx : ∑ l ∈ Finset.range (Fintype.card E + 1),
        ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
          |if D0 ≤ l + r then B_lr m sgn q ω l r y else 0| ≤
      y ^ ((1:ℝ)/100) * ∑ k ∈ Finset.Icc D0 (Fintype.card E),
        (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k := by
    have h1 : ∀ l r, |if D0 ≤ l + r then B_lr m sgn q ω l r y else 0| ≤
        if D0 ≤ l + r then y ^ ((1:ℝ)/100) * (1 / 8 : ℝ) ^ (l + r) else 0 := fun l r => by
      split_ifs with h
      · exact (hB_abs l r).trans (mul_le_mul_of_nonneg_left (hsum_k (l + r) h) (by positivity))
      · simp
    calc _ ≤ ∑ l ∈ Finset.range (Fintype.card E + 1),
            ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
              (if D0 ≤ l + r then y ^ ((1:ℝ)/100) * (1 / 8 : ℝ) ^ (l + r) else 0) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun r _ => h1 l r
      _ = ∑ p ∈ ((Finset.range (Fintype.card E + 1)).sigma fun l => Finset.range (Fintype.card E + 1 - l)).filter
              (fun p => D0 ≤ p.1 + p.2),
            y ^ ((1:ℝ)/100) * (1 / 8 : ℝ) ^ (p.1 + p.2) := by
          rw [Finset.sum_filter]
          exact Finset.sum_sigma' (Finset.range (Fintype.card E + 1))
            (fun l => Finset.range (Fintype.card E + 1 - l))
            (fun l r => if D0 ≤ l + r then y ^ ((1:ℝ)/100) * (1 / 8 : ℝ) ^ (l + r) else 0)
      _ = ∑ k ∈ Finset.Icc D0 (Fintype.card E),
            ∑ _l ∈ Finset.range (k + 1), y ^ ((1:ℝ)/100) * (1 / 8 : ℝ) ^ k := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro ⟨l, r⟩ hp
            simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
            exact ⟨⟨hp.2, by omega⟩, by omega⟩
          · intro ⟨l1, r1⟩ _ ⟨l2, r2⟩ _ heq
            dsimp only at heq
            have hs : l1 + r1 = l2 + r2 := congrArg Sigma.fst heq
            have hl : l1 = l2 := eq_of_heq (Sigma.mk.inj heq).2
            have hr : r1 = r2 := by omega
            subst hl; subst hr; rfl
          · intro ⟨k, l⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range, Finset.mem_filter] at hp ⊢
            refine ⟨⟨l, k - l⟩, ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩, ?_⟩
            exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
          · intro ⟨l, r⟩ _; rfl
      _ = y ^ ((1:ℝ)/100) * ∑ k ∈ Finset.Icc D0 (Fintype.card E), (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp; ring
  have hgeom : ∑ k ∈ Finset.Icc D0 (Fintype.card E), (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k ≤
      2 * (1 / 4 : ℝ) ^ D0 := by
    have hk_pow : ∀ k : ℕ, (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; push_cast; linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k)]
    have hstep1 : ∑ k ∈ Finset.Icc D0 (Fintype.card E), (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k ≤
        ∑ k ∈ Finset.Icc D0 (Fintype.card E), (1 / 4 : ℝ) ^ k :=
      Finset.sum_le_sum fun k _ => by
        calc (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k ≤ (2 : ℝ) ^ k * (1 / 8 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (hk_pow k) (by positivity)
          _ = (1 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hsub : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (D0 + j) ≤ 2 * (1 / 4 : ℝ) ^ D0 := fun n => by
      have ht : ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (D0 + j) =
          (1 / 4 : ℝ) ^ D0 * ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => pow_add _ _ _
      have hg : ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
        rw [geom_sum_eq (show (1/4 : ℝ) ≠ 1 by norm_num) n,
          show ((1 / 4 : ℝ) ^ n - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ n) by ring]
        have hnn : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
        linarith
      rw [ht]; nlinarith [show (0:ℝ) ≤ (1/4:ℝ)^D0 by positivity]
    refine hstep1.trans ?_
    by_cases hle : D0 ≤ Fintype.card E
    · have heq : ∑ k ∈ Finset.Icc D0 (Fintype.card E), (1 / 4 : ℝ) ^ k =
          ∑ j ∈ Finset.range (Fintype.card E + 1 - D0), (1 / 4 : ℝ) ^ (D0 + j) :=
        Finset.sum_bij (fun k _ => k - D0)
          (fun k hk => by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
          (fun k1 h1 k2 h2 heq => by simp only [Finset.mem_Icc] at h1 h2; omega)
          (fun j hj => by
            simp only [Finset.mem_range] at hj
            exact ⟨D0 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun k hk => by simp only [Finset.mem_Icc] at hk; congr 1; omega)
      rw [heq]; exact hsub _
    · have hemp : Finset.Icc D0 (Fintype.card E) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
  calc |∑ l ∈ Finset.range (Fintype.card E + 1),
        ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
          if D0 ≤ l + r then B_lr m sgn q ω l r y else 0|
      ≤ ∑ l ∈ Finset.range (Fintype.card E + 1),
        ∑ r ∈ Finset.range (Fintype.card E + 1 - l),
          |if D0 ≤ l + r then B_lr m sgn q ω l r y else 0| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ y ^ ((1:ℝ)/100) * ∑ k ∈ Finset.Icc D0 (Fintype.card E), (k + 1 : ℝ) * (1 / 8 : ℝ) ^ k := hreidx
    _ ≤ y ^ ((1:ℝ)/100) * (2 * (1 / 4 : ℝ) ^ D0) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * y ^ ((1:ℝ)/100) * (1 / 4 : ℝ) ^ D0 := by ring

end BH04
end
