import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.LiLiuOddCharacterProjection
import Conjectures.Goldbach.LiLiuParityDiagonal

/-!
# Li–Liu transfer for the full critical strip

For odd characters the primitive explicit formula has no pole.
The conductor correction and trivial zeros give an error small
enough for the quadratic average after parity projection.
-/

namespace LiStrip
open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- Every contributing nonunit prime power divides the same power of the level. -/
private theorem euler_divisor {n N : ℕ} (hN : N ≠ 0) (hn : n ≤ N) (hv : Λ n ≠ 0)
    (hc : ¬ n.Coprime N) : n ∈ (N ^ Nat.log 2 N).divisors := by
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hv)
  have hpd : p ∣ N := Classical.byContradiction fun h =>
    hc ((hp.coprime_iff_not_dvd.mpr h).pow_left k)
  have hk := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hp.two_le k).trans hn)
  exact Nat.mem_divisors.mpr ⟨(pow_dvd_pow_of_dvd hpd k).trans (pow_dvd_pow N hk),
    pow_ne_zero _ hN⟩

private theorem euler_mass {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ (N ^ Nat.log 2 N).divisors, 2 * Λ n) ≤ 4*(1+Real.log N)^2 := by
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h : (2:ℝ) ^ Nat.log 2 N ≤ N :=
    by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h'
  have hk : (Nat.log 2 N:ℝ) ≤ 2*Real.log N := by
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]
  rw [← mul_sum,vonMangoldt_sum,Nat.cast_pow,Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_right hk hl]

private theorem finite_mangoldt {N : ℕ} (hN : 0 < N)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (φ : ℝ → ℝ)
    (hs : ∀ u : ℝ, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) :
    GoldbachR581.mangoldtSum χ (fun t => φ (Real.exp t / (N:ℝ))) =
      ∑ n ∈ Icc 1 N, (Λ n:ℂ) * χ (n : ZMod q) * (φ ((n:ℝ)/N) : ℂ) := by
  rw [GoldbachR581.mangoldtSum,tsum_eq_sum (s := Icc 1 N)]
  · refine sum_congr rfl fun n hn => ?_
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    rw [Real.exp_log hn',mul_comm (χ _)]
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp
  have hn' : (N:ℝ) < n := Nat.cast_lt.mpr (lt_of_not_ge (fun le => hn (mem_Icc.mpr ⟨h,le⟩)))
  have hz : φ ((n:ℝ)/N) = 0 := by
    by_contra hx
    linarith [(hs _ hx).2, (one_lt_div (Nat.cast_pos.mpr hN)).mpr hn']
  rw [Real.exp_log (Nat.cast_pos.mpr h),hz,Complex.ofReal_zero,mul_zero]

theorem conductor_error (N : ℕ) [NeZero N] (hN : 4 ≤ N) (χ : DirichletCharacter ℂ N)
    (φ : ℝ → ℝ) (hb : ∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1)
    (hs : ∀ u : ℝ, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) :
    ‖GoldbachR581.mangoldtSum χ.primitiveCharacter (fun t => φ (Real.exp t / (N:ℝ))) -
      ∑ n ∈ Icc 1 N, (Λ n:ℂ) * χ (n : ZMod N) * (φ ((n:ℝ)/N) : ℂ)‖ ≤
      4*(1+Real.log N)^2 := by
  classical
  let E (n : ℕ) := (Λ n:ℂ) *
    (χ.primitiveCharacter (n : ZMod χ.conductor) - χ (n : ZMod N)) * (φ ((n:ℝ)/N) : ℂ)
  let S := (Icc 1 N).filter (fun n => E n ≠ 0)
  have hsub : S ⊆ (N ^ Nat.log 2 N).divisors := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    apply euler_divisor (NeZero.ne N) (mem_Icc.mp hn).2
    · intro h
      exact he (by simp [E,h])
    intro hc
    have h := χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime
    push_cast at h
    exact he (by simp [E,h])
  have hE (n : ℕ) : ‖E n‖ ≤ 2 * Λ n := by
    have hu := χ.primitiveCharacter.norm_le_one (n:ZMod χ.conductor)
    have hv := χ.norm_le_one (n:ZMod N)
    unfold E
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,abs_of_nonneg (hb _).1]
    refine (mul_le_of_le_one_right (by positivity) (hb _).2).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans ((add_le_add hu hv).trans (by norm_num))) vonMangoldt_nonneg
  rw [finite_mangoldt (by omega : 0 < N) χ.primitiveCharacter φ hs,← sum_sub_distrib]
  calc
    _ = ‖∑ n ∈ S, E n‖ := by
      have hs' : ∑ n ∈ S, E n = ∑ n ∈ Icc 1 N, E n :=
        sum_subset (filter_subset _ _) fun n hn he =>
          Classical.byContradiction fun h => he (mem_filter.mpr ⟨hn,h⟩)
      rw [hs']
      simp only [E,mul_sub,sub_mul]
    _ ≤ ∑ n ∈ S, 2 * Λ n := (norm_sum_le _ _).trans (sum_le_sum fun n _ => hE n)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => mul_nonneg (by norm_num) vonMangoldt_nonneg)).trans (euler_mass (by omega))

end LiStrip

namespace LiStrip

open Set MeasureTheory GoldbachR581
open scoped ContDiff Classical
open private GoldbachR581.Triangular.criticalWeighted_eq_order from Conjectures.Goldbach.GmSmoothedExplicitFormula

private theorem trivial_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    {a : ℝ} (ha : 0 < a) (hex : 4 / 3 ≤ Real.exp a)
    {h : ℝ → ℝ} (hh : Continuous h) (hs : tsupport h ⊆ Icc a (a+1))
    (hu : ∀ t, ‖h t‖ ≤ 1) :
    ‖∑' n, laplaceTransform h (dirichletTrivialZero χ n)‖ ≤ 16 := by
  have hcompact : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hsub : Function.support h ⊆ Icc a (a+1) := subset_closure.trans hs
  have hmass : (∫ t, ‖h t‖) ≤ 1 := by
    have he : (∫ t, ‖h t‖) = ∫ t in Icc a (a+1), ‖h t‖ := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1
      symm
      apply indicator_eq_self.2
      intro t ht
      exact hsub (Function.mem_support.mpr fun he => (Function.mem_support.mp ht) (by simp [he]))
    have hab : a ≤ a + 1 := by linarith
    rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab (hh.norm.intervalIntegrable a (a+1))
      (continuous_const.intervalIntegrable a (a+1)) (f := fun t => ‖h t‖) (g := fun _ => (1 : ℝ))
      (fun t _ => hu t)
    simpa using hmono
  have hpt (n : ℕ) : ‖laplaceTransform h (dirichletTrivialZero χ n)‖ ≤ (3 / 4 : ℝ)^n := by
    have hz : (dirichletTrivialZero χ n).re ≤ -(n : ℝ) := by
      unfold dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re] <;> linarith
    apply (norm_laplaceTransform_le_of_re_nonpos (hh.integrable_of_hasCompactSupport hcompact)
      (hsub.trans Icc_subset_Ici_self) (dirichletTrivialZero_re_nonpos χ n)).trans
    refine (mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)).trans ?_
    rw [one_mul]
    calc
      _ ≤ Real.exp (-(n : ℝ) * a) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz ha.le)
      _ = Real.exp (-a) ^ n := by rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
      _ ≤ _ := by
        apply pow_le_pow_left₀ (Real.exp_nonneg _)
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
        linarith
  have hsum := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have hsum' := hsum.of_nonneg_of_le (fun n => norm_nonneg (laplaceTransform h (dirichletTrivialZero χ n))) hpt
  refine (norm_tsum_le_tsum_norm hsum').trans ((hsum'.tsum_le_tsum hpt hsum).trans ?_)
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)]
  norm_num

theorem zeros (N : ℕ) [NeZero N] (hN : 4 ≤ N) (χ : DirichletCharacter ℂ N)
    (ho : χ (-1 : ZMod N) = -1) (φ : ℝ → ℝ) (hf : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ)
    (hb : ∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1)
    (hs : ∀ u : ℝ, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let h : ℝ → ℝ := fun t => φ (Real.exp t / (N:ℝ))
    let Z := fun z : ℂ => if 0 < z.re ∧ z.re < 1 ∧ χ.primitiveCharacter.LFunction z = 0 then
      (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℂ) * GoldbachR581.laplaceTransform h z else (0 : ℂ)
    Summable (fun z : ℂ => ‖Z z‖) ∧ ‖(∑' z : ℂ, Z z) + GoldbachR581.mangoldtSum χ.primitiveCharacter h‖ ≤ 16 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  intro h Z
  have hc : χ.conductor ≠ 1 := by
    intro h1
    have he : χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1
    rw [he, MulChar.one_apply (by simp)] at ho
    norm_num at ho
  let a := Real.log ((N:ℝ)/3)
  have h4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have ha : 0 < a := Real.log_pos (by linarith)
  have hex : Real.exp a = (N:ℝ)/3 := Real.exp_log (by positivity)
  have hh : ContDiff ℝ ∞ h := hf.comp (f := fun t : ℝ => Real.exp t / (N:ℝ)) (by fun_prop)
  have hsub : tsupport h ⊆ Icc a (a+1) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    obtain ⟨hl,hr⟩ := hs (Real.exp t / (N:ℝ)) (Function.mem_support.mp ht)
    constructor
    · apply Real.exp_le_exp.mp
      rw [hex]
      linarith [(le_div_iff₀ hn).mp hl]
    · apply Real.exp_le_exp.mp
      rw [Real.exp_add, hex]
      have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      nlinarith [(div_le_iff₀ hn).mp hr]
  have hZ : Z = dirichletCriticalZeroTerm χ.primitiveCharacter (laplaceTransform h) := by
    funext z
    exact GoldbachR581.Triangular.criticalWeighted_eq_order χ.primitiveCharacter (laplaceTransform h) z
  rw [hZ]
  refine ⟨summable_norm_laplace_dirichletCriticalZero χ.primitiveCharacter hh hsub, ?_⟩
  rw [mangoldtSum_eq_full_zero_sums χ.primitiveCharacter_isPrimitive hh hsub ha, ite_eq_right hc, add_sub_cancel, zero_sub, norm_neg]
  apply trivial_sum χ.primitiveCharacter ha (by linarith) hh.continuous hsub
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
  exact (hb _).2

end LiStrip

namespace LiStrip
open Finset Filter
open scoped Classical Topology

noncomputable def en (N : ℕ) [NeZero N] (A : DirichletCharacter ℂ N → ℂ) :=
  (2 / (N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
    if χ (-1 : ZMod N) = -1 then ‖A χ‖^2 / (N : ℝ) else 0

private theorem pair_error {L : ℝ} (hl : 1 ≤ L) {a b : ℂ} (hab : ‖a+b‖ ≤ 20*L^2) :
    |‖a‖^2 - ‖b‖^2| ≤ ‖b‖^2/L^2 + 800*L^6 := by
  have hdiff : |‖a‖ - ‖b‖| ≤ 20*L^2 := by
    simpa only [norm_neg, sub_neg_eq_add] using (abs_norm_sub_norm_le a (-b)).trans
      (show ‖a - -b‖ ≤ 20*L^2 by simpa only [sub_neg_eq_add] using hab)
  have hsum : ‖a‖ + ‖b‖ ≤ 2*‖b‖ + 20*L^2 := by linarith [(abs_le.mp hdiff).2]
  have hy : 40 * ‖b‖ * L^2 ≤ ‖b‖^2/L^2 + 400*L^6 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < L^2)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith only [sq_nonneg (‖b‖ - 20*L^4)]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), mul_comm]
  calc
    _ ≤ 20*L^2*(2*‖b‖ + 20*L^2) :=
      mul_le_mul hdiff hsum (by positivity) (by positivity)
    _ ≤ _ := by nlinarith only [hy, pow_le_pow_right₀ hl (by decide : 4 ≤ 6)]

private theorem en_error (N : ℕ) [NeZero N] (A B : DirichletCharacter ℂ N → ℂ)
    (L : ℝ) (hl : 1 ≤ L) (h : ∀ χ, χ (-1 : ZMod N) = -1 → ‖A χ + B χ‖ ≤ 20*L^2) :
    |en N A - en N B| ≤ en N B / L^2 + 1600*L^6/N := by
  let F (v : DirichletCharacter ℂ N → ℂ) (χ : DirichletCharacter ℂ N) :=
    if χ (-1 : ZMod N) = -1 then ‖v χ‖^2 / (N:ℝ) else 0
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hφ : 0 < (N.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hs (χ) : |F A χ - F B χ| ≤ F B χ / L^2 + 800*L^6/N := by
    unfold F
    split
    next ho =>
      rw [← sub_div, abs_div, abs_of_pos hp, div_right_comm (‖B χ‖^2), ← add_div]
      exact div_le_div_of_nonneg_right (pair_error hl (h χ ho)) hp.le
    next => simp; positivity
  change |2/(N.totient:ℝ)*(∑ χ, F A χ) - 2/(N.totient:ℝ)*(∑ χ, F B χ)| ≤
      (2/(N.totient:ℝ)*(∑ χ, F B χ)) / L^2 + _
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2/(N.totient:ℝ)), ← sum_sub_distrib]
  calc
    _ ≤ 2/(N.totient:ℝ) * ∑ χ, (F B χ / L^2 + 800*L^6/N) :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun χ _ => hs χ)) (by positivity)
    _ = _ := by
      rw [sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul, card_univ,
        ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      field_simp
      ring

theorem perturb (C : ℝ) (hc : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ A B : DirichletCharacter ℂ N → ℂ,
      (∀ χ, χ (-1 : ZMod N) = -1 → ‖A χ + B χ‖ ≤ 20*(1+Real.log N)^2) →
      en N B ≤ C * (1 + Real.log N) → |en N A - en N B| < ε := by
  have ht : Tendsto (fun x : ℝ => C / Real.log x +
      (1600*2^6) * ((Real.log x)^6 / x)) atTop (𝓝 0) := by
    have ht₁ : Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa only [Real.rpow_natCast, Real.rpow_one, mul_zero, add_zero] using
      ht₁.add ((isLittleO_log_rpow_rpow_atTop ((6:ℕ):ℝ) zero_lt_one).tendsto_div_nhds_zero.const_mul
        (1600*2^6))
  have hu : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (hu.eventually ((ht.eventually_lt_const hε).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))))
  refine ⟨N₀, ?_⟩
  intro N _ hN A B h hB
  obtain ⟨he, hl⟩ := h₀ N hN
  change 1 ≤ Real.log N at hl
  have hp : 0 < Real.log N := zero_lt_one.trans_le hl
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine (en_error N A B _ (by linarith : 1 ≤ 1+Real.log N) h).trans_lt (lt_of_le_of_lt ?_ he)
  apply add_le_add
  · calc
      _ ≤ C * (1 + Real.log N) / (1+Real.log N)^2 :=
        div_le_div_of_nonneg_right hB (sq_nonneg _)
      _ = C / (1+Real.log N) := by field_simp
      _ ≤ C / Real.log N := div_le_div_of_nonneg_left hc.le hp (by linarith)
  · calc
      _ ≤ 1600*(2*Real.log N)^6 / (N:ℝ) := by gcongr; linarith
      _ = _ := by ring

end LiStrip

namespace LiStrip
open Finset

noncomputable def named (N : ℕ) (φ : ℝ → ℝ) (χ : DirichletCharacter ℂ N) :=
  ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n:ℂ) * χ (n : ZMod N) *
    (φ ((n:ℝ)/N) : ℂ)

noncomputable def diag (φ : ℝ → ℝ) (N : ℕ) := (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N,
  if Nat.Coprime n N then ArithmeticFunction.vonMangoldt n ^ 2 * φ ((n : ℝ) / N) ^ 2 else 0

noncomputable def pair (φ : ℝ → ℝ) (N : ℕ) := (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N,
  if Nat.Coprime (n * (N - n)) N then
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n) *
      φ ((n : ℝ) / N) * φ (((N - n : ℕ) : ℝ) / N) else 0

theorem nonneg (φ : ℝ → ℝ) (hb : ∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) (N : ℕ) :
    0 ≤ pair φ N := by
  apply mul_nonneg (by positivity)
  refine sum_nonneg fun n _ => ?_
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg) (hb _).1) (hb _).1
  exact le_rfl

theorem projection (φ : ℝ → ℝ)
    (hs : ∀ u : ℝ, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3)
    (N : ℕ) [NeZero N] (hN : 4 ≤ N) (he : Even N) :
    pair φ N = diag φ N - en N (named N φ) := by
  have hpos : (0:ℝ) < N := by positivity
  have hh (n : ℕ) (hn : φ ((n:ℝ)/N) ≠ 0) : 3*n ≥ N ∧ 3*n ≤ 2*N := by
    obtain ⟨h₁,h₂⟩ := hs _ hn
    rw [le_div_iff₀ hpos] at h₁
    rw [div_le_iff₀ hpos] at h₂
    exact ⟨by exact_mod_cast (show 3*(n:ℝ) ≥ N by linarith),
      by exact_mod_cast (show 3*(n:ℝ) ≤ 2*N by linarith)⟩
  have hp := Conjectures.Goldbach.LiLiuOddCharacterProjection N
    (fun n => φ ((n:ℝ)/N)) he hN hh
  unfold pair diag en named
  refine hp.trans ?_
  congr 2
  refine sum_congr rfl fun χ _ => ?_
  split
  · rw [norm_mul,mul_pow,norm_div,norm_one,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,one_pow,Real.sq_sqrt hpos.le]
    ring
  rfl

end LiStrip

open LiStrip

theorem Conjectures.Goldbach.LiLiuParityStripTransfer : (by
  classical
  exact ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ → φ ≠ 0 →
    (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) → (∀ u : ℝ, φ u = φ (1 - u)) →
    (∀ u : ℝ, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) →
    let c : ℝ := ∫ u in (0 : ℝ)..1, φ u ^ 2
    let ell : ℝ := ∫ u in (0 : ℝ)..1, φ u ^ 2 * Real.log u
    let Z := fun (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ) =>
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      if 0 < z.re ∧ z.re < 1 ∧ χ.primitiveCharacter.LFunction z = 0 then
        (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℂ) *
          (∫ t : ℝ, (φ (Real.exp t / (N : ℝ)) : ℂ) * Complex.exp (z * (t : ℂ)))
      else (0 : ℂ)
    let C := fun (N : ℕ) [NeZero N] => (2 / (N.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ N, if χ (-1 : ZMod N) = -1 then
        ‖∑' z : ℂ, Z N χ z‖ ^ 2 / (N : ℝ) else 0
    let G : ℕ → ℝ := fun N => (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
      if Nat.Coprime (n * (N - n)) N then
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n) *
          φ ((n : ℝ) / N) * φ (((N - n : ℕ) : ℝ) / N) else 0
    (∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N → ∀ χ : DirichletCharacter ℂ N,
      χ (-1 : ZMod N) = -1 → Summable (fun z : ℂ => ‖Z N χ z‖)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |C N + G N - (c * Real.log N + ell)| < ε) := by
  classical
  intro φ hf hn hb hy hs c ell Z C G
  constructor
  · intro N _ hN _ χ ho
    exact (zeros N hN χ ho φ hf hb hs).1
  intro ε hε
  let K := |c| + |ell| + 1
  have hK : 0 < K := by unfold K; positivity
  have hε' : 0 < ε/2 := by positivity
  obtain ⟨X,hX⟩ := Conjectures.Goldbach.LiLiuParityDiagonal φ hf hn hb hy hs
    (min 1 (ε/2)) (by positivity)
  obtain ⟨Y,hY⟩ := perturb K hK (ε/2) hε'
  refine ⟨max 4 (max X Y),?_⟩
  intro N _ hN he
  have h₄ : 4 ≤ N := by omega
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hd : |diag φ N - (c * Real.log N + ell)| < min 1 (ε/2) := hX N (by omega) he
  have hp : G N = diag φ N - en N (named N φ) := projection φ hs N h₄ he
  have hpair : 0 ≤ G N := LiStrip.nonneg φ hb N
  have hB : en N (named N φ) ≤ K * (1 + Real.log N) := by
    have h₁ := (abs_lt.mp (lt_of_lt_of_le hd (min_le_left _ _))).2
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self c) hlog
    unfold K
    linarith only [h₁,h₂,hp,hpair,le_abs_self ell,hlog,mul_nonneg (abs_nonneg ell) hlog,abs_nonneg c]
  let A := fun χ : DirichletCharacter ℂ N => ∑' z : ℂ, Z N χ z
  have ha (χ : DirichletCharacter ℂ N) (ho : χ (-1 : ZMod N) = -1) :
      ‖A χ + named N φ χ‖ ≤ 20*(1+Real.log N)^2 := by
    let m := GoldbachR581.mangoldtSum χ.primitiveCharacter (fun t => φ (Real.exp t / (N:ℝ)))
    have hz : ‖A χ + m‖ ≤ 16 := (zeros N h₄ χ ho φ hf hb hs).2
    have hdiff : ‖m - named N φ χ‖ ≤ 4*(1+Real.log N)^2 :=
      LiStrip.conductor_error N h₄ χ φ hb hs
    rw [show A χ + named N φ χ = (A χ + m) - (m - named N φ χ) by ring]
    apply (norm_sub_le _ _).trans
    nlinarith only [hz,hdiff,hlog,sq_nonneg (Real.log N)]
  have ht : |C N - en N (named N φ)| < ε/2 := hY N (by omega) A (named N φ) ha hB
  have hδ := lt_of_lt_of_le hd (min_le_right _ _)
  rw [hp,show C N + (diag φ N - en N (named N φ)) - (c*Real.log N + ell) =
    C N - en N (named N φ) + (diag φ N - (c*Real.log N + ell)) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add ht hδ).trans_eq (add_halves ε))
