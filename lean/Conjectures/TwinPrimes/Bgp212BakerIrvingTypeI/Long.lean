import Mathlib
import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CorrelationEstimates
import Conjectures.TwinPrimes.Bgp212PolymathTypeIi.Transfer

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Uses the BGP212 Type II conversion lemmas and the smooth progression estimate
adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
The coprimality argument follows the BGP212 Harman reduction.
-/

namespace BI212L
open PrimeGap186 B212
open scoped ContDiff

lemma coprime_of_coprimeBelow {a q : ℕ} {x : ℝ}
    (hq1 : 1 ≤ q) (hqx : (q : ℝ) ≤ x) (ha : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → Nat.Coprime a p) :
    Nat.Coprime a q := by
  by_contra hnc
  have hg : a.gcd q ≠ 1 := hnc
  have hp : (a.gcd q).minFac.Prime := Nat.minFac_prime hg
  have hpdvd : (a.gcd q).minFac ∣ a.gcd q := Nat.minFac_dvd _
  have hpa : (a.gcd q).minFac ∣ a := hpdvd.trans (Nat.gcd_dvd_left a q)
  have hpq : (a.gcd q).minFac ∣ q := hpdvd.trans (Nat.gcd_dvd_right a q)
  have hqpos : 0 < q := by omega
  have hple : (a.gcd q).minFac ≤ q := Nat.le_of_dvd hqpos hpq
  have hpx : ((a.gcd q).minFac : ℝ) ≤ x := (Nat.cast_le.mpr hple).trans hqx
  have hcop : Nat.Coprime a (a.gcd q).minFac := ha _ hp hpx
  have hd1 : (a.gcd q).minFac ∣ 1 := by
    have := Nat.dvd_gcd hpa (dvd_refl _)
    rwa [hcop.gcd_eq_one] at this
  exact hp.not_dvd_one hd1

lemma log_budget {x u : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) :
    (Real.log x) ^ u ≤ (u + 1) ^ u * x := by
  have hx0 := zero_lt_one.trans_le hx
  have hu1 : 0 < u + 1 := by positivity
  have he : 1 / (u + 1) * u ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hu1]
    linarith
  calc
    _ ≤ (x ^ (1 / (u + 1)) / (1 / (u + 1))) ^ u :=
      Real.rpow_le_rpow (Real.log_nonneg hx) (Real.log_le_rpow_div hx0.le (by positivity)) hu
    _ = (u + 1) ^ u * x ^ (1 / (u + 1) * u) := by
      rw [div_eq_mul_inv _ (1 / (u + 1)), one_div, inv_inv, mul_comm, Real.mul_rpow hu1.le
        (Real.rpow_nonneg hx0.le _), Real.rpow_mul hx0.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hx he).trans_eq (Real.rpow_one x)) (by positivity)

noncomputable def amplitude (b : ℕ → ℝ) (m : ℕ → ℕ) (i : ℕ) : ℝ :=
  |b i| * ((m i : ℝ) + 1) ^ (m i : ℝ)

lemma amp_nonneg (b : ℕ → ℝ) (m : ℕ → ℕ) (i : ℕ) : 0 ≤ amplitude b m i := by
  unfold amplitude
  positivity

lemma profile_bound {N : ℝ} {ψ : ℝ → ℂ} {b : ℕ → ℝ} {m : ℕ → ℕ}
    (hN : 1 ≤ N)
    (hd : ∀ (i : ℕ) (t : ℝ), ‖iteratedDeriv i ψ t‖ ≤ b i * (Real.log N) ^ m i)
    (j : ℕ) (t : ℝ) :
    ‖ψ t‖ ≤ (amplitude b m 0 + amplitude b m (j + 2)) * N ∧
    ‖iteratedDeriv (j + 2) ψ t‖ ≤ (amplitude b m 0 + amplitude b m (j + 2)) * N := by
  have hN0 := zero_lt_one.trans_le hN
  have hlog := Real.log_nonneg hN
  have h (i : ℕ) : ‖iteratedDeriv i ψ t‖ ≤ amplitude b m i * N := by
    apply (hd i t).trans
    unfold amplitude
    rw [mul_assoc, ← Real.rpow_natCast]
    exact mul_le_mul (le_abs_self _) (log_budget hN (Nat.cast_nonneg (m i))) (by positivity)
      (abs_nonneg _)
  have h0 := h 0
  rw [iteratedDeriv_zero] at h0
  exact ⟨h0.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (amp_nonneg ..)) hN0.le),
    (h _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (amp_nonneg ..)) hN0.le)⟩

lemma count_le {S : Finset ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ Y) : (S.card : ℝ) ≤ Y := by
  have h : S ⊆ Finset.Icc 1 ⌊Y⌋₊ := fun n hn =>
    Finset.mem_Icc.mpr ⟨(hS n hn).1, Nat.le_floor (hS n hn).2⟩
  have H := Finset.card_le_card h
  rw [Nat.card_Icc, Nat.add_sub_cancel] at H
  exact (Nat.cast_le.mpr H).trans (Nat.floor_le hY)

lemma coeff_sum {W c T M Y : ℝ} {k l : ℕ} {f : ℕ → ℂ}
    (hf : IsCoeff' W k l f) (hl : LocScale' c T f M) (hY : 0 ≤ Y) (hT : T * M ≤ Y)
    (q : ℕ) :
    (∑ n ∈ (clip f (T*M)).support with Nat.Coprime n q, ‖clip f (T*M) n‖)
      ≤ |W| * Y ^ (k+l+1) := by
  let S := (clip f (T*M)).support.filter (fun n => Nat.Coprime n q)
  have hs (n : ℕ) (hn : n ∈ S) : 1 ≤ n ∧ (n : ℝ) ≤ Y := by
    have hnz := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hn).1
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; exact hnz (clip_zero ..))
    rw [clip_eq hl n hn0] at hnz
    exact ⟨hn0,(hl n hn0 hnz).2.trans hT⟩
  have point (n : ℕ) (hn : n ∈ S) : ‖clip f (T*M) n‖ ≤ |W| * Y^k * Y^l := by
    obtain ⟨hn1,hny⟩ := hs n hn
    have hn1' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hd : (n.divisors.card : ℝ) ≤ Y :=
      (Nat.cast_le.mpr (Nat.card_divisors_le_self n)).trans hny
    have hlog := Real.log_nonneg hn1'
    have hlog' : 1 + Real.log n ≤ Y := by
      linarith only [hny, Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn1')]
    rw [clip_eq hl n hn1]
    exact (hf n hn1).trans (mul_le_mul
      (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) hd _) (by positivity)
        (abs_nonneg _)) (pow_le_pow_left₀ (by positivity) hlog' _) (by positivity) (by positivity))
  calc
    _ ≤ ∑ _n ∈ S, |W| * Y^k * Y^l := Finset.sum_le_sum point
    _ = (S.card : ℝ) * (|W| * Y^k * Y^l) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Y * (|W| * Y^k * Y^l) := mul_le_mul_of_nonneg_right (count_le hY hs) (by positivity)
    _ = _ := by rw [pow_succ, pow_add]; ring

lemma clip_profile {T N : ℝ} {ψ : ℝ → ℂ} {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, g n = ψ ((n : ℝ) / N)) :
    clip g (T*N) = positiveCompactProfileSequence ψ T N 0 := by
  unfold positiveCompactProfileSequence
  simp only [zero_add, sub_zero, ← hg]
  exact Finsupp.indicator_eq_sum_single _ _

lemma decay {ε x N : ℝ} {p j q : ℕ} (hx : 1 ≤ x) (hq : 0 < q)
    (hj : ((p+2 : ℕ) : ℝ) ≤ ε * (j : ℝ))
    (hlong : x ^ ε * (q : ℝ) ≤ N) :
    x ^ (p+2) / (2 : ℝ)^j ≤ (1 + N / (2 * (q : ℝ))) ^ j := by
  have hx0 := zero_lt_one.trans_le hx
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hs : x ^ ε / 2 ≤ N / (2 * (q : ℝ)) := by
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) (by positivity)).mpr
    nlinarith only [hlong]
  have ht : x ^ (p+2) ≤ (x ^ ε) ^ j := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_natCast x (p+2)]
    exact Real.rpow_le_rpow_of_exponent_le hx hj
  calc
    _ ≤ (x ^ ε) ^ j / (2 : ℝ)^j := div_le_div_of_nonneg_right ht (by positivity)
    _ = (x ^ ε / 2) ^ j := (div_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hs]) j

noncomputable def cost (j p : ℕ) (T H L W : ℝ) : ℝ :=
  (2 : ℝ)^(j+5) * T * L * H * 2^j * |W| * (T*H)^p

lemma ratio {T H L W x N : ℝ} {p j q : ℕ}
    (hx : 0 < x) (hN : 0 < N) (hT : 0 < T) (hH : 0 < H) (hL : 0 ≤ L)
    (hNx : N ≤ H*x)
    (hd : x ^ (p+2) / (2 : ℝ)^j ≤ (1 + N / (2 * (q : ℝ))) ^ j) :
    (2 : ℝ)^(j+5) * T * (L*N) / (1 + N / (2 * (q : ℝ)))^j *
        (|W| * (T*H*x)^p) ≤ cost j p T H L W / x := by
  calc
    _ ≤ (2 : ℝ)^(j+5) * T * (L*(H*x)) / (x ^ (p+2) / (2 : ℝ)^j) *
        (|W| * (T*H*x)^p) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNx hL) (by positivity)
    _ = _ := by
      unfold cost
      rw [pow_add x p 2, mul_pow (T*H) x]
      field_simp

lemma total {x K A : ℝ} (hx : 1 < x) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (S : Finset ℕ) (hS : ∀ q ∈ S, 1 ≤ q ∧ (q:ℝ) ≤ x) (v : ℕ → ℝ)
    (hv : ∀ q ∈ S, v q ≤ K / x) :
    ∑ q ∈ S, v q ≤ (K * (A+1)^A) * x / (Real.log x)^A := by
  have hx0 := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  calc
    _ ≤ ∑ _q ∈ S, K / x := Finset.sum_le_sum hv
    _ = (S.card : ℝ) * (K / x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ x * (K / x) := mul_le_mul_of_nonneg_right (count_le hx0.le hS) (by positivity)
    _ = K := by field_simp
    _ ≤ _ := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog A), mul_assoc K]
      exact mul_le_mul_of_nonneg_left (log_budget hx.le hA) hK

lemma per_modulus {T c H W x N M ε : ℝ} {j k l q a : ℕ}
    {b : ℕ → ℝ} {m : ℕ → ℕ} {f g : ℕ → ℂ} {ψ : ℝ → ℂ}
    (hc : 0 < c) (hcT : c ≤ T) (hH : 0 < H) (hx : 1 ≤ x)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M*N ≤ H*x)
    (hf : IsCoeff' W k l f) (hlf : LocScale' c T f M) (hlg : LocScale' c T g N)
    (hψ : ContDiff ℝ ∞ ψ) (hs : Function.support ψ ⊆ Set.Icc c T)
    (hd : ∀ (i : ℕ) (t : ℝ), ‖iteratedDeriv i ψ t‖ ≤ b i * (Real.log N) ^ m i)
    (hg : ∀ n : ℕ, g n = ψ ((n : ℝ) / N))
    (hj : ((k+l+1+2 : ℕ) : ℝ) ≤ ε * (j : ℝ))
    (hq : 0 < q) (hlong : x ^ ε * (q : ℝ) ≤ N) (ha : a.Coprime q) :
    ‖SumErr' (DConv' f g) q a‖ ≤
      cost j (k+l+1) T H (amplitude b m 0 + amplitude b m (j+2)) W / x := by
  let : NeZero q := ⟨hq.ne'⟩
  have hx0 := zero_lt_one.trans_le hx
  have hT := hc.trans_le hcT
  have hM0 := zero_lt_one.trans_le hM
  have hN0 := zero_lt_one.trans_le hN
  have hMx := (le_mul_of_one_le_right hM0.le hN).trans hMN
  have hNx := (le_mul_of_one_le_left hN0.le hM).trans hMN
  have hTM : T * M ≤ T*H*x := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hMx hT.le
  let L := amplitude b m 0 + amplitude b m (j+2)
  have hL : 0 ≤ L := add_nonneg (amp_nonneg ..) (amp_nonneg ..)
  rw [conv_eq hlf hlg, sumErr_eq_fullDiscrepancy, clip_profile hg]
  have hpoint := positiveCompactProfile_convolution_discrepancy_le j q c T (L*N) N 0
    hc hcT (by positivity) hN0 (by positivity) ψ hψ hs (profile_bound hN hd j)
    (clip f (T*M)) a ha
  exact hpoint.trans ((mul_le_mul_of_nonneg_left
    (coeff_sum hf hlf (by positivity) hTM q) (by positivity)).trans
      (ratio hx0 hN0 hT hH hL hNx (decay hx hq hj hlong)))

end BI212L

open BI212L in
theorem BI212.Long : (by
  classical
  exact
    let AsympEq (lo hi x y : ℝ) : Prop := lo * y ≤ x ∧ x ≤ hi * y
    let IsCoefficientSequence (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
      ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l
    let LocatedAtScale (c₀ c₁ : ℝ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ n ≥ (1 : ℕ), α n ≠ 0 → c₀ * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ c₁ * N
    let dconv (α β : ℕ → ℂ) : ℕ → ℂ :=
      fun n ↦ ∑ d ∈ n.divisors, α d * β (n / d)
    let sumError (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
      (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
        (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n
    let CoprimeBelow (a : ℕ) (x : ℝ) : Prop :=
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → Nat.Coprime a p
    let HasEquidistribution (x : ℝ) (D : Finset ℕ) (f : ℕ → ℂ) (a : ℕ) (A C : ℝ) : Prop :=
      ∑ d ∈ D with Squarefree d, ‖sumError f d a‖ ≤ C * x / (Real.log x) ^ A
    let moduliRange (x ω : ℝ) : Finset ℕ :=
      Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * ω)⌋₊
    let IsSmoothAtScale (c C : ℝ) (b : ℕ → ℝ) (m : ℕ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∃ ψ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
        (∀ t : ℝ, ψ t ≠ 0 → t ∈ Set.Icc c C) ∧
        (∀ (j : ℕ) (t : ℝ), ‖iteratedDeriv j ψ t‖ ≤ b j * (Real.log N) ^ m j) ∧
        ∀ n : ℕ, α n = ψ ((n : ℝ) / N)
    let moduliI (x ω N δ ε : ℝ) : Finset ℕ :=
      if N ≤ (Real.sqrt x) then
          {d ∈ moduliRange x ω | ∃ r : ℕ, r ∣ d ∧ N * x ^ (- δ - 3 * ε) < r ∧ r < N * x ^ (- 3 * ε)}
        else if N ≤ x ^ (1 / 2 + 2 * ω + ε) then
          {d ∈ moduliRange x ω |
            ∃ r : ℕ, r ∣ d ∧ N⁻¹ * x ^ (1 - δ - 3 * ε) < r ∧ r < N⁻¹ * x ^ (1 - 3 * ε)}
        else
          moduliRange x ω
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi), ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ θ > (0 : ℝ),
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → γ₁ ≤ γ₂ →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ δ > (0 : ℝ), ∀ x ≥ (3 : ℝ), ∀ α β : ℕ → ℂ, ∀ M ≥ (1 : ℝ), ∀ N ≥ (1 : ℝ), ∀ a : ℕ,
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β →
      LocatedAtScale scaleLo scaleHi α M → LocatedAtScale scaleLo scaleHi β N →
      AsympEq asympLo asympHi (M * N) x → IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow β N →
      x ^ γ₁ ≤ N → N ≤ x ^ γ₂ →
      (N ≤ (Real.sqrt x) → 3 * (Real.log N / Real.log x) - 12 * ω - 3 * δ ≥ 1 + θ) →
      ((Real.sqrt x) < N → N ≤ x ^ (1 / 2 + 2 * ω + ε) → 68 * ω + 14 * δ ≤ 1 - θ) →
      x ^ (1 / 2 + 2 * ω + ε) < N →
      CoprimeBelow a x →
      HasEquidistribution x (moduliI x ω N δ ε) (dconv α β) a A C) := by
  classical
  intro AsympEq IsCoefficientSequence LocatedAtScale dconv sumError CoprimeBelow
    HasEquidistribution moduliRange IsSmoothAtScale moduliI
    W k l c T lo H b m _S _E hc hcT hlo hloH ω hω _θ _hθ _γ₁ _γ₂ _hγ₁ _hγ₁₂
  refine ⟨1, zero_lt_one, ?_⟩
  intro ε hε A hA
  have hH := hlo.trans hloH
  have hT := hc.trans hcT
  let j := ⌈((k+l+1+2 : ℕ) : ℝ) / ε⌉₊
  have hj : ((k+l+1+2 : ℕ) : ℝ) ≤ ε * (j : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε.1).mp (Nat.le_ceil _)
  let L := amplitude b m 0 + amplitude b m (j+2)
  have hL : 0 ≤ L := add_nonneg (amp_nonneg ..) (amp_nonneg ..)
  let K := cost j (k+l+1) T H L W
  have hK : 0 ≤ K := by unfold K cost; positivity
  refine ⟨K * (A+1)^A, ?_⟩
  intro δ _hδ x hx f g M hM N hN a hf _hg hlf hlg hMN hs _hNlo _hNhi _hs _hm hlong ha
  have hx1 : 1 < x := by linarith only [hx]
  have hx0 := zero_lt_one.trans hx1
  let D := (moduliI x ω N δ ε).filter Squarefree
  have hq (q : ℕ) (h : q ∈ D) : 1 ≤ q ∧ (q : ℝ) ≤ x ^ (1/2+2*ω) := by
    have hmem : q ∈ moduliRange x ω := by
      have h' : q ∈ moduliI x ω N δ ε := (Finset.mem_filter.mp h).1
      unfold moduliI at h'
      split_ifs at h' <;> first | exact h' | exact (Finset.mem_filter.mp h').1
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hmem
    exact ⟨h1,(Nat.le_floor_iff (by positivity)).mp h2⟩
  have hS (q : ℕ) (h : q ∈ D) : 1 ≤ q ∧ (q : ℝ) ≤ x := by
    have he : 1/2+2*ω ≤ 1 := by linarith only [hω.2]
    exact ⟨(hq q h).1,(hq q h).2.trans
      ((Real.rpow_le_rpow_of_exponent_le hx1.le he).trans_eq (Real.rpow_one x))⟩
  obtain ⟨ψ,hψ,hsupp,hd,hval⟩ := hs
  change (∑ q ∈ D, ‖B212.SumErr' (B212.DConv' f g) q a‖) ≤ K * (A+1)^A * x / (Real.log x)^A
  refine total hx1 hA.le hK D hS _ ?_
  intro q h
  have hscale : x ^ ε * (q : ℝ) ≤ N := by
    apply (mul_le_mul_of_nonneg_left (hq q h).2 (Real.rpow_nonneg hx0.le ε)).trans
    rw [mul_comm, ← Real.rpow_add hx0]
    exact hlong.le
  exact per_modulus hc hcT.le hH hx1.le hM hN hMN.2
    (show B212.IsCoeff' W k l f from hf) (show B212.LocScale' c T f M from hlf)
    (show B212.LocScale' c T g N from hlg) hψ (fun t ht => hsupp t ht) hd hval hj
    (hq q h).1 hscale (coprime_of_coprimeBelow (hS q h).1 (hS q h).2 ha)
