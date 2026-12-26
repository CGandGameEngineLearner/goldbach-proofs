import Conjectures.TwinPrimes.Bgp212StadlmannTypeI.Smooth
import Conjectures.TwinPrimes.Bgp212StadlmannTypeI.Terminal
import Conjectures.TwinPrimes.Bgp212StadlmannTypeI.Secondary

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from PrimeGaps186, revision 61340d0b74163003b32756bb16e91d9209a5e330.
https://github.com/openai/PrimeGaps186
The fixed windows use the divisor normalization and finite support conversions
from the BGP212 Type II proof. The Taylor estimate uses the shortened frequency
range. The remaining divisor choices use the full range.
-/

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186
open scoped ContDiff
open Classical in
def stad_secondary_goal (sieveOmega δ ε C₁ cM TM cN TN : ℝ)
    (CM EM CN EN CD : ℕ → ℝ) (K₂ x : ℝ) (r₁ q₀ u₁ v₁ v₂ q₂ aN b₁N b₂N : ℕ) (ℓ : ℤ) : Prop :=
      ∀ (M N R₀ Q U V H Hstar Δ d₀ γ : ℝ),
      0 < M → 0 < N → 0 < R₀ → 0 < Q → 0 < U → 0 < V → 1 ≤ Δ →
      x / C₁ ≤ M * N → M * N ≤ C₁ * x → N = x ^ γ →
      max (1 / 4 + 12 * sieveOmega + 4 * δ + 100 * ε)
        (32 * sieveOmega + 10 * δ + 400 * ε) ≤ γ →
      γ ≤ 1 / 2 - 4 * sieveOmega - 2 * δ - 50 * ε →
      N ≤ C₁ * x ^ (δ + 4 * ε) * R₀ →
      R₀ ≤ C₁ * x ^ (-2 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C₁ * R₀ * Q →
      R₀ * Q ≤ C₁ * x ^ (1 / 2 + 2 * sieveOmega + ε) →
      H = x ^ ε * R₀ * Q ^ 2 / M → (q₀ : ℝ) ≤ H →
      x ^ (-δ - 5 * ε) * Q / ((q₀ : ℝ) * H) ≤ C₁ * U →
      U ≤ C₁ * x ^ (-5 * ε) * Q / H →
      x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C₁ * V →
      V ≤ C₁ * x ^ (δ + 5 * ε) * H →
      Q / (q₀ : ℝ) ≤ C₁ * U * V → U * V ≤ C₁ * Q / (q₀ : ℝ) →
      R₀ / C₁ ≤ (r₁ : ℝ) * Δ → (r₁ : ℝ) * Δ ≤ C₁ * R₀ →
      U / C₁ ≤ (u₁ : ℝ) → (u₁ : ℝ) ≤ C₁ * U →
      V / C₁ ≤ (v₁ : ℝ) → (v₁ : ℝ) ≤ C₁ * V →
      V / C₁ ≤ (v₂ : ℝ) → (v₂ : ℝ) ≤ C₁ * V →
      Q / (C₁ * (q₀ : ℝ)) ≤ (q₂ : ℝ) → (q₂ : ℝ) ≤ C₁ * Q / (q₀ : ℝ) →
      (q₀ : ℝ) ≤ C₁ * Q →
      (∀ p ∈ q₀.primeFactors,
        Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (p : ℝ)) →
      N ≤ C₁ * x ^ (δ + 50 * ε) * H ^ 2 * Δ →
      Δ ≤ C₁ * N / (x ^ (50 * ε) * H ^ 2) → Δ / C₁ ≤ d₀ → d₀ ≤ C₁ * Δ →
      ℓ ≠ 0 → |(ℓ : ℝ)| ≤ C₁ * N / R₀ →
      Hstar ≠ 0 → 1 ≤ C₁ * |Hstar| → |Hstar| ≤ C₁ * (H / (q₀:ℝ)) →
      1 ≤ N → N ≤ x → R₀ ≤ x ^ (2 : ℕ) → Q ≤ x ^ (4 : ℕ) →
      H ≤ x ^ (12 : ℕ) → U ≤ x ^ (5 : ℕ) → C₁ * V ≤ x ^ (15 : ℕ) →
      ∀ (ψM ψN ψD : ℝ → ℝ),
      ContDiff ℝ ∞ ψM → ContDiff ℝ ∞ ψN → ContDiff ℝ ∞ ψD →
      Function.support ψM ⊆ Set.Icc cM TM →
      Function.support ψN ⊆ Set.Icc cN TN →
      Function.support ψD ⊆ Set.Icc (1 / 2) (5 / 2) →
      (∀ t : ℝ, 0 ≤ ψM t ∧ 0 ≤ ψN t) →
      (∀ t : ℝ, 0 ≤ ψD t ∧ ψD t ≤ 1) →
      (∀ (j : ℕ) (t : ℝ),
        |iteratedDeriv j ψM t| ≤ CM j * (Real.log x) ^ EM j ∧
        |iteratedDeriv j ψN t| ≤ CN j * (Real.log x) ^ EN j) →
      (∀ (j : ℕ) (t : ℝ),
        |iteratedDeriv j ψD t| ≤ CD j * (Real.log x) ^ (0 : ℝ)) →
      let Hbound : ℕ := ⌊2 * |Hstar|⌋₊
      let J : Finset ℤ :=
        (Finset.Icc (-(Hbound : ℤ)) (Hbound : ℤ)).filter
          (fun h => 1 ≤ (h : ℝ) / Hstar ∧ (h : ℝ) / Hstar < 2)
      (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * C₁ * H) →
      sourceSigmaTwo J ψM (fun z => ψN (z / N)) ψD M (x ^ (-5 * ε) * Δ) d₀
        r₁ q₀ u₁ v₁ v₂ q₂ aN b₁N b₂N ℓ ≤
          K₂ * (q₀ : ℝ) * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * Δ * N *
            (Nat.gcd v₁ v₂ : ℝ) * x ^ (-10 * ε) 
theorem stad_sourceSigmaOne_uniform_secondary_bound
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ ε C₁ cM TM cN TN : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hworking : 72 * sieveOmega + 24 * δ < 1) (hsmall : ε < δ / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hεsmall : ε < 1 / 1000) (hC₁ : 1 ≤ C₁)
    (hcM : 0 < cM) (hMT : cM ≤ TM) (hcN : 0 < cN) (hNT : cN ≤ TN)
    (CM EM CN EN CD : ℕ → ℝ)
    (henvelopes : ∀ j : ℕ, 0 ≤ CM j ∧ 0 ≤ CN j ∧ 0 ≤ CD j) :
    ∃ K₂ Xtwo : ℝ, 0 < K₂ ∧ Real.exp 1 ≤ Xtwo ∧
      ∀ (x : ℝ), Xtwo ≤ x →
      ∀ (r₁ q₀ u₁ v₁ v₂ q₂ aN b₁N b₂N : ℕ) (ℓ : ℤ),
      0 < r₁ → 0 < q₀ → 0 < u₁ → 0 < v₁ → 0 < v₂ → 0 < q₂ →
      Squarefree (r₁ * q₀ * u₁ * Nat.lcm v₁ v₂ * q₂) →
      Nat.Coprime (r₁ * q₀ * u₁ * v₁ * v₂ * q₂) (aN * b₁N * b₂N) →
      stad_secondary_goal sieveOmega δ ε C₁ cM TM cN TN CM EM CN EN CD K₂ x r₁ q₀ u₁ v₁ v₂ q₂ aN b₁N b₂N ℓ := by
  try norm_num at hsmall
  classical
  have hFiniteEnvelope (J₀ : ℕ) (A E : ℕ → ℕ → ℝ)
      (hA : ∀ j k : ℕ, 0 ≤ A j k) :
      ∃ Abar Ebar : ℕ → ℝ, (∀ k, 0 ≤ Abar k) ∧
        ∀ j ≤ J₀, ∀ (k : ℕ) (L : ℝ), 1 ≤ L →
          A j k * L ^ E j k ≤ Abar k * L ^ Ebar k := by
    clear * - hA
    let S : Finset ℕ := Finset.range (J₀ + 1)
    have hS : S.Nonempty := by simp [S]
    let Abar : ℕ → ℝ := fun k => ∑ j ∈ S, A j k
    let Ebar : ℕ → ℝ := fun k => S.sup' hS (fun j => max 0 (E j k))
    have hAbar : ∀ k, 0 ≤ Abar k := fun k => Finset.sum_nonneg fun j _ => hA j k
    refine ⟨Abar, Ebar, hAbar, ?_⟩
    intro j hj k L hL
    have hjS : j ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hAj : A j k ≤ Abar k := Finset.single_le_sum (fun i _ => hA i k) hjS
    have hEj : E j k ≤ Ebar k :=
      (le_max_right (0 : ℝ) (E j k)).trans
        (Finset.le_sup' (fun j => max 0 (E j k)) hjS)
    exact mul_le_mul hAj (Real.rpow_le_rpow_of_exponent_le hL hEj)
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (hAbar k)
  have hThreeFinish (x ε C K₃ K₅ R s₂ qg N κ A S : ℝ)
      (hx : 1 ≤ x) (hε : 0 < ε)
      (hK₃ : 0 ≤ K₃) (hR : 0 < R) (hs₂ : 0 < s₂)
      (hκ : 0 < κ) (hκupper : κ ≤ C * qg)
      (hA : A ≤ K₅ * s₂ * qg ^ 2 * N ^ 2 / (κ ^ 2 * x ^ (27 * ε) * R))
      (hS : S ≤ K₃ * R / s₂ * A + K₃ * x ^ (-47 * ε) * N ^ 2) :
      S ≤ K₃ * (K₅ + C ^ 2) * qg ^ 2 * N ^ 2 / (κ ^ 2 * x ^ (27 * ε)) := by
    clear * - hx hε hK₃ hR hs₂ hκ hκupper hA hS
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hpow (a : ℝ) : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
    have hκsq : κ ^ 2 ≤ C ^ 2 * qg ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hκ.le hκupper 2
    have hfactor : 1 ≤ C ^ 2 * qg ^ 2 / κ ^ 2 :=
      (one_le_div (sq_pos_of_pos hκ)).mpr hκsq
    have herr : x ^ (-47 * ε) * N ^ 2 ≤
        C ^ 2 * qg ^ 2 * N ^ 2 / (κ ^ 2 * x ^ (27 * ε)) := by
      calc
        _ ≤ x ^ (-27 * ε) * N ^ 2 := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (sq_nonneg N)
        _ ≤ (C ^ 2 * qg ^ 2 / κ ^ 2) * (x ^ (-27 * ε) * N ^ 2) :=
          le_mul_of_one_le_left (by positivity) hfactor
        _ = _ := by
          rw [show -27 * ε = -(27 * ε) by ring, Real.rpow_neg hx0.le]
          ring
    have hmain : K₃ * R / s₂ * A ≤
        K₃ * K₅ * qg ^ 2 * N ^ 2 / (κ ^ 2 * x ^ (27 * ε)) := by
      calc
        _ ≤ K₃ * R / s₂ *
            (K₅ * s₂ * qg ^ 2 * N ^ 2 / (κ ^ 2 * x ^ (27 * ε) * R)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        _ = _ := by
          field_simp [hs₂.ne', hR.ne', hκ.ne', (hpow (27 * ε)).ne']
    calc
      S ≤ K₃ * R / s₂ * A + K₃ * x ^ (-47 * ε) * N ^ 2 := hS
      _ ≤ K₃ * K₅ * qg ^ 2 * N ^ 2 / (κ ^ 2 * x ^ (27 * ε)) +
          K₃ * (C ^ 2 * qg ^ 2 * N ^ 2 / (κ ^ 2 * x ^ (27 * ε))) :=
        (add_le_add) hmain (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left herr hK₃)
      _ = _ := by ring
  have hTwoFinish (x ε K A qg κ Δ N g S Z : ℝ)
      (hx : 1 ≤ x) (hεsmall : ε < 1 / 1000)
      (hK : 0 ≤ K) (hA : 0 ≤ A) (hqg : 1 ≤ qg) (hκ : 0 < κ)
      (hΔ : 1 ≤ Δ) (hN : 1 ≤ N) (hg : 1 ≤ g)
      (hS : S ≤ A * qg ^ 2 * N ^ 2 / (κ ^ 2 * x ^ (27 * ε)))
      (hZ : Z ≤ K * x ^ (7 * ε / 2) * g * κ * Δ * Real.sqrt S + K * x ^ (-100 : ℝ)) :
      Z ≤ K * (Real.sqrt A + 1) * qg * Δ * N * g * x ^ (-10 * ε) := by
    clear * - hx hεsmall hK hA hqg hκ hΔ hN hg hS hZ
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hpow (a : ℝ) : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
    let W : ℝ := Real.sqrt A * qg * N / κ * x ^ (-27 * ε / 2)
    have hW : 0 ≤ W := by dsimp only [W]; positivity
    have hWsq : W ^ 2 = A * qg ^ 2 * N ^ 2 / (κ ^ 2 * x ^ (27 * ε)) := by
      dsimp only [W]
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hA,
        ← Real.rpow_mul_natCast hx0.le]
      simp only [Nat.cast_ofNat]
      rw [show (-27 * ε / 2) * (2 : ℝ) = -(27 * ε) by ring,
        Real.rpow_neg hx0.le]
      ring
    have hsqrt : Real.sqrt S ≤ W := Real.sqrt_le_iff.mpr ⟨hW, hS.trans_eq hWsq.symm⟩
    have hp : x ^ (7 * ε / 2) * x ^ (-27 * ε / 2) = x ^ (-10 * ε) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have hmain : K * x ^ (7 * ε / 2) * g * κ * Δ * W =
        K * Real.sqrt A * qg * Δ * N * g * x ^ (-10 * ε) := by
      dsimp only [W]
      rw [← hp]
      field_simp [hκ.ne']
    have hscale : 1 ≤ qg * Δ * N * g :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hqg hΔ) hN) hg
    have herr : x ^ (-100 : ℝ) ≤ qg * Δ * N * g * x ^ (-10 * ε) := by
      exact (Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans
        (le_mul_of_one_le_left (hpow _).le hscale)
    calc
      Z ≤ K * x ^ (7 * ε / 2) * g * κ * Δ * Real.sqrt S + K * x ^ (-100 : ℝ) := hZ
      _ ≤ K * x ^ (7 * ε / 2) * g * κ * Δ * W +
          K * (qg * Δ * N * g * x ^ (-10 * ε)) :=
        (add_le_add) (mul_le_mul_of_nonneg_left hsqrt (by positivity))
          (mul_le_mul_of_nonneg_left herr hK)
      _ = _ := by rw [hmain]; ring
  have hNormalizedFrequencyBand (C H V : ℝ) (hC : 1 ≤ C) (hH : 0 < H) (_ : 0 < V)
      (v₁ v₂ : ℕ) (hv₁ : 0 < v₁) (_ : 0 < v₂)
      (hv₁bound : (v₁ : ℝ) ≤ C * V) (hv₂bound : (v₂ : ℝ) ≤ C * V)
      (J : Finset ℤ) (hJ : ∀ h ∈ J, |(h : ℝ)| ≤ 2 * C * H) :
      let g := Nat.gcd v₁ v₂
      let φ : ℤ × ℤ → ℤ := fun h =>
        h.1 * ((v₂ / g : ℕ) : ℤ) - h.2 * ((v₁ / g : ℕ) : ℤ)
      let L := ((J ×ˢ J).image φ).erase 0
      (∀ y ∈ L, y ≠ 0 ∧ |(y : ℝ)| ≤ 4 * C ^ 2 * H * V / (g : ℝ)) ∧
      (∀ y ∈ L, ∀ Y : ℝ, 1 ≤ (y : ℝ) / Y → (y : ℝ) / Y < 2 →
        ∀ w₁ : ℕ, 0 < w₁ → ∀ x δ ε : ℝ, 1 ≤ x →
          V ≤ C * x ^ (δ + 5 * ε) * H →
          Y ≠ 0 ∧ |Y / (w₁ : ℝ)| ≤
            4 * C ^ 3 * x ^ (δ + 5 * ε) * H ^ 2 / ((w₁ : ℝ) * (g : ℝ))) := by
    clear * - hC hH hv₁ hv₁bound hv₂bound hJ
    classical
    intro g φ L
    have hCpos : 0 < C := zero_lt_one.trans_le hC
    have hg : 0 < (g : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left v₂ hv₁
    have hc₁ : ((v₁ / g : ℕ) : ℝ) ≤ C * V / (g : ℝ) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_right hv₁bound hg.le)
    have hc₂ : ((v₂ / g : ℕ) : ℝ) ≤ C * V / (g : ℝ) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_right hv₂bound hg.le)
    have hpoint (y : ℤ) (hy : y ∈ L) :
        y ≠ 0 ∧ |(y : ℝ)| ≤ 4 * C ^ 2 * H * V / (g : ℝ) := by
      obtain ⟨hyzero, hyimage⟩ := Finset.mem_erase.mp hy
      obtain ⟨h, hh, hφ⟩ := Finset.mem_image.mp hyimage
      obtain ⟨hh₁, hh₂⟩ := Finset.mem_product.mp hh
      refine ⟨hyzero, ?_⟩
      rw [← hφ]
      change |((h.1 * ((v₂ / g : ℕ) : ℤ) -
        h.2 * ((v₁ / g : ℕ) : ℤ) : ℤ) : ℝ)| ≤ _
      rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      calc
        |(h.1 : ℝ) * ((v₂ / g : ℕ) : ℝ) -
            (h.2 : ℝ) * ((v₁ / g : ℕ) : ℝ)| ≤
            |(h.1 : ℝ) * ((v₂ / g : ℕ) : ℝ)| +
              |(h.2 : ℝ) * ((v₁ / g : ℕ) : ℝ)| := abs_sub _ _
        _ = |(h.1 : ℝ)| * ((v₂ / g : ℕ) : ℝ) +
            |(h.2 : ℝ)| * ((v₁ / g : ℕ) : ℝ) := by
          rw [abs_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (v₂ / g) : (0 : ℝ) ≤ ((v₂ / g : ℕ) : ℝ)),
            abs_of_nonneg (Nat.cast_nonneg (v₁ / g) : (0 : ℝ) ≤ ((v₁ / g : ℕ) : ℝ))]
        _ ≤ (2 * C * H) * (C * V / (g : ℝ)) +
            (2 * C * H) * (C * V / (g : ℝ)) :=
          (add_le_add)
            (mul_le_mul (hJ h.1 hh₁) hc₂ (Nat.cast_nonneg _) (by positivity))
            (mul_le_mul (hJ h.2 hh₂) hc₁ (Nat.cast_nonneg _) (by positivity))
        _ = 4 * C ^ 2 * H * V / (g : ℝ) := by ring
    refine ⟨hpoint, ?_⟩
    intro y hy Y hlower _ w₁ hw₁ x δ ε _ hVupper
    have hY : Y ≠ 0 := by
      intro hzero
      simp only [hzero, div_zero] at hlower
      norm_num at hlower
    have hw : 0 < (w₁ : ℝ) := by exact_mod_cast hw₁
    have habsY : |Y| ≤ |(y : ℝ)| := by
      have hratio : 1 ≤ |(y : ℝ) / Y| := hlower.trans (le_abs_self _)
      rw [abs_div] at hratio
      exact (one_le_div (abs_pos.mpr hY)).1 hratio
    refine ⟨hY, ?_⟩
    calc
      |Y / (w₁ : ℝ)| = |Y| / (w₁ : ℝ) := by rw [abs_div, abs_of_pos hw]
      _ ≤ |(y : ℝ)| / (w₁ : ℝ) := div_le_div_of_nonneg_right habsY hw.le
      _ ≤ (4 * C ^ 2 * H * V / (g : ℝ)) / (w₁ : ℝ) :=
        div_le_div_of_nonneg_right (hpoint y hy).2 hw.le
      _ ≤ (4 * C ^ 2 * H * (C * x ^ (δ + 5 * ε) * H) / (g : ℝ)) /
          (w₁ : ℝ) :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hVupper (by positivity)) hg.le) hw.le
      _ = 4 * C ^ 3 * x ^ (δ + 5 * ε) * H ^ 2 /
          ((w₁ : ℝ) * (g : ℝ)) := by
        field_simp [ne_of_gt hw, ne_of_gt hg]
  have hC₁pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  obtain ⟨J₀, CDpoly, EDpoly, hCDpoly, Kss, Xss, hKss, hXss, hSecondary⟩ :=
    stad_sourceSigmaTwo_uniform_secondary_reduction sieveOmega δ ε C₁ 100 cM TM cN TN (1 / 2) (5 / 2)
      hω hδ hε hworking (by exact hsmall) hC₁ (by norm_num) hcM hMT hcN hNT
      (by norm_num) (by norm_num) CM EM CN EN CD (fun _ => 0)
      (fun j => ⟨(henvelopes j).1, (henvelopes j).2.1, (henvelopes j).2.2⟩)
  obtain ⟨Cφ, Eφ, hCφ, hφEnvelope⟩ := hFiniteEnvelope J₀ CDpoly EDpoly hCDpoly
  obtain ⟨Kfour, Xfour, hKfour, hXfour, hFourAt⟩ :=
    stad_sourceSigmaOne_sigmaFour_bound hDeligne sieveOmega δ ε C₁ cN TN (1 / 2) (5 / 2)
      hω hδ hε hC₁ hcN hNT (by norm_num) (by norm_num)
      Cφ Eφ CN EN hCφ (fun j => (henvelopes j).2.1)
  obtain ⟨Kthree, Xthree, hKthree, hXthree, hThreeAt⟩ :=
    sourceSigmaThree_uniform_large_gcd_truncation δ ε (2 * C₁) 100
      cN TN (1 / 2) (5 / 2) (CN 0) (EN 0) (CD 0) 0 J₀
      hδ hε (by linarith) (by norm_num) hcN hNT (by norm_num) (by norm_num)
      (henvelopes 0).2.1 (henvelopes 0).2.2
  let K₃ : ℝ := Kthree * (Kfour + C₁ ^ 2)
  let K₂ : ℝ := Kss * (Real.sqrt K₃ + 1)
  have hK₃ : 0 < K₃ := by dsimp only [K₃]; positivity
  have hK₂ : 0 < K₂ := by dsimp only [K₂]; positivity
  let thresholds : Finset ℝ := {Real.exp 1, 3, C₁, Xss, Xfour, Xthree}
  have hthresholds : thresholds.Nonempty := ⟨Real.exp 1, by simp [thresholds]⟩
  let Xtwo : ℝ := thresholds.sup' hthresholds id
  have hthreshold (z : ℝ) (hz : z ∈ thresholds) : z ≤ Xtwo := Finset.le_sup' id hz
  refine ⟨K₂, Xtwo, hK₂, hthreshold _ (by simp [thresholds]), ?_⟩
  intro x hx r₁ q₀ u₁ v₁ v₂ q₂ aN b₁N b₂N ℓ
    hr₁ hq₀ hu₁ hv₁ hv₂ hq₂ hsq hcop
  unfold stad_secondary_goal
  intro M N R₀ Q U V H Hstar Δ d₀ γ
    hM hN hR₀ hQ hU hV hΔone hMNlo₁ hMNhi₁ hNγ hγlo hγhi
    hNR₁ hRhi₁ hRQlo₁ hRQhi₁ hHdef hqH hUlo₁ hUhi₁ hVlo₁ hVhi₁ hUVlo₁ hUVhi₁
    hrlo hrhi hulo huhi hv₁lo hv₁hi hv₂lo hv₂hi hq₂lo hq₂hi hq₀Q₁ hrough
    hΔlo hΔhi hd₀lo hd₀hi hℓne hℓbound₁ hHstarne hHstarlo₁ hHstarhi₁
    hNone hNx hRx hQx hHx hUx hCVx ψM ψN ψD hψM hψN hψD hsM hsN hsD
    hvalues hDvalues hderivatives hDderiv Hbound J hJdata
  have hxt (z : ℝ) (hz : z ∈ thresholds) : z ≤ x := (hthreshold z hz).trans hx
  have hxe : Real.exp 1 ≤ x := hxt _ (by simp [thresholds])
  have hx3 : 3 ≤ x := hxt _ (by simp [thresholds])
  have hxC : C₁ ≤ x := hxt _ (by simp [thresholds])
  have hxss : Xss ≤ x := hxt _ (by simp [thresholds])
  have hxfour : Xfour ≤ x := hxt _ (by simp [thresholds])
  have hxthree : Xthree ≤ x := hxt _ (by simp [thresholds])
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hpow (z : ℝ) : 0 < x ^ z := Real.rpow_pos_of_pos hx0 z
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hq₀one : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀real : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hH : 1 ≤ H := hq₀one.trans hqH
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  let g₀ : ℕ := Int.gcd (q₀ : ℤ) ℓ
  have hg₀nat : 0 < g₀ := Int.gcd_pos_of_ne_zero_left ℓ (by exact_mod_cast hq₀.ne')
  have hg₀one : (1 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀nat
  let : NeZero q₀ := ⟨hq₀.ne'⟩
  clear * - hδ hε hThreeFinish hTwoFinish hNormalizedFrequencyBand hC₁ hC₁pos hεsmall hψD
    hsD hDvalues hKss hSecondary hφEnvelope hFourAt hKthree hKfour hThreeAt hK₃
    hq₀ hM hN hR₀ hQ hU hV hNγ hγlo hγhi
    hHdef hH hqH hrough hℓne hHstarne hψM hψN hsM hsN hvalues
    hderivatives hxC hxss hxfour hxthree hx1 hx0 hpow hlogx hq₀one
    hq₀real hHpos hg₀one hMNlo₁ hMNhi₁ hNR₁ hRhi₁ hRQlo₁ hRQhi₁ hUlo₁
    hUhi₁ hVlo₁ hVhi₁ hUVlo₁ hUVhi₁ hq₀Q₁ hℓbound₁ hHstarlo₁ hHstarhi₁ hNone
    hNx hJdata hDderiv hRx hQx hHx hUx hCVx hr₁
    hu₁ hv₁ hv₂ hq₂ hsq hcop hΔone hrlo hrhi hulo
    huhi hv₁lo hv₁hi hv₂lo hv₂hi hq₂lo hq₂hi hΔlo hΔhi hd₀lo
    hd₀hi
  let m : ℕ := r₁ * q₀ * u₁ * Nat.lcm v₁ v₂ * q₂
  let g : ℕ := Nat.gcd v₁ v₂
  let Δ₁ : ℝ := x ^ (-5 * ε) * Δ
  let κ : ℝ := max 1 (x ^ (5 * ε) * (H / (q₀:ℝ)) / V)
  let E : ZMod q₀ → Finset (ZMod q₀) := fun r =>
    if IsUnit r then Finset.univ.filter (fun n =>
      IsUnit (n * (n + (ℓ : ZMod q₀) * r * (r₁ : ZMod q₀))) ∧
      (b₁N : ZMod q₀) * n⁻¹ =
        (b₂N : ZMod q₀) * (n + (ℓ : ZMod q₀) * r * (r₁ : ZMod q₀))⁻¹)
    else ∅
  obtain ⟨A, B, -, -, -, -, -, -, hAcoprime, hEcard, -, -, hSecondaryAt⟩ :=
    hSecondary x hxss r₁ q₀ u₁ v₁ v₂ q₂ aN b₁N b₂N
      ⟨hr₁, hq₀, hu₁, hv₁, hv₂, hq₂⟩ hsq hcop ℓ
  have hrealH : (q₀:ℝ) * (H / (q₀:ℝ)) = H := mul_div_cancel₀ H hq₀real.ne'
  have hsmallH : H / (q₀:ℝ) ≤ H := div_le_self hHpos.le hq₀one
  unfold stad_inputs at hSecondaryAt
  have hs := hSecondaryAt M N R₀ Q U V (H/(q₀:ℝ)) Hstar Δ d₀ γ
      hM hN hR₀ hQ hU hV (zero_lt_one.trans_le hΔone)
      hMNlo₁ hMNhi₁ hNγ hγlo hγhi hNR₁ hRhi₁ hRQlo₁ hRQhi₁
      (by rw [hHdef]; ring) ((one_le_div hq₀real).mpr hqH)
      (by simpa only [show (q₀:ℝ)^2 * (H / (q₀:ℝ)) = (q₀:ℝ) * H by field_simp] using hUlo₁)
      (by simpa only [hrealH] using hUhi₁)
      (by exact le_trans (by gcongr) hVlo₁)
      (by simpa only [hrealH] using hVhi₁)
      hUVlo₁ hUVhi₁ hrlo hrhi hulo huhi
      hv₁lo hv₁hi hv₂lo hv₂hi hq₂lo hq₂hi hq₀Q₁ hrough (by simpa only [hrealH] using hΔlo)
      (hΔhi.trans (by gcongr)) hd₀lo hd₀hi
      hℓne hℓbound₁ hHstarne hHstarlo₁ hHstarhi₁

      ψM ψN ψD hψM hψN hψD hsM hsN hsD
      (fun t => ⟨(hvalues t).1, (hvalues t).2, (hDvalues t).1⟩)
      (fun j t => ⟨(hderivatives j t).1, (hderivatives j t).2, hDderiv j t⟩)
  unfold stad_subgoal at hs
  obtain ⟨hpoly,hFinal⟩ := hs
  clear hSecondary hSecondaryAt
  obtain ⟨hgNat, _, _, hΔ₁pos, hmlower0, hmupper0⟩ :=
    sourceSigmaOne_modulus_resources x δ ε C₁ R₀ Q U V H Δ hx1 hC₁ hδ.le hε.le
      hR₀ hQ hU hV hHpos (zero_lt_one.trans_le hΔone)
      r₁ q₀ u₁ v₁ v₂ q₂ hr₁ hq₀ hu₁ hv₁ hv₂ hq₂
      hrlo hrhi hulo huhi hv₁lo hv₁hi hv₂lo hv₂hi hq₂lo hq₂hi
      hUVlo₁ hUVhi₁ hVlo₁ hVhi₁
  have hgReal : 0 < (g : ℝ) := by exact_mod_cast hgNat
  have hgOne : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgNat
  have hmNat : 0 < m := Nat.pos_of_ne_zero hsq.ne_zero
  have hκone : 1 ≤ κ := le_max_left _ _
  have hκpos : 0 < κ := zero_lt_one.trans_le hκone
  have hκupper : κ ≤ C₁ := by
    refine max_le hC₁ ((div_le_iff₀ hV).mpr ?_)
    rw [← mul_div_assoc]
    exact hVlo₁
  have hκscaled : max 1 (x^(5*ε)*H/V) ≤ (q₀:ℝ) * κ := by
    refine max_le (one_le_mul_of_one_le_of_one_le hq₀one hκone) ?_
    calc
      _ = (q₀:ℝ) * (x^(5*ε) * (H/(q₀:ℝ)) / V) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hq₀real.le
  have hmlower : (1 / C₁^6) * (R₀*Q^2*H) / ((g:ℝ)*κ*Δ₁) ≤ (q₀:ℝ)^2 * (m:ℝ) := by
    apply (div_le_iff₀ (mul_pos (mul_pos hgReal hκpos) hΔ₁pos)).mpr
    have hl := (div_le_iff₀ (by positivity)).mp hmlower0
    apply hl.trans
    calc
      _ ≤ (m:ℝ) * ((q₀:ℝ) * (g:ℝ) * ((q₀:ℝ)*κ) * Δ₁) := by gcongr
      _ = _ := by ring
  have hmupper : (m:ℝ) ≤ C₁^7 * x^δ * R₀ * Q^2 * H / ((g:ℝ)*Δ₁) := by
    apply hmupper0.trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hgReal.le hq₀one) hΔ₁pos.le
  let : NeZero m := ⟨hsq.ne_zero⟩
  have hΔpos : 0 < Δ := zero_lt_one.trans_le hΔone
  have hΔscale : x ^ (5 * ε) * Δ₁ = Δ := by
    clear * - hx0
    dsimp only [Δ₁]
    rw [← mul_assoc, ← Real.rpow_add hx0,
      show 5 * ε + -5 * ε = 0 by ring, Real.rpow_zero, one_mul]
  have hΔshort : Δ₁ ≤ Δ := by
    clear * - hΔpos hx1 hε
    dsimp only [Δ₁]
    exact mul_le_of_le_one_left hΔpos.le
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith))
  have hpow100 (n : ℕ) (hn : n ≤ 100) : x ^ n ≤ x ^ (100 : ℝ) := by
    clear * - hx1 hn
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hn)
  have hN100 : N ≤ x ^ (100 : ℝ) := hNx.trans (by simpa using hpow100 1 (by decide))
  have hH100 : H ≤ x ^ (100 : ℝ) := hHx.trans (hpow100 12 (by decide))
  have hCQx : C₁ * Q ≤ x ^ (5 : ℕ) := by
    clear * - hxC hQx hQ hx0
    calc
      C₁ * Q ≤ x * x ^ (4 : ℕ) := mul_le_mul hxC hQx hQ.le hx0.le
      _ = _ := by ring
  have hr₁x : (r₁ : ℝ) ≤ x ^ (3 : ℕ) := by
    clear * - hΔone hrhi hxC hRx hR₀ hx0
    calc
      (r₁ : ℝ) ≤ (r₁ : ℝ) * Δ := le_mul_of_one_le_right (Nat.cast_nonneg _) hΔone
      _ ≤ C₁ * R₀ := hrhi
      _ ≤ x * x ^ (2 : ℕ) := mul_le_mul hxC hRx hR₀.le hx0.le
      _ = _ := by ring
  have hq₀x : (q₀ : ℝ) ≤ x ^ (5 : ℕ) := hq₀Q₁.trans hCQx
  have hu₁x : (u₁ : ℝ) ≤ x ^ (6 : ℕ) := by
    clear * - huhi hxC hUx hU hx0
    calc
      (u₁ : ℝ) ≤ C₁ * U := huhi
      _ ≤ x * x ^ (5 : ℕ) := mul_le_mul hxC hUx hU.le hx0.le
      _ = _ := by ring
  have hv₁x : (v₁ : ℝ) ≤ x ^ (15 : ℕ) := hv₁hi.trans hCVx
  have hv₂x : (v₂ : ℝ) ≤ x ^ (15 : ℕ) := hv₂hi.trans hCVx
  have hq₂x : (q₂ : ℝ) ≤ x ^ (5 : ℕ) :=
    hq₂hi.trans ((div_le_self (mul_pos hC₁pos hQ).le hq₀one).trans hCQx)
  have hm100 : (m : ℝ) ≤ x ^ (100 : ℝ) := by
    clear * - hv₁ hv₂ hpow100 hr₁x hq₀x hu₁x hv₁x hv₂x hq₂x hx0
    have hlcm : (Nat.lcm v₁ v₂ : ℝ) ≤ (v₁ : ℝ) * (v₂ : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (mul_pos hv₁ hv₂) (Nat.lcm_dvd_mul v₁ v₂)
    calc
      (m : ℝ) ≤ (r₁ : ℝ) * (q₀ : ℝ) * (u₁ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) * (q₂ : ℝ) := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlcm
            (by positivity : 0 ≤ (r₁ : ℝ) * (q₀ : ℝ) * (u₁ : ℝ)))
          (Nat.cast_nonneg q₂)
        simpa only [m, Nat.cast_mul, mul_assoc] using hh
      _ ≤ x ^ (3 : ℕ) * x ^ (5 : ℕ) * x ^ (6 : ℕ) *
          x ^ (15 : ℕ) * x ^ (15 : ℕ) * x ^ (5 : ℕ) := by
        exact mul_le_mul
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul
                (mul_le_mul hr₁x hq₀x (Nat.cast_nonneg _) (pow_nonneg hx0.le _))
                hu₁x (Nat.cast_nonneg _) (by positivity))
              hv₁x (Nat.cast_nonneg _) (by positivity))
            hv₂x (Nat.cast_nonneg _) (by positivity))
          hq₂x (Nat.cast_nonneg _) (by positivity)
      _ = x ^ (49 : ℕ) := by simp only [← pow_add]
      _ ≤ _ := hpow100 49 (by decide)
  let φ : ℤ × ℤ → ℤ := fun h =>
    h.1 * ((v₂ / g : ℕ) : ℤ) - h.2 * ((v₁ / g : ℕ) : ℤ)
  let L : Finset ℤ := ((J ×ˢ J).image φ).erase 0
  let Dmax : ℕ := ⌊d₀ + (5 / 2 : ℝ) * Δ₁⌋₊
  let W : Finset ℕ := (Finset.Icc 1 Dmax).filter (fun w => Squarefree w ∧ Nat.Coprime w m)
  let supported : ℤ → ℕ := fun y => ∏ p ∈ m.primeFactors, p ^ y.natAbs.factorization p
  let W₂ : Finset ℕ := L.image supported
  let Ys : Finset ℤ := L.image (fun y =>
    Int.sign y * ((2 ^ Nat.log 2 y.natAbs : ℕ) : ℤ))
  let WW : Finset (ℕ × ℕ) := W.biUnion (fun w₁ =>
    (w₁.divisors.filter (fun w₀ => w₀ * w₁ ≤ Dmax)).image (fun w₀ => (w₀, w₁)))
  let P₃ : Finset ((ℕ × ℕ) × ℕ × ℤ × ℕ) := WW ×ˢ W₂ ×ˢ Ys ×ˢ Finset.range (J₀ + 1)
  let S₃ : (ℕ × ℕ) × ℕ × ℤ × ℕ → ℝ := fun p =>
    sourceSigmaThree m r₁ q₀ u₁ v₁ v₂ q₂ p.1.1 p.1.2 p.2.1
      (A.val : ℤ) (B.val : ℤ) ℓ E L ψN ψD N Δ₁ d₀ (p.2.2.1 : ℝ) p.2.2.2
  let qg : ℝ := (q₀ : ℝ) * (g₀ : ℝ)
  let B₃ : ℝ := K₃ * qg ^ 2 * N ^ 2 / (κ ^ 2 * x ^ (27 * ε))
  have hqg : 1 ≤ qg := one_le_mul_of_one_le_of_one_le hq₀one hg₀one
  have hκqg : κ ≤ C₁ * qg := hκupper.trans (le_mul_of_one_le_right hC₁pos.le hqg)

  have hB₃ : 0 ≤ B₃ := by dsimp only [B₃]; positivity
  have hBand := hNormalizedFrequencyBand C₁ H V hC₁ hHpos hV
    v₁ v₂ hv₁ hv₂ hv₁hi hv₂hi J (fun h hh => (hJdata h hh).2)
  have hAunit : IsUnit ((A.val : ℤ) : ZMod m) := by
    clear * - hAcoprime
    simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime A.val m).mpr hAcoprime
  have hS₃bound : ∀ p ∈ P₃, S₃ p ≤ B₃ := by
    clear hFinal
    rintro ⟨⟨w₀, w₁⟩, w₂, Y, j⟩ hp
    obtain ⟨hww, hw₂Yj⟩ := Finset.mem_product.mp hp
    obtain ⟨hw₂, hYj⟩ := Finset.mem_product.mp hw₂Yj
    obtain ⟨hY, hj⟩ := Finset.mem_product.mp hYj
    have hj₀ : j ≤ J₀ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨w, hw, hpw⟩ := Finset.mem_biUnion.mp hww
    obtain ⟨w', hw', heq⟩ := Finset.mem_image.mp hpw
    obtain ⟨heq₀, heq₁⟩ := Prod.mk.inj heq
    subst w'
    subst w
    obtain ⟨hwD, hw₁sq, hw₁cop⟩ := Finset.mem_filter.mp hw
    have hw₁pos : 0 < w₁ := (Finset.mem_Icc.mp hwD).1
    have hw₀dvd : w₀ ∣ w₁ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hw').1
    have hw₁upper : (w₁ : ℝ) ≤ (C₁ + 5 / 2) * x ^ (5 * ε) * Δ₁ := by
      have hwle : (w₁ : ℝ) ≤ (Dmax : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hwD).2
      have hdpos : 0 < d₀ := (div_pos hΔpos hC₁pos).trans_le hd₀lo
      calc
        (w₁ : ℝ) ≤ (Dmax : ℝ) := hwle
        _ ≤ d₀ + (5 / 2 : ℝ) * Δ₁ := Nat.floor_le (by positivity)
        _ ≤ C₁ * Δ + (5 / 2 : ℝ) * Δ := add_le_add hd₀hi (by gcongr)
        _ = (C₁ + 5 / 2) * x ^ (5 * ε) * Δ₁ := by
          rw [mul_assoc (C₁ + 5 / 2), hΔscale]
          ring
    let s₂ : ℕ := Nat.gcd w₂ m
    let R : ℝ := max (x ^ (δ + 10 * ε) * H ^ 3) (H ^ 4)
    let Tcut : ℝ := max ((s₂ : ℝ)⁻¹) H⁻¹ *
      (x ^ (δ + 100 * ε) * H ^ 2 * N / ((g : ℝ) * Δ₁))
    let pairs : Finset (ℤ × ℤ) := (L ×ˢ L).filter (fun p =>
      1 ≤ (p.1 : ℝ) / (Y : ℝ) ∧ (p.1 : ℝ) / (Y : ℝ) < 2 ∧
      1 ≤ (p.2 : ℝ) / (Y : ℝ) ∧ (p.2 : ℝ) / (Y : ℝ) < 2 ∧
      (w₁ : ℤ) ∣ p.1 ∧ (w₁ : ℤ) ∣ p.2 ∧
      supported p.1 = w₂ ∧ supported p.2 = w₂)
    let f₄ : ℤ × ℤ → ℝ := fun p =>
      ‖∑' d : ℕ, sourceSecondaryDTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₀ w₁
        (A.val : ℤ) (B.val : ℤ) ℓ E ψN ψD N Δ₁ d₀ j p.1 p.2 (Tcut : WithTop ℝ) d‖
    let B₄ : ℝ := Kfour * (s₂ : ℝ) * qg ^ 2 * N ^ 2 /
      (κ ^ 2 * x ^ (27 * ε) * R)
    have hs₂pos : 0 < (s₂ : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right w₂ hmNat
    have hRpos : 0 < R := (mul_pos (hpow _) (pow_pos hHpos 3)).trans_le (le_max_left _ _)
    have hB₄ : 0 ≤ B₄ := by dsimp only [B₄]; positivity
    have hf₄ : ∀ p ∈ pairs, f₄ p ≤ B₄ := by
      clear hThreeAt hThreeFinish hTwoFinish
      rintro ⟨y, y'⟩ hyy
      obtain ⟨hLL, hyband, hyband', hy'band, hy'band', hydiv, hy'div, hysup, hy'sup⟩ :=
        Finset.mem_filter.mp hyy
      obtain ⟨hyL, hy'L⟩ := Finset.mem_product.mp hLL
      have hΛ := (hBand.2 y hyL (Y : ℝ) hyband hyband'
        w₁ hw₁pos x δ ε hx1 hVhi₁).2
      have hχ (r : ℕ) (u : ℝ) :
          |iteratedDeriv r (fun z : ℝ => ψD z * z ^ j) u| ≤
            Cφ r * (Real.log x) ^ Eφ r :=
        ((hpoly j hj₀).2.2.2 r u).trans (hφEnvelope j hj₀ r (Real.log x) hlogx)
      have hh := hFourAt x hxfour m r₁ q₀ u₁ v₁ v₂ q₂ g hsq rfl hq₀ hgNat
        M N R₀ Q H Δ d₀ κ γ hM hN hR₀ hQ hΔpos hH hκone hNγ hγlo hγhi
        hMNlo₁ hMNhi₁ hNR₁ hRQhi₁ hHdef hΔlo hΔhi hd₀lo
        hκupper hmlower hmupper w₀ w₁ w₂ hw₁pos hw₀dvd hw₁sq hw₁cop hw₁upper
        y y' (Y : ℝ) hydiv hy'div ⟨hyband, hyband'⟩ ⟨hy'band, hy'band'⟩
        hysup.symm hy'sup.symm hΛ (A.val : ℤ) (B.val : ℤ) ℓ E hEcard hAunit
        ψN ψD hψN hψD hsN hsD j hχ (fun r u => (hderivatives r u).2)
      calc
        f₄ (y, y') ≤ Kfour * (s₂ : ℝ) * (q₀ : ℝ) ^ 2 * (g₀ : ℝ) ^ 2 * N ^ 2 /
            (κ ^ 2 * x ^ (27 * ε) * R) := hh
        _ = B₄ := by
          dsimp only [B₄, qg]
          ring
    clear hFourAt hpoly hφEnvelope hBand hAunit
    have hmaxFour : ((pairs.sup (fun p => Real.toNNReal (f₄ p)) : NNReal) : ℝ) ≤ B₄ := by
      clear_value pairs f₄ B₄
      clear * - hB₄ hf₄
      exact (Real.le_toNNReal_iff_coe_le hB₄).mp
        (Finset.sup_le fun p hp => Real.toNNReal_mono (hf₄ p hp))
    have hCdouble : C₁ ≤ 2 * C₁ :=
      le_mul_of_one_le_left hC₁pos.le (by norm_num)
    have hThree := hThreeAt x hxthree r₁ q₀ u₁ v₁ v₂ q₂ w₀ w₁ w₂
      hr₁ hq₀ hu₁ hv₁ hv₂ hq₂ A B ℓ E N Δ d₀ H V hNone hΔone hH hV
      hN100 hH100 hm100
      (hΔhi.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCdouble hN.le)
        (mul_nonneg (hpow (50 * ε)).le (sq_nonneg H))))
      ((div_le_div_of_nonneg_left hΔpos.le hC₁pos hCdouble).trans hd₀lo)
      (hd₀hi.trans (mul_le_mul_of_nonneg_right hCdouble hΔpos.le))
      (hv₁hi.trans (mul_le_mul_of_nonneg_right hCdouble hV.le))
      (hv₂hi.trans (mul_le_mul_of_nonneg_right hCdouble hV.le))
      (hVhi₁.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCdouble (hpow (δ + 5 * ε)).le) hHpos.le))
      J (fun h hh => (hJdata h hh).2)
      ψN ψD hsN hsD
      (fun t => by simpa only [iteratedDeriv_zero] using (hderivatives 0 t).2)
      (fun t => by simpa only [iteratedDeriv_zero] using hDderiv 0 t)
      (Y : ℝ) j hj₀
    exact hThreeFinish x ε C₁ Kthree Kfour R (s₂ : ℝ) qg N κ
      _ (S₃ ((w₀, w₁), w₂, Y, j)) hx1 hε hKthree.le hRpos hs₂pos hκpos hκqg
      hmaxFour hThree
  clear hFourAt hThreeAt hpoly hφEnvelope hBand
  have hmaxThree : ((P₃.sup (fun p => Real.toNNReal (S₃ p)) : NNReal) : ℝ) ≤ B₃ := by
    clear_value P₃ S₃ B₃
    clear * - hB₃ hS₃bound
    exact (Real.le_toNNReal_iff_coe_le hB₃).mp
      (Finset.sup_le fun p hp => Real.toNNReal_mono (hS₃bound p hp))
  have hh := hTwoFinish x ε Kss K₃ qg κ Δ N (g : ℝ)
    _ (sourceSigmaTwo J ψM (fun z => ψN (z / N)) ψD M Δ₁ d₀
      r₁ q₀ u₁ v₁ v₂ q₂ aN b₁N b₂N ℓ)
    hx1 hεsmall hKss.le hK₃.le hqg hκpos hΔone hNone hgOne hmaxThree hFinal
  simpa only [K₂, qg, g₀, mul_assoc] using hh

end PrimeGap186

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186
open scoped ContDiff
def stad_window (T Y : ℝ) (n : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ T / Y ≤ (d:ℝ) ∧ (d:ℝ) ≤ T

theorem stad_sourceSigmaOne_selected_family_bound_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ ε C cM TM cN TN : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hworking : 72 * sieveOmega + 24 * δ < 1) (hsmall : ε < δ / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN)
    (CM EM CN EN : ℕ → ℝ)
    (henvelopes : ∀ j : ℕ, 0 ≤ CM j ∧ 0 ≤ CN j) :
    ∃ K X₀ : ℝ, 0 < K ∧ Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (q₀ : ℕ), 0 < q₀ → Squarefree q₀ →
      ∀ (a b₁ b₂ ℓ : ℤ),
      Int.gcd (a * b₁ * b₂) (q₀ : ℤ) = 1 →
      ∀ (M N R₀ Q U V H Hstar γ : ℝ),
      0 < M → 0 < N → 0 < R₀ → 0 < Q → 0 < U → 0 < V →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      max (1 / 4 + 12 * sieveOmega + 4 * δ + 100 * ε)
        (32 * sieveOmega + 10 * δ + 400 * ε) ≤ γ →
      γ ≤ 1 / 2 - 4 * sieveOmega - 2 * δ - 50 * ε →
      N ≤ C * x ^ (δ + 4 * ε) * R₀ →
      R₀ ≤ C * x ^ (-2 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R₀ * Q →
      R₀ * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
      H = x ^ ε * R₀ * Q ^ 2 / M → (q₀ : ℝ) ≤ H →
      x ^ (-δ - 5 * ε) * Q / ((q₀ : ℝ) * H) ≤ C * U →
      U ≤ C * x ^ (-5 * ε) * Q / H →
      x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
      V ≤ C * x ^ (δ + 5 * ε) * H →
      Q / (q₀ : ℝ) ≤ C * U * V → U * V ≤ C * Q / (q₀ : ℝ) →
      (q₀ : ℝ) ≤ C * Q →
      (∀ p ∈ q₀.primeFactors,
        Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (p : ℝ)) →
      ℓ ≠ 0 → |(ℓ : ℝ)| ≤ C * N / R₀ →
      Hstar ≠ 0 → 1 ≤ C * |Hstar| → |Hstar| ≤ C * (H / (q₀:ℝ)) →
      ∀ (ψM ψN : ℝ → ℝ), ContDiff ℝ ∞ ψM → ContDiff ℝ ∞ ψN →
      Function.support ψM ⊆ Set.Icc cM TM →
      Function.support ψN ⊆ Set.Icc cN TN →
      (∀ t : ℝ, 0 ≤ ψM t ∧ 0 ≤ ψN t) →
      (∀ (j : ℕ) (t : ℝ),
        |iteratedDeriv j ψM t| ≤ CM j * (Real.log x) ^ EM j ∧
        |iteratedDeriv j ψN t| ≤ CN j * (Real.log x) ^ EN j) →
      ∀ (𝒯 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)),
      (∀ t ∈ 𝒯,
        0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧
        0 < t.2.2.2.1 ∧ 0 < t.2.2.2.2 ∧
        R₀ / C ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ C * R₀ ∧
        U / C ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ C * U ∧
        V / C ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ C * V ∧
        V / C ≤ (t.2.2.2.1 : ℝ) ∧ (t.2.2.2.1 : ℝ) ≤ C * V ∧
        Q / (C * (q₀ : ℝ)) ≤ (t.2.2.2.2 : ℝ) ∧
        (t.2.2.2.2 : ℝ) ≤ C * Q / (q₀ : ℝ) ∧
        stad_window (N / (x ^ (50 * ε) * H ^ 2)) (x ^ δ) t.1 ∧

        Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2.2) ∧
        Squarefree (t.1 * q₀ * t.2.1 * t.2.2.2.1 * t.2.2.2.2) ∧
        Int.gcd (a * b₁ * b₂)
          ((t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2 : ℕ) : ℤ) = 1) →
      let Hbound : ℕ := ⌊2 * |Hstar|⌋₊
      let J : Finset ℤ :=
        (Finset.Icc (-(Hbound : ℤ)) (Hbound : ℤ)).filter
          (fun h => 1 ≤ (h : ℝ) / Hstar ∧ (h : ℝ) / Hstar < 2)
      (∑ t ∈ 𝒯,
        ‖sourceSignedDispersionFrequencyBlock (J ×ˢ J)
          ψM (fun z => ψN (z / N)) M
          t.1 q₀ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 a b₁ b₂ ℓ‖) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * R₀ * Q * N * U * V ^ 2 *
          x ^ (-4 * ε)
:= by

  classical
  have hLogAbsorb (A B η : ℝ) (hη : 0 < η) :
      ∀ᶠ x : ℝ in Filter.atTop, A * (Real.log x) ^ B ≤ x ^ η := by
    clear * - hη
    filter_upwards [((isLittleO_log_rpow_rpow_atTop B hη).const_mul_left A).eventuallyLE,
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (le_abs_self (A * (Real.log x) ^ B)).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 η)] using hx)
  have hPrimeWindowMass (ψ : ℝ → ℝ) (c T N A E x : ℝ)
      (hc : 0 < c) (hcT : c ≤ T) (hN : 1 ≤ N) (hA : 0 ≤ A)
      (hx : Real.exp 1 ≤ x) (hs : Function.support ψ ⊆ Set.Icc c T)
      (hb : ∀ t : ℝ, |ψ t| ≤ A * (Real.log x) ^ E) :
      let I : Finset ℤ := Finset.Icc ⌈c * N⌉ ⌊T * N⌋
      (∀ n ∉ I, ψ ((n : ℝ) / N) = 0) ∧
        (∑ n ∈ I, |ψ ((n : ℝ) / N)|) ≤
          (T + 1) * A * N * (Real.log x) ^ E := by
    clear * - hc hcT hN hA hx hs hb
    intro I
    have hNpos : 0 < N := zero_lt_one.trans_le hN
    have hTpos : 0 < T := hc.trans_le hcT
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
    have hweight : 0 ≤ A * (Real.log x) ^ E := by positivity
    have hcard : (I.card : ℝ) ≤ (T + 1) * N := by
      have hcount := int_finset_card_le_of_mem_real_Icc I 0 (T * N)
        (mul_nonneg hTpos.le hNpos.le) (by
          intro n hn
          obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
          exact ⟨(mul_nonneg hc.le hNpos.le).trans (Int.ceil_le.mp hlo),
            Int.le_floor.mp hhi⟩)
      nlinarith
    constructor
    · intro n hn
      by_contra hn0
      have hsupport := hs hn0
      exact hn (Finset.mem_Icc.mpr
        ⟨Int.ceil_le.mpr ((le_div_iff₀ hNpos).mp hsupport.1),
          Int.le_floor.mpr ((div_le_iff₀ hNpos).mp hsupport.2)⟩)
    · calc
        (∑ n ∈ I, |ψ ((n : ℝ) / N)|) ≤
            ∑ _n ∈ I, A * (Real.log x) ^ E := Finset.sum_le_sum fun n _ => hb _
        _ = (I.card : ℝ) * (A * (Real.log x) ^ E) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((T + 1) * N) * (A * (Real.log x) ^ E) :=
          mul_le_mul_of_nonneg_right hcard hweight
        _ = _ := by ring

  have hLiteralJWindow (C H Hstar : ℝ) (hstar : |Hstar| ≤ C * H) :
      let Hbound : ℕ := ⌊2 * |Hstar|⌋₊
      let J : Finset ℤ := (Finset.Icc (-(Hbound : ℤ)) (Hbound : ℤ)).filter
        (fun h => 1 ≤ (h : ℝ) / Hstar ∧ (h : ℝ) / Hstar < 2)
      (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * C * H) ∧
        J ⊆ (Finset.Icc (-(Hbound : ℤ)) (Hbound : ℤ)).filter (fun h => h ≠ 0) := by
    clear * - hstar
    intro Hbound J
    have hpoint (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * C * H := by
      obtain ⟨hinterval, hratio⟩ := Finset.mem_filter.mp hh
      obtain ⟨hlower, hupper⟩ := Finset.mem_Icc.mp hinterval
      refine ⟨?_, ?_⟩
      · intro hzero
        simp only [hzero, Int.cast_zero, zero_div] at hratio
        norm_num at hratio
      · have habs : |(h : ℝ)| ≤ (Hbound : ℝ) := by
          apply abs_le.mpr
          exact ⟨by exact_mod_cast hlower, by exact_mod_cast hupper⟩
        calc
          |(h : ℝ)| ≤ (Hbound : ℝ) := habs
          _ ≤ 2 * |Hstar| := Nat.floor_le (by positivity)
          _ ≤ 2 * (C * H) := mul_le_mul_of_nonneg_left hstar (by norm_num)
          _ = 2 * C * H := by ring
    refine ⟨hpoint, ?_⟩
    intro h hh
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, (hpoint h hh).1⟩
  let C₁ : ℝ := 2 * C
  have hC₁two : 2 ≤ C₁ := by dsimp only [C₁]; linarith
  have hC₁ : 1 ≤ C₁ := by linarith
  have hC₁pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hCC₁ : C ≤ C₁ := by dsimp only [C₁]; linarith
  have hεsmall : ε < 1 / 1000 := by
    clear * - hsmall hworking hω
    have hδone : δ < 1 := by linarith only [hworking, hω]
    nlinarith [show (1000 : ℝ) ≤ 10 ^ 100 by norm_num]
  obtain ⟨ψD, CD, hψD, hsD, hDvalues, hDone, hCDpos, hDbound, hcoverUniform⟩ :=
    stad_scale_positive_short_cover
  obtain ⟨Xcover, hXcover, hcoverAt⟩ := hcoverUniform ε hε
  obtain ⟨K₂, Xtwo, hK₂, hXtwo, hTwoAt⟩ :=
    stad_sourceSigmaOne_uniform_secondary_bound hDeligne sieveOmega δ ε C₁ cM TM cN TN
      hω hδ hε hworking (by norm_num at ⊢; exact hsmall) hεsmall hC₁ hcM hMT hcN hNT
      CM EM CN EN CD
      (fun j => ⟨(henvelopes j).1, (henvelopes j).2, (hCDpos j).le⟩)
  obtain ⟨Xtarget, hXtarget, hTargetAt⟩ :=
    sourceSigmaOne_divisor_target_resources C₁ sieveOmega δ ε hC₁ hω hδ hε hworking
      (by norm_num at ⊢; exact hsmall)
  let AM : ℝ := CM 0
  let AN : ℝ := (TN + 1) * CN 0
  let EM₀ : ℝ := max 0 (EM 0)
  let EN₀ : ℝ := max 0 (EN 0)
  let Efinal : ℝ := 2 * EM₀ + EN₀ + 1
  let Kfiber : ℝ := 128 * C₁ ^ 5 * (TM * AM) ^ 2 * AN + 48 * K₂ * C₁ ^ 2
  let Ktotal : ℝ := C₁ ^ 3 * Kfiber * (1 + 1 / Real.log 2)
  have hAM : 0 ≤ AM := (henvelopes 0).1
  have hAN : 0 ≤ AN := by
    clear * - hcN hNT henvelopes
    have hTN : 0 < TN := hcN.trans_le hNT
    dsimp only [AN]
    exact mul_nonneg (by positivity) (henvelopes 0).2
  have hEM₀ : 0 ≤ EM₀ := le_max_left _ _
  have hEN₀ : 0 ≤ EN₀ := le_max_left _ _
  have hEfinal : 0 ≤ Efinal := by dsimp only [Efinal]; positivity
  have hKfiber : 0 ≤ Kfiber := by dsimp only [Kfiber]; positivity
  obtain ⟨Xlog, hLogAt⟩ := (hLogAbsorb Ktotal (Efinal + 1) ε hε).exists_forall_of_atTop
  let thresholds : Finset ℝ :=
    {Real.exp 1, 3, C₁, Xcover, Xtwo, Xtarget, Xlog}
  have hthresholds : thresholds.Nonempty := ⟨Real.exp 1, by simp [thresholds]⟩
  let X₀ : ℝ := thresholds.sup' hthresholds id
  have hthreshold (z : ℝ) (hz : z ∈ thresholds) : z ≤ X₀ := Finset.le_sup' id hz
  refine ⟨1, X₀, zero_lt_one, hthreshold _ (by simp [thresholds]), ?_⟩
  intro x hx q₀ hq₀ hq₀sq a b₁ b₂ ℓ hprimitive₀ M N R₀ Q U V H Hstar γ
    hM hN hR₀ hQ hU hV hMNlo hMNhi hNγ hγlo hγhi hNR hRhi hRQlo hRQhi
    hHdef hqH hUlo hUhi hVlo hVhi hUVlo hUVhi hq₀Q hrough hℓne hℓbound
    hHstarne hHstarlo hHstarhi ψM ψN hψM hψN hsM hsN hvalues hderivatives
    𝒯 h𝒯 Hbound J
  have hxt (z : ℝ) (hz : z ∈ thresholds) : z ≤ x := (hthreshold z hz).trans hx
  have hxe : Real.exp 1 ≤ x := hxt _ (by simp [thresholds])
  have hx3 : 3 ≤ x := hxt _ (by simp [thresholds])
  have hxC : C₁ ≤ x := hxt _ (by simp [thresholds])
  have hxtwo : Xtwo ≤ x := hxt _ (by simp [thresholds])
  have hxcover : Xcover ≤ x := hxt _ (by simp [thresholds])
  have hxtarget : Xtarget ≤ x := hxt _ (by simp [thresholds])
  have hxlog : Xlog ≤ x := hxt _ (by simp [thresholds])
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hpow (z : ℝ) : 0 < x ^ z := Real.rpow_pos_of_pos hx0 z
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hq₀one : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀real : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hH := hq₀one.trans hqH
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  let g₀ : ℕ := Int.gcd (q₀ : ℤ) ℓ
  have hg₀nat : 0 < g₀ := Int.gcd_pos_of_ne_zero_left ℓ (by exact_mod_cast hq₀.ne')
  have hg₀one : (1 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀nat
  have hg₀real : 0 < (g₀ : ℝ) := by exact_mod_cast hg₀nat
  let : NeZero q₀ := ⟨hq₀.ne'⟩
  have hMNlo₁ : x / C₁ ≤ M * N :=
    (div_le_div_of_nonneg_left hx0.le hCpos hCC₁).trans hMNlo
  have hMNhi₁ : M * N ≤ C₁ * x := hMNhi.trans (by gcongr)
  have hNR₁ : N ≤ C₁ * x ^ (δ + 4 * ε) * R₀ := hNR.trans (by gcongr)
  have hRhi₁ : R₀ ≤ C₁ * x ^ (-2 * ε) * N := hRhi.trans (by gcongr)
  have hRQlo₁ : x ^ (1 / 2 - ε) ≤ C₁ * R₀ * Q := hRQlo.trans (by gcongr)
  have hRQhi₁ : R₀ * Q ≤ C₁ * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQhi.trans (by gcongr)
  have hUlo₁ : x ^ (-δ - 5 * ε) * Q / ((q₀ : ℝ) * H) ≤ C₁ * U :=
    hUlo.trans (by gcongr)
  have hUhi₁ : U ≤ C₁ * x ^ (-5 * ε) * Q / H := hUhi.trans (by gcongr)
  have hVlo₁ : x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C₁ * V := hVlo.trans (by gcongr)
  have hVhi₁ : V ≤ C₁ * x ^ (δ + 5 * ε) * H := hVhi.trans (by gcongr)
  have hUVlo₁ : Q / (q₀ : ℝ) ≤ C₁ * U * V := hUVlo.trans (by gcongr)
  have hUVhi₁ : U * V ≤ C₁ * Q / (q₀ : ℝ) := hUVhi.trans (by gcongr)
  have hq₀Q₁ : (q₀ : ℝ) ≤ C₁ * Q := hq₀Q.trans (by gcongr)
  have hℓbound₁ : |(ℓ : ℝ)| ≤ C₁ * N / R₀ := hℓbound.trans (by gcongr)
  have hHstarlo₁ : 1 ≤ C₁ * |Hstar| := hHstarlo.trans (by gcongr)
  have hHa : |Hstar| ≤ C₁ * (H / (q₀:ℝ)) := hHstarhi.trans (by gcongr)
  have hHstarhi₁ : |Hstar| ≤ C₁ * H := hHa.trans
    (mul_le_mul_of_nonneg_left (div_le_self hHpos.le hq₀one) hC₁pos.le)
  let Dtarget : ℝ := N / (x ^ (50 * ε) * H ^ 2)
  obtain ⟨hHrough, hNone, hNx, hDtargetpos, hDtargetone, hDtargetN, hxδ, hDtargetUpper⟩ :=
    hTargetAt x hxtarget 1 Nat.one_pos M N R₀ Q H γ hM hN hR₀ hQ hH hNγ
      ((le_max_left _ _).trans hγlo) hγhi hMNlo₁ hNR₁ hRQhi₁ (by simpa only [Nat.cast_one,one_mul] using hHdef)
  obtain ⟨hJdata, hJwindow⟩ := hLiteralJWindow C₁ H Hstar hHstarhi₁
  have hDderiv (j : ℕ) (t : ℝ) :
      |iteratedDeriv j ψD t| ≤ CD j * (Real.log x) ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero, mul_one, Real.norm_eq_abs] using hDbound j t
  have hMamp (t : ℝ) : |ψM t| ≤ AM * (Real.log x) ^ EM₀ := by
    clear * - hderivatives hlogx hAM
    have hh := (hderivatives 0 t).1
    simp only [iteratedDeriv_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlogx (le_max_right 0 (EM 0))) hAM)
  have hNamp (t : ℝ) : |ψN t| ≤ CN 0 * (Real.log x) ^ EN₀ := by
    clear * - hderivatives hlogx henvelopes
    have hh := (hderivatives 0 t).2
    simp only [iteratedDeriv_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlogx (le_max_right 0 (EN 0))) (henvelopes 0).2)
  let Isupport : Finset ℤ := Finset.Icc ⌈cN * N⌉ ⌊TN * N⌋
  obtain ⟨hNzero, hNmass⟩ :=
    hPrimeWindowMass ψN cN TN N (CN 0) EN₀ x hcN hNT hNone (henvelopes 0).2 hxe hsN hNamp
  have hxneg (e : ℝ) (he : 0 ≤ e) : x ^ (-e) ≤ 1 := by
    clear * - hx1 he
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hx1 (show -e ≤ 0 by linarith)
  have hRsimple : R₀ ≤ C₁ * N := by
    clear * - hRhi₁ hxneg hε hN hC₁pos
    calc
      R₀ ≤ C₁ * x ^ (-2 * ε) * N := hRhi₁
      _ ≤ C₁ * 1 * N := by
        gcongr
        simpa only [neg_mul] using hxneg (2 * ε) (by positivity)
      _ = _ := by ring
  have hUsimple : U * H ≤ C₁ * Q := by
    clear * - hUhi₁ hHpos hxneg hε hQ hC₁pos
    have hu := (le_div_iff₀ hHpos).mp hUhi₁
    calc
      U * H ≤ C₁ * x ^ (-5 * ε) * Q := hu
      _ ≤ C₁ * 1 * Q := by
        gcongr
        simpa only [neg_mul] using hxneg (5 * ε) (by positivity)
      _ = _ := by ring
  have hHmul : H * 1 * M = x ^ ε * R₀ * Q ^ 2 := by
    rw [mul_one]; exact (eq_div_iff hM.ne').mp hHdef

  have hTargetScale : N ≤ C₁ * x ^ (δ + 50 * ε) * H ^ 2 * Dtarget := by
    clear * - hHpos hpow hx0 hN hC₁ hxδ
    have heq : C₁ * x ^ (δ + 50 * ε) * H ^ 2 * Dtarget = C₁ * x ^ δ * N := by
      dsimp only [Dtarget]
      rw [Real.rpow_add hx0]
      field_simp [hHpos.ne', (hpow (50 * ε)).ne']
    rw [heq]
    exact le_mul_of_one_le_left hN.le (one_le_mul_of_one_le_of_one_le hC₁ hxδ)
  obtain ⟨hMx, hMlower, hRx, hRlower, hQx, hHx, hUx, hVx, _, _, _, _, _, _, _, _⟩ :=
    sourceSecondary_coarse_parameter_bounds sieveOmega δ ε C₁ hω hδ hε hworking hC₁ hεsmall
      x M N R₀ Q U V H Dtarget 0 1 0 0 0 0
      hx3 hxC hM hNone hNx hR₀ hQ hU hV hH hDtargetpos (by norm_num) le_rfl
      (by norm_num)
      (by simpa only [mul_assoc] using (div_le_iff₀' hC₁pos).mp hMNlo₁)
      hMNhi₁ hNR₁ hRsimple hRQhi₁ hHmul hUsimple hVhi₁ hTargetScale
      (hDtargetN.trans (le_mul_of_one_le_left hN.le hC₁))
      (by simpa only [zero_mul] using (mul_pos hC₁pos hR₀).le) (hq₀one.trans hq₀Q₁)
      (by positivity) (by positivity) (by positivity)
      (by simpa only [zero_mul] using (mul_pos hC₁pos hQ).le)
  have hCVx : C₁ * V ≤ x ^ (15 : ℕ) := by
    clear * - hxC hVx hV hx0
    calc
      C₁ * V ≤ x * x ^ (14 : ℕ) := mul_le_mul hxC hVx hV.le hx0.le
      _ = _ := by ring
  let Kv : ℕ := ⌊C₁ * V⌋₊
  have hKvbound : (Kv : ℝ) ≤ C₁ * V := Nat.floor_le (mul_pos hC₁pos hV).le
  have hlogKv : 1 + Real.log (Kv : ℝ) ≤ 16 * Real.log x := by
    clear * - hlogx hKvbound hCVx
    by_cases hz : Kv = 0
    · simp only [hz, Nat.cast_zero, Real.log_zero]
      linarith
    · have hp : 0 < (Kv : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      have hlog := Real.log_le_log hp (hKvbound.trans hCVx)
      rw [Real.log_pow] at hlog
      norm_num at hlog
      linarith
  have hHV : H / V ≤ C₁ * (q₀ : ℝ) * x ^ (-5 * ε) := by
    clear * - hVlo₁ hV hq₀real hx0 hpow hC₁pos
    have hmul := (div_le_iff₀ hq₀real).mp hVlo₁
    apply (div_le_iff₀ hV).mpr
    calc
      H = (x ^ (5 * ε) * H) * x ^ (-5 * ε) := by
        have hp : x ^ (5 * ε) * x ^ (-5 * ε) = 1 := by
          rw [← Real.rpow_add hx0, show 5 * ε + -5 * ε = 0 by ring, Real.rpow_zero]
        rw [mul_right_comm, hp, one_mul]
      _ ≤ (C₁ * V * (q₀ : ℝ)) * x ^ (-5 * ε) :=
        mul_le_mul_of_nonneg_right hmul (hpow _).le
      _ = _ := by ring
  have hHbound : (Hbound : ℝ) ≤ 2 * C₁ * H :=
    (Nat.floor_le (by positivity : 0 ≤ 2 * |Hstar|)).trans (by
      calc
        2 * |Hstar| ≤ 2 * (C₁ * H) :=
          mul_le_mul_of_nonneg_left hHstarhi₁ (by norm_num)
        _ = 2 * C₁ * H := by ring)
  clear hTargetAt
  let Rs : Finset ℕ := 𝒯.image Prod.fst
  have hex (r : ℕ) : ∃ e : ℕ, r ∈ Rs →
      0 < e ∧ e ∣ r ∧ Dtarget / x ^ δ ≤ (e : ℝ) ∧ (e : ℝ) ≤ Dtarget := by
    by_cases hr : r ∈ Rs
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hden, _⟩ := h𝒯 t ht
      obtain ⟨e,he⟩ := hden
      exact ⟨e, fun _ => he⟩
    · exact ⟨1,fun h => (hr h).elim⟩
  choose d hd using hex

  have hd𝒯 (t : ℕ × ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒯) :
      0 < d t.1 ∧ d t.1 ∣ t.1 ∧ Dtarget / x ^ δ ≤ (d t.1 : ℝ) ∧
        (d t.1 : ℝ) ≤ Dtarget := hd t.1 (Finset.mem_image_of_mem Prod.fst ht)
  let key : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ := fun t => Nat.log2 (d t.1)
  let aKey : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ :=
    fun t => (t.1 / d t.1, t.2.1, t.2.2.2.2)
  let value : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ :=
    fun t => (d t.1, t.2.2.1, t.2.2.2.1)
  let reconstruct : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ × ℕ :=
    fun z p => (p.1 * z.1, z.2.1, p.2.1, p.2.2, z.2.2)
  let Ks : Finset ℕ := 𝒯.image key
  let As : ℕ → Finset (ℕ × ℕ × ℕ) :=
    fun k => (𝒯.filter fun t => key t = k).image aKey
  let Fs : ℕ → (ℕ × ℕ × ℕ) → Finset (ℕ × ℕ × ℕ) :=
    fun k z => (𝒯.filter fun t => key t = k ∧ aKey t = z).image value
  let Δs : ℕ → ℝ := fun k => (2 ^ k : ℕ)
  let Δshorts : ℕ → ℝ := fun k => x ^ (-5 * ε) * Δs k
  let Ds : ℕ → Finset ℕ := fun k => Finset.Icc (2 ^ k) (2 * 2 ^ k)
  let grids : ℕ → Finset ℕ := fun k => Finset.range (⌈Δs k / Δshorts k⌉₊ + 1)
  let centers : ℕ → ℕ → ℝ := fun k i => Δs k - Δshorts k + (i : ℝ) * Δshorts k
  let Dcut : ℕ → Finset ℕ := fun k => (grids k).biUnion (fun i =>
    Finset.Icc 1 ⌊centers k i + (5 / 2 : ℝ) * Δshorts k⌋₊)
  have hΔsone (k : ℕ) : 1 ≤ Δs k := by
    dsimp only [Δs]
    exact_mod_cast Nat.one_le_pow k 2 (by decide)
  have hΔspos (k : ℕ) : 0 < Δs k := zero_lt_one.trans_le (hΔsone k)
  have hcoverData (k : ℕ) := hcoverAt x hxcover (Δs k) (hΔspos k)
  have hcenterData (k i : ℕ) (hi : i ∈ grids k) :
      Δs k / 2 ≤ centers k i ∧ centers k i ≤ 2 * Δs k :=
    (hcoverData k).2.2.2.2.2.2.1 i hi
  have hgridCard (k : ℕ) : ((grids k).card : ℝ) ≤ 3 * x ^ (5 * ε) :=
    (hcoverData k).2.2.2.2.2.1
  have hcenterNonneg (k i : ℕ) (hi : i ∈ grids k) : 0 ≤ centers k i :=
    (div_nonneg (hΔspos k).le (by norm_num)).trans (hcenterData k i hi).1
  have hcoverD (k : ℕ) (d' : ℕ) (hd' : d' ∈ Ds k) :
      ∃ i ∈ grids k, Δshorts k ≤ (d' : ℝ) - centers k i ∧
        (d' : ℝ) - centers k i ≤ 2 * Δshorts k := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hd'
    apply (hcoverData k).2.2.2.2.2.2.2.1
    exact ⟨by
      change ((2 ^ k : ℕ) : ℝ) ≤ (d' : ℝ)
      exact_mod_cast hlo, by
      change (d' : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ)
      exact_mod_cast hhi⟩
  have hDcutpos (k : ℕ) (d' : ℕ) (hd' : d' ∈ Dcut k) : 0 < d' := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hd'
    exact (Finset.mem_Icc.mp hi).1
  have hAspos (k : ℕ) (z : ℕ × ℕ × ℕ) (hz : z ∈ As k) :
      0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    have ht' := (Finset.mem_filter.mp ht).1
    obtain ⟨hr, hu, _, _, hq₂, _⟩ := h𝒯 t ht'
    obtain ⟨hdpos, hdvd, _, _⟩ := hd𝒯 t ht'
    exact ⟨Nat.div_pos (Nat.le_of_dvd hr hdvd) hdpos, hu, hq₂⟩
  have hFsource (k : ℕ) (z p : ℕ × ℕ × ℕ) (hp : p ∈ Fs k z) :
      reconstruct z p ∈ 𝒯 ∧ d (reconstruct z p).1 = p.1 ∧
        Nat.log2 p.1 = k := by
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hp
    obtain ⟨ht𝒯, hkey, haKey⟩ := Finset.mem_filter.mp ht
    have hrecon : reconstruct (aKey t) (value t) = t := by
      rcases t with ⟨r, u, v₁, v₂, q₂⟩
      change (d r * (r / d r), u, v₁, v₂, q₂) = (r, u, v₁, v₂, q₂)
      rw [Nat.mul_div_cancel' (hd𝒯 (r, u, v₁, v₂, q₂) ht𝒯).2.1]
    have hrecon' : reconstruct z p = t := by
      simpa only [haKey, heq] using hrecon
    refine ⟨hrecon'.symm ▸ ht𝒯, ?_, ?_⟩
    · rw [hrecon']
      exact congrArg Prod.fst heq
    · have he := congrArg (fun p : ℕ × ℕ × ℕ => Nat.log2 p.1) heq
      exact he.symm.trans hkey
  have hFspos (k : ℕ) (z p : ℕ × ℕ × ℕ) (hp : p ∈ Fs k z) :
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := by
    obtain ⟨ht, hd', _⟩ := hFsource k z p hp
    obtain ⟨_, _, hv₁, hv₂, _⟩ := h𝒯 _ ht
    exact ⟨hd' ▸ (hd𝒯 _ ht).1, hv₁, hv₂⟩
  have hFiberGeometry (k : ℕ) (z p : ℕ × ℕ × ℕ) (hp : p ∈ Fs k z) :
      p.1 ∈ Ds k ∧ R₀ / C₁ ≤ (z.1 : ℝ) * Δs k ∧
      (z.1 : ℝ) * Δs k ≤ C₁ * R₀ ∧
      N ≤ C₁ * x ^ (δ + 50 * ε) * H ^ 2 * Δs k ∧
      Δs k ≤ C₁ * N / (x ^ (50 * ε) * H ^ 2) ∧
      ((Ds k).card : ℝ) ≤ 2 * Δs k := by
    obtain ⟨ht, hd', hkey⟩ := hFsource k z p hp
    obtain ⟨hr, _, _, _, _, hrlo, hrhi, _⟩ := h𝒯 _ ht
    obtain ⟨hdpos, _, hdlo, hdhi⟩ := hd𝒯 _ ht
    rw [hd'] at hdpos hdlo hdhi
    have hzpos : 0 < z.1 :=
      Nat.pos_of_mul_pos_left hr
    have hh := sourceSigmaOne_dyadic_source_geometry C x δ ε N H R₀ hC hx1 hδ hε hN hHpos hR₀
      (p.1 * z.1) p.1 z.1 hr hdpos hzpos rfl hrlo hrhi hdlo hdhi
    obtain ⟨_, hlo, hhi, hrlo', hrhi', hΔlo, hΔhi, hcard⟩ := hh
    rw [hkey] at hlo hhi hrlo' hrhi' hΔlo hΔhi hcard
    exact ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hrlo', hrhi', hΔlo, hΔhi, hcard⟩
  have hFnonempty (k : ℕ) (z : ℕ × ℕ × ℕ) (hz : z ∈ As k) :
      (Fs k z).Nonempty := by
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hz
    obtain ⟨ht𝒯, hkey⟩ := Finset.mem_filter.mp ht
    exact ⟨value t, Finset.mem_image.mpr
      ⟨t, Finset.mem_filter.mpr ⟨ht𝒯, hkey, heq⟩, rfl⟩⟩
  obtain ⟨P, hP, _, hcommon⟩ := sourceSigmaOne_global_cutoff_residues Ks As Fs Dcut q₀ hq₀
    (fun k _ z hz => hAspos k z hz)
    (fun k _ z _ p hp => hFspos k z p hp)
    (fun k _ d' hd' => hDcutpos k d' hd')
  let : NeZero P := ⟨hP.ne'⟩
  let aN : ℕ := (a : ZMod P).val
  let b₁N : ℕ := (b₁ : ZMod P).val
  let b₂N : ℕ := (b₂ : ZMod P).val
  have hcommon' := hcommon a b₁ b₂
  let f : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ := fun t =>
    ‖sourceSignedDispersionFrequencyBlock (J ×ˢ J) ψM (fun z => ψN (z / N)) M
      t.1 q₀ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 a b₁ b₂ ℓ‖
  have hFibers (k : ℕ) (hk : k ∈ Ks) (z : ℕ × ℕ × ℕ) (hz : z ∈ As k) :
      (∑ p ∈ Fs k z, f (reconstruct z p)) ≤
        Kfiber * (q₀ : ℝ) * (g₀ : ℝ) * Δs k * N * V ^ 2 *
          x ^ (-5 * ε) * (Real.log x) ^ Efinal := by
    obtain ⟨hr₁, hu₁, hq₂⟩ := hAspos k z hz
    obtain ⟨p₀, hp₀⟩ := hFnonempty k z hz
    obtain ⟨_, hrlo, hrhi, hΔlo, hΔhi, hDcard⟩ := hFiberGeometry k z p₀ hp₀
    have hΔ₁pos : 0 < Δshorts k := (hcoverData k).1
    have hDmajor (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2) : 1 ≤ ψD t :=
      (hDone t ht).ge
    have hF (p : ℕ × ℕ × ℕ) (hp : p ∈ Fs k z) :
        p.1 ∈ Ds k ∧ p.2.1 ∈ Finset.Icc 1 Kv ∧ p.2.2 ∈ Finset.Icc 1 Kv ∧
        V / C₁ ≤ ((max p.2.1 p.2.2 : ℕ) : ℝ) ∧
        Squarefree ((p.1 * z.1) * q₀ * z.2.1 * p.2.1 * z.2.2) ∧
        Squarefree ((p.1 * z.1) * q₀ * z.2.1 * p.2.2 * z.2.2) ∧
        Nat.Coprime ((p.1 * z.1) * q₀ * z.2.1 * p.2.1 * p.2.2 * z.2.2)
          (aN * b₁N * b₂N) := by
      obtain ⟨ht, _, _⟩ := hFsource k z p hp
      obtain ⟨_, _, hv₁, hv₂, _, _, _, _, _, hv₁lo, hv₁hi,
        _, hv₂hi, _, _, _, hs₁, hs₂, hprim⟩ := h𝒯 _ ht
      have hv₁upper : (p.2.1 : ℝ) ≤ C₁ * V := hv₁hi.trans (by gcongr)
      have hv₂upper : (p.2.2 : ℝ) ≤ C₁ * V := hv₂hi.trans (by gcongr)
      refine ⟨(hFiberGeometry k z p hp).1,
        Finset.mem_Icc.mpr ⟨hv₁, Nat.le_floor hv₁upper⟩,
        Finset.mem_Icc.mpr ⟨hv₂, Nat.le_floor hv₂upper⟩, ?_, hs₁, hs₂, ?_⟩
      · exact ((div_le_div_of_nonneg_left hV.le hCpos hCC₁).trans hv₁lo).trans
          (by exact_mod_cast le_max_left p.2.1 p.2.2)
      · exact (hcommon' k hk z hz p (Finset.mem_union_left _ hp)).2.1.mpr hprim
    have hbase := (sourceSelectedBlock_le_diagonal_add_sigmaTwo (Fs k z) (Ds k)
      (grids k) (centers k) J Isupport Hbound Kv (V / C₁) cM TM M
      (AM * (Real.log x) ^ EM₀) (Δshorts k) (1 / 2) (5 / 2)
      ψM (fun t => ψN (t / N)) ψD z.1 q₀ z.2.1 z.2.2 aN b₁N b₂N ℓ
      hr₁ hq₀ hu₁ hq₂ (div_pos hV hC₁pos) hcM hMT hM (by positivity)
      hsM hMamp hNzero hJwindow hΔ₁pos (by norm_num) (by norm_num)
      hsD (fun t => (hDvalues t).1) hDmajor (hcenterNonneg k) (hcoverD k) hF).1
    have htwo (v : ℕ × ℕ) (hv : v ∈ (Fs k z).image Prod.snd)
        (i : ℕ) (hi : i ∈ grids k) :
        sourceSigmaTwo J ψM (fun t => ψN (t / N)) ψD M (Δshorts k) (centers k i)
          z.1 q₀ z.2.1 v.1 v.2 z.2.2 aN b₁N b₂N ℓ ≤
            K₂ * (q₀ : ℝ) * (g₀ : ℝ) * Δs k * N * (Nat.gcd v.1 v.2 : ℝ) *
              x ^ (-10 * ε) := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨ht, _, _⟩ := hFsource k z p hp
      obtain ⟨_, _, hv₁, hv₂, _, _, _, hulo, huhi, hv₁lo, hv₁hi,
        hv₂lo, hv₂hi, hq₂lo, hq₂hi, _⟩ := h𝒯 _ ht
      have hbasecop : Nat.Coprime (z.1 * q₀ * z.2.1 * p.2.1 * p.2.2 * z.2.2)
          (aN * b₁N * b₂N) := by
        apply Nat.Coprime.of_dvd_left (b := aN * b₁N * b₂N) ?_ (hF p hp).2.2.2.2.2.2
        exact ⟨p.1, by ring⟩
      have hcenterlo : Δs k / C₁ ≤ centers k i :=
        (div_le_div_of_nonneg_left (hΔspos k).le (by norm_num) hC₁two).trans
          (hcenterData k i hi).1
      have hcenterhi : centers k i ≤ C₁ * Δs k :=
        (hcenterData k i hi).2.trans (mul_le_mul_of_nonneg_right hC₁two (hΔspos k).le)
      have hTwo := hTwoAt x hxtwo z.1 q₀ z.2.1 p.2.1 p.2.2 z.2.2 aN b₁N b₂N ℓ
        hr₁ hq₀ hu₁ hv₁ hv₂ hq₂
        (hbase p.2 (Finset.mem_image_of_mem Prod.snd hp)).1 hbasecop
      unfold stad_secondary_goal at hTwo
      exact hTwo
        M N R₀ Q U V H Hstar (Δs k) (centers k i) γ
        hM hN hR₀ hQ hU hV (hΔsone k)
        hMNlo₁ hMNhi₁ hNγ hγlo hγhi hNR₁ hRhi₁ hRQlo₁ hRQhi₁ hHdef hqH
        hUlo₁ hUhi₁ hVlo₁ hVhi₁ hUVlo₁ hUVhi₁ hrlo hrhi
        ((div_le_div_of_nonneg_left hU.le hCpos hCC₁).trans hulo)
        (huhi.trans (by gcongr))
        ((div_le_div_of_nonneg_left hV.le hCpos hCC₁).trans hv₁lo)
        (hv₁hi.trans (by gcongr))
        ((div_le_div_of_nonneg_left hV.le hCpos hCC₁).trans hv₂lo)
        (hv₂hi.trans (by gcongr))
        ((div_le_div_of_nonneg_left hQ.le (mul_pos hCpos hq₀real)
          (mul_le_mul_of_nonneg_right hCC₁ hq₀real.le)).trans hq₂lo)
        (hq₂hi.trans (by gcongr)) hq₀Q₁ hrough hΔlo hΔhi hcenterlo hcenterhi
        hℓne hℓbound₁ hHstarne hHstarlo₁ hHa
        hNone hNx hRx hQx hHx hUx hCVx
        ψM ψN ψD hψM hψN hψD hsM hsN hsD hvalues hDvalues hderivatives hDderiv hJdata
    have hphysical := sourceSigmaOne_fixed_fiber_bound
      (Fs k z) (Ds k) (grids k) (centers k) J Isupport
      Hbound Kv x ε C₁ (Δs k) (Δshorts k) N V H cM TM M AM EM₀ AN EN₀ K₂ (g₀ : ℝ)
      ψM (fun t => ψN (t / N)) ψD z.1 q₀ z.2.1 z.2.2 aN b₁N b₂N ℓ
      hxe hε hC₁ (hΔspos k) hN hV hHpos rfl hr₁ hq₀ hu₁ hq₂
      hcM hMT hM hAM hAN hEM₀ hEN₀ hK₂ hg₀one hsM hMamp hNzero hNmass hJwindow
      hsD (fun t => (hDvalues t).1) hDmajor (hcenterNonneg k) (hcoverD k) hF
      hDcard (hgridCard k) hHbound hKvbound hlogKv hHV htwo
    have heq : (∑ p ∈ Fs k z, f (reconstruct z p)) =
        ∑ p ∈ Fs k z, ‖sourceDispersionFrequencyBlock (J ×ˢ J) ψM
          (fun t => ψN (t / N)) M (p.1 * z.1) q₀ z.2.1 p.2.1 p.2.2 z.2.2
            aN b₁N b₂N ℓ‖ := by
      apply Finset.sum_congr rfl
      intro p hp
      exact congrArg norm ((hcommon' k hk z hz p
        (Finset.mem_union_left _ hp)).2.2 (J ×ˢ J) ψM (fun t => ψN (t / N)) M ℓ).symm
    rw [heq]
    exact hphysical
  have htotal := sourceSigmaOne_total_fiber_bound 𝒯 d C₁ R₀ Q N U V (g₀ : ℝ) x ε Efinal Kfiber q₀
    hC₁ hR₀ hQ hN hU hV hg₀one hq₀ hxe hε hEfinal hKfiber
    (by
      intro t ht
      obtain ⟨hr, hu, _, _, hq₂, _, hrhi, _, huhi, _, _, _, _, _, hq₂hi, _⟩ := h𝒯 t ht
      obtain ⟨hdpos, hdvd, _, hdhi⟩ := hd𝒯 t ht
      exact ⟨hr, hu, hq₂, hdpos, hdvd, hrhi.trans (by gcongr),
        huhi.trans (by gcongr), hq₂hi.trans (by gcongr), hdhi.trans (hDtargetN.trans hNx)⟩)
    f hFibers
  have hlogAbsorb : Ktotal * (Real.log x) ^ (Efinal + 1) ≤ x ^ ε := hLogAt x hxlog
  have hpowers : x ^ (-5 * ε) * x ^ ε = x ^ (-4 * ε) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  calc
    (∑ t ∈ 𝒯, f t) ≤ Ktotal * (g₀ : ℝ) * R₀ * Q * N * U * V ^ 2 *
        x ^ (-5 * ε) * (Real.log x) ^ (Efinal + 1) := htotal
    _ = ((g₀ : ℝ) * R₀ * Q * N * U * V ^ 2 * x ^ (-5 * ε)) *
        (Ktotal * (Real.log x) ^ (Efinal + 1)) := by ring
    _ ≤ ((g₀ : ℝ) * R₀ * Q * N * U * V ^ 2 * x ^ (-5 * ε)) * x ^ ε :=
      mul_le_mul_of_nonneg_left hlogAbsorb (by positivity)
    _ = 1 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * R₀ * Q * N * U * V ^ 2 * x ^ (-4 * ε) := by
      rw [mul_assoc, hpowers]
      simp only [g₀, one_mul]

open Classical in
theorem stad_opening_uniform_band
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ ε C cM TM cN TN : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hworking : 72 * sieveOmega + 24 * δ < 1) (hsmall : ε < δ / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN)
    (dβ : ℕ) (Eβ : ℝ) (CM CN : ℕ → ℝ)
    (henvelopes : ∀ j : ℕ, 0 ≤ CM j ∧ 0 ≤ CN j)
    (ψM ψN : ℝ → ℝ) (hψM : ContDiff ℝ ∞ ψM) (hψN : ContDiff ℝ ∞ ψN)
    (hsupportM : Function.support ψM ⊆ Set.Icc cM TM)
    (hsupportN : Function.support ψN ⊆ Set.Icc cN TN)
    (hnonneg : ∀ t : ℝ, 0 ≤ ψM t ∧ 0 ≤ ψN t)
    (hderivatives : ∀ (j : ℕ) (t : ℝ),
      |iteratedDeriv j ψM t| ≤ CM j ∧ |iteratedDeriv j ψN t| ≤ CN j) :
    ∃ K X₀ : ℝ, 0 < K ∧ Real.exp 1 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
      ∀ q₀ : ℕ, 0 < q₀ → Squarefree q₀ →
      ∀ a b₁ b₂ : ℕ, Nat.Coprime (a * b₁ * b₂) q₀ →
      ∀ (ℓ : ℤ) (M N R Q U V H Hstar γ : ℝ),
      0 < M → 0 < N → 0 < R → 0 < Q → 0 < U → 0 < V →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      max (1 / 4 + 12 * sieveOmega + 4 * δ + 100 * ε)
        (32 * sieveOmega + 10 * δ + 400 * ε) ≤ γ →
      γ ≤ 1 / 2 - 4 * sieveOmega - 2 * δ - 50 * ε →
      N ≤ C * x ^ (δ + 4 * ε) * R →
      R ≤ C * x ^ (-2 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q →
      R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) → N ≤ x →
      H = x ^ ε * R * Q ^ 2 / M → (q₀ : ℝ) ≤ H →
      x ^ (-δ - 5 * ε) * Q / ((q₀ : ℝ) * H) ≤ C * U →
      U ≤ C * x ^ (-5 * ε) * Q / H →
      x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
      V ≤ C * x ^ (δ + 5 * ε) * H →
      Q / (q₀ : ℝ) ≤ C * U * V → U * V ≤ C * Q / (q₀ : ℝ) →
      (q₀ : ℝ) ≤ C * Q →
      (∀ p ∈ q₀.primeFactors,
        Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (p : ℝ)) →
      ℓ ≠ 0 → |(ℓ : ℝ)| ≤ C * N / R →
      Hstar ≠ 0 → 1 ≤ C * |Hstar| → |Hstar| ≤ C * (H / (q₀:ℝ)) →
      ∀ β : ℕ →₀ ℂ,
      (∀ n ∈ β.support, 0 < n ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ ∧
        1 ≤ ψN ((n : ℝ) / N)) →
      ∀ (c : ℕ × ℕ → ℂ) (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)),
      (∀ t ∈ 𝒜,
        0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
        R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
        U / C ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ C * U ∧
        V / C ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ C * V ∧
        Q / (C * (q₀ : ℝ)) ≤ (t.2.2.2 : ℝ) ∧
        (t.2.2.2 : ℝ) ≤ C * Q / (q₀ : ℝ) ∧
        Q ≤ ((q₀ * t.2.1 * t.2.2.1 : ℕ) : ℝ) ∧
        Q ≤ ((q₀ * t.2.2.2 : ℕ) : ℝ) ∧
        stad_window (N / (x ^ (50 * ε) * H ^ 2)) (x ^ δ) t.1 ∧

        Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
        Nat.Coprime (a * b₁ * b₂) (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2)) →
      (∀ t ∈ 𝒜,
        ‖c (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
        ‖c (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      let Hbound : ℕ := ⌊2 * |Hstar|⌋₊
      let J : Finset ℤ :=
        (Finset.Icc (-(Hbound : ℤ)) (Hbound : ℤ)).filter
          (fun h => 1 ≤ (h : ℝ) / Hstar ∧ (h : ℝ) / Hstar < 2)
      let γβ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖c (q₀ * t.2.1 * t.2.2.1, t.1) *
          star (c (q₀ * t.2.2.2, t.1)) * ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ γβ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              γβ n * star (γβ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
                      a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) *
          x ^ (-3 * ε / 2) := by

  let CSigma : ℝ := max 2 C
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hCCSigma : C ≤ CSigma := le_max_right _ _
  have htwoCSigma : 2 ≤ CSigma := le_max_left _ _
  have hCSigmaone : 1 ≤ CSigma := hC.trans hCCSigma
  have hCSigmapos : 0 < CSigma := hCpos.trans_le hCCSigma
  have hTNpos : 0 < TN := hcN.trans_le hNT
  obtain ⟨KSigma, XSigma, hKSigma, hXSigma, hSigma⟩ :=
    stad_sourceSigmaOne_selected_family_bound_of_deligne hDeligne sieveOmega δ ε CSigma cM TM cN TN
      hω hδ hε hworking (by norm_num at ⊢; exact hsmall) hCSigmaone hcM hMT hcN hNT
      CM (fun _ => 0) CN (fun _ => 0) henvelopes
  obtain ⟨XΓ, hGamma⟩ := Filter.eventually_atTop.mp
    (sourceGamma_uniform_subpower_bound dβ Eβ 1 ε C TN CSigma C C (1 / C) (1 / C)
      C sieveOmega δ ε (by norm_num) hε hCpos.le hTNpos hCSigmapos hCpos hCpos
      (div_pos zero_lt_one hCpos) (div_pos zero_lt_one hCpos) hCpos hω hδ hε)
  refine ⟨C * Real.sqrt KSigma + 1, max XSigma XΓ, ?_, hXSigma.trans (le_max_left _ _), ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hCpos.le (Real.sqrt_nonneg KSigma)) zero_lt_one
  intro x hx q₀ hq₀ hq₀sf a b₁ b₂ hprimitive ℓ M N R Q U V H Hstar γ
    hM hN hR hQ hU hV hMNlo hMNhi hNγ hγlo hγhi hNR hRN hRQlo hRQhi hNx
    hHdef hqH hUlo hUhi hVlo hVhi hUVlo hUVhi hq₀Q hrough hℓ hℓbound
    hHstar hHstarlo hHstarhi β hβ c 𝒜 h𝒜 hc Hbound J γβ P
  have hxSigma : XSigma ≤ x := (le_max_left _ _).trans hx
  have hxΓ : XΓ ≤ x := (le_max_right _ _).trans hx
  have hxe : Real.exp 1 ≤ x := hXSigma.trans hxSigma
  have hxone : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxe
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hqreal : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hHone : 1 ≤ H := le_trans (by exact_mod_cast hq₀ : (1:ℝ) ≤ q₀) hqH
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hp (a : ℝ) : 0 < x ^ a := Real.rpow_pos_of_pos hxpos a
  have hb₁ : Nat.Coprime b₁ q₀ :=
    (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hprimitive).1).2
  have hIntPrimitive : Int.gcd ((a : ℤ) * b₁ * b₂) (q₀ : ℤ) = 1 := by
    have hh : Int.gcd ((a * b₁ * b₂ : ℕ) : ℤ) (q₀ : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hprimitive
    simpa only [Nat.cast_mul] using hh
  have hNlower : x ^ (1 / 4 + 12 * sieveOmega + 4 * δ + 100 * ε) ≤ N := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone ((le_max_left _ _).trans hγlo)
  have hRlower : (1 / C) * x ^ (-δ - 4 * ε) * N ≤ R := by
    calc
      (1 / C) * x ^ (-δ - 4 * ε) * N ≤
          ((1 / C) * x ^ (-δ - 4 * ε)) * (C * x ^ (δ + 4 * ε) * R) :=
        mul_le_mul_of_nonneg_left hNR (by positivity)
      _ = R := by
        rw [show -δ - 4 * ε = -(δ + 4 * ε) by ring, Real.rpow_neg hxpos.le]
        field_simp [hCpos.ne', (hp (δ + 4 * ε)).ne']
  have hGammaFamily : ∀ t ∈ 𝒜,
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.2 ∧ Nat.Coprime t.1 q₀ ∧
      (t.1 : ℝ) ≤ CSigma * R ∧ (t.2.1 : ℝ) ≤ C * U ∧
      ((q₀ * t.2.2.2 : ℕ) : ℝ) ≤ C * Q := by
    intro t ht
    obtain ⟨hr, hu, _, hq₂, _, hrhi, _, huhi, _, _, _, hq₂hi,
      _, _, _, hsf, _⟩ := h𝒜 t ht
    have hrq₀ : Nat.Coprime t.1 q₀ :=
      Nat.coprime_of_squarefree_mul hsf.of_mul_left.of_mul_left.of_mul_left
    refine ⟨hr, hu, hq₂, hrq₀,
      hrhi.trans (mul_le_mul_of_nonneg_right htwoCSigma hR.le), huhi, ?_⟩
    have hh := (le_div_iff₀ hqreal).1 hq₂hi
    simpa only [Nat.cast_mul, mul_comm] using hh
  have hΓ := (hGamma x hxΓ 𝒜 β q₀ b₁ b₂ ℓ M N R Q U hq₀ hb₁
    hM hN hR hQ hU (by simpa only [Real.rpow_one] using hNx) hNlower
    (by simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hMNlo)
    hRlower hRQhi (by rw [show x ^ ε * R * Q ^ 2 / ((q₀:ℝ)*M) = H / (q₀:ℝ) by rw [hHdef]; ring]; exact (one_le_div hqreal).mpr hqH)
    (fun n hn => ⟨(hβ n hn).1, (hβ n hn).2.1⟩)
    (fun n hn => (hβ n hn).2.2.1) hGammaFamily).2
  let Ω := (𝒜 ×ˢ 𝒜).filter (fun p =>
    p.2.1 = p.1.1 ∧ p.2.2.1 = p.1.2.1 ∧ p.2.2.2.2 = p.1.2.2.2)
  let 𝒯 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) := Ω.image (fun p =>
    (p.1.1, p.1.2.1, p.1.2.2.1, p.2.2.2.1, p.1.2.2.2))
  have hTFamily : ∀ t ∈ 𝒯,
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2.1 ∧ 0 < t.2.2.2.2 ∧
      R / CSigma ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ CSigma * R ∧
      U / CSigma ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ CSigma * U ∧
      V / CSigma ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ CSigma * V ∧
      V / CSigma ≤ (t.2.2.2.1 : ℝ) ∧ (t.2.2.2.1 : ℝ) ≤ CSigma * V ∧
      Q / (CSigma * (q₀ : ℝ)) ≤ (t.2.2.2.2 : ℝ) ∧
      (t.2.2.2.2 : ℝ) ≤ CSigma * Q / (q₀ : ℝ) ∧
        stad_window (N / (x ^ (50 * ε) * H ^ 2)) (x ^ δ) t.1 ∧

      Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2.2) ∧
      Squarefree (t.1 * q₀ * t.2.1 * t.2.2.2.1 * t.2.2.2.2) ∧
      Int.gcd ((a : ℤ) * b₁ * b₂)
        ((t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2 : ℕ) : ℤ) = 1 := by
    clear * - h𝒜 hCpos hCSigmaone htwoCSigma hCCSigma hR hU hV hQ hqreal
    intro t ht
    obtain ⟨p, hpΩ, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hpA, hpEq⟩ := Finset.mem_filter.mp hpΩ
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hpA
    rcases p with ⟨⟨r, u, v₁, q₂⟩, ⟨s, w, v₂, z⟩⟩
    change s = r ∧ w = u ∧ z = q₂ at hpEq
    rcases hpEq with ⟨hs, hw, hz⟩
    subst s
    subst w
    subst z
    obtain ⟨hr, hu, hv₁, hq₂, hrlo, hrhi, hulo, huhi, hv₁lo, hv₁hi,
      hq₂lo, hq₂hi, _, _, hdense, hsf₁, hprimitive₁⟩ := h𝒜 _ hp₁
    obtain ⟨_, _, hv₂, _, _, _, _, _, hv₂lo, hv₂hi, _, _, _, _, _,
      hsf₂, hprimitive₂⟩ := h𝒜 _ hp₂
    have hprimitiveV₂ : Nat.Coprime (a * b₁ * b₂) v₂ :=
      hprimitive₂.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left v₂ (r * q₀ * u)) q₂)
    have hfull : Nat.Coprime (a * b₁ * b₂) (r * q₀ * u * v₁ * v₂ * q₂) := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        hprimitive₁.mul_right hprimitiveV₂
    have hfullInt : Int.gcd ((a : ℤ) * b₁ * b₂)
        ((r * q₀ * u * v₁ * v₂ * q₂ : ℕ) : ℤ) = 1 := by
      have hh : Int.gcd ((a * b₁ * b₂ : ℕ) : ℤ)
          ((r * q₀ * u * v₁ * v₂ * q₂ : ℕ) : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact hfull
      simpa only [Nat.cast_mul] using hh
    refine ⟨hr, hu, hv₁, hv₂, hq₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hdense, hsf₁, hsf₂, hfullInt⟩
    · exact (div_le_self hR.le hCSigmaone).trans hrlo
    · exact hrhi.trans (mul_le_mul_of_nonneg_right htwoCSigma hR.le)
    · exact (div_le_div_of_nonneg_left hU.le hCpos hCCSigma).trans hulo
    · exact huhi.trans (mul_le_mul_of_nonneg_right hCCSigma hU.le)
    · exact (div_le_div_of_nonneg_left hV.le hCpos hCCSigma).trans hv₁lo
    · exact hv₁hi.trans (mul_le_mul_of_nonneg_right hCCSigma hV.le)
    · exact (div_le_div_of_nonneg_left hV.le hCpos hCCSigma).trans hv₂lo
    · exact hv₂hi.trans (mul_le_mul_of_nonneg_right hCCSigma hV.le)
    · exact (div_le_div_of_nonneg_left hQ.le (mul_pos hCpos hqreal)
        (mul_le_mul_of_nonneg_right hCCSigma hqreal.le)).trans hq₂lo
    · exact hq₂hi.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCCSigma hQ.le) hqreal.le)
  have hMNloSigma : x / CSigma ≤ M * N :=
    (div_le_div_of_nonneg_left hxpos.le hCpos hCCSigma).trans hMNlo
  have hMNhiSigma : M * N ≤ CSigma * x :=
    hMNhi.trans (mul_le_mul_of_nonneg_right hCCSigma hxpos.le)
  have hNRSigma : N ≤ CSigma * x ^ (δ + 4 * ε) * R :=
    hNR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCCSigma (hp (δ + 4 * ε)).le) hR.le)
  have hRNSigma : R ≤ CSigma * x ^ (-2 * ε) * N :=
    hRN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCCSigma (hp (-2 * ε)).le) hN.le)
  have hRQloSigma : x ^ (1 / 2 - ε) ≤ CSigma * R * Q :=
    hRQlo.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCCSigma hR.le) hQ.le)
  have hRQhiSigma : R * Q ≤ CSigma * x ^ (1 / 2 + 2 * sieveOmega + ε) :=
    hRQhi.trans (mul_le_mul_of_nonneg_right hCCSigma (hp (1 / 2 + 2 * sieveOmega + ε)).le)
  have hUloSigma : x ^ (-δ - 5 * ε) * Q / ((q₀ : ℝ) * H) ≤ CSigma * U :=
    hUlo.trans (mul_le_mul_of_nonneg_right hCCSigma hU.le)
  have hUhiSigma : U ≤ CSigma * x ^ (-5 * ε) * Q / H :=
    hUhi.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCCSigma (hp (-5 * ε)).le) hQ.le) hHpos.le)
  have hVloSigma : x ^ (5 * ε) * H / (q₀ : ℝ) ≤ CSigma * V :=
    hVlo.trans (mul_le_mul_of_nonneg_right hCCSigma hV.le)
  have hVhiSigma : V ≤ CSigma * x ^ (δ + 5 * ε) * H :=
    hVhi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCCSigma (hp (δ + 5 * ε)).le) hHpos.le)
  have hUVloSigma : Q / (q₀ : ℝ) ≤ CSigma * U * V :=
    hUVlo.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCCSigma hU.le) hV.le)
  have hUVhiSigma : U * V ≤ CSigma * Q / (q₀ : ℝ) :=
    hUVhi.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCCSigma hQ.le) hqreal.le)
  have hq₀QSigma : (q₀ : ℝ) ≤ CSigma * Q :=
    hq₀Q.trans (mul_le_mul_of_nonneg_right hCCSigma hQ.le)
  have hℓboundSigma : |(ℓ : ℝ)| ≤ CSigma * N / R :=
    hℓbound.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCCSigma hN.le) hR.le)
  have hHstarloSigma : 1 ≤ CSigma * |Hstar| :=
    hHstarlo.trans (mul_le_mul_of_nonneg_right hCCSigma (abs_nonneg Hstar))
  have hHstarhiSigma : |Hstar| ≤ CSigma * (H / (q₀:ℝ)) :=
    hHstarhi.trans (mul_le_mul_of_nonneg_right hCCSigma (div_pos hHpos hqreal).le)
  have hSigma := hSigma x hxSigma q₀ hq₀ hq₀sf (a : ℤ) (b₁ : ℤ) (b₂ : ℤ) ℓ
    hIntPrimitive M N R Q U V H Hstar γ hM hN hR hQ hU hV
    hMNloSigma hMNhiSigma hNγ hγlo hγhi hNRSigma hRNSigma hRQloSigma hRQhiSigma hHdef hqH
    hUloSigma hUhiSigma hVloSigma hVhiSigma hUVloSigma hUVhiSigma hq₀QSigma hrough hℓ hℓboundSigma
    hHstar hHstarloSigma hHstarhiSigma ψM ψN hψM hψN hsupportM hsupportN hnonneg
    (by intro j t; simpa only [Real.rpow_zero, mul_one] using hderivatives j t)
    𝒯 hTFamily
  have hBasicFamily : ∀ t ∈ 𝒜,
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
      R ≤ (t.1 : ℝ) ∧ Q ≤ ((q₀ * t.2.1 * t.2.2.1 : ℕ) : ℝ) ∧
      Q ≤ ((q₀ * t.2.2.2 : ℕ) : ℝ) := by
    intro t ht
    obtain ⟨hr, hu, hv, hq₂, hrlo, _, _, _, _, _, _, _, hq₁, hq₂orig,
      _, _, _⟩ := h𝒜 t ht
    exact ⟨hr, hu, hv, hq₂, hrlo, hq₁, hq₂orig⟩
  have hBound := opening_band_cauchy 𝒜 β c q₀ a b₁ b₂ ℓ J ψM ψN
    C KSigma x ε cN TN M N R Q U V hq₀ hCpos.le hKSigma.le hxpos hcN hNT
    hM hN hR hQ hU.le hV.le hUVhi hsupportN (fun t => (hnonneg t).2)
    (fun n hn => (hβ n hn).2.2.2) hBasicFamily hc hΓ hSigma
  apply hBound.trans
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM.le)
          hN.le) (Nat.cast_nonneg _)) hqreal.le)
    (Real.rpow_nonneg hxpos.le _)

end PrimeGap186
