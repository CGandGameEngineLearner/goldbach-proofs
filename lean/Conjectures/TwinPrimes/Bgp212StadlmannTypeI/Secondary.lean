import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CorrelationEstimates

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
section
open scoped ContDiff
private theorem fourScale {C cM TM ε : ℝ} (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM) (hε : 0 < ε)
    (x Δ d₀ M H R₁ R₂ : ℝ)
      (hx : 1 ≤ x) (hΔ : 0 < Δ) (hd₀ : 0 < d₀)
      (hM : 0 ≤ M) (hH : 0 ≤ H) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
      (hcenter : Δ / C ≤ d₀)
      (h₁ : M * H / (d₀ * R₁) ≤ C ^ 6 * x ^ ε)
      (h₂ : M * H / (d₀ * R₂) ≤ C ^ 6 * x ^ ε) :
      (x ^ (-5 * ε) * Δ) / d₀ *
          (1 + TM * M * (2 * C * H) / d₀ * (R₁⁻¹ + R₂⁻¹)) ≤
        (C + 4 * TM * C ^ 8) * x ^ (-4 * ε) := by
    clear * - hC hcM hMT hε hx hΔ hd₀ hM hH hR₁ hR₂ hcenter h₁ h₂
    have hCpos : 0 < C := zero_lt_one.trans_le hC
    have hTM : 0 < TM := hcM.trans_le hMT
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hpower : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
    have hratio : Δ / d₀ ≤ C :=
      (div_le_iff₀ hd₀).mpr (by
        have ht := (div_le_iff₀ hCpos).mp hcenter
        nlinarith)
    have hsum :
        TM * M * (2 * C * H) / d₀ * (R₁⁻¹ + R₂⁻¹) ≤
          4 * TM * C ^ 7 * x ^ ε := by
      calc
        _ = 2 * C * TM * (M * H / (d₀ * R₁) + M * H / (d₀ * R₂)) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ 2 * C * TM * (C ^ 6 * x ^ ε + C ^ 6 * x ^ ε) :=
          mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
        _ = _ := by ring
    have hG : 1 + TM * M * (2 * C * H) / d₀ * (R₁⁻¹ + R₂⁻¹) ≤
        (1 + 4 * TM * C ^ 7) * x ^ ε := by
      nlinarith
    have hSratio : (x ^ (-5 * ε) * Δ) / d₀ ≤ C * x ^ (-5 * ε) := by
      rw [mul_div_assoc]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hxpos.le _)
    calc
      _ ≤ (C * x ^ (-5 * ε)) * ((1 + 4 * TM * C ^ 7) * x ^ ε) := by
        exact mul_le_mul hSratio hG (by positivity) (by positivity)
      _ = (C + 4 * TM * C ^ 8) * (x ^ (-5 * ε) * x ^ ε) := by ring
      _ = _ := by rw [← Real.rpow_add hxpos]; congr 2; ring

private theorem periodScale {R₀ Q U V M H C x ε Δ d₀ : ℝ} {r₁ q₀ u₁ q₂ : ℕ}
    (hr : 0 < r₁) (hq : 0 < q₀) (hu : 0 < u₁) (hq₂ : 0 < q₂)
    (hCpos : 0 < C) (hqpos : 0 < (q₀:ℝ)) (hHtimes : H * (q₀:ℝ) * M = x^ε * R₀ * Q ^ 2)
    (hd₀pos : 0 < d₀) (hR : 0 < R₀) (hQ : 0 < Q) (hU : 0 < U) (hV : 0 < V)
    (hΔ : 0 < Δ) (hM : 0 < M) (hHpos : 0 < H) (hx0 : 0 < x)
    (hrΔlo : R₀ / C ≤ (r₁:ℝ) * Δ) (hulo : U / C ≤ (u₁:ℝ))
    (hq₂lo : Q / (C * (q₀:ℝ)) ≤ (q₂:ℝ)) (hUVlo : Q / (q₀:ℝ) ≤ C * U * V)
    (hd₀lo : Δ / C ≤ d₀)
    (v : ℕ) (hv : 0 < v) (hvlo : V / C ≤ (v : ℝ)) :
      M * H / (d₀ * ((r₁ * q₀ * u₁ * v * q₂ : ℕ) : ℝ)) ≤ C ^ 6 * x ^ ε := by

    have hrΔ : R₀ ≤ C * (r₁ : ℝ) * Δ := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using (div_le_iff₀ hCpos).mp hrΔlo
    have hU' : U ≤ C * (u₁ : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hCpos).mp hulo
    have hV' : V ≤ C * (v : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hCpos).mp hvlo
    have hq' : Q ≤ C * (q₀ : ℝ) * (q₂ : ℝ) := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        (div_le_iff₀ (mul_pos hCpos hqpos)).mp hq₂lo
    have hUV' : Q ≤ C * (q₀ : ℝ) * U * V := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using (div_le_iff₀ hqpos).mp hUVlo
    have hd' : Δ ≤ C * d₀ := by
      simpa only [mul_comm] using (div_le_iff₀ hCpos).mp hd₀lo
    have hperiodpos : 0 < ((r₁ * q₀ * u₁ * v * q₂ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        hr hq) hu) hv) hq₂)
    have hlower : R₀ * Q ^ 2 ≤
        C ^ 6 * (q₀ : ℝ) * d₀ * ((r₁ * q₀ * u₁ * v * q₂ : ℕ) : ℝ) := by
      calc
        R₀ * Q ^ 2 = R₀ * Q * Q := by ring
        _ ≤ (C * (r₁ : ℝ) * Δ) * (C * (q₀ : ℝ) * U * V) *
            (C * (q₀ : ℝ) * (q₂ : ℝ)) := by gcongr
        _ ≤ (C * (r₁ : ℝ) * (C * d₀)) *
            (C * (q₀ : ℝ) * (C * (u₁ : ℝ)) * (C * (v : ℝ))) *
            (C * (q₀ : ℝ) * (q₂ : ℝ)) := by gcongr
        _ = _ := by simp only [Nat.cast_mul]; ring
    apply (div_le_iff₀ (mul_pos hd₀pos hperiodpos)).mpr
    apply (mul_le_mul_iff_left₀ hqpos).mp
    calc
      M * H * (q₀ : ℝ) = H * (q₀ : ℝ) * M := by ring
      _ = x ^ ε * R₀ * Q ^ 2 := hHtimes
      _ ≤ x ^ ε * (C ^ 6 * (q₀ : ℝ) * d₀ *
          ((r₁ * q₀ * u₁ * v * q₂ : ℕ) : ℝ)) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hlower (Real.rpow_nonneg hx0.le ε)
      _ = (C ^ 6 * x ^ ε * (d₀ * ((r₁ * q₀ * u₁ * v * q₂ : ℕ) : ℝ))) *
          (q₀ : ℝ) := by ring
open Classical in
def stad_subgoal (m r₁ q₀ u₁ v₁ v₂ q₂ a b₁ b₂ J₀ : ℕ) [NeZero q₀] (A B : Fin m)
    (ℓ : ℤ) (E : ZMod q₀ → Finset (ZMod q₀)) (ψM ψN ψD : ℝ → ℝ)
    (M N V H Hstar Δ d₀ K x ε Bsave cD TD : ℝ) (CDpoly EDpoly : ℕ → ℕ → ℝ) : Prop :=
        let Δ₁ : ℝ := x ^ (-5 * ε) * Δ
        let g : ℕ := Nat.gcd v₁ v₂
        let κ : ℝ := max 1 (x ^ (5 * ε) * H / V)
        let Hbound : ℕ := ⌊2 * |Hstar|⌋₊
        let J : Finset ℤ :=
          (Finset.Icc (-(Hbound : ℤ)) (Hbound : ℤ)).filter
            (fun h => 1 ≤ (h : ℝ) / Hstar ∧ (h : ℝ) / Hstar < 2)
        let φ : ℤ × ℤ → ℤ := fun h =>
          h.1 * ((v₂ / g : ℕ) : ℤ) - h.2 * ((v₁ / g : ℕ) : ℤ)
        let L : Finset ℤ := ((J ×ˢ J).image φ).erase 0
        let Dmax : ℕ := ⌊d₀ + TD * Δ₁⌋₊
        let D : Finset ℕ := Finset.Icc 1 Dmax
        let supported : ℤ → ℕ := fun y =>
          ∏ p ∈ m.primeFactors, p ^ y.natAbs.factorization p
        let W : Finset ℕ := D.filter (fun w => Squarefree w ∧ Nat.Coprime w m)
        let W₂ : Finset ℕ := L.image supported
        let Ys : Finset ℤ := L.image (fun y =>
          Int.sign y * ((2 ^ Nat.log 2 y.natAbs : ℕ) : ℤ))
        let WW : Finset (ℕ × ℕ) := W.biUnion (fun w₁ =>
          (w₁.divisors.filter (fun w₀ => w₀ * w₁ ≤ Dmax)).image (fun w₀ => (w₀, w₁)))
        let P₃ : Finset ((ℕ × ℕ) × ℕ × ℤ × ℕ) :=
          WW ×ˢ W₂ ×ˢ Ys ×ˢ Finset.range (J₀ + 1)
        let maxSigmaThree : ℝ :=
          ((P₃.sup (fun p => Real.toNNReal
            (sourceSigmaThree m r₁ q₀ u₁ v₁ v₂ q₂ p.1.1 p.1.2 p.2.1
              (A.val : ℤ) (B.val : ℤ) ℓ E L ψN ψD
              N Δ₁ d₀ (p.2.2.1 : ℝ) p.2.2.2)) : NNReal) : ℝ)
        (∀ j ≤ J₀,
          ContDiff ℝ ∞ (fun t : ℝ => ψD t * t ^ j) ∧
          Function.support (fun t : ℝ => ψD t * t ^ j) ⊆ Set.Icc cD TD ∧
          (∀ t : ℝ, 0 ≤ ψD t * t ^ j) ∧
          ∀ (k : ℕ) (t : ℝ),
            |iteratedDeriv k (fun u : ℝ => ψD u * u ^ j) t| ≤
              CDpoly j k * (Real.log x) ^ EDpoly j k) ∧

        sourceSigmaTwo J ψM (fun t => ψN (t / N)) ψD M Δ₁ d₀
          r₁ q₀ u₁ v₁ v₂ q₂ a b₁ b₂ ℓ ≤
            K * x ^ (7 * ε / 2) * (g : ℝ) * κ * Δ * Real.sqrt maxSigmaThree +
              K * x ^ (-Bsave)

open Classical in
def stad_inputs (m r₁ q₀ u₁ v₁ v₂ q₂ a b₁ b₂ J₀ : ℕ) [NeZero q₀] (A B : Fin m)
    (ℓ : ℤ) (E : ZMod q₀ → Finset (ZMod q₀)) (sieveOmega δ ε C Bsave cM TM cN TN cD TD x K : ℝ)
    (CM EM CN EN CD ED : ℕ → ℝ) (CDpoly EDpoly : ℕ → ℕ → ℝ) : Prop :=
        ∀ M N R₀ Q U V H Hstar Δ d₀ γ : ℝ,
        0 < M → 0 < N → 0 < R₀ → 0 < Q → 0 < U → 0 < V → 0 < Δ →
        x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
        max (1 / 4 + 12 * sieveOmega + 4 * δ + 100 * ε)
            (32 * sieveOmega + 10 * δ + 400 * ε) ≤ γ →
        γ ≤ 1 / 2 - 4 * sieveOmega - 2 * δ - 50 * ε →
        N ≤ C * x ^ (δ + 4 * ε) * R₀ →
        R₀ ≤ C * x ^ (-2 * ε) * N →
        x ^ (1 / 2 - ε) ≤ C * R₀ * Q →
        R₀ * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        H = x ^ ε * R₀ * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
        x ^ (-δ - 5 * ε) * Q / ((q₀ : ℝ)^2 * H) ≤ C * U →
        U ≤ C * x ^ (-5 * ε) * Q / ((q₀ : ℝ) * H) →
        x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
        V ≤ C * x ^ (δ + 5 * ε) * ((q₀ : ℝ) * H) →
        Q / (q₀ : ℝ) ≤ C * U * V → U * V ≤ C * Q / (q₀ : ℝ) →
        R₀ / C ≤ (r₁ : ℝ) * Δ → (r₁ : ℝ) * Δ ≤ C * R₀ →
        U / C ≤ (u₁ : ℝ) → (u₁ : ℝ) ≤ C * U →
        V / C ≤ (v₁ : ℝ) → (v₁ : ℝ) ≤ C * V →
        V / C ≤ (v₂ : ℝ) → (v₂ : ℝ) ≤ C * V →
        Q / (C * (q₀ : ℝ)) ≤ (q₂ : ℝ) → (q₂ : ℝ) ≤ C * Q / (q₀ : ℝ) →
        (q₀ : ℝ) ≤ C * Q →
        (∀ p ∈ q₀.primeFactors, Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (p : ℝ)) →
        N ≤ C * x ^ (δ + 50 * ε) * ((q₀ : ℝ) * H) ^ 2 * Δ →
        Δ ≤ C * N / (x ^ (50 * ε) * H ^ 2) →
        Δ / C ≤ d₀ → d₀ ≤ C * Δ →
        ℓ ≠ 0 → |(ℓ : ℝ)| ≤ C * N / R₀ →
        Hstar ≠ 0 → 1 ≤ C * |Hstar| → |Hstar| ≤ C * H →
        ∀ ψM ψN ψD : ℝ → ℝ,
        ContDiff ℝ ∞ ψM → ContDiff ℝ ∞ ψN → ContDiff ℝ ∞ ψD →
        Function.support ψM ⊆ Set.Icc cM TM →
        Function.support ψN ⊆ Set.Icc cN TN →
        Function.support ψD ⊆ Set.Icc cD TD →
        (∀ t : ℝ, 0 ≤ ψM t ∧ 0 ≤ ψN t ∧ 0 ≤ ψD t) →
        (∀ (j : ℕ) (t : ℝ),
          |iteratedDeriv j ψM t| ≤ CM j * (Real.log x) ^ EM j ∧
          |iteratedDeriv j ψN t| ≤ CN j * (Real.log x) ^ EN j ∧
          |iteratedDeriv j ψD t| ≤ CD j * (Real.log x) ^ ED j) →
        stad_subgoal m r₁ q₀ u₁ v₁ v₂ q₂ a b₁ b₂ J₀ A B ℓ E ψM ψN ψD
          M N V H Hstar Δ d₀ K x ε Bsave cD TD CDpoly EDpoly

open Classical in
theorem stad_sourceSigmaTwo_uniform_secondary_reduction
    (sieveOmega δ ε C Bsave cM TM cN TN cD TD : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hworking : 72 * sieveOmega + 24 * δ < 1) (hsmall : ε < δ / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hC : 1 ≤ C) (hBsave : 0 < Bsave)
    (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN)
    (hcD : 0 < cD) (hDT : cD ≤ TD)
    (CM EM CN EN CD ED : ℕ → ℝ)
    (henvelopes : ∀ j : ℕ, 0 ≤ CM j ∧ 0 ≤ CN j ∧ 0 ≤ CD j) :
    ∃ J₀ : ℕ, ∃ CDpoly EDpoly : ℕ → ℕ → ℝ,
      (∀ j k : ℕ, 0 ≤ CDpoly j k) ∧
      ∃ K X₀ : ℝ, 0 < K ∧ Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (r₁ q₀ u₁ v₁ v₂ q₂ a b₁ b₂ : ℕ)
        (hpos : 0 < r₁ ∧ 0 < q₀ ∧ 0 < u₁ ∧ 0 < v₁ ∧ 0 < v₂ ∧ 0 < q₂)
        (_ : Squarefree (r₁ * q₀ * u₁ * Nat.lcm v₁ v₂ * q₂))
        (_ : Nat.Coprime (r₁ * q₀ * u₁ * v₁ * v₂ * q₂) (a * b₁ * b₂))
        (ℓ : ℤ),
      let m : ℕ := r₁ * q₀ * u₁ * Nat.lcm v₁ v₂ * q₂
      letI : NeZero q₀ := ⟨ne_of_gt hpos.2.1⟩
      let E : ZMod q₀ → Finset (ZMod q₀) := fun r =>
        if IsUnit r then Finset.univ.filter (fun n =>
          IsUnit (n * (n + (ℓ : ZMod q₀) * r * (r₁ : ZMod q₀))) ∧
          (b₁ : ZMod q₀) * n⁻¹ =
            (b₂ : ZMod q₀) * (n + (ℓ : ZMod q₀) * r * (r₁ : ZMod q₀))⁻¹)
        else ∅
      ∃ A B : Fin m,
        (A.val : ZMod r₁) = (a : ZMod r₁) ∧
        (A.val : ZMod (q₀ * u₁ * Nat.lcm v₁ v₂)) =
          (b₁ : ZMod (q₀ * u₁ * Nat.lcm v₁ v₂)) ∧
        (A.val : ZMod q₂) = (b₂ : ZMod q₂) ∧
        (B.val : ZMod r₁) = 0 ∧
        (B.val : ZMod (q₀ * u₁ * Nat.lcm v₁ v₂)) = 0 ∧
        (B.val : ZMod q₂) = ((ℓ * (r₁ : ℤ)) : ZMod q₂) ∧
        Nat.Coprime A.val m ∧
        (∀ r : ZMod q₀, (E r).card ≤ Int.gcd (q₀ : ℤ) ℓ) ∧
        (∀ r : ZMod q₀, ¬IsUnit r → E r = ∅) ∧
        (∀ d : ℕ, Nat.Coprime d q₀ → ∀ n : ℤ,
          sourceCompatibility (d * r₁) q₀ b₁ b₂ ℓ n =
            if (n : ZMod q₀) ∈ E (d : ZMod q₀) then 1 else 0) ∧
        stad_inputs m r₁ q₀ u₁ v₁ v₂ q₂ a b₁ b₂ J₀ A B ℓ E
          sieveOmega δ ε C Bsave cM TM cN TN cD TD x K CM EM CN EN CD ED CDpoly EDpoly
:= by
  have hFourScale := fourScale hC hcM hMT hε

  have hεbound : ε < 1 / 1000 := by
    have hδone : δ < 1 := by linarith
    try norm_num at hsmall
    exact hsmall.trans ((div_lt_div_of_pos_right hδone (by positivity)).trans_le
      (by norm_num))
  obtain ⟨CDpoly, EDpoly, hCDpoly, hpolyBound⟩ :=
    sourceSecondary_polynomial_profile_envelopes
      cD TD hcD CD ED (fun j => (henvelopes j).2.2)
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ((2 * Bsave + 1000) / ε)
  obtain ⟨CF, hCF, hTaylor⟩ := sourcePhi_fourfold_common_cutoff_taylor.{0} J₀
  let KS : ℝ := C + 4 * TM * C ^ 8
  let KF : ℝ := CF * (TM * CM 0) ^ 4 * KS ^ J₀
  let K : ℝ := 1 + KF * (1 + 4 * C ^ 2) ^ 2
  let KR : ℝ := CF * TM ^ 4 * (TD * KS) ^ (J₀ + 1)
  have hTMpos : 0 < TM := hcM.trans_le hMT
  have hTDpos : 0 < TD := hcD.trans_le hDT
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hKS : 1 ≤ KS := by
    exact hC.trans (le_add_of_nonneg_right (by positivity))
  have hKone : 1 ≤ K := by
    exact le_add_of_nonneg_right (by dsimp only [KF]; positivity)
  have hK : 0 < K := zero_lt_one.trans_le hKone
  have hJlarge : 2 * Bsave + 1000 < ε * (J₀ : ℝ) := by
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hJ₀
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (sourceSecondary_uniform_loss_packet
      ε (CM 0) (EM 0) (CN 0) (EN 0) (CD 0) (ED 0) K KR C TD J₀ hε)
  let X₀ : ℝ := max (max (Real.exp 1) X) (max 3 (max C (max TN TD)))
  have hX₀ : Real.exp 1 ≤ X₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨J₀, CDpoly, EDpoly, hCDpoly, K, X₀, hK, hX₀, ?_⟩
  intro x hx r₁ q₀ u₁ v₁ v₂ q₂ a b₁ b₂ hpos hsq hprim ℓ m E
  have hxX : X ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxe : Real.exp 1 ≤ x := hX₀.trans hx
  obtain ⟨hx3, hCx, hTNx, hTDx⟩ := by
    simpa only [max_le_iff] using ((le_max_right _ _).trans hx)
  have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 3).trans hx3
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  have valueshW₂x := hX x hxX
  have hW₂x := valueshW₂x.2.1
  have hTaux := valueshW₂x.2.2.1
  have hlogFx := valueshW₂x.2.2.2.1
  have hCMx := valueshW₂x.2.2.2.2.1
  have hCNx := valueshW₂x.2.2.2.2.2.1
  have hCDx := valueshW₂x.2.2.2.2.2.2.1
  have hCDsmall := valueshW₂x.2.2.2.2.2.2.2.1
  have hDSmall := valueshW₂x.2.2.2.2.2.2.2.2.1
  have hKRSmall := valueshW₂x.2.2.2.2.2.2.2.2.2.1
  have hFinalSmall := valueshW₂x.2.2.2.2.2.2.2.2.2.2.1
  have hKSmall := valueshW₂x.2.2.2.2.2.2.2.2.2.2.2.1
  have hDyadicX := valueshW₂x.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHarmonicX := valueshW₂x.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨A, B, hAr, hAW, hAq, hBr, hBW, hBq, hAcop, hEcard, hEempty, hCompat⟩ :=
    sourceSecondary_crt_and_compatibility_family
      r₁ q₀ u₁ v₁ v₂ q₂ a b₁ b₂ hpos hsq hprim ℓ
  refine ⟨A, B, hAr, hAW, hAq, hBr, hBW, hBq, hAcop, hEcard, hEempty, hCompat, ?_⟩
  unfold stad_inputs
  intro M N R₀ Q U V H Hstar Δ d₀ γ hM hN hR hQ hU hV hΔ hMNlo hMNhi
    hNpow hγlo hγhi hRlo hRhi hRQlo hRQhi hHdef hHone hUlo hUhi hVlo hVhi
    hUVlo hUVhi hrΔlo hrΔhi hulo huhi hv₁lo hv₁hi hv₂lo hv₂hi hq₂lo hq₂hi
    hq₀hi hq₀rough hΔlo hΔhi hd₀lo hd₀hi hℓne hℓhi hHsne hHslo hHshi
    ψM ψN ψD hψM hψN hψD hsM hsN hsD hnprofiles hbprofiles
  unfold stad_subgoal
  intro Δ₁ g κ Hbound J φ L Dmax D supported W W₂ Ys WW P₃ maxSigmaThree
  let Freq : Finset (ℤ × ℤ) := (J ×ˢ J).filter
    (fun h => h.1 * (v₂ : ℤ) ≠ h.2 * (v₁ : ℤ))
  let I : Finset ℤ := Finset.Icc ⌈cN * N⌉ ⌊TN * N⌋
  let Blocks : Finset (ℕ × ℕ × ℤ) := W ×ˢ W₂ ×ˢ Ys
  let Ypairs : ℕ → ℕ → ℤ → Finset (ℤ × ℤ) := fun w₁ w₂ Y =>
    (L ×ˢ L).filter (fun p =>
      1 ≤ (p.1 : ℝ) / (Y : ℝ) ∧ (p.1 : ℝ) / (Y : ℝ) < 2 ∧
      1 ≤ (p.2 : ℝ) / (Y : ℝ) ∧ (p.2 : ℝ) / (Y : ℝ) < 2 ∧
      (w₁ : ℤ) ∣ p.1 ∧ (w₁ : ℤ) ∣ p.2 ∧
      supported p.1 = w₂ ∧ supported p.2 = w₂)
  let Fblock : ℕ → ℕ → ℤ → Finset (ℤ × ℤ) := fun w₁ w₂ Y =>
    Freq.filter (fun h =>
      (w₁ : ℤ) ∣ φ h ∧ supported (φ h) = w₂ ∧
      1 ≤ (φ h : ℝ) / (Y : ℝ) ∧ (φ h : ℝ) / (Y : ℝ) < 2)
  let R₁ : ℕ := r₁ * q₀ * u₁ * v₁ * q₂
  let R₂ : ℕ := r₁ * q₀ * u₁ * v₂ * q₂
  let Four : (ℤ × ℤ) → (ℤ × ℤ) → ℝ → ℂ := fun h h' d =>
    sourcePhiRealFactor ψM M R₁ h.1 d *
      star (sourcePhiRealFactor ψM M R₂ h.2 d) *
      star (sourcePhiRealFactor ψM M R₁ h'.1 d) *
      sourcePhiRealFactor ψM M R₂ h'.2 d
  let coeff : (ℤ × ℤ) → (ℤ × ℤ) → ℕ → ℂ := fun h h' j =>
    (Δ₁ ^ j / (j.factorial : ℝ)) • iteratedDeriv j (Four h h') d₀
  let Γ : ℕ → ℤ → ℤ → ℂ := fun j y y' =>
    ∑ h ∈ Freq.filter (fun h => φ h = y),
      ∑ h' ∈ Freq.filter (fun h' => φ h' = y'), coeff h h' j
  let kernel : ℕ → ℕ → ℤ → ℤ → ℂ := fun w₁ d y y' =>
    ∑ n ∈ I, ∑ n' ∈ I,
      sourceSecondaryPairTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₁
        (A.val : ℤ) (B.val : ℤ) ℓ E ψN N y y' ⊤ d n n'
  let energyTerm : ℕ → ℕ → ℤ → ℕ → ℂ := fun w₁ w₂ Y d =>
    if w₁ ∣ d ∧ Nat.Coprime (d / w₁) w₁ then
      (ψD (((d : ℝ) - d₀) / Δ₁) : ℂ) *
        ∑ h ∈ Fblock w₁ w₂ Y, ∑ h' ∈ Fblock w₁ w₂ Y,
          if Int.gcd ((d / w₁ : ℕ) : ℤ)
              (((m : ℤ) * φ h * φ h') / (w₁ : ℤ) ^ 2) = 1 then
            kernel w₁ d (φ h) (φ h') * Four h h' (d : ℝ)
          else 0
    else 0
  let energy : ℕ → ℕ → ℤ → ℂ := fun w₁ w₂ Y =>
    ∑ d ∈ D, energyTerm w₁ w₂ Y d
  let remainder : ℕ → ℕ → ℤ → ℕ → ℂ := fun w₁ w₂ Y d =>
    if w₁ ∣ d ∧ Nat.Coprime (d / w₁) w₁ then
      (ψD (((d : ℝ) - d₀) / Δ₁) : ℂ) *
        ∑ h ∈ Fblock w₁ w₂ Y, ∑ h' ∈ Fblock w₁ w₂ Y,
          if Int.gcd ((d / w₁ : ℕ) : ℤ)
              (((m : ℤ) * φ h * φ h') / (w₁ : ℤ) ^ 2) = 1 then
            kernel w₁ d (φ h) (φ h') *
              (Four h h' (d : ℝ) -
                ∑ j ∈ Finset.range (J₀ + 1),
                  ((((d : ℝ) - d₀) / Δ₁) ^ j : ℝ) • coeff h h' j)
          else 0
    else 0
  let expansion : ℕ → ℕ → ℤ → ℂ := fun w₁ w₂ Y =>
    ∑ j ∈ Finset.range (J₀ + 1), ∑ w₀ ∈ w₁.divisors,
      (ArithmeticFunction.moebius w₀ : ℂ) *
        ∑ p ∈ Ypairs w₁ w₂ Y, Γ j p.1 p.2 *
          ∑ d ∈ D,
            sourceSecondaryDTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₀ w₁
              (A.val : ℤ) (B.val : ℤ) ℓ E ψN ψD N Δ₁ d₀ j p.1 p.2 ⊤ d
  let maxEnergy : ℝ :=
    ((Blocks.sup (fun b => Real.toNNReal (energy b.1 b.2.1 b.2.2).re) : NNReal) : ℝ)
  let sigmaTwoTerm : ℕ → ℝ := fun d =>
    if Squarefree d ∧ Nat.Coprime d m then
      ψD (((d : ℝ) - d₀) / Δ₁) *
        ‖sourceDispersionFrequencyBlock Freq ψM (fun t => ψN (t / N)) M
          (d * r₁) q₀ u₁ v₁ v₂ q₂ a b₁ b₂ ℓ‖
    else 0
  have hmpos : 0 < m := Nat.pos_of_ne_zero hsq.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := Nat.cast_pos.mpr hpos.2.1
  have hqone : (1 : ℝ) ≤ q₀ := by exact_mod_cast hpos.2.1
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hγzero : 0 ≤ γ := by
    have hg := (le_max_left _ _).trans hγlo
    linarith only [hg, hω, hδ, hε]
  have hγone : γ ≤ 1 := by linarith only [hγhi, hω, hδ, hε]
  have hNlower : 1 ≤ N := by rw [hNpow]; exact Real.one_le_rpow hx1 hγzero
  have hNupper : N ≤ x := by
    rw [hNpow]
    exact Real.rpow_le_self_of_one_le hx1 hγone
  have hMNlower : x ≤ C * M * N := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      (div_le_iff₀ hCpos).mp hMNlo
  have hRweak : R₀ ≤ C * N := by
    calc
      R₀ ≤ C * x ^ (-2 * ε) * N := hRhi
      _ ≤ C * 1 * N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) hCpos.le)
          (zero_le_one.trans hNlower)
      _ = C * N := by ring
  have hHtimes : H * (q₀ : ℝ) * M = x ^ ε * R₀ * Q ^ 2 := by
    rw [hHdef]
    field_simp [hqpos.ne', hM.ne']
  have hBpos : 0 < (q₀:ℝ)*H := mul_pos hqpos hHpos
  have hUweak : U * ((q₀:ℝ)*H) ≤ C * Q := by
    calc
      U * ((q₀:ℝ)*H) ≤ C * x ^ (-5 * ε) * Q := (le_div_iff₀ hBpos).mp hUhi
      _ ≤ C * 1 * Q :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) hCpos.le)
          hQ.le
      _ = _ := by ring
  have hΔweak : Δ ≤ C * N := by
    have hp : 1 ≤ x ^ (50 * ε) := Real.one_le_rpow hx1 (by positivity)
    have hden : 1 ≤ x ^ (50 * ε) * H ^ 2 :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hHone)
    exact (le_mul_of_one_le_right hΔ.le hden).trans
      ((le_div_iff₀ (zero_lt_one.trans_le hden)).mp hΔhi)
  let HH := (q₀:ℝ) * H
  have hB : 1 ≤ HH := one_le_mul_of_one_le_of_one_le hqone hHone
  have hBtimes : HH * 1 * M = x ^ ε * R₀ * Q ^ 2 := by
    simpa only [mul_one,HH,mul_comm H (q₀:ℝ)] using hHtimes
  have hQhi : 1 ≤ C * Q := hqone.trans hq₀hi
  have valueshQupper := sourceSecondary_coarse_parameter_bounds
      sieveOmega δ ε C hω hδ hε hworking hC hεbound
      x M N R₀ Q U V HH Δ r₁ 1 u₁ v₁ v₂ q₂
      hx3 hCx hM hNlower hNupper hR hQ hU hV hB hΔ
      (Nat.cast_nonneg _) le_rfl (Nat.cast_nonneg _) hMNlower hMNhi hRlo hRweak
      hRQhi hBtimes hUweak hVhi hΔlo hΔweak hrΔhi hQhi huhi hv₁hi hv₂hi
      (by simpa only [mul_one] using hq₂hi.trans (div_le_self (by positivity) hqone))
  have hQupper := valueshQupper.2.2.2.2.1
  have hBupper := valueshQupper.2.2.2.2.2.1
  have hΔupper := valueshQupper.2.2.2.2.2.2.2.2.1
  have hrupper := valueshQupper.2.2.2.2.2.2.2.2.2.2.1
  have huupper := valueshQupper.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvupper := valueshQupper.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv'upper := valueshQupper.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq'upper := valueshQupper.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hHupper : H ≤ x ^ (12:ℕ) := (le_mul_of_one_le_left hHpos.le hqone).trans hBupper
  have hqupper : (q₀:ℝ) ≤ x ^ (5:ℕ) := hq₀hi.trans ((mul_le_mul hCx hQupper hQ.le hx0.le).trans_eq (by ring))
  have hΔ₁pos : 0 < Δ₁ := mul_pos (Real.rpow_pos_of_pos hx0 _) hΔ
  have hΔ₁le : Δ₁ ≤ Δ := by
    calc
      Δ₁ = x ^ (-5 * ε) * Δ := rfl
      _ ≤ 1 * Δ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) hΔ.le
      _ = Δ := one_mul _
  have hd₀pos : 0 < d₀ := (div_pos hΔ hCpos).trans_le hd₀lo
  have valueshDmax := sourceSecondary_literal_support_census
      x C H Hstar Δ Δ₁ d₀ TD r₁ q₀ u₁ v₁ v₂ q₂
      hx3 hC hCx hTDx hΔ hΔ₁pos hd₀pos hTDpos hΔ₁le hd₀hi hΔupper
      hHpos.le hHupper hHshi hpos.2.2.2.1 hpos.2.2.2.2.1
      hrupper hqupper huupper hvupper hv'upper hq'upper
  have hDmax := valueshDmax.1
  have hDsize := valueshDmax.2.1
  have hDhundred := valueshDmax.2.2.1
  have hmBound := valueshDmax.2.2.2.1
  have hφmem := valueshDmax.2.2.2.2.1
  have hHbound := valueshDmax.2.2.2.2.2.1
  have hJdata := valueshDmax.2.2.2.2.2.2.1
  have hFreqcard := valueshDmax.2.2.2.2.2.2.2.1
  have hLdata := valueshDmax.2.2.2.2.2.2.2.2
  have hfin := sourceSecondary_literal_finite_support m r₁ q₀ u₁ v₁ v₂ q₂ a b₁ b₂
    (A.val : ℤ) (B.val : ℤ) ℓ E J L ψM ψN ψD M N Δ₁ d₀ cN TN cD TD
    hN hΔ₁pos hd₀pos.le hcN hNT hcD hDT hsN hsD
  have hexpansion := sourceSecondary_signed_mobius_expansion
    J₀ Dmax m r₁ q₀ u₁ v₁ v₂ q₂ A B ℓ E ψN ψD N Δ₁ d₀
    Freq L φ I Four coeff hφmem
      (fun w₁ y y' T d => (hfin.1 w₁ y y' T d).2.2.tsum_eq)
  have hWsubset : W ⊆ Finset.Icc 1 Dmax := Finset.filter_subset _ _
  have hPeriodScale := periodScale hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.2.2
    hCpos hqpos hHtimes hd₀pos hR hQ hU hV hΔ hM hHpos hx0 hrΔlo hulo hq₂lo hUVlo hd₀lo

  let ST : ℝ := Δ₁ / d₀ *
    (1 + TM * M * (2 * C * H) / d₀ * ((R₁ : ℝ)⁻¹ + (R₂ : ℝ)⁻¹))
  have hR₁pos : 0 < R₁ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpos.1 hpos.2.1)
      hpos.2.2.1) hpos.2.2.2.1) hpos.2.2.2.2.2
  have hR₂pos : 0 < R₂ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpos.1 hpos.2.1)
      hpos.2.2.1) hpos.2.2.2.2.1) hpos.2.2.2.2.2
  have hST : ST ≤ KS * x ^ (-4 * ε) := hFourScale x Δ d₀ M H R₁ R₂
    hx1 hΔ hd₀pos hM.le hHpos.le (Nat.cast_pos.mpr hR₁pos) (Nat.cast_pos.mpr hR₂pos)
    hd₀lo (hPeriodScale v₁ hpos.2.2.2.1 hv₁lo) (hPeriodScale v₂ hpos.2.2.2.2.1 hv₂lo)
  have hMzero (t : ℝ) : |ψM t| ≤ CM 0 * (Real.log x) ^ EM 0 := by
    simpa only [iteratedDeriv_zero] using (hbprofiles 0 t).1
  have hNzero (t : ℝ) : |ψN t| ≤ CN 0 * (Real.log x) ^ EN 0 := by
    simpa only [iteratedDeriv_zero] using (hbprofiles 0 t).2.1
  have hDzero (t : ℝ) : |ψD t| ≤ CD 0 * (Real.log x) ^ ED 0 := by
    simpa only [iteratedDeriv_zero] using (hbprofiles 0 t).2.2
  obtain ⟨hCoeff, hGammaBound, hRemainder⟩ :=
    sourceSecondary_fourfold_taylor_certificate
      J₀ Dmax Hbound m r₁ q₀ u₁ v₁ v₂ q₂ A B ℓ E
      CF KS x C ε Bsave cM TM cN TN cD TD M N H V Δ₁ d₀ (CM 0) (EM 0)
      hCF hKS hxe hC hε hBsave hM hN hHpos.le hV hΔ₁pos hd₀pos
      hcM hMT hcN hNT hcD hDT (henvelopes 0).1 hmpos hpos hTNx hNupper
      ψM ψN ψD hsM hsD hMzero hCMx
      (fun t => (hNzero t).trans hCNx) (fun t => (hDzero t).trans hCDx)
      J (fun h hh => ⟨(Finset.mem_filter.mp hh).1, (hJdata h hh).2⟩)
      hHbound hv₁lo hlogFx hJlarge hTaylor hFreqcard hST hDsize hKRSmall
  let sigma3 (w₀ w₁ w₂ : ℕ) (Y : ℤ) (j : ℕ) : ℝ :=
    sourceSigmaThree m r₁ q₀ u₁ v₁ v₂ q₂ w₀ w₁ w₂
      (A.val : ℤ) (B.val : ℤ) ℓ E L ψN ψD N Δ₁ d₀ (Y : ℝ) j
  have hSigma3Finite (w₀ w₁ w₂ : ℕ) (Y : ℤ) (j : ℕ) :
      sigma3 w₀ w₁ w₂ Y j = ∑ yy ∈ Ypairs w₁ w₂ Y,
        ‖∑ d ∈ D, sourceSecondaryDTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₀ w₁
          (A.val : ℤ) (B.val : ℤ) ℓ E ψN ψD N Δ₁ d₀ j yy.1 yy.2 ⊤ d‖ :=
    hfin.2.2.2.2 w₀ w₁ w₂ (Y : ℝ) j
  have hMaxSigma3 : 0 ≤ maxSigmaThree := NNReal.coe_nonneg _
  have hSigma3Le (w₀ w₁ w₂ : ℕ) (Y : ℤ) (j : ℕ)
      (hp : ((w₀, w₁), w₂, Y, j) ∈ P₃) : sigma3 w₀ w₁ w₂ Y j ≤ maxSigmaThree := by
    have hs := Finset.le_sup (f := fun p => Real.toNNReal
      (sigma3 p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)) hp
    have hr := Real.toNNReal_le_iff_le_coe.mp hs
    exact hr
  have hDtermOut (w₀ w₁ : ℕ) (j : ℕ) (y y' : ℤ) (d : ℕ) (hd : d ∈ D)
      (hlarge : Dmax < w₀ * w₁) :
      sourceSecondaryDTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₀ w₁
        (A.val : ℤ) (B.val : ℤ) ℓ E ψN ψD N Δ₁ d₀ j y y' ⊤ d = 0 := by
    have hnot : ¬w₀ * w₁ ∣ d := by
      intro hdiv
      have he := Nat.le_of_dvd (Finset.mem_Icc.mp hd).1 hdiv
      exact (not_le_of_gt hlarge) (he.trans (Finset.mem_Icc.mp hd).2)
    simp only [sourceSecondaryDTerm, hnot, false_and, and_false, ite_false]
  have hSigma3Out (w₀ w₁ w₂ : ℕ) (Y : ℤ) (j : ℕ) (hlarge : Dmax < w₀ * w₁) :
      sigma3 w₀ w₁ w₂ Y j = 0 := by
    rw [hSigma3Finite]
    apply Finset.sum_eq_zero
    intro p _
    rw [show (∑ d ∈ D, sourceSecondaryDTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₀ w₁
      (A.val : ℤ) (B.val : ℤ) ℓ E ψN ψD N Δ₁ d₀ j p.1 p.2 ⊤ d) = 0 from
      Finset.sum_eq_zero (fun d hd => hDtermOut w₀ w₁ j p.1 p.2 d hd hlarge), norm_zero]
  have hSigma3Block (b : ℕ × ℕ × ℤ) (hb : b ∈ Blocks) (w₀ : ℕ)
      (hw₀ : w₀ ∈ b.1.divisors) (j : ℕ) (hj : j ≤ J₀) :
      sigma3 w₀ b.1 b.2.1 b.2.2 j ≤ maxSigmaThree := by
    by_cases hsmall : w₀ * b.1 ≤ Dmax
    · apply hSigma3Le
      obtain ⟨hw₁, hw₂Y⟩ := Finset.mem_product.mp hb
      obtain ⟨hw₂, hY⟩ := Finset.mem_product.mp hw₂Y
      have hww : (w₀, b.1) ∈ WW := Finset.mem_biUnion.mpr
        ⟨b.1, hw₁, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw₀, hsmall⟩)⟩
      exact Finset.mem_product.mpr ⟨hww, Finset.mem_product.mpr
        ⟨hw₂, Finset.mem_product.mpr ⟨hY, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)⟩⟩⟩
    · rw [hSigma3Out _ _ _ _ _ (lt_of_not_ge hsmall)]
      exact hMaxSigma3
  have hExpansionBound (b : ℕ × ℕ × ℤ) (hb : b ∈ Blocks) :
      ‖expansion b.1 b.2.1 b.2.2‖ ≤
        K * (J₀ + 1) * x ^ (3 * ε / 2) * ((g : ℝ) * κ) ^ 2 * maxSigmaThree := by
    clear * - hGammaBound hSigma3Finite hSigma3Block hTaux hWsubset hDhundred
      hx0 hK hMaxSigma3 hε hb
    have hw : b.1 ∈ W := (Finset.mem_product.mp hb).1
    have hwsq : Squarefree b.1 := (Finset.mem_filter.mp hw).2.1
    have hwb : (b.1 : ℝ) ≤ x ^ (100 : ℝ) :=
      (show (b.1 : ℝ) ≤ (Dmax : ℝ) from
        by exact_mod_cast (Finset.mem_Icc.mp (hWsubset hw)).2).trans hDhundred
    have hdiv := hTaux b.1 hwsq hwb
    have hmu (w₀ : ℕ) : ‖(ArithmeticFunction.moebius w₀ : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_intCast, Int.cast_abs, Int.cast_one] using
        (show (|ArithmeticFunction.moebius w₀| : ℝ) ≤ 1 from
          by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := w₀))
    have hrow (w₀ j : ℕ) (hw₀ : w₀ ∈ b.1.divisors) (hj : j ≤ J₀) :
        ‖(ArithmeticFunction.moebius w₀ : ℂ) *
          ∑ p ∈ Ypairs b.1 b.2.1 b.2.2, Γ j p.1 p.2 *
            ∑ d ∈ D, sourceSecondaryDTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₀ b.1
              (A.val : ℤ) (B.val : ℤ) ℓ E ψN ψD N Δ₁ d₀ j p.1 p.2 ⊤ d‖ ≤
          K * x ^ ε * ((g : ℝ) * κ) ^ 2 * maxSigmaThree := by
      calc
        _ ≤ 1 * ∑ p ∈ Ypairs b.1 b.2.1 b.2.2,
            (K * x ^ ε * ((g : ℝ) * κ) ^ 2) *
              ‖∑ d ∈ D, sourceSecondaryDTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₀ b.1
                (A.val : ℤ) (B.val : ℤ) ℓ E ψN ψD N Δ₁ d₀ j p.1 p.2 ⊤ d‖ := by
          apply norm_mul_le_of_le (hmu w₀)
          apply norm_sum_le_of_le
          intro p hp
          obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          exact norm_mul_le_of_le (hGammaBound j hj p.1 hp₁ p.2 hp₂) le_rfl
        _ = K * x ^ ε * ((g : ℝ) * κ) ^ 2 * sigma3 w₀ b.1 b.2.1 b.2.2 j := by
          rw [one_mul, ← Finset.mul_sum, hSigma3Finite]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hSigma3Block b hb w₀ hw₀ j hj) (by positivity)
    calc
      ‖expansion b.1 b.2.1 b.2.2‖ ≤
          ∑ j ∈ Finset.range (J₀ + 1), ∑ w₀ ∈ b.1.divisors,
            K * x ^ ε * ((g : ℝ) * κ) ^ 2 * maxSigmaThree := by
        apply norm_sum_le_of_le
        intro j hj
        exact norm_sum_le_of_le b.1.divisors (fun w₀ hw₀ =>
          hrow w₀ j hw₀ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      _ = (J₀ + 1 : ℕ) * (b.1.divisors.card : ℝ) *
          (K * x ^ ε * ((g : ℝ) * κ) ^ 2 * maxSigmaThree) := by
        simp [mul_assoc]
      _ ≤ (J₀ + 1 : ℕ) * x ^ (ε / 2) *
          (K * x ^ ε * ((g : ℝ) * κ) ^ 2 * maxSigmaThree) := by gcongr
      _ = K * (J₀ + 1) * (x ^ (ε / 2) * x ^ ε) *
          ((g : ℝ) * κ) ^ 2 * maxSigmaThree := by
        push_cast
        ring
      _ = _ := by rw [← Real.rpow_add hx0]; congr 3; ring_nf
  have hEnergyUpper (b : ℕ × ℕ × ℤ) (hb : b ∈ Blocks) :
      (energy b.1 b.2.1 b.2.2).re ≤
        K * (J₀ + 1) * x ^ (3 * ε / 2) * ((g : ℝ) * κ) ^ 2 * maxSigmaThree +
          K * x ^ (-2 * Bsave - 100) := by
    have he : energy b.1 b.2.1 b.2.2 = expansion b.1 b.2.1 b.2.2 +
        ∑ d ∈ D, remainder b.1 b.2.1 b.2.2 d :=
      sub_eq_iff_eq_add'.mp (hexpansion b hb)
    rw [he]
    exact (Complex.re_le_norm _).trans (norm_add_le_of_le
      (hExpansionBound b hb) ((norm_sum_le _ _).trans (hRemainder b hb)))
  have hMaxEnergyUpper : maxEnergy ≤
      K * (J₀ + 1) * x ^ (3 * ε / 2) * ((g : ℝ) * κ) ^ 2 * maxSigmaThree +
        K * x ^ (-2 * Bsave - 100) := by
    have hr : 0 ≤ K * (J₀ + 1) * x ^ (3 * ε / 2) * ((g : ℝ) * κ) ^ 2 * maxSigmaThree +
        K * x ^ (-2 * Bsave - 100) := by positivity
    have hs := Finset.sup_le (fun b hb => Real.toNNReal_le_toNNReal (hEnergyUpper b hb))
    have hbound := (Real.le_toNNReal_iff_coe_le hr).mp hs
    exact hbound
  have hFinalSqrt : K * x ^ (5 * ε / 2) * Δ * Real.sqrt maxEnergy ≤
      K * x ^ (7 * ε / 2) * (g : ℝ) * κ * Δ * Real.sqrt maxSigmaThree +
        K * x ^ (-Bsave) := by
    simpa only [mul_assoc] using
      sourceSecondary_sqrt_error_absorption
        x ε Bsave K Δ maxEnergy maxSigmaThree ((g : ℝ) * κ) J₀
        hx1 hε hεbound hKone hΔ hΔupper hMaxSigma3
        (mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ (g : ℝ))
          (zero_le_one.trans (show (1 : ℝ) ≤ κ from le_max_left _ _)))
        hMaxEnergyUpper hFinalSmall hKSmall
  obtain ⟨hEnergyPositive, hInitialBound⟩ := sourceSecondary_positive_block_cauchy
    x ε K C Δ hx1 hε hKone hC hΔ
    r₁ q₀ u₁ v₁ v₂ q₂ a b₁ b₂ hpos hsq ℓ A B E
    hAr hAW hAq hBr hBW hBq hCompat
    M N Δ₁ d₀ cM TM cN TN cD TD (CM 0 * (Real.log x) ^ EM 0)
    hM hN hΔ₁pos hd₀pos hcM hMT hcN hNT hcD hDT
    (mul_nonneg (henvelopes 0).1 (Real.rpow_nonneg (zero_le_one.trans hlogx) _))
    ψM ψN ψD hsM hsN hsD (fun t => (hnprofiles t).2.2) hMzero
    (fun t => (le_abs_self _).trans ((hDzero t).trans hCDsmall))
    J hφmem (hW₂x m hmpos hmBound L hLdata) (hDyadicX L hLdata) hDmax hDSmall
      (hHarmonicX Dmax W hWsubset hDhundred)
  refine ⟨?_, hInitialBound.trans hFinalSqrt⟩

  · intro j _
    exact hpolyBound x hxe ψD hψD hsD (fun t => (hnprofiles t).2.2)
      (fun k t => (hbprofiles k t).2.2) j

end

end PrimeGap186
