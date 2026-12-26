import Conjectures.TwinPrimes.Bgp212PolymathTypeIi.Dyadic

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from PrimeGap186Conditional.SiftedTuples and SeparatedSums at
https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean
and the verified Bgp212PolymathTypeIi proof. The extra divisor is selected
before pairing. The correlation bound below uses square-root completion.
-/
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise ContDiff
open MeasureTheory AddChar Filter Metric
namespace PrimeGap186
open Classical in
theorem ib_fiber
    (T A₀ A₁ κ η : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hκ : 0 < κ) (hη : 0 < η) :
    ∃ C X : ℝ, 0 < C ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ r q₀ u q₂ a b₁ b₂ N₀ H K : ℕ,
        0 < r → 0 < q₀ → 0 < u → 0 < q₂ →
        (r : ℝ) ≤ x ^ κ → (H : ℝ) * (K : ℝ) ≤ x ^ κ →
        (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (K : ℝ) ^ 2 * (q₂ : ℝ) ≤ x ^ κ →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ v ≤ K ∧ Squarefree (r * q₀ * (u * v) * q₂)) →
        (∀ h ∈ J, h ≠ 0 ∧ -(H : ℤ) ≤ h ∧ h ≤ (H : ℤ)) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (N t₀ W L : ℝ),
        (q₀ : ℝ) ≤ N → N ≤ (r : ℝ) ^ (3 : ℝ) → 0 ≤ W → 0 ≤ L →

      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 N₀ →
        (∀ n ∈ β.support, ‖β n‖ ≤ W) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (K : ℝ) ^ 2 * (q₂ : ℝ)
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖) ^ 2 ≤
        C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
          (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 * x ^ η *
          ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 *
              (Real.sqrt P₀) +
            (N / (q₀ : ℝ) / (r : ℝ)) *
              (x ^ η * (J.card : ℝ) * (F.card : ℝ) *
                ((H : ℝ) * (K : ℝ) + (r : ℝ)))) := by
  obtain ⟨C, hC, hphase⟩ := b212_pair_finite_bounds
    T A₀ A₁ 3 (η / κ) hT hA₀ hA₁ (div_pos hη hκ)
  obtain ⟨X, hX, hgcd⟩ := sourceSignedProduct_pair_gcd_sum_uniform κ η hκ hη
  refine ⟨C, X, hC, hX, ?_⟩
  intro x hx r q₀ u q₂ a b₁ b₂ N₀ H K hr hq₀ hu hq₂ hrx hHKx hP₀x
    F J hF hJ ha hb₁ ℓ N t₀ W L hN hNr hW hL ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc βℤ P₀
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := hq₀pos.trans_le hN

  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty, zero_pow (by decide : 2 ≠ 0),
      Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero, le_refl]
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hK : 0 < K := (hF v₀ hv₀).1.trans_le (hF v₀ hv₀).2.1
  have hP₀pos : 0 < P₀ := by dsimp only [P₀]; positivity
  let f : ℕ → ℕ × ℕ := fun v => (u * v, q₂)
  let Fq : Finset (ℕ × ℕ) := F.image f
  have hfinj : Function.Injective f := by
    intro v w hvw
    exact Nat.eq_of_mul_eq_mul_left hu (congrArg Prod.fst hvw)
  have hsum (g : (ℕ × ℕ) → ℝ) :
      (∑ q ∈ Fq, g q) = ∑ v ∈ F, g (f v) :=
    Finset.sum_image (fun _ _ _ _ hvw => hfinj hvw)
  have hFq (q : ℕ × ℕ) (hq : q ∈ Fq) : Squarefree (r * q₀ * q.1 * q.2) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact (hF v hv).2.2

  let P : ℕ → ℕ → ℕ := fun v w =>
    Nat.lcm (r * q₀ * (u * v) * q₂) (r * q₀ * (u * w) * q₂)
  have hP (v : ℕ) (hv : v ∈ F) (w : ℕ) (hw : w ∈ F) :
      0 < P v w ∧ (r : ℝ) ≤ (P v w : ℝ) ∧ (P v w : ℝ) ≤ P₀ := by
    have hvpos : 0 < v := (hF v hv).1
    have hwpos : 0 < w := (hF w hw).1
    have hp : 0 < P v w := Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero (hF v hv).2.2.ne_zero (hF w hw).2.2.ne_zero)
    have hdr : r ∣ P v w :=
      (show r ∣ r * q₀ * (u * v) * q₂ from ⟨q₀ * (u * v) * q₂, by ring⟩).trans
        (Nat.dvd_lcm_left _ _)
    have hdP : P v w ∣ r * q₀ * u * v * w * q₂ := by
      apply Nat.lcm_dvd
      · exact ⟨w, by ring⟩
      · exact ⟨v, by ring⟩
    refine ⟨hp, by exact_mod_cast Nat.le_of_dvd hp hdr, ?_⟩
    calc
      (P v w : ℝ) ≤ ((r * q₀ * u * v * w * q₂ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by positivity) hdP
      _ = (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * ((v : ℝ) * (w : ℝ)) * (q₂ : ℝ) := by
        push_cast
        ring
      _ ≤ P₀ := by
        dsimp only [P₀]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul (Nat.cast_le.mpr (hF v hv).2.1)
              (Nat.cast_le.mpr (hF w hw).2.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (by positivity)) (Nat.cast_nonneg q₂)
  have hNP (q : ℕ × ℕ) (hq : q ∈ Fq) (s : ℕ × ℕ) (hs : s ∈ Fq) :
      N ≤ (Nat.lcm (r * q₀ * q.1 * q.2) (r * q₀ * s.1 * s.2) : ℝ) ^ (3 : ℝ) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    exact hNr.trans (Real.rpow_le_rpow hrpos.le (hP v hv w hw).2.1 (by norm_num))
  have hPη (v : ℕ) (hv : v ∈ F) (w : ℕ) (hw : w ∈ F) :
      (P v w : ℝ) ^ (η / κ) ≤ x ^ η := by
    calc
      _ ≤ (x ^ κ) ^ (η / κ) := Real.rpow_le_rpow (Nat.cast_nonneg _)
        ((hP v hv w hw).2.2.trans hP₀x) (div_nonneg hη.le hκ.le)
      _ = x ^ η := by rw [← Real.rpow_mul hxpos.le]; congr 1; field_simp
  have hcop : Int.gcd ((u * q₂ : ℕ) : ℤ) (r : ℤ) = 1 := by
    have hsf : Squarefree (r * (u * q₂)) := by
      have hh : Squarefree ((r * (u * q₂)) * (q₀ * v₀)) := by
        convert (hF v₀ hv₀).2.2 using 1
        ring
      exact hh.of_mul_left
    have hh := (Nat.coprime_of_squarefree_mul hsf).symm.gcd_eq_one
    simpa only [Int.gcd_natCast_natCast] using hh
  have hdet (v w : ℕ) (h k : ℤ) :
      Int.gcd (r : ℤ) (h * ((u * w : ℕ) : ℤ) * (q₂ : ℤ) -
        k * ((u * v : ℕ) : ℤ) * (q₂ : ℤ)) =
      Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) := by
    rw [Int.gcd_comm]
    have heq : h * ((u * w : ℕ) : ℤ) * (q₂ : ℤ) -
        k * ((u * v : ℕ) : ℤ) * (q₂ : ℤ) =
        ((u * q₂ : ℕ) : ℤ) * (h * (w : ℤ) - k * (v : ℤ)) := by push_cast; ring
    rw [heq, Int.gcd_mul_right_left_of_gcd_eq_one hcop]
  let F₁ : Finset (ℕ × ℕ) := F.image (fun v => (v, 1))
  have hsum₁ (g : (ℕ × ℕ) → ℝ) :
      (∑ q ∈ F₁, g q) = ∑ v ∈ F, g (v, 1) :=
    Finset.sum_image (fun _ _ _ _ hvw => congrArg Prod.fst hvw)
  have hcard₁ : F₁.card = F.card :=
    Finset.card_image_of_injective F (fun _ _ hvw => congrArg Prod.fst hvw)
  have hG₁ := hgcd x hx r H K hr hrx hHKx J F₁ hJ (by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(hF v hv).1, by norm_num, by simpa using (hF v hv).2.1⟩)
  simp_rw [hsum₁] at hG₁
  simp only [Nat.cast_one, mul_one, hcard₁] at hG₁
  let G : ℝ := ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ)
  have hG : G ≤ x ^ η * (J.card : ℝ) * (F.card : ℝ) *
      ((H : ℝ) * (K : ℝ) + (r : ℝ)) := by
    have heq : G = ∑ h ∈ J, ∑ w ∈ F, ∑ k ∈ J, ∑ v ∈ F,
        (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
      calc
        G = ∑ w ∈ F, ∑ v ∈ F, ∑ h ∈ J, ∑ k ∈ J,
            (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := Finset.sum_comm
        _ = ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J, ∑ v ∈ F,
            (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro w _
          exact Finset.sum_comm_cycle.symm
        _ = _ := Finset.sum_comm
    rw [heq]
    exact hG₁
  let c' : (ℕ × ℕ) → ℤ → ℂ := fun q h => c (q.1 / u) h
  have hc' (q : ℕ × ℕ) (hq : q ∈ Fq) (h : ℤ) (hh : h ∈ J) : ‖c' q h‖ ≤ L := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    simpa only [c', f, Nat.mul_div_cancel_left _ hu] using hc v hv h hh
  have hraw := (hphase r q₀ a b₁ b₂ N₀ Fq J hFq ha hb₁ ℓ N t₀ W L
    hN hW hL hNP ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c' hc').1
  simp_rw [hsum] at hraw
  simp only [f, c', Nat.mul_div_cancel_left _ hu] at hraw
  change _ ≤ C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
    (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
      ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        (P v w : ℝ) ^ (η / κ) *
          (Real.sqrt ((P v w / q₀ : ℕ) : ℝ) +
            (N / (q₀ : ℝ)) * ((Int.gcd (r : ℤ)
              (h * ((u * w : ℕ) : ℤ) * (q₂ : ℤ) -
                k * ((u * v : ℕ) : ℤ) * (q₂ : ℤ)) : ℝ) / (r : ℝ))) at hraw
  simp_rw [hdet] at hraw
  let B : ℝ := Real.sqrt P₀
  let A : ℝ := N / (q₀ : ℝ) / (r : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hmain : (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
      βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖) ^ 2 ≤
      C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
      (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
      ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        x ^ η * (B + A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ)) := by
    apply hraw.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro v hv
    apply Finset.sum_le_sum
    intro w hw
    apply Finset.sum_le_sum
    intro h _
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul (hPη v hv w hw) ?_ (by positivity) (Real.rpow_nonneg hxpos.le _)
    have hroot : Real.sqrt ((P v w / q₀ : ℕ) : ℝ) ≤ B :=
      Real.sqrt_le_sqrt ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (hP v hv w hw).2.2)

    have hmean : (N / (q₀ : ℝ)) *
        ((Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) / (r : ℝ)) =
        A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
      dsimp only [A]
      ring
    rw [hmean]
    exact add_le_add hroot le_rfl
  have hsumAffine : (∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        x ^ η * (B + A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ))) =
      x ^ η * ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) :=
    sourceHighGamma_four_sum_affine F J (x ^ η) B A
      (fun v w h k => (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ))
  rw [hsumAffine] at hmain
  apply hmain.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hG hA)

theorem ib_envelope
    (C H N R V r q P E : ℝ)
    (hC : 1 ≤ C) (hH : 0 < H) (hN : 0 < N)
    (hR : 0 < R) (hV : 0 < V) (hr : R ≤ r) (hq : 1 ≤ q)
    (hP : 0 < P) (h₁ : H ^ 2 * Real.sqrt P / N ≤ E)

    (h₂ : H ^ 2 / R ≤ E) (h₃ : H / (V * q) ≤ E) :
    (N / q) *
        ((5 * H) ^ 2 * (C * V) ^ 2 *
            Real.sqrt P +
          (N / q / r) * (5 * H) * (C * V) * (2 * C * H * V + r)) ≤
      65 * C ^ 3 * (N * V) ^ 2 * E := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC

  have hrpos : 0 < r := hR.trans_le hr
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hdeep : (N / q) * (5 * H) ^ 2 * (C * V) ^ 2 * Real.sqrt P ≤
      50 * C ^ 3 * (N * V) ^ 2 * (H^2 * Real.sqrt P / N) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    have hlog50 : Real.log 50 = Real.log 2 + 2 * Real.log 5 := by
      rw [show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
    simp (disch := positivity) only [Real.sqrt_eq_rpow, Real.log_div, Real.log_mul,
      Real.log_pow, Real.log_rpow, Nat.cast_ofNat, hlog50]
    linarith only [Real.log_nonneg hC, Real.log_nonneg hq, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

  have hq₂ : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hsecond : H ^ 2 / (q ^ 2 * r) ≤ E := by
    apply le_trans ?_ h₂
    exact div_le_div_of_nonneg_left (sq_nonneg _) hR
      (hr.trans (le_mul_of_one_le_left hrpos.le hq₂))
  have hthird : H / (q ^ 2 * V) ≤ E := by
    apply le_trans ?_ h₃
    apply div_le_div_of_nonneg_left hH.le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg hqpos.le hV.le)]
  have hmean : (N / q) * (N / q / r) * (5 * H) * (C * V) *
      (2 * C * H * V + r) ≤ (N * V) ^ 2 * (10 * C ^ 2 * E + 5 * C * E) := by
    calc
      _ = (N * V) ^ 2 *
          (10 * C ^ 2 * (H ^ 2 / (q ^ 2 * r)) + 5 * C * (H / (q ^ 2 * V))) := by
        field_simp [hqpos.ne', hrpos.ne', hV.ne']
        ring
      _ ≤ _ := by gcongr
  have hE : 0 ≤ E := (div_nonneg (sq_nonneg H) hR.le).trans h₂
  have hC₂ : C ^ 2 ≤ C ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_left hC (sq_nonneg C)]
  have hC₃ : C ≤ C ^ 3 := by
    have hh : C ≤ C ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hC hCpos.le]
    exact hh.trans hC₂
  calc
    _ = (N / q) * (5 * H) ^ 2 * (C * V) ^ 2 *
        Real.sqrt P +
          (N / q) * (N / q / r) * (5 * H) * (C * V) * (2 * C * H * V + r) := by ring
    _ ≤ 50 * C ^ 3 * (N * V) ^ 2 * E + (N * V) ^ 2 * (10 * C ^ 2 * E + 5 * C * E) :=
      (add_le_add) (hdeep.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) hmean
    _ ≤ 50 * C ^ 3 * (N * V) ^ 2 * E + (N * V) ^ 2 * (10 * C ^ 3 * E + 5 * C ^ 3 * E) := by
      gcongr
    _ = _ := by ring

open Classical in
theorem ib_geometry
    (sieveOmega δ ε C x M N R Q H V γ : ℝ) (r q₀ u q₂ : ℕ)
    (hω : 0 ≤ sieveOmega) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hx : 1 ≤ x) (hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ))
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 100)
    (hδsmall : δ + 6 * ε ≤ 1 / 12) (hδ₅ : 4 * sieveOmega + 2 * δ + 18 * ε ≤ 1)
    (hRQexponent : 1 / 2 + 2 * sieveOmega + ε ≤ 7 / 12)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q) (hV : 0 < V)
    (hq₀ : 0 < q₀) (hu : 0 < u) (hq₂ : 0 < q₂)
    (hMN : x / C ≤ M * N) (hNγ : N = x ^ γ)
    (hNR : N ≤ C * x ^ (δ + 6 * ε) * R)
    (hRN : R ≤ C * x ^ (-2 * ε) * N)
    (hRQ : R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε))
    (hγlo : 24 * sieveOmega + 7 * δ - 3 * γ + 1000 * ε ≤ -1)
    (hγlower : 1 / 4 ≤ γ) (hγhi : γ ≤ 1 / 2)
    (hRr : R ≤ (r : ℝ)) (hrR : (r : ℝ) ≤ 2 * R)
    (hH : H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M)) (hHone : 1 ≤ H)
    (huV : (u : ℝ) * V ≤ C * Q / (q₀ : ℝ))
    (hq₂Q : (q₀ : ℝ) * (q₂ : ℝ) ≤ C * Q)
    (hVupper : V ≤ C * x ^ (4 * sieveOmega + 2 * δ + 18 * ε)) :
    let HN : ℕ := ⌊2 * H⌋₊
    let KN : ℕ := ⌊C * V⌋₊
    let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (KN : ℝ) ^ 2 * (q₂ : ℝ)
    (q₀ : ℝ) ≤ N ∧ N ≤ (r : ℝ) ^ (3 : ℝ) ∧ (r : ℝ) ≤ x ^ (10 : ℝ) ∧
      (HN : ℝ) * (KN : ℝ) ≤ x ^ (10 : ℝ) ∧ P₀ ≤ x ^ (10 : ℝ) ∧
      P₀ ≤ 2 * C ^ 4 * R * Q ^ 2 * V / (q₀ : ℝ) ∧
      (HN : ℝ) * (KN : ℝ) ≤ 2 * C * H * V := by
  intro HN KN P₀
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqone : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogq : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg hqone
  have hlogH0 : 0 ≤ Real.log H := Real.log_nonneg hHone
  have hlogC : Real.log C ≤ (1 / 100 : ℝ) * Real.log x := by
    have hh := Real.log_le_log hCpos ((show C ≤ 100 * C by nlinarith only [hCpos]).trans hxlarge)
    simpa only [Real.log_rpow hxpos] using hh
  have hlog2 : Real.log 2 ≤ (1 / 100 : ℝ) * Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      ((show (2 : ℝ) ≤ 100 * C by linarith only [hC]).trans hxlarge)
    simpa only [Real.log_rpow hxpos] using hh
  have hlogN : Real.log N = γ * Real.log x := by rw [hNγ, Real.log_rpow hxpos]
  have hlogNlo : (1 / 4 : ℝ) * Real.log x ≤ Real.log N := by
    rw [hlogN]; exact mul_le_mul_of_nonneg_right hγlower hlogx
  have hlogNhi : Real.log N ≤ (1 / 2 : ℝ) * Real.log x := by
    rw [hlogN]; exact mul_le_mul_of_nonneg_right hγhi hlogx
  have hlogMN : Real.log x - Real.log C ≤ Real.log M + Real.log N := by
    have hh := Real.log_le_log (by positivity : 0 < x / C) hMN
    simpa (disch := positivity) only [Real.log_div, Real.log_mul] using hh
  have hlogNR : Real.log N ≤ Real.log C + (δ + 6 * ε) * Real.log x + Real.log R := by
    have hh := Real.log_le_log hN hNR
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRN : Real.log R ≤ Real.log C + (-2 * ε) * Real.log x + Real.log N := by
    have hh := Real.log_le_log hR hRN
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRQ : Real.log R + Real.log Q ≤ Real.log C +
      (1 / 2 + 2 * sieveOmega + ε) * Real.log x := by
    have hh := Real.log_le_log (mul_pos hR hQ) hRQ
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRlo : (3 / 20 : ℝ) * Real.log x ≤ Real.log R := by
    nlinarith only [hlogNlo, hlogNR, hlogC,
      mul_le_mul_of_nonneg_right hδsmall hlogx, hlogx]
  have hlogRhi : Real.log R ≤ (51 / 100 : ℝ) * Real.log x := by
    nlinarith only [hlogRN, hlogC, hlogNhi, hε, hlogx]
  have hlogQ : Real.log Q ≤ (1 / 2 : ℝ) * Real.log x := by
    nlinarith only [hlogRQ, hlogRlo, hlogC,
      mul_le_mul_of_nonneg_right hRQexponent hlogx, hlogx]
  have hlogM : 0 ≤ Real.log M := by nlinarith only [hlogMN, hlogC, hlogNhi, hlogx]
  have hlogH : Real.log H = ε * Real.log x + Real.log R +
      2 * Real.log Q - Real.log (q₀ : ℝ) - Real.log M := by
    rw [hH]
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow, Real.log_pow]
    ring
  have hlogHhi : Real.log H ≤ 2 * Real.log x := by
    nlinarith only [hlogH, hlogRhi, hlogQ, hlogq, hlogM,
      mul_le_mul_of_nonneg_right hεsmall hlogx, hlogx]
  have hlogV : Real.log V ≤ 3 * Real.log x := by
    have hh := Real.log_le_log hV hVupper
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at hh
    nlinarith only [hh, hlogC, mul_le_mul_of_nonneg_right hδ₅ hlogx, hlogx]
  have hbound {z p : ℝ} (hz : 0 < z) (hh : Real.log z ≤ p * Real.log x) : z ≤ x ^ p := by
    apply (Real.log_le_log_iff hz (Real.rpow_pos_of_pos hxpos _)).mp
    simpa only [Real.log_rpow hxpos] using hh
  have hqN : (q₀ : ℝ) ≤ N := by
    apply (Real.log_le_log_iff hqpos hN).mp
    have hgamma := mul_le_mul_of_nonneg_right hγlo hlogx
    nlinarith only [hlogH, hlogH0, hlogMN, hlogRQ, hlogNR, hlogC, hlogN, hgamma,
      mul_nonneg hω hlogx, mul_nonneg hδ hlogx, mul_nonneg hε.le hlogx, hlogx]
  have hNr : N ≤ (r : ℝ) ^ (3 : ℝ) := by
    apply (Real.log_le_log_iff hN (Real.rpow_pos_of_pos hrpos _)).mp
    rw [Real.log_rpow hrpos]
    have hh := Real.log_le_log hR hRr
    nlinarith only [hh, hlogNR, hlogNlo, hlogC,
      mul_le_mul_of_nonneg_right hδsmall hlogx, hlogx]
  have hrx : (r : ℝ) ≤ x ^ (10 : ℝ) := by
    apply hbound hrpos
    have hh := Real.log_le_log hrpos hrR
    rw [Real.log_mul (by norm_num) hR.ne'] at hh
    nlinarith only [hh, hlog2, hlogRhi, hlogx]
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ C * V := Nat.floor_le (by positivity)
  have hHK : (HN : ℝ) * (KN : ℝ) ≤ 2 * C * H * V := by
    calc
      _ ≤ (2 * H) * (C * V) := mul_le_mul hHN hKN (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hHKx : (HN : ℝ) * (KN : ℝ) ≤ x ^ (10 : ℝ) := by
    apply hHK.trans
    apply hbound (by positivity)
    simp (disch := positivity) only [Real.log_mul]
    nlinarith only [hlog2, hlogC, hlogHhi, hlogV, hlogx]
  have hP : P₀ ≤ 2 * C ^ 4 * R * Q ^ 2 * V / (q₀ : ℝ) := by
    have hq₂bound : (q₂ : ℝ) ≤ C * Q / (q₀ : ℝ) := by
      apply (le_div_iff₀ hqpos).mpr
      simpa only [mul_comm] using hq₂Q
    calc
      P₀ ≤ (2 * R) * (q₀ : ℝ) * (u : ℝ) * (C * V) ^ 2 * (C * Q / (q₀ : ℝ)) := by
        dsimp only [P₀]
        gcongr
      _ = (2 * C ^ 3 * R * Q * V) * ((u : ℝ) * V) := by field_simp [hqpos.ne']
      _ ≤ (2 * C ^ 3 * R * Q * V) * (C * Q / (q₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left huV (by positivity)
      _ = _ := by ring
  have hPx : P₀ ≤ x ^ (10 : ℝ) := by
    apply hP.trans
    apply hbound (by positivity)
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Nat.cast_ofNat]
    nlinarith only [hlog2, hlogC, hlogRhi, hlogQ, hlogV, hlogq, hlogx]
  exact ⟨hqN, hNr, hrx, hHKx, hPx, hP, hHK⟩

theorem ib_cost (om δ ε C x M N R Q H V γ q P : ℝ)
    (_hω : 0 < om) (_hδ : 0 < δ) (hε : 0 < ε) (hC : 1 ≤ C)
    (hx : 1 ≤ x) (hXC : 100*C ≤ x^ε)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q) (hV : 0 < V)
    (hHpos : 0 < H) (hq : 1 ≤ q) (hP : 0 < P)
    (hMN : x/C ≤ M*N) (hNγ : N = x ^ γ)
    (hNR : N ≤ C * x ^ (δ + 6*ε) * R)
    (hRQ : R*Q ≤ C * x ^ (1/2 + 2*om + ε))
    (hH : H = x ^ ε * R * Q ^ 2 / (q * M))
    (hVlow : x^(5*ε)*H/q ≤ C*V)
    (hVhigh : V ≤ C * x ^ (4*om + 2*δ + 18*ε))
    (hPupper : P ≤ 2 * C ^ 4 * R * Q ^ 2 * V / q)
    (hlead : 24*om + 7*δ - 3*γ + 1000*ε ≤ -1)
    (hsecond : 8*om + 3*δ - γ + 1000*ε ≤ 0) :
    H^2 * Real.sqrt P / N ≤ C^12 * x^(-5*ε) ∧
    H^2 / R ≤ C^12 * x^(-5*ε) ∧
    H / (V*q) ≤ C^12 * x^(-5*ε) := by
  have hCpos := zero_lt_one.trans_le hC
  have hxpos := zero_lt_one.trans_le hx
  have hqpos := zero_lt_one.trans_le hq
  have hlogC := Real.log_nonneg hC
  have hlogq := Real.log_nonneg hq
  have hlogx := Real.log_nonneg hx
  have hlogC' := Real.log_le_log hCpos ((show C ≤ 100*C by linarith).trans hXC)
  have hlog2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) ((show 2 ≤ 100*C by linarith).trans hXC)
  have hm := Real.log_le_log (div_pos hxpos hCpos) hMN
  have hn := congrArg Real.log hNγ
  have hr := Real.log_le_log hN hNR
  have hv := Real.log_le_log hV hVhigh
  have hv' := Real.log_le_log (by positivity) hVlow
  have hp := Real.log_le_log hP hPupper
  have hrq := Real.log_le_log (mul_pos hR hQ) hRQ
  have hh := congrArg Real.log hH
  simp (disch := positivity) only [Real.log_div,Real.log_pow,Real.log_mul,Real.log_rpow,
    Nat.cast_ofNat] at hm hn hr hv hv' hp hrq hh hlogC' hlog2
  refine ⟨?_,?_,?_⟩ <;> apply (Real.log_le_log_iff (by positivity) (by positivity)).mp <;>
    simp (disch := positivity) only [Real.sqrt_eq_rpow,Real.log_div,Real.log_mul,Real.log_pow,
      Real.log_rpow,Nat.cast_ofNat]
  · linarith only [hm,hn,hr,hv,hp,hrq,hh,hlogC,hlogC',hlog2,hlogq,
      mul_le_mul_of_nonneg_right hlead hlogx, mul_nonneg hε.le hlogx]
  · linarith only [hm,hn,hr,hrq,hh,hlogC,hlogq,
      mul_le_mul_of_nonneg_right hsecond hlogx,mul_nonneg hε.le hlogx]
  · linarith only [hv',hlogC]
open Classical in
theorem ib_power
    (sieveOmega ε C T TN A₀ A₁ L : ℝ)
    (hω : 0 < sieveOmega) (hε : 0 < ε)
    (hworking : 24 * sieveOmega + 1000 * ε ≤ 1/2)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hTN : 1 ≤ TN)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/14 → ∀ M N R Q H V γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q → 0 < V →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 6 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        24 * sieveOmega + 7 * δ - 3 * γ + 1000 * ε ≤ -1 →
        8 * sieveOmega + 3 * δ - γ + 1000 * ε ≤ 0 → γ ≤ 1/2 →
      ∀ r q₀ u q₂ a b₁ b₂ : ℕ,
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
        (u : ℝ) * V ≤ C * Q / (q₀ : ℝ) →
        (q₀ : ℝ) * (q₂ : ℝ) ≤ C * Q →
        x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
        V ≤ C * x ^ (4 * sieveOmega + 2 * δ + 18 * ε) →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ (v : ℝ) ≤ C * V ∧ Squarefree (r * q₀ * (u * v) * q₂)) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (t₀ : ℝ),

      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hεsmall : ε ≤ 1 / 100 := by
    linarith only [hworking,hω]

  have hRQexponent : 1 / 2 + 2 * sieveOmega + ε ≤ 7 / 12 := by
    linarith only [hworking,hε]
  obtain ⟨C₀, X₀, hC₀, hX₀, hraw⟩ := ib_fiber
    T A₀ A₁ 10 (ε / 100) hT hA₀ hA₁ (by norm_num) (by positivity)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hε).eventually_ge_atTop (100 * C))
  let K := Real.sqrt (65 * C₀ * (1 + TN) * L ^ 2 * C ^ 15 + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 1 (max X₀ Xc), hK, le_max_left _ _, ?_⟩
  intro x hx δ hδ hδmax M N R Q H V γ hM hN hR hQ hV hMN hNγ hNR hRN hRQ hγlo hγsec hγhi
    r q₀ u q₂ a b₁ b₂ hRr hrR hH hHone huV hq₂Q hVlower hVupper F J hF hJ
    ha hb₁ ℓ t₀ ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc βℤ
  have hxone : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hx₀ : X₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxc : Xc ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxC := hXc x hxc
  have hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ) :=
    hxC.trans (Real.rpow_le_rpow_of_exponent_le hxone hεsmall)
  have hδsmall : δ + 6 * ε ≤ 1/12 := by linarith only [hworking,hω,hδmax]
  have hδ₅ : 4 * sieveOmega + 2 * δ + 18 * ε ≤ 1 := by linarith only [hworking,hδmax,hε]
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty]
    positivity
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hsf := (hF v₀ hv₀).2.2
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hu : 0 < u := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_right.of_mul_left.ne_zero
  have hq₂ : 0 < q₂ := Nat.pos_of_ne_zero hsf.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqone : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hγlower : 1/4 ≤ γ := by linarith only [hγlo,hω,hδ,hε]

  let HN : ℕ := ⌊2 * H⌋₊
  let KN : ℕ := ⌊C * V⌋₊
  let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (KN : ℝ) ^ 2 * (q₂ : ℝ)
  obtain ⟨hqN, hNr, hrx, hHKx, hPx, hPupper, hHK⟩ :=
    ib_geometry sieveOmega δ ε C x M N R Q H V γ r q₀ u q₂ hω.le hδ.le
      hC hxone hxlarge hε hεsmall hδsmall hδ₅ hRQexponent hM hN hR hQ hV hq₀ hu hq₂
      hMN hNγ hNR hRN hRQ hγlo hγlower hγhi hRr hrR hH hHone huV hq₂Q hVupper
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ C * V := Nat.floor_le (by positivity)
  have hFnat (v : ℕ) (hv : v ∈ F) : 0 < v ∧ v ≤ KN ∧ Squarefree (r * q₀ * (u * v) * q₂) :=
    ⟨(hF v hv).1, (Nat.le_floor_iff (by positivity)).mpr (hF v hv).2.1, (hF v hv).2.2⟩
  have hKNpos : 0 < KN := (hFnat v₀ hv₀).1.trans_le (hFnat v₀ hv₀).2.1
  have hPpos : 0 < P₀ := by dsimp only [P₀]; positivity
  have hJnat (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ) := by
    have hreal : (h.natAbs : ℝ) ≤ 2 * H := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact (hJ h hh).2
    have habs : h.natAbs ≤ HN := (Nat.le_floor_iff (by positivity)).mpr hreal
    exact ⟨(hJ h hh).1, by omega, by omega⟩
  have hFcard : (F.card : ℝ) ≤ C * V := by
    have hsub : F ⊆ Finset.Icc 1 KN := fun v hv =>
      Finset.mem_Icc.mpr ⟨(hFnat v hv).1, (hFnat v hv).2.1⟩
    have hh : F.card ≤ KN := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans hKN
  have hJcard : (J.card : ℝ) ≤ 5 * H := by
    have hsub : J ⊆ Finset.Icc (-(HN : ℤ)) (HN : ℤ) :=
      fun h hh => Finset.mem_Icc.mpr (hJnat h hh).2
    have hcard := Int.card_Icc_of_le (a := -(HN : ℤ)) (b := (HN : ℤ)) (by omega)
    have hcardR : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) =
        (HN : ℝ) + 1 - (-(HN : ℝ)) := by exact_mod_cast hcard
    have hh : (J.card : ℝ) ≤ ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith only [hh, hcardR, hHN, hHone]
  let D : ℝ := x ^ (ε / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  let A := Real.sqrt P₀
  let B : ℝ := N / (q₀ : ℝ) / (r : ℝ)

  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hS0 : 0 ≤ (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))) :=
    (add_nonneg) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hA0)
      (mul_nonneg hB0 (mul_nonneg
        (mul_nonneg (mul_nonneg hDpos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))))
  let U : ℝ := ∑ v ∈ F, ‖∑ n ∈ βℤ.support,
    βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hbound := hraw x hx₀ r q₀ u q₂ a b₁ b₂ ⌊TN * N⌋₊ HN KN
    hrnat hq₀ hu hq₂ hrx hHKx hPx F J hFnat hJnat ha hb₁
    ℓ N t₀ D L hqN hNr hDpos.le hL ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc
  clear hraw
  change U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 * (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * D *
    ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)))) at hbound
  have hmass : 1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ) ≤ (1 + TN) * N / (q₀ : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ TN * N by positivity)
    calc
      _ ≤ N / (q₀ : ℝ) + (TN * N) / (q₀ : ℝ) :=
        (add_le_add) ((one_le_div hqpos).mpr hqN) (div_le_div_of_nonneg_right hf hqpos.le)
      _ = _ := by ring
  have hparts : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A ≤ (5 * H) ^ 2 * (C * V) ^ 2 * A :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 2) (sq_nonneg _) (sq_nonneg _)) hA0
  have hmean : (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)) ≤
      (5 * H) * (C * V) * (2 * C * H * V + (r : ℝ)) := by gcongr
  have hbracket : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))) ≤
      D * ((5 * H) ^ 2 * (C * V) ^ 2 * A + B * (5 * H) * (C * V) *
        (2 * C * H * V + (r : ℝ))) := by
    have hfirst : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A ≤
        D * ((5 * H) ^ 2 * (C * V) ^ 2 * A) :=
      hparts.trans (le_mul_of_one_le_left (by positivity) hDone)
    have hsecond := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmean hDpos.le) hB0
    nlinarith only [hfirst, hsecond]
  have hscale := ib_cost sieveOmega δ ε C x M N R Q H V γ (q₀ : ℝ) P₀
    hω hδ hε hC hxone hxC hM hN hR hQ hV hHpos hqone hPpos hMN hNγ hNR hRQ
    hH hVlower hVupper hPupper hγlo hγsec
  have hnormalized := ib_envelope C H N R V (r : ℝ) (q₀ : ℝ) P₀ (C ^ 12 * x ^ (-5 * ε))
    hC hHpos hN hR hV hRr hqone hPpos hscale.1 hscale.2.1 hscale.2.2

  change U ≤ K * g * N * V * x ^ (-2 * ε)
  exact sourceHighGamma_split_energy_finish C₀ C TN L x ε N V (q₀ : ℝ) U g
    (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ))
    ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))))
    ((5 * H) ^ 2 * (C * V) ^ 2 * A + B * (5 * H) * (C * V) *
      (2 * C * H * V + (r : ℝ)))
    hC₀ hC hTN hxone hε hN hV hqpos hU hg hS0
    hbound hmass hbracket hnormalized

open Classical in
theorem ib_band
    (sieveOmega ε C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < sieveOmega) (hε : 0 < ε)
    (hworking : 24 * sieveOmega + 1000 * ε ≤ 1/2)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/14 → ∀ M N R Q H U V γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q → 0 < U → 0 < V →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 6 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        24 * sieveOmega + 7 * δ - 3 * γ + 1000 * ε ≤ -1 →
        8 * sieveOmega + 3 * δ - γ + 1000 * ε ≤ 0 → γ ≤ 1/2 →
      ∀ q₀ a b₁ b₂ : ℕ, 0 < q₀ →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
        U * V ≤ C * Q / (q₀ : ℝ) →
        x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
        V ≤ C * x ^ (4 * sieveOmega + 2 * δ + 18 * ε) →

      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          (t.2.1 : ℝ) ≤ C * U ∧ (t.2.2.1 : ℝ) ≤ C * V ∧
          Q ≤ (q₀ * t.2.1 * t.2.2.1 : ℕ) ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ C * Q) →

        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ βℤ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ε / 4) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTM : 0 < TM := hcM.trans_le hMT
  let D : ℝ := 4 * C ^ 2
  have hCD : C ≤ D := by dsimp only [D]; nlinarith only [hC, sq_nonneg (C - 1)]
  have hC₂D : C ^ 2 ≤ D := by dsimp only [D]; nlinarith only [sq_nonneg C]
  have hD : 1 ≤ D := hC.trans hCD
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨K, X, hK, hX, hsplit⟩ := ib_power
    sieveOmega ε D T TN A₀ A₁ (TM * LM) hω hε hworking hD hT hTN
      hA₀ hA₁ (mul_nonneg hTM.le hLM)
  refine ⟨2 * C ^ 3 * K, X, by positivity, hX, ?_⟩
  intro x hx δ hδ hδmax M N R Q H U V γ hM hN hR hQ hU hV hMN hNγ hNR hRN hRQ hγlo hγsec hγhi
    q₀ a b₁ b₂ hq₀ hH hHone hUV hVlo hVhi 𝒜 J h𝒜 hJ ha hb₁
    ν hν ℓ t₀ ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hψmajor βℤ P
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hMN' : x / D ≤ M * N :=
    (div_le_div_of_nonneg_left hxpos.le hCpos hCD).trans hMN
  have hNR' : N ≤ D * x ^ (δ + 6 * ε) * R := hNR.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _)) hR.le)
  have hRN' : R ≤ D * x ^ (-2 * ε) * N := hRN.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _)) hN.le)
  have hRQ' : R * Q ≤ D * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQ.trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _))
  have hVlo' : x ^ (5 * ε) * H / (q₀ : ℝ) ≤ D * V :=
    hVlo.trans (mul_le_mul_of_nonneg_right hCD hV.le)
  have hVhi' : V ≤ D * x ^ (4 * sieveOmega + 2 * δ + 18 * ε) := hVhi.trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _))

  have hPhi (d : ℕ) (h : ℤ) : ‖sourcePhi ψM M d h‖ ≤ TM * LM := by
    have hh := sourcePhiRealFactor_sampling_and_norm cM TM M LM hcM hMT hM hLM
      ψM hψMs hψMb d h
    have heq := hh.2.1 1
    simp only [Nat.cast_one, Nat.one_mul] at heq
    simpa only [heq] using hh.2.2 (1 : ℝ)
  let π : (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ := fun t => (t.1, t.2.1, t.2.2.2)
  let I : Finset (ℕ × ℕ × ℕ) := 𝒜.image π
  let F : (ℕ × ℕ × ℕ) → Finset ℕ := fun i =>
    (𝒜.filter (fun t => π t = i)).image (fun t => t.2.2.1)
  let w : (ℕ × ℕ × ℕ) → ℕ → ℝ := fun i v =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (i.1 : ℤ))) *
      (sourceCompatibility i.1 q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (i.1 * q₀ * (i.2.1 * v) * i.2.2) h *
          sourceTheta i.1 q₀ 1 (i.2.1 * v) i.2.2 a b₁ b₂ ℓ n h‖
  have hFmem (i : ℕ × ℕ × ℕ) (v : ℕ) (hv : v ∈ F i) :
      (i.1, i.2.1, v, i.2.2) ∈ 𝒜 := by
    obtain ⟨t, ht, htv⟩ := Finset.mem_image.mp hv
    obtain ⟨htA, hti⟩ := Finset.mem_filter.mp ht
    have hfirst : t.1 = i.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.1) hti
    have hsecond : t.2.1 = i.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hti
    have hfourth : t.2.2.2 = i.2.2 := by
      simpa only [π] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hti
    have heq : t = (i.1, i.2.1, v, i.2.2) :=
      Prod.ext hfirst (Prod.ext hsecond (Prod.ext htv hfourth))
    exact heq ▸ htA
  have hTheta (r u v q₂ : ℕ) (n h : ℤ) :
      sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h =
        sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h := by
    let θ : ℕ → ℂ := fun z =>
      if hp : r ≠ 0 ∧ z ≠ 0 ∧ q₂ ≠ 0 then
        let _ : NeZero r := ⟨hp.1⟩
        let _ : NeZero z := ⟨hp.2.1⟩
        let _ : NeZero q₂ := ⟨hp.2.2⟩
        reciprocalUnitPhase r ((a : ZMod r) * (h : ZMod r))
          ((n : ZMod r) * ((z * q₂ : ℕ) : ZMod r)) *
        reciprocalUnitPhase z ((b₁ : ZMod z) * (h : ZMod z))
          ((n : ZMod z) * ((r * q₂ : ℕ) : ZMod z)) *
        reciprocalUnitPhase q₂ ((b₂ : ZMod q₂) * (h : ZMod q₂))
          (((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) * ((r * z : ℕ) : ZMod q₂))
      else 0
    have hf (u v : ℕ) : sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h = θ (q₀ * u * v) := by
      unfold sourceTheta
      dsimp only [θ]
      split_ifs
      · congr 3
        push_cast
        ring
      · rfl
    rw [hf u v, hf 1 (u * v)]
    congr 1
    ring
  have hrow (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜) :
      ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
        ((M : ℂ) / (P t : ℂ)) *
          ∑ n ∈ βℤ.support.filter (fun n =>
            Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
            Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
            βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
              (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                ∑ h ∈ J, sourcePhi ψM M (P t) h *
                  sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖ ≤
        (M * (q₀ : ℝ) / (R * Q ^ 2)) * w (π t) t.2.2.1 := by
    obtain ⟨hr, hu, hv, hq₂, _, hRr, _, _, _, hQ₁, hQ₂, _⟩ := h𝒜 t ht
    have hh := sourceHighGamma_weighted_row_norm t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
      a b₁ b₂ ℓ M R Q hM hR hQ hr hq₀ hu hv hq₂ hRr hQ₁ hQ₂
      (ν (q₀ * t.2.1 * t.2.2.1, t.1)) (ν (q₀ * t.2.2.2, t.1))
      (hν t ht).1 (hν t ht).2 βℤ.support J βℤ (fun h => sourcePhi ψM M (P t) h)
    dsimp only at hh
    have hTh : sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ =
        sourceTheta t.1 q₀ 1 (t.2.1 * t.2.2.1) t.2.2.2 a b₁ b₂ ℓ :=
      funext fun n => funext fun h => hTheta _ _ _ _ n h
    conv_rhs at hh => rw [hTh]
    simpa only [P, w, π, Nat.mul_assoc] using hh
  have hlocal (i : ℕ × ℕ × ℕ) (hi : i ∈ I) :
      (∑ v ∈ F i, w i v) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_, _, _, _, _, hRr, hrR, huU, _, _, _, hq₂Q⟩ := h𝒜 t ht
    have huV : (t.2.1 : ℝ) * V ≤ D * Q / (q₀ : ℝ) := by
      calc
        _ ≤ (C * U) * V := mul_le_mul_of_nonneg_right huU hV.le
        _ = C * (U * V) := by ring
        _ ≤ C * (C * Q / (q₀ : ℝ)) := mul_le_mul_of_nonneg_left hUV hCpos.le
        _ = C ^ 2 * Q / (q₀ : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₂D hQ.le) hqpos.le
    have hq₂Q' : (q₀ : ℝ) * (t.2.2.2 : ℝ) ≤ D * Q := by
      have hh : (q₀ : ℝ) * (t.2.2.2 : ℝ) ≤ C * Q := by
        simpa only [Nat.cast_mul] using hq₂Q
      exact hh.trans (mul_le_mul_of_nonneg_right hCD hQ.le)
    have hFdata (v : ℕ) (hv : v ∈ F (π t)) :
        0 < v ∧ (v : ℝ) ≤ D * V ∧ Squarefree (t.1 * q₀ * (t.2.1 * v) * t.2.2.2) := by
      obtain ⟨_, _, hvpos, _, hsf, _, _, _, hvV, _, _, _⟩ :=
        h𝒜 _ (hFmem (π t) v hv)
      refine ⟨hvpos, hvV.trans (mul_le_mul_of_nonneg_right hCD hV.le), ?_⟩
      simpa only [π, Nat.mul_assoc] using hsf

    exact hsplit x hx δ hδ hδmax M N R Q H V γ hM hN hR hQ hV hMN' hNγ hNR' hRN' hRQ'
      hγlo hγsec hγhi t.1 q₀ t.2.1 t.2.2.2 a b₁ b₂ hRr hrR hH hHone huV hq₂Q'
      hVlo' hVhi' (F (π t)) J hFdata hJ (ha t ht) hb₁ ℓ t₀
      ψN hψN hψNs hψN0 hψNb β hβs hβ hψmajor
      (fun v h => sourcePhi ψM M (t.1 * q₀ * (t.2.1 * v) * t.2.2.2) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumfiber (i : ℕ × ℕ × ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => π t = i), w (π t) t.2.2.1) =
        ∑ v ∈ F i, w i v := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1)
        (𝒜.filter (fun t => π t = i) : Set _) := by
      intro t ht s hs hv
      have heq : π t = π s := (Finset.mem_filter.mp ht).2.trans
        (Finset.mem_filter.mp hs).2.symm
      have hfirst : t.1 = s.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.1) heq
      have hsecond : t.2.1 = s.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) heq
      have hfourth : t.2.2.2 = s.2.2.2 := by
        simpa only [π] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) heq
      exact Prod.ext hfirst (Prod.ext hsecond (Prod.ext hv hfourth))
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => π t = i), w i t.2.2.1 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hIcard : (I.card : ℝ) ≤ 2 * C ^ 2 * R * U * Q / (q₀ : ℝ) := by
    let IR := Finset.Icc 1 ⌊2 * R⌋₊
    let IU := Finset.Icc 1 ⌊C * U⌋₊
    let IQ := Finset.Icc 1 ⌊C * Q / (q₀ : ℝ)⌋₊
    have hsub : I ⊆ IR ×ˢ (IU ×ˢ IQ) := by
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hr, hu, _, hq₂, _, _, hrR, huU, _, _, _, hq₂Q⟩ := h𝒜 t ht
      have hq₂bound : (t.2.2.2 : ℝ) ≤ C * Q / (q₀ : ℝ) := by
        apply (le_div_iff₀ hqpos).mpr
        simpa only [Nat.cast_mul, mul_comm] using hq₂Q
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr, Nat.le_floor hrR⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu, Nat.le_floor huU⟩,
            Finset.mem_Icc.mpr ⟨hq₂, Nat.le_floor hq₂bound⟩⟩⟩
    have hc : I.card ≤ ⌊2 * R⌋₊ * (⌊C * U⌋₊ * ⌊C * Q / (q₀ : ℝ)⌋₊) := by
      simpa only [Finset.card_product, IR, IU, IQ, Nat.card_Icc, Nat.add_sub_cancel] using
        Finset.card_le_card hsub
    calc
      (I.card : ℝ) ≤ (⌊2 * R⌋₊ : ℝ) *
          ((⌊C * U⌋₊ : ℝ) * (⌊C * Q / (q₀ : ℝ)⌋₊ : ℝ)) := by exact_mod_cast hc
      _ ≤ (2 * R) * ((C * U) * (C * Q / (q₀ : ℝ))) := by
        gcongr <;> exact Nat.floor_le (by positivity)
      _ = _ := by ring
  have hfamily : (∑ t ∈ 𝒜, w (π t) t.2.2.1) ≤
      (2 * C ^ 2 * R * U * Q / (q₀ : ℝ)) *
        (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε)) := by
    calc
      _ = ∑ i ∈ I, ∑ t ∈ 𝒜.filter (fun t => π t = i), w (π t) t.2.2.1 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := I) (g := π)
          (fun t ht => Finset.mem_image_of_mem π ht) _).symm
      _ = ∑ i ∈ I, ∑ v ∈ F i, w i v :=
        Finset.sum_congr rfl (fun i _ => hsumfiber i)
      _ ≤ ∑ _i ∈ I, K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) :=
        Finset.sum_le_sum hlocal
      _ = (I.card : ℝ) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hIcard (by positivity)
  have hpow : x ^ (-2 * ε) ≤ x ^ (-ε / 4) :=
    Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε])
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w (π t) t.2.2.1 :=
      Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w (π t) t.2.2.1 :=
      (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((2 * C ^ 2 * R * U * Q / (q₀ : ℝ)) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = (2 * C ^ 2 * K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ)) *
        ((U * V) / Q) * x ^ (-2 * ε) := by
      field_simp [hR.ne', hQ.ne', hqpos.ne']
    _ ≤ (2 * C ^ 2 * K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ)) *
        (C / (q₀ : ℝ)) * x ^ (-ε / 4) := by
      apply mul_le_mul _ hpow (Real.rpow_nonneg hxpos.le _) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        (U * V) / Q ≤ (C * Q / (q₀ : ℝ)) / Q :=
          div_le_div_of_nonneg_right hUV hQ.le
        _ = C / (q₀ : ℝ) := by field_simp [hQ.ne', hqpos.ne']
    _ = _ := by ring

end PrimeGap186

namespace PrimeGap186

def ib_part (lo hi : ℝ) (q : ℕ) : Prop :=
  ∃ u : ℕ, 0 < u ∧ u ∣ q ∧ lo ≤ (u:ℝ) ∧ (u:ℝ) ≤ hi

theorem ib_remove (lo hi : ℝ) (q g : ℕ) (hg : 0 < g)
    (hw : ib_part lo hi (g*q)) :
    ∃ v : ℕ, 0 < v ∧ v ∣ q ∧ lo ≤ (g:ℝ)*v ∧ (v:ℝ) ≤ hi := by
  obtain ⟨u,hu,hd,hl,hh⟩ := hw
  obtain ⟨b,v,hb,hv,he⟩ := Nat.dvd_mul.mp hd
  have hpos : 0 < v := Nat.pos_of_ne_zero (fun hz => hu.ne' (by rw [← he,hz,Nat.mul_zero]))
  refine ⟨v,hpos,hv,hl.trans ?_,le_trans ?_ hh⟩
  · rw [← he, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hg hb)) (by positivity)
  · exact Nat.cast_le.mpr (Nat.le_of_dvd hu ⟨b,he.symm.trans (Nat.mul_comm ..)⟩)

theorem ib_choose (lo hi : ℝ) :
    ∃ u : ℕ → ℕ → ℕ, ∀ g q : ℕ, 0 < g → ib_part lo hi (g*q) →
      0 < u g q ∧ u g q ∣ q ∧ lo ≤ (g:ℝ) * u g q ∧ (u g q : ℝ) ≤ hi := by
  classical
  have hh (g q : ℕ) : ∃ v : ℕ, 0 < g → ib_part lo hi (g*q) →
      0 < v ∧ v ∣ q ∧ lo ≤ (g:ℝ)*v ∧ (v:ℝ) ≤ hi := by
    by_cases h : 0 < g ∧ ib_part lo hi (g*q)
    · obtain ⟨v,hv⟩ := ib_remove lo hi q g h.1 h.2
      exact ⟨v,fun _ _ => hv⟩
    exact ⟨1,fun hg hw => (h ⟨hg,hw⟩).elim⟩
  choose u hu using hh
  exact ⟨u,hu⟩

theorem ib_window_scales (x M N R Q C om δ ε U u g : ℝ)
    (hx : 1 ≤ x) (hε : 0 < ε) (hC : 2 ≤ C) (hg : 1 ≤ g) (hU : 0 < U)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (hMN : x/C ≤ M*N)
    (hNR : x^(-δ-6*ε)*N ≤ R)
    (hRQ : R*Q ≤ x^(1/2+2*om+ε))
    (hu : U ≤ u) (hu' : u ≤ 2*U)
    (hlo : x^(1/2-2*om-10*ε-δ-ε) / N ≤ g*u)
    (hhi : u ≤ x^(1/2-2*om-10*ε) / N) :
    let H := x^ε * R * Q^2 / (g*M)
    let V := Q / (g*U)
    U*V ≤ C*Q/g ∧ x^(5*ε)*H/g ≤ C*V ∧ V ≤ C*x^(4*om+2*δ+18*ε) := by
  intro H V
  have hx0 := zero_lt_one.trans_le hx
  have hg0 := zero_lt_one.trans_le hg
  have hC0 : 0 < C := by linarith
  have hu0 := hU.trans_le hu
  have hxlog := Real.log_nonneg hx
  have hglog := Real.log_nonneg hg
  have hlogC := Real.log_le_log (by norm_num : (0:ℝ) < 2) hC
  have hlogC0 := Real.log_nonneg (show 1 ≤ C by linarith)
  have hm := Real.log_le_log (div_pos hx0 hC0) hMN
  have hr := Real.log_le_log (by positivity) hNR
  have hq := Real.log_le_log (by positivity) hRQ
  have hl := Real.log_le_log (by positivity) hlo
  have hh := Real.log_le_log hu0 hhi
  have hup := Real.log_le_log hU hu
  have huq := Real.log_le_log hu0 hu'
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow] at hm hr hq hl hh hup huq
  dsimp only [H,V]
  refine ⟨?_,?_,?_⟩ <;> apply (Real.log_le_log_iff (by positivity) (by positivity)).mp <;>
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Real.log_rpow,
      Nat.cast_ofNat]
  · linarith only [hlogC0]
  · linarith only [hup,hh,hglog,hm,hq,mul_nonneg hε.le hxlog]
  · linarith only [hlogC,huq,hl,hr,hq]

end PrimeGap186

namespace PrimeGap186
theorem ib_rough
    (sieveOmega ε C cM TM cN TN : ℝ)
    (hω : 0 < sieveOmega) (hε : 0 < ε)
    (hmargin : 24 * sieveOmega + 1000 * ε ≤ 1 / 2)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN)
    (dα dβ : ℕ) (Eα Eβ A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 14 → ∀ (M N R Q γ : ℝ),
      0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      24 * sieveOmega + 7 * δ - 3 * γ + 1000 * ε ≤ -1 →
      8 * sieveOmega + 3 * δ - γ + 1000 * ε ≤ 0 →
      γ ≤ 1 / 2 →
      x ^ (-δ - 6 * ε) * N ≤ R →
      R ≤ x ^ (-4 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q →
      R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α β : ℕ →₀ ℂ),
      (∀ n ∈ α.support,
        cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      (∀ n ∈ β.support,
        cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ) →
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S,
        0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        ib_part (x ^ (1/2 - 2*sieveOmega - 10*ε - δ - ε) / N) (x ^ (1/2 - 2*sieveOmega - 10*ε) / N) p.1 ∧
        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ),
      (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S,
        ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
          η * (M * N) * (Real.log x) ^ (-A)
:= by
  classical
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTMpos : 0 < TM := hcM.trans_le hMT
  have hTNpos : 0 < TN := hcN.trans_le hNT
  have hεhalf : ε < 1 / 2 := by
    linarith only [hmargin, hω, hε]
  have hεone : ε ≤ 1 := by linarith only [hεhalf]
  let δ₀ : ℝ := 1 / 12
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
  obtain ⟨ψM, hψM, hsM, hMnonneg, hMmajor, hMderivatives⟩ := opening_majorant cM TM hcM hMT
  obtain ⟨ψN, hψN, hsN, hNnonneg, hNmajor, hNderivatives⟩ := opening_majorant cN TN hcN hNT
  choose CM hCM hCMbound using hMderivatives
  choose CN hCN hCNbound using hNderivatives
  let C₀ : ℝ := 4 * (C + TM + TN + 1)
  have hC₀four : 4 ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hC₀ : 1 ≤ C₀ := by linarith
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hCC₀ : C ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hTN₀ : 2 * TN ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hMinterval : cM / 2 ≤ 2 * TM := by linarith
  have hNinterval : cN / 2 ≤ 2 * TN := by linarith
  have hC₀two : 2 ≤ C₀ := (by norm_num : (2 : ℝ) ≤ 4).trans hC₀four
  obtain ⟨Knear, Xnear, hKnear, hXnear, hNearAt⟩ :=
    ib_band sieveOmega ε C₀ (cM / 2) (2 * TM)
      C₀ C₀ (CN 0) (CN 1) (CM 0)
      hω hε hmargin hC₀ (by positivity) hMinterval
      hC₀ hC₀ (hCN 0) (hCN 1) (hCM 0)
  let Kband := Knear
  let Xband := Xnear
  have hKband : 0 < Kband := hKnear
  have hNearK : Knear ≤ Kband := le_rfl
  have hψN1 : ContDiff ℝ 1 ψN := hψN.of_le (by simp)
  have hsNsym : Function.support ψN ⊆ Set.Icc (-C₀) C₀ :=
    hsN.trans (Set.Icc_subset_Icc (by linarith only [hcN, hC₀pos]) hTN₀)
  have hMbound : ∀ t : ℝ, |ψM t| ≤ CM 0 := by
    intro t
    simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using hCMbound 0 t
  have hNbound : ∀ t : ℝ, |ψN t| ≤ CN 0 ∧ |deriv ψN t| ≤ CN 1 := by
    intro t
    exact ⟨by simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using hCNbound 0 t,
      by simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hCNbound 1 t⟩
  have hBetaAt := opening_high_beta_subpower dβ Eβ C TN ε hCpos.le hTNpos hε
  obtain ⟨Kα, Fα, hKα, hMomentAt⟩ := opening_moment dα Eα C TM hCpos.le hTMpos
  let D : ℝ := 2 * A + |Fα| + 2
  have hD : 0 < D := by dsimp only [D]; positivity
  let k : ℕ := Nat.ceil ((1 + ((2 * dβ + 5 : ℕ) : ℝ) * 2 + 2) / ε)
  let Ltail : ℝ := max (CM 0) (CM (k + 2))
  have hLtail : 0 ≤ Ltail := (hCM 0).trans (le_max_left _ _)
  have hTailAt := (opening_padded_truncation dβ Eβ 2 C ε 1
    (by norm_num) hCpos.le hε (by norm_num)).2
      (cM / 2) (2 * TM) Ltail 0 (by positivity) hMinterval hLtail
  let Lzero : ℝ := max (CM 0) (max (CM 1) (CM 2))
  have hLzero : 0 ≤ Lzero := (hCM 0).trans (le_max_left _ _)
  have hZeroAt := opening_zero_mode dβ Eβ C TN (2 * TM) Lzero ε D
    hCpos hTNpos (by positivity) hLzero hε ψM (hψM.of_le (by simp))
    (hsM.trans (Set.Icc_subset_Icc_left (by linarith))) (by
      intro t
      refine ⟨(by simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using
        (hCMbound 0 t).trans (le_max_left _ _)), ?_, ?_⟩
      · simpa only [iteratedDeriv_one, Real.norm_eq_abs] using
          (hCMbound 1 t).trans ((le_max_left _ _).trans (le_max_right _ _))
      · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
          Real.norm_eq_abs] using
          (hCMbound 2 t).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hDiagonalAt := opening_lower_diagonal dβ sieveOmega δ₀ ε C₀
    (2 * TM) C (CM 0) Eβ 0 D hω hδ₀ hε hC₀ (by positivity) hCpos.le (hCM 0) hD.le
  let Bcount : ℝ := 2 + 4 / Real.log 2
  have hBcount : 0 < Bcount := by
    dsimp only [Bcount]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let Koff : ℝ := 36 * Kband * Bcount ^ 2 * (2 * TN)
  have hKoff : 0 < Koff := by dsimp only [Koff]; positivity
  have hLogAbsorb (K E ρ : ℝ) (hρ : 0 < ρ) :
      ∀ᶠ x : ℝ in Filter.atTop, K * (Real.log x) ^ E ≤ x ^ ρ := by
    clear * - hρ
    filter_upwards [((isLittleO_log_rpow_rpow_atTop E hρ).const_mul_left K).eventuallyLE,
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 ρ)] using hx)
  have hmain : ∀ᶠ x : ℝ in Filter.atTop,
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 14 → ∀ (M N R Q γ : ℝ), 0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      24 * sieveOmega + 7 * δ - 3 * γ + 1000 * ε ≤ -1 →
      8 * sieveOmega + 3 * δ - γ + 1000 * ε ≤ 0 →
      γ ≤ 1 / 2 →
      x ^ (-δ - 6 * ε) * N ≤ R → R ≤ x ^ (-4 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q → R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α β : ℕ →₀ ℂ),
      (∀ n ∈ α.support, cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      (∀ n ∈ β.support, cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ) →
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        ib_part (x ^ (1/2 - 2*sieveOmega - 10*ε - δ - ε) / N) (x ^ (1/2 - 2*sieveOmega - 10*ε) / N) p.1 ∧
        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ), (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S, ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
        η * (M * N) * (Real.log x) ^ (-A) := by
    filter_upwards [opening_lower_scale_resources C₀ sieveOmega δ₀ ε 1 hC₀ hω hδ₀ hε hεhalf
      (by linarith only [hmargin,hω]),
      hMomentAt, hBetaAt, hZeroAt, hDiagonalAt, hTailAt,
      hLogAbsorb Koff (4 + D) (ε / 4) (by positivity),
      hLogAbsorb 1 D 1 zero_lt_one,
      Filter.eventually_ge_atTop Xband,
      Filter.eventually_ge_atTop (max (C₀ ^ 2) (max (2 * TN)
        (Real.exp (max 1 (26 * Kα / η ^ 2)))))]
      with x hscales hmomentAt hbetaAt hzeroAt hdiagonalAt htailAt hoffAbsorb
        htailAbsorb hxband hxlarge
    obtain ⟨hxexp, hxtwo, htarget, hscaleAt⟩ := hscales
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hxtwo
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
    have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hlog1
    have hC₀square : C₀ ^ 2 ≤ x := (le_max_left _ _).trans hxlarge
    have hTNx : 2 * TN ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxlarge)
    intro δ hδ hδmax M N R Q γ hM hN hR hQ hMNlo hMNhi hNγ hγlo hγsec hγhi hNR hRhi hRQlo hRQhi
      α β hα hβ S hS a b₁ b₂ hprim
    have hMNlo₀ : x / C₀ ≤ M * N :=
      (div_le_div_of_nonneg_left hx0.le hCpos hCC₀).trans hMNlo
    have hMNhi₀ : M * N ≤ C₀ * x := hMNhi.trans
      (mul_le_mul_of_nonneg_right hCC₀ hx0.le)
    have hNRib : N ≤ C₀ * x ^ (δ + 6 * ε) * R := by
      have hmul := mul_le_mul_of_nonneg_left hNR
        (Real.rpow_nonneg hx0.le (δ + 6 * ε))
      have hcancel : x ^ (δ + 6 * ε) * (x ^ (-δ - 6 * ε) * N) = N := by
        rw [← mul_assoc, ← Real.rpow_add hx0]
        simp only [show δ + 6 * ε + (-δ - 6 * ε) = 0 by ring, Real.rpow_zero, one_mul]
      rw [hcancel] at hmul
      calc
        N ≤ x ^ (δ + 6 * ε) * R := hmul
        _ ≤ C₀ * (x ^ (δ + 6 * ε) * R) :=
          le_mul_of_one_le_left (by positivity) hC₀
        _ = C₀ * x ^ (δ + 6 * ε) * R := by ring
    have hNR₀ : N ≤ C₀ * x ^ (δ₀ + 4 * ε) * R := by
      apply hNRib.trans
      dsimp only [δ₀]
      gcongr C₀ * x ^ ?_ * R
      linarith only [hδmax,hmargin,hω]

    have hRhi₀ : R ≤ C₀ * x ^ (-2 * ε) * N := hRhi.trans (by
      calc
        x ^ (-4 * ε) * N ≤ x ^ (-2 * ε) * N := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) hN.le
        _ ≤ C₀ * (x ^ (-2 * ε) * N) := le_mul_of_one_le_left (by positivity) hC₀
        _ = _ := by ring)
    have hRQlo₀ : x ^ (1 / 2 - ε) ≤ C₀ * R * Q := hRQlo.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₀ hR.le) hQ.le)
    have hRQhi₀ : R * Q ≤ C₀ * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQhi.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hC₀)
    have hγresource : 1 / 4 + 2 * sieveOmega + δ₀ + 5 * ε ≤ γ := by
      dsimp only [δ₀]
      linarith only [hγlo,hω,hδ,hε]
    have hγdiagonal : 4 * sieveOmega + δ₀ + 6 * ε ≤ γ := by
      dsimp only [δ₀]
      linarith only [hγlo,hω,hδ,hε]
    obtain ⟨hNone, hNx, hMone, hMx, hRx, hQx, hMshort⟩ :=
      hscaleAt M N R Q γ hM hN hR hQ hMNlo₀ hMNhi₀ hNγ
        hγresource hγhi hNR₀ hRhi₀ hRQhi₀
    have hSsimple : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) := by
      intro p hp
      exact ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩
    have hScoprime : ∀ p ∈ S, Nat.Coprime p.1 p.2 :=
      fun p hp => Nat.coprime_of_squarefree_mul (hSsimple p hp).2.2
    have hβpos (n : ℕ) (hn : n ∈ β.support) : 0 < n := by
      exact_mod_cast (mul_pos hcN hN).trans_le (hβ n hn).1
    have hαpos (n : ℕ) (hn : n ∈ α.support) : 0 < n := by
      exact_mod_cast (mul_pos hcM hM).trans_le (hα n hn).1
    let NI : ℕ := ⌊TN * N⌋₊
    have hβsupport : β.support ⊆ Finset.Icc 1 NI := fun n hn =>
      Finset.mem_Icc.mpr ⟨hβpos n hn, Nat.le_floor (hβ n hn).2.1⟩
    have hNI : (NI : ℝ) ≤ TN * N := Nat.floor_le (by positivity)
    have hNIx : (NI : ℝ) ≤ x ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc
        (NI : ℝ) ≤ TN * N := hNI
        _ ≤ x * x := mul_le_mul (by linarith only [hTNx, hTNpos]) hNx hN.le hx0.le
        _ = x ^ 2 := (pow_two x).symm
    have hNIscale : (NI : ℝ) ≤ C₀ * N := hNI.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hTN₀, hTNpos]) hN.le)
    let sm : Finset ℕ := Finset.Icc 1 ⌊(2 * TM) * M⌋₊
    let w : ℕ → ℝ := fun n => ψM ((n : ℝ) / M)
    have hsm : α.support ⊆ sm := by
      intro n hn
      refine Finset.mem_Icc.mpr ⟨hαpos n hn, Nat.le_floor ?_⟩
      exact (hα n hn).2.1.trans (by nlinarith only [hTMpos, hM])
    have hw0 : ∀ n ∈ sm, 0 ≤ w n := fun n _ => hMnonneg _
    have hw1 : ∀ n ∈ α.support, 1 ≤ w n := by
      intro n hn
      exact hMmajor _ ⟨(le_div_iff₀ hM).mpr (hα n hn).1,
        (div_le_iff₀ hM).mpr (hα n hn).2.1⟩
    have hψNmajor : ∀ n ∈ β.support, 1 ≤ ψN ((n : ℝ) / N) := by
      intro n hn
      exact hNmajor _ ⟨(le_div_iff₀ hN).mpr (hβ n hn).1,
        (div_le_iff₀ hN).mpr (hβ n hn).2.1⟩
    have hαmoment := hmomentAt M hM hMx α (fun n hn =>
      ⟨hαpos n hn, (hα n hn).2.1, (hα n hn).2.2⟩)
    let H : ℕ → ℝ := fun g => x ^ ε * R * Q ^ 2 / ((g : ℝ) * M)
    obtain ⟨u,hu₀⟩ := ib_choose (x ^ (1/2 - 2*sieveOmega - 10*ε - δ - ε) / N) (x ^ (1/2 - 2*sieveOmega - 10*ε) / N)
    let shells : ℕ → ℕ := fun g => if H g < 1 then 0 else Nat.log 2 ⌊H g⌋₊ + 1
    let J : ℕ → Finset ℤ := fun g =>
      (Finset.Ioo (-((2 : ℤ) ^ shells g)) ((2 : ℤ) ^ shells g)).erase 0

    have hu : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 = p₂.2 →
        let g := Nat.gcd p₁.1 p₂.1
        0 < u g (p₁.1 / g) ∧ u g (p₁.1 / g) ∣ p₁.1 / g := by
      intro p₁ hp₁ p₂ hp₂ _ g
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (hSsimple p₁ hp₁).1
      have hd : g ∣ p₁.1 := Nat.gcd_dvd_left _ _
      have hw := (hS p₁ hp₁).2.2.2.2.2.2.2.1
      have hh := hu₀ g (p₁.1/g) hgpos (by rwa [Nat.mul_div_cancel' hd])
      exact ⟨hh.1,hh.2.1⟩
    let Ω : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (S ×ˢ S).filter (fun p => p.1.2 = p.2.2)
    let G : Finset ℕ := Ω.image (fun p => Nat.gcd p.1.1 p.2.1)
    let 𝒜 : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g =>
      (Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g)).image (fun p =>
        (p.1.2, u g (p.1.1 / g), (p.1.1 / g) / u g (p.1.1 / g), p.2.1 / g))
    let γβ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
    let L : ℕ → Finset ℤ := fun r =>
      ((γβ.support ×ˢ γβ.support).filter
        (fun p => p.1 ≠ p.2 ∧ Int.ModEq (r : ℤ) p.1 p.2)).image
          (fun p => (p.2 - p.1) / (r : ℤ))
    let LI : ℕ := ⌊(2 * TN) * N / R⌋₊
    let Lall : Finset ℤ := (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0
    let bins : ℕ → Finset ℕ := fun g => (𝒜 g).image (fun t => Nat.log 2 t.2.1)
    let block : ℕ → ℤ → ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g ℓ i =>
      (𝒜 g).filter (fun t => ℓ ∈ L t.1 ∧ Nat.log 2 t.2.1 = i)
    have hfactor := mixedFourier_offDiagonal_gcd_shift_factorization
      sm w S β (fun _ => 0) a b₁ b₂ J u hSsimple hprim hu
    have hGdata (g : ℕ) (hg : g ∈ G) :
        0 < g ∧ Squarefree g ∧ (g : ℝ) ≤ 2 * Q ∧
        Nat.Coprime (a * b₁ * b₂) g ∧
        ∀ p ∈ g.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (p : ℝ) := by
      obtain ⟨p, hpΩ, hpg⟩ := Finset.mem_image.mp hg
      obtain ⟨hp₁, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpΩ).1
      obtain ⟨hq, _, hsf, _, hqhi, _, _, _, hrough⟩ := hS p.1 hp₁
      have hgdvd : g ∣ p.1.1 := by
        rw [← hpg]
        exact Nat.gcd_dvd_left _ _
      have hgpos : 0 < g := by
        rw [← hpg]
        exact Nat.gcd_pos_of_pos_left _ hq
      have hgle : (g : ℝ) ≤ (p.1.1 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hq hgdvd
      refine ⟨hgpos, hsf.of_mul_left.squarefree_of_dvd hgdvd, hgle.trans hqhi,
        (hprim p.1 hp₁).of_dvd_right (dvd_mul_of_dvd_left hgdvd p.1.2), ?_⟩
      intro t ht
      exact hrough t (Nat.primeFactors_mono hgdvd hq.ne' ht)
    have hLall : ∀ r ∈ S.image Prod.snd, L r ⊆ Lall := by
      intro r hr ℓ hℓ
      have hℓne : ℓ ≠ 0 := (hfactor.2.1 r hr ℓ hℓ).1
      have hsupport0 : β.support ⊆ Finset.Icc 0 (0 + NI) := by
        intro n hn
        exact Finset.mem_Icc.mpr
          ⟨Nat.zero_le n, by simpa only [zero_add] using (Finset.mem_Icc.mp (hβsupport hn)).2⟩
      have hnat : ℓ.natAbs * r ≤ NI := hfactor.2.2.1 0 NI hsupport0 r hr ℓ hℓ
      have hRr : R ≤ (r : ℝ) := by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨_, _, _, _, _, hrlow, _, _⟩ := hS p hp
        exact hrlow
      have hreal : (ℓ.natAbs : ℝ) * (r : ℝ) ≤ (NI : ℝ) := by exact_mod_cast hnat
      have hratio : (ℓ.natAbs : ℝ) ≤ (2 * TN) * N / R := by
        apply (le_div_iff₀ hR).2
        calc
          (ℓ.natAbs : ℝ) * R ≤ (ℓ.natAbs : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hRr (Nat.cast_nonneg _)
          _ ≤ (NI : ℝ) := hreal
          _ ≤ TN * N := hNI
          _ ≤ (2 * TN) * N :=
            mul_le_mul_of_nonneg_right (by linarith only [hTNpos]) hN.le
      have hℓLI : ℓ.natAbs ≤ LI := Nat.le_floor hratio
      have hℓabs : |ℓ| ≤ (LI : ℤ) := by
        have hh : (ℓ.natAbs : ℤ) ≤ (LI : ℤ) := by exact_mod_cast hℓLI
        simpa only [Int.natCast_natAbs] using hh
      exact Finset.mem_erase.mpr ⟨hℓne, Finset.mem_Icc.mpr (abs_le.mp hℓabs)⟩
    have hSelected (g : ℕ) (hg : g ∈ G)
        (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜 g) :
        x ^ (1/2 - 2*sieveOmega - 10*ε - δ - ε) / N ≤ (g:ℝ) * t.2.1 ∧ (t.2.1 : ℝ) ≤ x ^ (1/2 - 2*sieveOmega - 10*ε) / N := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      have hpg := (Finset.mem_filter.mp hp).2
      have hpΩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      obtain ⟨hp₁, _⟩ := Finset.mem_product.mp hpΩ.1
      have hgpos := (hGdata g hg).1
      have hgq : g ∣ p.1.1 := by rw [← hpg]; exact Nat.gcd_dvd_left _ _
      have hrec' : g * (p.1.1 / g) = p.1.1 := Nat.mul_div_cancel' hgq
      have hw := (hS p.1 hp₁).2.2.2.2.2.2.2.1
      rw [← hrec'] at hw
      exact (hu₀ g (p.1.1/g) hgpos hw).2.2
    have hBins (g : ℕ) (hg : g ∈ G) :
        ((bins g).card : ℝ) ≤ Bcount * Real.log x := by
      have hgpos := (hGdata g hg).1
      have hQsquare : 2 * Q ≤ x ^ 2 :=
        (opening_frequency_cutoff_power_bounds x ε M R Q g hxtwo hεone hMone
          hR.le hQ.le hRx hQx hgpos).2
      have hsubset : bins g ⊆ Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1) := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨_, huPos, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t ht
        have hqPos : 0 < g * t.2.1 * t.2.2.1 := (hSsimple _ htS).1
        have huDvd : t.2.1 ∣ g * t.2.1 * t.2.2.1 :=
          dvd_mul_of_dvd_left (dvd_mul_left t.2.1 g) t.2.2.1
        have huUpper : (t.2.1 : ℝ) ≤ x ^ 2 := by
          calc
            (t.2.1 : ℝ) ≤ ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_of_dvd hqPos huDvd
            _ ≤ 2 * Q := by
              obtain ⟨_, _, _, _, hqhi, _, _, _⟩ := hS _ htS
              exact hqhi
            _ ≤ x ^ 2 := hQsquare
        simpa only [Nat.log2_eq_log_two] using
          (opening_selected_dyadic_log_budget x hx1 t.2.1 huPos huUpper).1
      have hcard : ((bins g).card : ℝ) ≤
          ((Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      have hbudget := (opening_selected_dyadic_log_budget x hx1 1 (by decide)
        (by simpa only [Nat.cast_one] using
          (show (1 : ℝ) ≤ x ^ 2 from by nlinarith only [hxtwo]))).2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hnonneg : 0 ≤ (2 / Real.log 2) * Real.log x := by positivity
      calc
        ((bins g).card : ℝ) ≤ 2 * Real.log x / Real.log 2 + 1 := hcard.trans hbudget
        _ = (2 / Real.log 2) * Real.log x + 1 := by ring
        _ ≤ (2 / Real.log 2) * Real.log x + Real.log x := add_le_add_right hlog1 _
        _ ≤ 2 * ((2 / Real.log 2) * Real.log x + Real.log x) := by
          linarith only [hnonneg, hlog0.le]
        _ = Bcount * Real.log x := by dsimp only [Bcount]; ring
    have hShells (g : ℕ) (hg : g ∈ G) : (shells g : ℝ) ≤ Bcount * Real.log x := by
      have hupper := (opening_frequency_cutoff_power_bounds x ε M R Q g
        hxtwo hεone hMone hR.le hQ.le
        hRx hQx (hGdata g hg).1).1
      have hupperReal : H g ≤ x ^ (4 : ℝ) := by
        simpa only [H, Real.rpow_ofNat] using hupper
      simpa only [shells, Bcount] using opening_padded_count x (H g) hxexp hupperReal
    let Ebase : ℝ := M * N ^ 2 / R * (Real.log x) ^ (-D)
    have hEbase : 0 ≤ Ebase := by dsimp only [Ebase]; positivity
    have hSwitch (q : ℕ) (hq : Nat.Coprime (a * b₁ * b₂) q)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        Nat.Coprime (a * b * b') q := by
      have ha : Nat.Coprime a q := hq.coprime_mul_right.coprime_mul_right
      have h₁ : Nat.Coprime b₁ q := hq.coprime_mul_right.coprime_mul_left
      have h₂ : Nat.Coprime b₂ q := hq.coprime_mul_left
      have hside (z : ℕ) (hz : z ∈ ({b₁, b₂} : Finset ℕ)) : Nat.Coprime z q := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h₁
        · exact h₂
      exact (ha.mul_left (hside b hb)).mul_left (hside b' hb')
    have hOffDiagonalBound (c : ℕ × ℕ → ℂ)
        (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        ‖∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else
                    β n₁ * star (β n₂) *
                      ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                        mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                          ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)‖ ≤ Ebase := by
      clear htailAt hzeroAt hdiagonalAt hαmoment
      have hprimSides : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
        fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
      let F : ℕ → ℤ → Finset (ℕ × ℕ × ℕ × ℕ) → Finset ℤ → ℂ :=
        fun g ℓ B J' =>
          ∑ t ∈ B,
            c (g * t.2.1 * t.2.2.1, t.1) * star (c (g * t.2.2.2, t.1)) *
              ((M : ℂ) / ((t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℂ)) *
                ∑ n ∈ γβ.support.filter (fun n =>
                  Int.gcd n ((t.1 * g * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
                  Int.gcd (n + ℓ * (t.1 : ℤ)) ((g * t.2.2.2 : ℕ) : ℤ) = 1),
                  γβ n * star (γβ (n + ℓ * (t.1 : ℤ))) *
                    (sourceCompatibility t.1 g b b' ℓ n : ℂ) *
                      ∑ h ∈ J', sourcePhi ψM M
                        (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) h *
                          sourceTheta t.1 g t.2.1 t.2.2.1 t.2.2.2 a b b' ℓ n h
      let Jpos : ℕ → Finset ℤ := fun j =>
        Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1))
      let Jneg : ℕ → Finset ℤ := fun j =>
        Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j))
      let Fband : ℕ → ℤ → ℕ → ℕ → Bool → ℂ := fun g ℓ i j side =>
        F g ℓ (block g ℓ i) (if side then Jneg j else Jpos j)
      have hPoint : ∀ g ∈ G, ∀ ℓ ∈ (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0,
          ∀ i ∈ bins g, ∀ j ∈ Finset.range (shells g), ∀ side : Bool,
            ‖Fband g ℓ i j side‖ ≤
              Kband * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) *
                x ^ (-ε / 4) := by
        intro g hg ℓ _hℓ i _hi j hj side
        have hgpos : 0 < g := (hGdata g hg).1
        by_cases hempty : block g ℓ i = ∅
        · simp only [Fband, F, hempty, Finset.sum_empty, norm_zero]
          positivity
        have hHone : 1 ≤ H g := by
          by_contra hbad
          have hsmallH : H g < 1 := lt_of_not_ge hbad
          simp [shells, hsmallH] at hj
        have hBlockGpos : 0 < (g : ℝ) := by exact_mod_cast hgpos
        have hBlockHpos : 0 < H g := zero_lt_one.trans_le hHone
        have hBlockTwo : (2 : ℝ) ≤ C₀ := (by norm_num : (2 : ℝ) ≤ 4).trans hC₀four
        have hPhase : ∀ t ∈ block g ℓ i,
            ‖c (g * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
            ‖c (g * t.2.2.2, t.1)‖ ≤ 1 := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, hp₂, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          exact ⟨hc _ hp₁, hc _ hp₂⟩
        have hPrimitive : ∀ t ∈ block g ℓ i, Nat.Coprime a t.1 := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, _, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          have hp := hprimSides _ hp₁
          exact hp.coprime_mul_right.coprime_mul_right.of_dvd_right (dvd_mul_left _ _)
        have hbg : Nat.Coprime b g :=
          (hSwitch _ (hGdata g hg).2.2.2.1 b hb b' hb').coprime_mul_right.coprime_mul_left
        have hβCarrier : β.support ⊆ Finset.Icc 1 ⌊C₀ * N⌋₊ := by
          intro n hn
          refine Finset.mem_Icc.mpr ⟨hβpos n hn, Nat.le_floor ?_⟩
          exact (hβ n hn).2.1.trans (mul_le_mul_of_nonneg_right
            (by linarith only [hTN₀, hTNpos]) hN.le)
        have hβBound : ∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100) := by
          intro n hn
          exact (hβ n hn).2.2.trans (hbetaAt n (hβpos n hn)
            ((hβ n hn).2.1.trans (mul_le_mul_of_nonneg_left hNx hTNpos.le)))
        have hβMajor : ∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - 0) / N) := by
          intro n hn
          simpa only [sub_zero] using hψNmajor n hn
        have hjShell : j ∈ Finset.range (Nat.log 2 ⌊H g⌋₊ + 1) := by
          simpa only [shells, ite_eq_right (not_lt_of_ge hHone)] using hj
        have hShellWindow : 1 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ H g :=
          (padded_dyadic_cutoff_bounds (H g) hHone).2.2.2.2.2.2 j hjShell
        have hShellUpper : (2 : ℝ) ^ (j + 1) ≤ 2 * H g := by
          calc
            (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ, mul_comm]
            _ ≤ 2 * H g := mul_le_mul_of_nonneg_left hShellWindow.2 zero_le_two
        have hJband : ∀ h ∈ (if side then Jneg j else Jpos j),
            h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H g := by
          intro h hh
          cases side with
          | false =>
            change h ∈ Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)) at hh
            have hmem := Finset.mem_Ico.mp hh
            have hpos : 0 < h := (pow_pos (by norm_num : (0 : ℤ) < 2) j).trans_le hmem.1
            refine ⟨ne_of_gt hpos, ?_⟩
            have hreal : (h : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hmem.2
            have hrealpos : 0 ≤ (h : ℝ) := by exact_mod_cast hpos.le
            rw [abs_of_nonneg hrealpos]
            exact hreal.le.trans hShellUpper
          | true =>
            change h ∈ Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j)) at hh
            have hmem := Finset.mem_Ioc.mp hh
            have hneg : h < 0 := hmem.2.trans_lt
              (neg_lt_zero.mpr (pow_pos (by norm_num : (0 : ℤ) < 2) j))
            refine ⟨ne_of_lt hneg, ?_⟩
            have hreal : -((2 : ℝ) ^ (j + 1)) < (h : ℝ) := by exact_mod_cast hmem.1
            have hrealneg : (h : ℝ) ≤ 0 := by exact_mod_cast hneg.le
            rw [abs_of_nonpos hrealneg]
            exact (show -(h : ℝ) ≤ (2 : ℝ) ^ (j + 1) by linarith only [hreal]).trans
              hShellUpper
        have hKbound (K : ℝ) (hK : K ≤ Kband) :
            K * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 4) ≤
              Kband * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 4) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hM.le) hN.le)
                (Nat.cast_nonneg _)) hBlockGpos.le)
            (Real.rpow_nonneg hx0.le _)
        let U : ℝ := (2 : ℝ)^i
        let V : ℝ := Q / ((g:ℝ)*U)
        have hU : 0 < U := by dsimp only [U]; positivity
        have hV : 0 < V := by dsimp only [V]; positivity
        have hTupleGeometry (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ block g ℓ i) :
            U ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ 2 * U ∧ (t.2.2.1 : ℝ) ≤ 2 * V := by
          have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
          have htbin : Nat.log 2 t.2.1 = i := (Finset.mem_filter.mp ht).2.2
          obtain ⟨_, htu, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t htA
          have huLo : U ≤ (t.2.1 : ℝ) := by
            have hn : 2 ^ i ≤ t.2.1 := by
              simpa only [htbin] using Nat.pow_log_le_self 2 htu.ne'
            dsimp only [U]
            exact_mod_cast hn
          have huHi : (t.2.1 : ℝ) < 2 * U := by
            have hn : t.2.1 < 2 ^ (i + 1) := by
              simpa only [htbin] using
                Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) t.2.1
            have hr : (t.2.1 : ℝ) < (2 : ℝ) ^ (i + 1) := by exact_mod_cast hn
            simpa only [U, pow_succ, mul_comm] using hr
          obtain ⟨_, _, _, _, hqHi, _, _, _, _⟩ := hS _ htS
          have hq : (g:ℝ) * (t.2.1:ℝ) * t.2.2.1 ≤ 2 * Q := by
            simpa only [Nat.cast_mul] using hqHi
          refine ⟨huLo, huHi.le, ?_⟩
          unfold V
          rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
          exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            huLo hBlockGpos.le) (Nat.cast_nonneg _)) hq
        obtain ⟨t₀,ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨htlow,hthigh⟩ := hSelected g hg t₀ (Finset.mem_filter.mp ht₀).1
        obtain ⟨hUlow,hUhi,_⟩ := hTupleGeometry t₀ ht₀
        obtain ⟨hUV,hVlo,hVhi⟩ := ib_window_scales x M N R Q C₀ sieveOmega δ ε U
          (t₀.2.1:ℝ) (g:ℝ) hx1 hε hBlockTwo (by exact_mod_cast hgpos) hU
          hM hN hR hQ hMNlo₀ hNR hRQhi hUlow hUhi htlow hthigh
        have hFamily : ∀ t ∈ block g ℓ i,
            0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
            Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
            R ≤ (t.1:ℝ) ∧ (t.1:ℝ) ≤ 2*R ∧
            (t.2.1:ℝ) ≤ C₀*U ∧ (t.2.2.1:ℝ) ≤ C₀*V ∧
            Q ≤ ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) ∧
            Q ≤ ((g * t.2.2.2 : ℕ) : ℝ) ∧ ((g * t.2.2.2 : ℕ) : ℝ) ≤ C₀*Q := by
          intro t ht
          obtain ⟨hrt, htu, htv, htq, htS₁, htS₂, _, _, hsf, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          obtain ⟨_,_,_,hq₁lo,_,hrlo,hrhi,_,_⟩ := hS _ htS₁
          obtain ⟨_,_,_,hq₂lo,hq₂hi,_,_,_,_⟩ := hS _ htS₂
          obtain ⟨_,huHi,hvHi⟩ := hTupleGeometry t ht
          exact ⟨hrt,htu,htv,htq,hsf,hrlo,hrhi,
            huHi.trans (mul_le_mul_of_nonneg_right hBlockTwo hU.le),
            hvHi.trans (mul_le_mul_of_nonneg_right hBlockTwo hV.le),
            hq₁lo,hq₂lo,hq₂hi.trans (mul_le_mul_of_nonneg_right hBlockTwo hQ.le)⟩
        have hraw := hNearAt x hxband δ hδ hδmax
          M N R Q (H g) U V γ hM hN hR hQ hU hV hMNlo₀ hNγ hNRib hRhi₀ hRQhi₀
          hγlo hγsec hγhi g a b b' hgpos rfl hHone hUV hVlo hVhi
          (block g ℓ i) (if side then Jneg j else Jpos j)
          hFamily hJband hPrimitive hbg c hPhase ℓ 0 ψM ψN
          hsM hMbound hψN1 hsNsym hNnonneg hNbound β hβCarrier hβBound hβMajor
        dsimp only at hraw
        dsimp only [Fband,F]
        exact (norm_sum_le _ _).trans (hraw.trans (hKbound Knear hNearK))

      have htwoQ : 2 * Q ≤ x ^ 2 := by
        calc
          2 * Q ≤ 2 * x := mul_le_mul_of_nonneg_left hQx (by norm_num)
          _ ≤ x * x := mul_le_mul_of_nonneg_right hxtwo hx0.le
          _ = x ^ 2 := (pow_two x).symm
      have hQI : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 :=
        (Nat.floor_le (by positivity : 0 ≤ 2 * Q)).trans htwoQ
      have hGI : ∀ g ∈ G, 0 < g ∧ g ≤ ⌊2 * Q⌋₊ :=
        fun g hg => ⟨(hGdata g hg).1, Nat.le_floor (hGdata g hg).2.2.1⟩
      have hLI : (LI : ℝ) ≤ (2 * TN) * N / R := Nat.floor_le (by positivity)
      have hsum := opening_summed_bands x (ε / 6) Kband Bcount (2 * TN) M N R
        hxexp hKband.le hBcount.le (by positivity) hM.le hN.le hR
        G ⌊2 * Q⌋₊ LI bins shells Fband hGI hQI hLI hBins hShells (by
          simpa only [show -3 * (ε / 6) / 2 = -ε / 4 by ring] using hPoint)
      have hsplit := opening_off_diagonal_split (cM / 2) (2 * TM) M
        (by positivity) hMinterval hM ψM hsM S β c a b b' shells u
        hSsimple hprimSides hu Lall hLall
      have hLogProduct :
          (Real.log x) ^ (4 + D) * (Real.log x) ^ (-D) = (Real.log x) ^ 4 := by
        rw [← Real.rpow_add hlog0, show (4 + D) + (-D) = (4 : ℝ) by ring]
        norm_num
      have hXProduct : x ^ (ε / 4) * x ^ (-ε / 4) = 1 := by
        rw [← Real.rpow_add hx0, show ε / 4 + (-ε / 4) = 0 by ring,
          Real.rpow_zero]
      have hOffScalar :
          Koff * (Real.log x) ^ 4 * x ^ (-ε / 4) ≤ (Real.log x) ^ (-D) := by
        calc
          _ = (Koff * (Real.log x) ^ (4 + D)) *
              ((Real.log x) ^ (-D) * x ^ (-ε / 4)) := by
            calc
              _ = Koff * ((Real.log x) ^ (4 + D) * (Real.log x) ^ (-D)) *
                  x ^ (-ε / 4) := by rw [hLogProduct]
              _ = _ := by ring
          _ ≤ x ^ (ε / 4) *
              ((Real.log x) ^ (-D) * x ^ (-ε / 4)) :=
            mul_le_mul_of_nonneg_right hoffAbsorb (by positivity)
          _ = (Real.log x) ^ (-D) := by
            calc
              _ = (Real.log x) ^ (-D) *
                  (x ^ (ε / 4) * x ^ (-ε / 4)) := by ring
              _ = _ := by rw [hXProduct, mul_one]
      calc
        _ ≤ ∑ g ∈ G, ∑ ℓ ∈ Lall, ∑ i ∈ bins g, ∑ j ∈ Finset.range (shells g),
            (‖F g ℓ (block g ℓ i) (Jpos j)‖ +
              ‖F g ℓ (block g ℓ i) (Jneg j)‖) := hsplit
        _ ≤ 36 * Kband * Bcount ^ 2 * (2 * TN) * (M * N ^ 2 / R) *
            (Real.log x) ^ 4 * x ^ (-ε / 4) := by
          simpa only [Fband, Bool.false_eq_true, ↓reduceIte,
            show -3 * (ε / 6) / 2 = -ε / 4 by ring] using hsum
        _ = (M * N ^ 2 / R) *
            (Koff * (Real.log x) ^ 4 * x ^ (-ε / 4)) := by
          dsimp only [Koff]
          ring
        _ ≤ (M * N ^ 2 / R) * (Real.log x) ^ (-D) :=
          mul_le_mul_of_nonneg_left hOffScalar (by positivity)
        _ = Ebase := rfl
    clear hNearAt hfactor hGdata hLall hBins hShells hu hψNmajor
    have hbaseOne : 1 ≤ M * N ^ 2 / R := by
      have hRsmall : R ≤ C₀ * N := hRhi₀.trans (by
        have hpow := Real.rpow_le_one_of_one_le_of_nonpos hx1
          (show -2 * ε ≤ 0 by linarith only [hε])
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC₀pos.le) hN.le)
      have hMNbig : C₀ ≤ M * N := by
        calc
          C₀ = C₀ ^ 2 / C₀ := by field_simp
          _ ≤ x / C₀ := div_le_div_of_nonneg_right hC₀square hC₀pos.le
          _ ≤ M * N := hMNlo₀
      apply (le_div_iff₀ hR).mpr
      calc
        1 * R = R := one_mul R
        _ ≤ C₀ * N := hRsmall
        _ ≤ (M * N) * N := mul_le_mul_of_nonneg_right hMNbig hN.le
        _ = M * N ^ 2 := by ring
    have hTailSmall : x ^ (-1 : ℝ) ≤ Ebase := by
      have hlogpower : (Real.log x) ^ D ≤ x := by
        simpa only [one_mul, Real.rpow_one] using htailAbsorb
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hlog0 D) hlogpower
      calc
        x ^ (-1 : ℝ) ≤ (Real.log x) ^ (-D) := by
          simpa only [Real.rpow_neg_one, Real.rpow_neg hlog0.le] using hinv
        _ ≤ M * N ^ 2 / R * (Real.log x) ^ (-D) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hlog0.le _) hbaseOne
    have hRlower : x ^ (-δ₀ - 4 * ε) * N / C₀ ≤ R := by
      calc
        x ^ (-δ₀ - 4 * ε) * N / C₀ = N / (C₀ * x ^ (δ₀ + 4 * ε)) := by
          rw [show -δ₀ - 4 * ε = -(δ₀ + 4 * ε) by ring, Real.rpow_neg hx0.le]
          ring_nf
        _ ≤ R := (div_le_iff₀ (mul_pos hC₀pos (Real.rpow_pos_of_pos hx0 _))).mpr
          (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hNR₀)
    have hScales : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        (p.1 : ℝ) ≤ x ^ (2 : ℝ) ∧ (p.2 : ℝ) ≤ x ^ (2 : ℝ) := by
      intro p hp
      obtain ⟨hq, hr, _, hqlo, hqhi, hrlo, hrhi, _⟩ := hS p hp
      have hQ2 : 2 * Q ≤ x ^ 2 := by nlinarith only [hQx, hxtwo]
      have hR2 : 2 * R ≤ x ^ 2 := by nlinarith only [hRx, hxtwo]
      exact ⟨hq, hr, hScoprime p hp, hqlo, hqhi, hrlo, hrhi,
        by simpa only [Real.rpow_two] using hqhi.trans hQ2,
        by simpa only [Real.rpow_two] using hrhi.trans hR2⟩
    have hEnergy : ∀ c : ℕ × ℕ → ℂ, (∀ p ∈ S, ‖c p‖ = 1) →
        dispersionEnergy sm w S β c a b₁ b₂ ≤ 13 * Ebase := by
      intro c hc
      have hc' : ∀ p ∈ S, ‖c p‖ ≤ 1 := fun p hp => (hc p hp).le
      let Dcorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n ∈ β.support, β n * star (β n) *
                  (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ)
      let Ocorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else β n₁ * star (β n₂) *
                    ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                      mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                        ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)
      apply opening_four_energy sm w S β c a b₁ b₂ Ebase Dcorr Ocorr
      · intro b hb b' hb'
        have hprimitive : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
          fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
        have htail := htailAt S β c NI M Q R hM hQ hR hβsupport hNIx
          (fun n hn => (hβ n hn).2.2) hc' hScales a b b' hprimitive ψM hψM hsM
          (by
            intro t
            simp only [Real.rpow_zero, mul_one]
            exact ⟨by simpa only [iteratedDeriv_zero] using
              (hCMbound 0 t).trans (le_max_left _ _),
              (hCMbound (k + 2) t).trans (le_max_right _ _)⟩) hMshort
        let V : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun r q₁ q₂ n₁ n₂ =>
          if n₁ = n₂ then (mixedFiberMass sm w q₁ q₂ r a b b' n₁ n₂ : ℂ)
          else mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂ 0 +
            ∑ h ∈ J (Nat.gcd q₁ q₂),
              mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂
                ((h : ZMod (r * Nat.lcm q₁ q₂)).val)
        have htail' :
            ‖mixedCorrelation sm w S β c a b b' -
                (∑ r ∈ S.image Prod.snd,
                  ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                    ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                      c p₁ * star (c p₂) *
                        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                          β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂)‖ ≤ x ^ (-1 : ℝ) := by
          clear * - htail
          simpa only [opening_padded_window, V, J, shells, H, sm, w] using htail
        have hidentity := opening_truncated_identity sm w S β c a b b' J
        change
          (∑ r ∈ S.image Prod.snd,
            ∑ p₁ ∈ S.filter (fun p => p.2 = r),
              ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                c p₁ * star (c p₂) *
                  ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                    β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂) =
            Dcorr b b' + offDiagonalZeroMode sm w S β c a b b' + Ocorr b b' at hidentity
        rw [hidentity] at htail'
        refine ⟨htail'.trans hTailSmall, ?_, hOffDiagonalBound c hc' b hb b' hb'⟩
        have hdiag := hdiagonalAt γ M Q R NI hγdiagonal hγhi hM hQ hR
          (by simpa only [← hNγ] using hMNlo₀)
          (by simpa only [← hNγ] using hMNhi₀)
          (by simpa only [← hNγ] using hRlower)
          (by simpa only [← hNγ] using hRhi₀) hRQhi₀
          (by simpa only [← hNγ] using hNIscale) S β c hβsupport
          (fun n hn => (hβ n hn).2.2) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi⟩)
          a b b' ψM (by
            intro t
            simpa only [Real.rpow_zero, mul_one, iteratedDeriv_zero, Real.norm_eq_abs]
              using hCMbound 0 t)
        calc
          ‖Dcorr b b'‖ ≤
              ∑ r ∈ S.image Prod.snd,
                ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                  ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                    ‖c p₁ * star (c p₂) *
                      (∑ n ∈ β.support, β n * star (β n) *
                        (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ))‖ := by
            dsimp only [Dcorr]
            apply norm_sum_le_of_le
            intro r _
            apply norm_sum_le_of_le
            intro p₁ _
            exact norm_sum_le _ _
          _ ≤ Ebase := by simpa only [← hNγ, sm, w, Ebase] using hdiag
      · have hRhiC : R ≤ C * x ^ (-2 * ε) * N := hRhi.trans (by
          calc
            x ^ (-4 * ε) * N ≤ x ^ (-2 * ε) * N := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) hN.le
            _ ≤ C * (x ^ (-2 * ε) * N) := le_mul_of_one_le_left (by positivity) hC
            _ = _ := by ring)
        have hz := hzeroAt M N R Q hM hN hR hQ hMone hNx hQx hRhiC
          sm S β c a b₁ b₂
          (fun n hn => ⟨hβpos n hn, (hβ n hn).2.1, (hβ n hn).2.2⟩) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, _, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hrlo, hrhi, hqhi⟩)
          hprim (fun p hp => (hS p hp).2.2.2.2.2.2.2.2)
        exact hz
    clear hOffDiagonalBound htailAt hzeroAt hdiagonalAt
    have hCauchy := opening_final_cauchy α β S sm w a b₁ b₂ R (13 * Ebase) hR
      (mul_nonneg (by norm_num) hEbase)
      (fun p hp => by
        obtain ⟨hq, hr, _, _, _, _, hrhi, _⟩ := hS p hp
        exact ⟨hq, hr, hrhi⟩) hprim hsm hw0 hw1 hEnergy
    refine opening_cauchy_logarithmic_absorption
      hM hN hR hKα hη hlog1
      ((le_max_right _ _).trans ((le_max_right _ _).trans hxlarge))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hαmoment ?_
    simpa only [Ebase, D] using hCauchy
  obtain ⟨X₀, hX₀⟩ := hmain.exists_forall_of_atTop
  refine ⟨max (Real.exp 1) X₀, le_max_left _ _, ?_⟩
  intro x hx
  exact hX₀ x ((le_max_right _ _).trans hx)

end PrimeGap186
