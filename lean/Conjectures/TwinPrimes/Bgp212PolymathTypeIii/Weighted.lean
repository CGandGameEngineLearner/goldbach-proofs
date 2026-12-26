import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CorrelationEstimates
/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

-- Modifications for Gap212 use a single prescribed divisor and the corresponding
-- unoptimized second moment instead of dense divisibility.
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace BgpSingle
open PrimeGap186 UniqueFactorizationMonoid
open scoped ContDiff

def Cut (x om Δ : ℝ) (n : ℕ) : Prop :=
  ∃ r : ℕ, r ∣ n ∧ x ^ (1/3 + Δ/3 - 4*om/3 - Δ/4) < r ∧
    (r : ℝ) < x ^ (1/3 + Δ/3 - 4*om/3)

theorem selectCut (x om Δ : ℝ) (hx : 1 ≤ x) (hΔ : 0 < Δ)
    (b : ℕ+) (D : Finset ℕ+) (hD : ∀ d ∈ D, Cut x om Δ ((b : ℕ)*(d : ℕ))) :
    ∃ ρ σ : ℕ+ → ℕ+, (∀ d ∈ D, d = ρ d * σ d) ∧
      ∀ d ∈ D, x ^ (1/3 + Δ/3 - 4*om/3) / ((b : ℝ)*x^Δ) ≤ (σ d : ℝ) ∧
        (σ d : ℝ) ≤ x ^ (1/3 + Δ/3 - 4*om/3) := by
  have hx0 := zero_lt_one.trans_le hx
  have single (d : ℕ+) (hd : d ∈ D) :
      ∃ ρ σ : ℕ+, d = ρ * σ ∧
        x ^ (1/3 + Δ/3 - 4*om/3) / ((b : ℝ)*x^Δ) ≤ (σ : ℝ) ∧
        (σ : ℝ) ≤ x ^ (1/3 + Δ/3 - 4*om/3) := by
    obtain ⟨r, hr, hlo, hhi⟩ := hD d hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hr
    have hu0 := Nat.pos_of_dvd_of_pos hu b.pos
    have hv0 := Nat.pos_of_dvd_of_pos hv d.pos
    obtain ⟨w, hw⟩ := hv
    have hw0 : 0 < w := Nat.pos_of_dvd_of_pos (show w ∣ (d : ℕ) by rw [hw]; exact dvd_mul_left _ _) d.pos
    refine ⟨⟨w,hw0⟩, ⟨v,hv0⟩, PNat.eq (hw.trans (mul_comm _ _)), ?_, ?_⟩
    · rw [mul_comm (b : ℝ), ← div_div]
      apply (div_le_iff₀ (by positivity : 0 < (b : ℝ))).mpr
      rw [← Real.rpow_sub hx0]
      exact (Real.rpow_le_rpow_of_exponent_le hx (by linarith :
        1/3 + Δ/3 - 4*om/3 - Δ ≤ 1/3 + Δ/3 - 4*om/3 - Δ/4)).trans
        (hlo.le.trans (by
          change (↑(u*v : ℕ) : ℝ) ≤ (v : ℝ) * (b : ℝ)
          rw [Nat.cast_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_dvd b.pos hu))
            (Nat.cast_nonneg _)))
    · exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hu0 hv0) (dvd_mul_left v u))).trans hhi.le
  choose! ρ σ h using single
  exact ⟨ρ, σ, fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩

theorem fixedMoment
    (b Qlo Qcenter Y M Hb Tψ Lw Wη Wα : ℝ) (τ Ω : ℕ)
    (hb : 0 < b) (hQlo : 0 < Qlo) (hQcenter : Qlo ≤ Qcenter)
    (hY : 1 ≤ Y) (hM : 1 ≤ M) (hHb : 1 ≤ Hb)
    (hTψ : 1 ≤ Tψ) (hLw : 0 ≤ Lw) (hWη : 0 ≤ Wη) (hWα : 0 ≤ Wα)
    (hτ : 1 ≤ τ) (S : ℝ) (hS : 1 ≤ S) :
    let Dscale : ℝ :=
      2 * Wη ^ 2 * Wα ^ 2 * Lw * (2 * Tψ * Hb + 1) *
        (9 : ℝ) ^ Ω * (τ : ℝ) * (M + 1) * Qlo * S / b
    let Oscale : ℝ :=
      (6 * (2 * Tψ + 3)) * Lw * Wη ^ 2 * Wα ^ 2 *
        (9 : ℝ) ^ (2 * Ω) * (τ : ℝ) ^ 2 * ((M + 1) ^ 2 + (M + 1)) *
          (768 * (τ : ℝ) * Hb * Qlo * Real.sqrt S / b +
            576 * Real.sqrt (2 * b * Y) * Qlo ^ 3 /
              (b ^ 3 * Real.sqrt S))
    let Loss : ℝ :=
      (2 * Tψ + 3) * Lw * Wη ^ 2 * Wα ^ 2 *
        (9 : ℝ) ^ (2 * Ω) * (τ : ℝ) ^ 3
    Dscale + Oscale ≤ 82944 * Loss *
        (Hb * M * (Qcenter/b) * S + Hb * M^2 * (Qcenter/b) * Real.sqrt S +
          Real.sqrt (b*Y) * M^2 * (Qcenter/b)^3 / Real.sqrt S) := by
  intro Dscale Oscale Loss
  let a := Qcenter / b
  let y := b * Y
  have hSpos := zero_lt_one.trans_le hS
  have hy : 0 < y := mul_pos hb (zero_lt_one.trans_le hY)
  have ha : 0 < a := div_pos (hQlo.trans_le hQcenter) hb
  let X₁ : ℝ := Hb * M * a * S
  let X₂ : ℝ := Hb * M ^ 2 * a * Real.sqrt S
  let X₃ : ℝ := Real.sqrt y * M ^ 2 * a ^ 3 / Real.sqrt S
  have hX₁ : 0 ≤ X₁ := by dsimp only [X₁]; positivity
  have hX₂ : 0 ≤ X₂ := by dsimp only [X₂]; positivity
  have hsqrt2 : Real.sqrt (2 : ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
  let E : ℝ := Lw * Wη ^ 2 * Wα ^ 2
  let P : ℝ := (2 * Tψ + 3) * E * (9 : ℝ) ^ (2 * Ω)
  let R : ℝ := Qlo / b
  let F : ℝ := (M + 1) ^ 2 + (M + 1)
  have hE : 0 ≤ E :=
    mul_nonneg (mul_nonneg hLw (pow_nonneg hWη 2)) (pow_nonneg hWα 2)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hR : 0 < R := div_pos hQlo hb
  have hRa : R ≤ a := div_le_div_of_nonneg_right hQcenter hb.le
  have hLoss : Loss = P * (τ : ℝ) ^ 3 := by dsimp only [Loss, P, E]; ring
  have hLoss0 : 0 ≤ Loss := by rw [hLoss]; positivity
  have hτR : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hτ₁₃ : (τ : ℝ) ≤ (τ : ℝ) ^ 3 := le_self_pow₀ hτR (by decide)
  have hτ₂₃ : (τ : ℝ) ^ 2 ≤ (τ : ℝ) ^ 3 :=
    pow_le_pow_right₀ hτR (by decide : 2 ≤ 3)
  have hΩ : (9 : ℝ) ^ Ω ≤ (9 : ℝ) ^ (2 * Ω) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) (by omega)
  have hTscale : 2 * Tψ * Hb + 1 ≤ (2 * Tψ + 3) * Hb := by
    nlinarith only [hHb]
  have hMplus : M + 1 ≤ 2 * M := by linarith only [hM]
  have hF : F ≤ 6 * M ^ 2 := by
    dsimp only [F]
    nlinarith only [hM, sq_nonneg (M - 1)]
  have hroot : Real.sqrt (2 * y) ≤ 2 * Real.sqrt y := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) y]
    exact mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg y)
  have hdiag : Dscale ≤ 4 * Loss * X₁ := by
    calc
      Dscale = 2 * E * (2 * Tψ * Hb + 1) *
          ((9 : ℝ) ^ Ω * (τ : ℝ)) * (M + 1) * R * S := by
        dsimp only [Dscale, E, R]
        ring
      _ ≤ 2 * E * ((2 * Tψ + 3) * Hb) *
          ((9 : ℝ) ^ (2 * Ω) * (τ : ℝ) ^ 3) * (2 * M) * a * S := by
        gcongr
      _ = 4 * Loss * X₁ := by dsimp only [Loss, E, X₁]; ring
  have hoff : Oscale =
      4608 * P * (τ : ℝ) ^ 3 * F * Hb * R * Real.sqrt S +
        3456 * P * (τ : ℝ) ^ 2 * F * Real.sqrt (2 * y) * R ^ 3 / Real.sqrt S := by
    dsimp only [Oscale, P, E, F, R, y]
    simp only [div_pow, div_mul_eq_div_div, mul_assoc]
    ring
  have hoff₁ : 4608 * P * (τ : ℝ) ^ 3 * F * Hb * R * Real.sqrt S ≤
      27648 * Loss * X₂ := by
    calc
      _ ≤ 4608 * P * (τ : ℝ) ^ 3 * (6 * M ^ 2) * Hb * a * Real.sqrt S := by
        gcongr
      _ = 27648 * Loss * X₂ := by rw [hLoss]; dsimp only [X₂]; ring
  have hoff₂ : 3456 * P * (τ : ℝ) ^ 2 * F * Real.sqrt (2 * y) * R ^ 3 / Real.sqrt S ≤
      41472 * Loss * X₃ := by
    calc
      _ ≤ 3456 * P * (τ : ℝ) ^ 3 * (6 * M ^ 2) *
          (2 * Real.sqrt y) * a ^ 3 / Real.sqrt S := by
        gcongr
      _ = 41472 * Loss * X₃ := by rw [hLoss]; dsimp only [X₃]; ring
  have hX₃ : 0 ≤ X₃ := by dsimp [X₃]; positivity
  change Dscale + Oscale ≤ 82944 * Loss * (X₁ + X₂ + X₃)
  calc
    _ ≤ 4 * Loss * X₁ + (27648 * Loss * X₂ + 41472 * Loss * X₃) := by
      rw [hoff]
      exact add_le_add hdiag (add_le_add hoff₁ hoff₂)
    _ ≤ 41472 * Loss * (X₁ + X₂ + X₃) := by
      nlinarith only [mul_nonneg hLoss0 hX₁, mul_nonneg hLoss0 hX₂]
    _ ≤ _ := by gcongr; norm_num

open Classical in
theorem weightedCut
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (qExp δ ε C θ omegaExp : ℝ) (hw : omegaExp < 1/12) (hw0 : 0 < omegaExp)
    (hδ : 0 < δ) (hε : 0 < ε) (hC : 1 ≤ C) (hθ : 0 < θ)
    (hgap : 3 * qExp + 3 * ε < 2 + δ) :
    ∃ X : ℝ, 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N Qcenter : ℝ, 1 ≤ M → 1 ≤ N → 0 < Qcenter →
        x / C ≤ M * N → M * N ≤ C * x → Qcenter ≤ C * x ^ qExp →
      ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ (b : ℕ+) (b₁ b₂ b₃ : ℕ),
        0 < b₁ → 0 < b₂ → 0 < b₃ →
        (b : ℕ) = (radical (b₁ * b₂ * b₃) : ℕ) →
      ∀ D : Finset ℕ+,
        (∀ d ∈ D,
          Squarefree ((b : ℕ) * (d : ℕ)) ∧
          Cut x omegaExp δ ((b : ℕ) * (d : ℕ)) ∧
          Qcenter * (1 - C * x ^ (-ε)) ≤ (b : ℝ) * (d : ℝ) ∧
          (b : ℝ) * (d : ℝ) ≤ Qcenter * (1 + C * x ^ (-ε))) →
      ∀ (a₀ : ℤ) (a : ∀ d : ℕ+, (ZMod ((b : ℕ) * (d : ℕ)))ˣ),
        (∀ d ∈ D,
          (a d : ZMod ((b : ℕ) * (d : ℕ))) =
            (a₀ : ZMod ((b : ℕ) * (d : ℕ)))) →
      ∀ M₀ M₁ : ℤ, 0 < M₀ → (M₁ : ℝ) - (M₀ : ℝ) ≤ M →
        (∀ m ∈ Finset.Icc M₀ M₁, |(m : ℝ)| ≤ C * M) →
      ∀ (η : ℕ → ℂ) (α : ℤ → ℂ) (Wη Wα : ℝ), 0 ≤ Wη → 0 ≤ Wα →
        (∀ d ∈ D, ‖η ((b : ℕ) * (d : ℕ))‖ ≤ Wη) →
        (∀ m ∈ Finset.Icc M₀ M₁, ‖α m‖ ≤ Wα) →
      ∀ (Tψ Lw : ℝ) (ψ : ℝ → ℝ), 1 ≤ Tψ → 0 ≤ Lw →
        ContDiff ℝ 2 ψ →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t ∈ Set.Icc (-1 : ℝ) 1, ψ t = 1) →
        Function.support ψ ⊆ Set.Icc (-Tψ) Tψ →
        (∀ t : ℝ,
          ‖ψ t‖ ≤ Lw ∧ ‖deriv ψ t‖ ≤ Lw ∧ ‖deriv (deriv ψ) t‖ ≤ Lw) →
          let I : Finset ℤ := Finset.Icc M₀ M₁
          let B : ℝ := ((b₁ * b₂ * b₃ : ℕ) : ℝ)
          let H : ℝ := Qcenter ^ 3 / N
          let Hb : ℝ := x ^ (3 * ε / 2) * H / B
          let L : Finset ℤ :=
            (Finset.Icc (Int.ceil (-Hb)) (Int.floor Hb)).filter (fun ℓ => ℓ ≠ 0)
          let τ₃ : ℤ → ℝ := fun ℓ =>
            (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) ℓ.natAbs : ℝ)
          let A_d : ∀ d : ℕ+, (ZMod (d : ℕ))ˣ := fun d =>
            Units.map ((ZMod.castHom (Nat.dvd_mul_left (d : ℕ) (b : ℕ))
              (ZMod (d : ℕ))).toMonoidHom) (a d)
          let K : ℤ → ℂ := fun ℓ =>
            ∑ d ∈ D, if Int.gcd (((b : ℕ) : ℤ) * ℓ) ((d : ℕ) : ℤ) = 1 then
              η ((b : ℕ) * (d : ℕ)) *
                ∑ m ∈ I, if Int.gcd m (((b : ℕ) * (d : ℕ) : ℕ) : ℤ) = 1 then
                  α m * normalizedKloosterman3Mod (d : ℕ)
                    ((A_d d : ZMod (d : ℕ)) * ((b₁ * b₂ * b₃ : ℕ) : ZMod (d : ℕ)) *
                      (ℓ : ZMod (d : ℕ)) * (m : ZMod (d : ℕ))⁻¹ *
                      (((b : ℕ) : ZMod (d : ℕ))⁻¹) ^ 3)
                else 0
            else 0
          let J : ℝ := ∑ ℓ ∈ L, τ₃ ℓ * ‖K ℓ‖
          let Eenv : ℝ := (2 * Tψ + 3) * Lw * Wη ^ 2 * Wα ^ 2
          let S : ℝ := x ^ (1/3 + δ/3 - 4*omegaExp/3)
          let Z : ℝ :=
            Hb * M * (Qcenter/(b : ℝ)) * S +
            Hb * M ^ 2 * (Qcenter/(b : ℝ)) * Real.sqrt S +
            Real.sqrt ((b : ℝ) * (Y : ℝ)) * M ^ 2 * (Qcenter/(b : ℝ)) ^ 3 / Real.sqrt S
          J ^ 2 ≤ 82944 * Eenv * x ^ (2 * θ) * Hb * Z ∧
            J ≤ 288 * Wη * Wα * Real.sqrt ((2 * Tψ + 3) * Lw) *
              x ^ (θ + 3 * ε / 2) / ((b : ℝ) * Real.sqrt B) *
                (H * Real.sqrt M * Real.sqrt Qcenter * Real.sqrt S +
            H * M * Real.sqrt Qcenter * S ^ ((1:ℝ)/4) +
            Real.sqrt H * M * Qcenter ^ ((3:ℝ)/2) * ((x^δ)/S) ^ ((1:ℝ)/4)) := by
  have hnormalize
      (x δ ε θ M H Hb Y b B Qcenter Tψ Lw Wη Wα J S : ℝ) (hS : 0 < S)
      (hx : 1 ≤ x) (hε : 0 < ε)
      (hM : 0 < M) (hH : 0 < H) (hQcenter : 0 < Qcenter)
      (hb : 1 ≤ b) (hbB : b ≤ B)
      (hY : Y = x ^ δ) (hHb : Hb = x ^ (3 * ε / 2) * H / B)
      (hTψ : 1 ≤ Tψ) (hLw : 0 ≤ Lw) (hWη : 0 ≤ Wη) (hWα : 0 ≤ Wα)
      (hquad : J ^ 2 ≤
        82944 * ((2 * Tψ + 3) * Lw * Wη ^ 2 * Wα ^ 2) * x ^ (2 * θ) * Hb *
          (Hb * M * (Qcenter/b) * S +
            Hb * M ^ 2 * (Qcenter/b) * Real.sqrt S +
            Real.sqrt (b * Y) * M ^ 2 * (Qcenter/b) ^ 3 / Real.sqrt S)) :
      J ≤ 288 * Wη * Wα * Real.sqrt ((2 * Tψ + 3) * Lw) *
        x ^ (θ + 3 * ε / 2) / (b * Real.sqrt B) *
          (H * Real.sqrt M * Real.sqrt Qcenter * Real.sqrt S +
            H * M * Real.sqrt Qcenter * S ^ ((1:ℝ)/4) +
            Real.sqrt H * M * Qcenter ^ ((3:ℝ)/2) * ((x^δ)/S) ^ ((1:ℝ)/4)) := by
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hb0 : 0 < b := zero_lt_one.trans_le hb
    have hB0 : 0 < B := hb0.trans_le hbB
    have hY0 : 0 < Y := by rw [hY]; positivity
    have hHb0 : 0 < Hb := by rw [hHb]; positivity
    have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg (hb.trans hbB)
    have hlogbB : Real.log b ≤ Real.log B := Real.log_le_log hb0 hbB
    have hεlogx : 0 ≤ ε * Real.log x := mul_nonneg hε.le (Real.log_nonneg hx)
    let k : ℝ := x ^ (3 * ε / 2) / (b * Real.sqrt B)
    let u : ℝ := H * Real.sqrt M * Real.sqrt Qcenter * Real.sqrt S
    let v : ℝ := H * M * Real.sqrt Qcenter * S ^ ((1:ℝ)/4)
    let w : ℝ := Real.sqrt H * M * Qcenter ^ ((3:ℝ)/2) * ((x^δ)/S) ^ ((1:ℝ)/4)
    let z₁ : ℝ := Hb * M * (Qcenter/b) * S
    let z₂ : ℝ := Hb * M ^ 2 * (Qcenter/b) * Real.sqrt S
    let z₃ : ℝ := Real.sqrt (b * Y) * M ^ 2 * (Qcenter/b) ^ 3 / Real.sqrt S
    have hk : 0 < k := by dsimp [k]; positivity
    have hu : 0 < u := by dsimp [u]; positivity
    have hv : 0 < v := by dsimp [v]; positivity
    have hw : 0 < w := by dsimp [w]; positivity
    have h₁ : Hb * z₁ ≤ (k * u) ^ 2 := by
      apply (Real.log_le_log_iff (by dsimp [z₁]; positivity)
        (by positivity)).mp
      dsimp [k, u, z₁]
      rw [hHb]
      simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow,
        Real.log_pow, Real.log_sqrt, Nat.cast_ofNat]
      linarith only [hlogbB]
    have h₂ : Hb * z₂ ≤ (k * v) ^ 2 := by
      apply (Real.log_le_log_iff (by dsimp [z₂]; positivity)
        (by positivity)).mp
      dsimp [k, v, z₂]
      rw [hHb]
      simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow,
        Real.log_pow, Real.log_sqrt, Nat.cast_ofNat]
      nlinarith only [hlogb, hlogbB]
    have h₃ : Hb * z₃ ≤ (k * w) ^ 2 := by
      apply (Real.log_le_log_iff (by dsimp [z₃]; positivity)
        (by positivity)).mp
      dsimp [k, w, z₃]
      rw [hHb, hY]
      simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow,
        Real.log_pow, Real.log_sqrt, Nat.cast_ofNat]
      linarith only [hεlogx, hlogb]
    have hmass : Hb * (z₁ + z₂ + z₃) ≤ (k * (u + v + w)) ^ 2 := by
      calc
        Hb * (z₁ + z₂ + z₃) = Hb * z₁ + Hb * z₂ + Hb * z₃ := by ring
        _ ≤ (k * u) ^ 2 + (k * v) ^ 2 + (k * w) ^ 2 :=
          (add_le_add) (add_le_add h₁ h₂) h₃
        _ ≤ (k * (u + v + w)) ^ 2 := by
          simpa [Fin.sum_univ_three, mul_add] using
            (Finset.sum_sq_le_sq_sum_of_nonneg
              (s := Finset.univ) (f := ![k * u, k * v, k * w])
              (by intro i _; fin_cases i <;> dsimp <;> positivity))
    have hprofile : 0 ≤ (2 * Tψ + 3) * Lw :=
      mul_nonneg (by linarith only [hTψ]) hLw
    let P : ℝ := 288 * Wη * Wα * Real.sqrt ((2 * Tψ + 3) * Lw) * x ^ θ
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hpow : (x ^ θ) ^ 2 = x ^ (2 * θ) := by
      simpa only [Nat.cast_ofNat, mul_comm] using (Real.rpow_mul_natCast hx0.le θ 2).symm
    have hP2 : P ^ 2 =
        82944 * ((2 * Tψ + 3) * Lw * Wη ^ 2 * Wα ^ 2) * x ^ (2 * θ) := by
      simp only [P, mul_pow, Real.sq_sqrt hprofile, hpow]
      ring
    have hJ2 : J ^ 2 ≤ P ^ 2 * (Hb * (z₁ + z₂ + z₃)) := by
      rw [hP2]
      simpa only [z₁, z₂, z₃, mul_assoc] using hquad
    have hsquare : J ^ 2 ≤ (P * k * (u + v + w)) ^ 2 := by
      calc
        J ^ 2 ≤ P ^ 2 * (Hb * (z₁ + z₂ + z₃)) := hJ2
        _ ≤ P ^ 2 * (k * (u + v + w)) ^ 2 :=
          mul_le_mul_of_nonneg_left hmass (sq_nonneg P)
        _ = (P * k * (u + v + w)) ^ 2 := by ring
    have hJ : J ≤ P * k * (u + v + w) :=
      le_of_sq_le_sq hsquare (by positivity)
    convert hJ using 1
    dsimp [P, k, u, v, w]
    rw [Real.rpow_add hx0 θ (3 * ε / 2)]
    ring
  let Kheight : ℝ := 2 + 4 * |qExp| + δ + 2 * ε
  have hKtwo : 2 ≤ Kheight := by
    dsimp only [Kheight]
    linarith only [abs_nonneg qExp, hδ, hε]
  have hKheight : 0 < Kheight := zero_lt_two.trans_le hKtwo
  have hKq : qExp + 1 ≤ Kheight := by
    dsimp only [Kheight]
    linarith only [le_abs_self qExp, abs_nonneg qExp, hδ, hε]
  have hKYq : δ + qExp + 1 ≤ Kheight := by
    dsimp only [Kheight]
    linarith only [le_abs_self qExp, abs_nonneg qExp, hε]
  have hKHb : 3 * qExp + 3 * ε / 2 + 1 ≤ Kheight := by
    dsimp only [Kheight]
    linarith only [le_abs_self qExp, abs_nonneg qExp, hδ, hε]
  obtain ⟨Xsrc, _, hsource⟩ :=
    typeIII_balancing_source_ranges_eventually qExp δ ε C hδ hε hC hgap
  obtain ⟨Xfirst, _, hfirstBound⟩ :=
    typeIII_first_moment_le_rpow Kheight θ hKheight hθ
  obtain ⟨Xloss, _, hlossBound⟩ :=
    typeIII_finite_divisor_primeFactor_loss_le_rpow Kheight θ hKheight hθ
  refine ⟨max 1 (max (4 * C ^ 3) (max Xsrc (max Xfirst Xloss))),
    le_max_left _ _, ?_⟩
  intro x hx M N Qcenter hM hN hQcenter hMNlo hMNhi hQmax
    Y hY b b₁ b₂ b₃ hb₁ hb₂ hb₃ hb D hD a₀ a ha
    M₀ M₁ hM₀ hMwidth hMheight η α Wη Wα hWη hWα hη hα
    Tψ Lw ψ hTψ hLw hψ hψnonneg hψone hψsupport hψbound
    I B H Hb L τ₃ A_d K J Eenv S Z
  simp only [max_le_iff] at hx
  obtain ⟨hxone, hxC, hxsrc, hxfirst, hxloss⟩ := hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  have hbone : 1 ≤ (b : ℝ) := Nat.one_le_cast.mpr b.pos
  have hbpos : 0 < (b : ℝ) := zero_lt_one.trans_le hbone
  have hbB : (b : ℝ) ≤ B := by
    change ((b : ℕ) : ℝ) ≤ ((b₁ * b₂ * b₃ : ℕ) : ℝ)
    rw [Nat.cast_le, hb, Nat.radical_le_self_iff]
    positivity
  have hBone : 1 ≤ B := hbone.trans hbB
  have hBpos : 0 < B := zero_lt_one.trans_le hBone
  have hHpos : 0 < H := by dsimp only [H]; positivity
  have hHbpos : 0 < Hb := by dsimp only [Hb]; positivity
  have hEenv : 0 ≤ Eenv := by
    have : 0 ≤ Tψ := zero_le_one.trans hTψ
    dsimp only [Eenv]
    positivity
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    positivity
  have hRHS : 0 ≤ 82944 * Eenv * x ^ (2 * θ) * Hb * Z := by
    positivity
  have hquadratic : J ^ 2 ≤ 82944 * Eenv * x ^ (2 * θ) * Hb * Z := by
    rcases D.eq_empty_or_nonempty with hDempty | hDnonempty
    · have hJ : J = 0 := by simp [J, K, hDempty]
      simpa only [hJ, zero_pow two_ne_zero] using hRHS
    by_cases hHbone : 1 ≤ Hb
    · have hsmall : C * x ^ (-ε) ≤ (1 : ℝ) / 3 := (hsource x hxsrc).1
      have hupper (d : ℕ+) (hd : d ∈ D) :
          (b : ℝ) * (d : ℝ) ≤ 2 * Qcenter := by
        have hscaled := mul_le_mul_of_nonneg_left hsmall hQcenter.le
        exact ((hD d hd).2.2.2).trans (by
          nlinarith only [hscaled, hQcenter.le])
      obtain ⟨d₀, hd₀⟩ := hDnonempty
      have hd₀one : 1 ≤ (d₀ : ℝ) := Nat.one_le_cast.mpr d₀.pos
      have hbQ : (b : ℝ) ≤ 2 * Qcenter :=
        (le_mul_of_one_le_right hbpos.le hd₀one).trans (hupper d₀ hd₀)
      let Qlo : ℝ := Qcenter * (1 - C * x ^ (-ε))
      obtain ⟨hQlo, hQhalf, hQlole, hband, _, _, hcap, hbalance⟩ :=
        (hsource x hxsrc).2 M N Qcenter (b : ℝ) B
          hMpos hNpos hQcenter hbone hbB hbQ hMNlo hQmax
      have hQrange : ∀ d ∈ D,
          Qlo ≤ (b : ℝ) * (d : ℝ) ∧ (b : ℝ) * (d : ℝ) ≤ 2 * Qlo :=
        fun d hd => hband ((b : ℝ) * (d : ℝ)) (hD d hd).2.2.1 (hD d hd).2.2.2
      have hCcube : C ≤ C ^ 3 := le_self_pow₀ hC three_ne_zero
      have hCcubeX : C ^ 3 ≤ x := by linarith only [hCcube, hC, hxC]
      have htwoCX : 2 * C ≤ x := by linarith only [hCcube, hC, hxC]
      have hhalfCX : C / 2 ≤ x := by linarith only [htwoCX, hC]
      have hCsquareX : C ^ 2 ≤ x :=
        (pow_le_pow_right₀ hC (by decide : (2 : ℕ) ≤ 3)).trans hCcubeX
      have hcoefficient (a p : ℝ) (ha : a ≤ x) (hp : p + 1 ≤ Kheight) :
          a * x ^ p ≤ x ^ Kheight := by
        calc
          a * x ^ p ≤ x * x ^ p :=
            mul_le_mul_of_nonneg_right ha (by positivity)
          _ = x ^ (p + 1) := by rw [Real.rpow_add_one hxpos.ne', mul_comm]
          _ ≤ x ^ Kheight := Real.rpow_le_rpow_of_exponent_le hxone hp
      have hDheight : ∀ d ∈ D, (d : ℝ) ≤ x ^ Kheight := by
        intro d hd
        calc
          (d : ℝ) ≤ (b : ℝ) * (d : ℝ) :=
            le_mul_of_one_le_left (by positivity) hbone
          _ ≤ 2 * Qcenter := hupper d hd
          _ ≤ 2 * (C * x ^ qExp) :=
            mul_le_mul_of_nonneg_left hQmax zero_le_two
          _ = (2 * C) * x ^ qExp := by ring
          _ ≤ x ^ Kheight := hcoefficient (2 * C) qExp htwoCX hKq
      have hMscale : M ≤ C * x :=
        (le_mul_of_one_le_right hMpos.le hN).trans hMNhi
      have hmarkScale : C * M ≤ x ^ Kheight := by
        calc
          C * M ≤ C * (C * x) := mul_le_mul_of_nonneg_left hMscale hCpos.le
          _ = C ^ 2 * x ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
          _ ≤ x ^ Kheight :=
            hcoefficient (C ^ 2) 1 hCsquareX (by linarith only [hKtwo])
      have hmarkHeight : ∀ m ∈ Finset.Icc M₀ M₁, |(m : ℝ)| ≤ x ^ Kheight :=
        fun m hm => (hMheight m hm).trans hmarkScale
      have hHle : H ≤ Qcenter ^ 3 := div_le_self (pow_nonneg hQcenter.le 3) hN
      have hHbraw : Hb ≤ C ^ 3 * x ^ (3 * qExp + 3 * ε / 2) := by
        have hqpower : (x ^ qExp) ^ 3 = x ^ (3 * qExp) := by
          simpa only [Nat.cast_ofNat, mul_comm] using (Real.rpow_mul_natCast hxpos.le qExp 3).symm
        calc
          Hb ≤ x ^ (3 * ε / 2) * H :=
            div_le_self (by positivity) hBone
          _ ≤ x ^ (3 * ε / 2) * Qcenter ^ 3 :=
            mul_le_mul_of_nonneg_left hHle (by positivity)
          _ ≤ x ^ (3 * ε / 2) * (C * x ^ qExp) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQcenter.le hQmax 3)
              (by positivity)
          _ = C ^ 3 * x ^ (3 * qExp + 3 * ε / 2) := by
            rw [mul_pow, hqpower, Real.rpow_add hxpos]
            ring
      have hHbHeight : Hb ≤ x ^ Kheight :=
        hHbraw.trans (hcoefficient (C ^ 3) (3 * qExp + 3 * ε / 2) hCcubeX hKHb)
      let Dmax : ℕ := D.sup (fun d : ℕ+ => (d : ℕ))
      let Mmax : ℕ := I.sup (fun m : ℤ => m.natAbs)
      let Nτ : ℕ := max (4 * Dmax) (2 * Dmax ^ 3 * Mmax)
      let τ : ℕ := max 1 ((Finset.Icc 1 Nτ).sup (fun n : ℕ => n.divisors.card))
      let Ω : ℕ := D.sup (fun d : ℕ+ => (d : ℕ).primeFactors.card)
      have hτ : 1 ≤ τ := le_max_left _ _
      have hloss : (9 : ℝ) ^ (2 * Ω) * (τ : ℝ) ^ 3 ≤ x ^ θ :=
        hlossBound x hxloss D M₀ M₁ hDheight hmarkHeight
      have hS : 1 ≤ S := Real.one_le_rpow hxone (by linarith only [hw, hδ])
      have hSheight : S ≤ x ^ Kheight :=
        Real.rpow_le_rpow_of_exponent_le hxone (by
          dsimp only [Kheight]
          linarith only [hw0, abs_nonneg qExp, hδ, hε])
      have hbalanced := fixedMoment (b : ℝ) Qlo Qcenter (Y : ℝ) M Hb Tψ Lw Wη Wα τ Ω
        hbpos hQlo hQlole Y.property hM hHbone hTψ hLw hWη hWα hτ S hS
      obtain ⟨ρ, σ, hfactor, hselected⟩ := selectCut x omegaExp δ hxone hδ b D
        (fun d hd => (hD d hd).2.1)
      have hσ : ∀ d ∈ D,
          S / ((b : ℝ) * (Y : ℝ)) ≤ (σ d : ℝ) ∧ (σ d : ℝ) ≤ S := by
        rw [hY]
        exact hselected
      have himage : ∀ s ∈ D.image σ, (s : ℝ) ≤ S :=
        Finset.forall_mem_image.mpr (fun d hd => (hσ d hd).2)
      have hfirst := hfirstBound x hxfirst Hb S hHbpos hHbHeight hS hSheight
        (D.image σ) himage
      have hDsq : ∀ d ∈ D, Squarefree ((b : ℕ) * (d : ℕ)) :=
        fun d hd => (hD d hd).1
      have hcauchy := typeIII_selected_factor_cauchy_correlation
        b b₁ b₂ b₃ hb₁ hb₂ hb₃ hb D hDsq ρ σ hfactor a₀ a ha I η α
        x H ε Tψ hxpos hHpos hTψ ψ hψnonneg hψone hψsupport
      have hsecond := typeIII_selected_factor_second_moment_bound_of_deligne
        hDeligne b b₁ b₂ b₃ hb₁ hb₂ hb₃ hb D hDsq Qlo hQlo hQrange
        Y S hS ρ σ hfactor hσ a₀ a ha M₀ M₁ hM₀ M hMpos.le hMwidth
        η α Wη Wα hWη hWα hη hα x H ε Tψ Lw hxpos hHpos hTψ hLw
        ψ hψ hψnonneg hψone hψsupport hψbound
      have hcostLoss :
          82944 * (Eenv * (9 : ℝ) ^ (2 * Ω) * (τ : ℝ) ^ 3) * Z ≤
            82944 * Eenv * x ^ θ * Z := by
        calc
          _ = (82944 * Eenv * Z) * ((9 : ℝ) ^ (2 * Ω) * (τ : ℝ) ^ 3) := by ring
          _ ≤ (82944 * Eenv * Z) * x ^ θ :=
            mul_le_mul_of_nonneg_left hloss (by positivity)
          _ = _ := by ring
      have hcost := hbalanced.trans hcostLoss
      have hsecondBound := hsecond.2.2.2.2.2.2.2.2.2.2.trans hcost
      have hproduct := mul_le_mul hfirst hsecondBound hsecond.2.2.2.2.1
        (by positivity)
      have htheta : x ^ θ * x ^ θ = x ^ (2 * θ) := by
        simpa only [two_mul] using (Real.rpow_add hxpos θ θ).symm
      calc
        J ^ 2 ≤ _ := hcauchy.2.2.2.2.2.2.2.2.1
        _ ≤ (x ^ θ * Hb) * (82944 * Eenv * x ^ θ * Z) := hproduct
        _ = 82944 * Eenv * (x ^ θ * x ^ θ) * Hb * Z := by ring
        _ = 82944 * Eenv * x ^ (2 * θ) * Hb * Z := by rw [htheta]
    · have hLempty : L = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro ℓ hℓ
        have hmember : (-Hb ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Hb) ∧ ℓ ≠ 0 := by
          simpa only [L, Finset.mem_filter, Finset.mem_Icc, Int.ceil_le, Int.le_floor] using hℓ
        have hℓone : (1 : ℝ) ≤ |(ℓ : ℝ)| := by
          exact_mod_cast Int.one_le_abs hmember.2
        exact hHbone (hℓone.trans (abs_le.mpr hmember.1))
      have hJ : J = 0 := by simp only [J, hLempty, Finset.sum_empty]
      simpa only [hJ, zero_pow two_ne_zero] using hRHS
  exact ⟨hquadratic,
    hnormalize x δ ε θ M H Hb (Y : ℝ) (b : ℝ) B Qcenter Tψ Lw Wη Wα J S (by dsimp [S]; positivity)
      hxone hε hMpos hHpos hQcenter hbone hbB hY rfl hTψ hLw hWη hWα hquadratic⟩

end BgpSingle
