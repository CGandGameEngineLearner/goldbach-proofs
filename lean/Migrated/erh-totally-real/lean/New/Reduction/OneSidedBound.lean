import New.Reduction.Data.LevelRayIdentities
import New.Reduction.MainInequality
import New.Reduction.Zeros.Criterion
import New.Reduction.Zeros.HeckeThetaFold
import New.Reduction.Zeros.PrimeNumberTheorem
import Statements

/-!
# The one-sided bound, and the theorem in half-plane form

For admissible data at an integer `x`, the main inequality and the prime number theorem at a much
larger cut-off `x₁` give the bound `R_{k,η,q₀}(x) ≤ x ^ (-1/2 + ε)` for large `x`; the one-sided
criterion together with the unconditional choice-of-`d` theorem `ERH.target1_choice_of_d`
(`HeckeThetaFold.lean`) turns it into the non-vanishing of norm-composed Hecke `L`-functions in
`re s > 1/2`.

Notions from other files:
* `Parameters k`: a multiple `q₀ = P.q₀` of `18480 * rad(d_k) * f(k^ab)` and a totally positive
  algebraic integer `δ = P.δ : 𝓞 k` of prime ideal norm `d = P.d = Nm(δ)` generating the intrinsic
  CM host `P.F = k(√−δ)` and quadratic ray-class character `P.quadChar`.
* `primeRemainderRay k η q x` / `primeRemainderMixed k η x`: the intrinsic ray-class and mixed
  prime-sum remainders with sharp PNT (`PrimeNumberTheorem.lean`) and polarity (`PrimeError.lean`).
* `Data P`: admissible data, among them the scales `x`, `x₁`, `b`, `a = x b`, the number of lifts
  `m` and two finite sets of places of the cyclotomic tower `D.E`, `Φ_a = D.aPlaces` and
  `Φ_b = D.bPlaces`.
-/

open DirichletCharacter Filter Finset Real ZMod

namespace New

/-- Let `P : Parameters kBase` and `D : Data P` satisfy the main inequality
`D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5`. Then
`R_{k,η,q₀}(x) ≤ [k : ℚ] [k : k^ab] φ(q₀) log⁶ b / m + |R_{k,η,q₀}(x₁)| + [k : ℚ] log b · |R_0(x₁)|`. -/
lemma Data.primeRemainderRay_le {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (h_star : D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5) :
    primeRemainderRay kBase P.quadChar P.q₀ D.x ≤
      Module.finrank ℚ kBase * Module.finrank (abelianSubfield kBase) kBase *
          P.q₀.totient * D.logB ^ 6 / D.m +
        |primeRemainderRay kBase P.quadChar P.q₀ D.x₁| +
        Module.finrank ℚ kBase * D.logB * |primeRemainderMixed kBase P.quadChar D.x₁| := by
  have hm : (0 : ℝ) < D.m := Data.HasLogBound.pos D
  have ha : (0 : ℝ) < D.a := Data.HasLogBound.pos D
  have h_logB_pos : 0 < D.logB := Data.HasLogBound.pos D
  have hk_pos : (0 : ℝ) < Module.finrank ℚ kBase := Nat.cast_pos.2 Module.finrank_pos
  have h_aPlaces_pos : (0 : ℝ) < #D.aPlaces := by
    rw [D.card_aPlaces]
    exact Data.HasLogBound.pos D
  have h_card : (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := by
    rw [D.card_aPlaces]
    exact D.towerDeg_le_card_bPlaces_mul
  have h_bPlaces_pos : (0 : ℝ) < #D.bPlaces :=
    (mul_pos_iff_of_pos_right h_logB_pos).1 (h_aPlaces_pos.trans_le h_card)
  have h_ratio : (#D.aPlaces : ℝ) / #D.bPlaces ≤ D.logB := (div_le_iff₀' h_bPlaces_pos).2 h_card
  have h_main : D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 / D.m :=
    (le_div_iff₀' hm).2 h_star
  calc primeRemainderRay kBase P.quadChar P.q₀ D.x
      = Module.finrank ℚ kBase * D.totalRemainder / (D.a * #D.bPlaces) +
          primeRemainderRay kBase P.quadChar P.q₀ D.x₁ -
          Module.finrank ℚ kBase * (#D.aPlaces / #D.bPlaces) *
            primeRemainderMixed kBase P.quadChar D.x₁ := by
        rw [D.totalRemainder_eq]
        field
    _ ≤ Module.finrank ℚ kBase * (D.f * D.a * D.logB ^ 5 / D.m) / (D.a * #D.bPlaces) +
          |primeRemainderRay kBase P.quadChar P.q₀ D.x₁| +
          Module.finrank ℚ kBase * (#D.aPlaces / #D.bPlaces) *
            |primeRemainderMixed kBase P.quadChar D.x₁| := by
        grw [h_main, le_abs_self (primeRemainderRay kBase P.quadChar P.q₀ D.x₁), sub_eq_add_neg,
          ← mul_neg, neg_le_abs]
    _ = Module.finrank ℚ kBase * Module.finrank (abelianSubfield kBase) kBase *
          P.q₀.totient * (#D.aPlaces / #D.bPlaces * D.logB ^ 5) / D.m +
          |primeRemainderRay kBase P.quadChar P.q₀ D.x₁| +
          Module.finrank ℚ kBase * (#D.aPlaces / #D.bPlaces) *
            |primeRemainderMixed kBase P.quadChar D.x₁| := by
        rw [D.f_eq_card_aPlaces_mul, Nat.cast_mul, Nat.cast_mul]
        field
    _ ≤ Module.finrank ℚ kBase * Module.finrank (abelianSubfield kBase) kBase *
          P.q₀.totient * D.logB ^ 6 / D.m +
          |primeRemainderRay kBase P.quadChar P.q₀ D.x₁| +
          Module.finrank ℚ kBase * D.logB * |primeRemainderMixed kBase P.quadChar D.x₁| := by
        grw [h_ratio, ← pow_succ']

/-- **Verified power-saving tail estimate at `x₁` (`PrimeNumberTheorem.lean`):** for any totally real
`k`, fixed `P : Parameters k`, and any exponent `A > 0`, for all large integers `x` and EVERY
cutoff `l ≥ 33 * A * log x` (automatically satisfied by `D.logX_le_logX₁ : 1e6 * D.logX ≤ D.logX₁`
for all `A ≤ 30000`, and by every superpolynomial cutoff `log x₁ / log x → ∞` for every `A > 0`),
both `|R_{k,η,q₀}(exp l)| ≤ x ^ (-A)` and `|R_0(exp l)| ≤ x ^ (-A)` unconditionally. -/
lemma eventually_abs_primeRemainderRay_exp_le {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ x : ℕ in atTop, ∀ l : ℝ, 33 * A * Real.log x ≤ l →
      |primeRemainderRay k P.quadChar P.q₀ (exp l)| ≤ (x : ℝ) ^ (-A) ∧
      |primeRemainderMixed k P.quadChar (exp l)| ≤ (x : ℝ) ^ (-A) := by
  have hm : Ideal.span {P.δ} ≠ ⊥ := fun h ↦ by
    have hp := P.norm_δ_prime
    rw [h, Ideal.absNorm_bot] at hp
    exact hp.ne_zero rfl
  have hη_le (I : Ideal (NumberField.RingOfIntegers k)) : ‖P.quadChar I‖ ≤ 1 :=
    (quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ I).2
  have hη_im (v : FinPlace k) : (P.quadChar v.asIdeal).im = 0 :=
    (quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ v.asIdeal).1
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ y ≥ Y,
      |primeRemainderRay k P.quadChar P.q₀ y| ≤ y ^ (-(1 / 33 : ℝ)) ∧
      |primeRemainderMixed k P.quadChar y| ≤ y ^ (-(1 / 33 : ℝ)) :=
    eventually_atTop.1
      ((eventually_abs_primeRemainderRay_le_rpow (k := k) (η := P.quadChar) (q := P.q₀)
          hm hη_le hη_im P.not_isPrincipal_mul_quadChar (c := 1 / 33) (by norm_num)).and
        (eventually_abs_primeRemainderMixed_le_rpow (k := k) (η := P.quadChar)
          hm hη_le hη_im P.quadChar_not_isPrincipal (c := 1 / 33) (by norm_num)))
  have h_large : ∀ᶠ x : ℕ in atTop, Y ≤ (x : ℝ) ^ (33 * A) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Y
  filter_upwards [h_large, eventually_ge_atTop 1] with x hY_le hx_one l hl
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  have hexp_ge : (x : ℝ) ^ (33 * A) ≤ exp l := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x)]
    exact exp_le_exp.2 hl
  have h_rpow : (exp l) ^ (-(1 / 33 : ℝ)) ≤ (x : ℝ) ^ (-A) := by
    rw [← Real.exp_mul, Real.rpow_def_of_pos hx_pos]
    exact exp_le_exp.2 (by linarith)
  exact (hY (exp l) (hY_le.trans hexp_ge)).imp (fun h ↦ h.trans h_rpow) (fun h ↦ h.trans h_rpow)

/-- The integer remainder bound uses the determinant inequality on the same
datum that realizes the subpower scale at each sufficiently large integer. -/
private lemma eventually_primeRemainderRay_natCast_le_of_data {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (data : ∀ᶠ x : ℕ in atTop, ∃ D : Data P, D.x = x ∧
      D.logB ≤ 2 * exp (6 * Real.sqrt (100 * P.q₀ * P.d + 2) *
        Real.sqrt (Real.log x * Real.log (Real.log x))) ∧ (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m ∧
      D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5) :
    ∀ᶠ x : ℕ in atTop,
      primeRemainderRay k P.quadChar P.q₀ x ≤
        (64 * Module.finrank ℚ k * Module.finrank (abelianSubfield k) k * P.q₀.totient +
          2 * Module.finrank ℚ k + 1) *
          exp (36 * Real.sqrt (100 * P.q₀ * P.d + 2) *
            Real.sqrt (Real.log x * Real.log (Real.log x))) *
          (x : ℝ) ^ (-1 / 2 : ℝ) := by
  let c_sub : ℝ := Real.sqrt (100 * P.q₀ * P.d + 2)
  filter_upwards [data, eventually_abs_primeRemainderRay_exp_le P (A := 2) (by norm_num),
    eventually_ge_atTop 1] with x ⟨D, hx_eq, h_logB, hm, hstar⟩ h_at_x₁ hx_one
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  have h_logX_eq : D.logX = Real.log x := by
    have h1 := congrArg Real.log hx_eq
    rwa [Real.log_exp] at h1
  have h_logX_nn : 0 ≤ D.logX := by rw [h_logX_eq]; exact Real.log_nonneg hx_ge
  obtain ⟨h_rem_q₀, h_rem_one⟩ : |primeRemainderRay k P.quadChar P.q₀ D.x₁| ≤ (x : ℝ) ^ (-2 : ℝ) ∧
      |primeRemainderMixed k P.quadChar D.x₁| ≤ (x : ℝ) ^ (-2 : ℝ) :=
    h_at_x₁ D.logX₁ (by linarith [D.logX_le_logX₁, h_logX_eq])
  set E6 : ℝ := exp (6 * c_sub * Real.sqrt (Real.log x * Real.log (Real.log x)))
  set E36 : ℝ := exp (36 * c_sub * Real.sqrt (Real.log x * Real.log (Real.log x)))
  have hE6_ge1 : 1 ≤ E6 := Real.one_le_exp (by positivity)
  have hE6_pow6 : E6 ^ 6 = E36 := by
    dsimp only [E6, E36]
    rw [← exp_nat_mul]
    congr 1
    ring
  have hE6_le_E36 : E6 ≤ E36 := by
    rw [← hE6_pow6]
    exact le_self_pow₀ hE6_ge1 (by norm_num)
  have hE36_ge1 : 1 ≤ E36 := hE6_ge1.trans hE6_le_E36
  have h_logB_pos : 0 < D.logB := Data.HasLogBound.pos D
  have h_inv_x : (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1 / 2 : ℝ) :=
    rpow_le_rpow_of_exponent_le hx_ge (by norm_num)
  have h_inv : (x : ℝ) ^ (-2 : ℝ) ≤ E36 * (x : ℝ) ^ (-1 / 2 : ℝ) :=
    h_inv_x.trans (le_mul_of_one_le_left (by positivity) hE36_ge1)
  have h_mul : E6 * (x : ℝ) ^ (-2 : ℝ) ≤ E36 * (x : ℝ) ^ (-1 / 2 : ℝ) :=
    mul_le_mul hE6_le_E36 h_inv_x (by positivity) (by positivity)
  have h_div_half : E36 / (x : ℝ) ^ (1 / 2 : ℝ) = E36 * (x : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [div_eq_mul_inv, ← rpow_neg hx_pos.le]
    ring_nf
  have hk_nonneg : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  calc primeRemainderRay k P.quadChar P.q₀ x = primeRemainderRay k P.quadChar P.q₀ D.x := by rw [hx_eq]
    _ ≤ Module.finrank ℚ k * Module.finrank (abelianSubfield k) k * P.q₀.totient * D.logB ^ 6 / D.m +
          |primeRemainderRay k P.quadChar P.q₀ D.x₁| +
          Module.finrank ℚ k * D.logB * |primeRemainderMixed k P.quadChar D.x₁| :=
        D.primeRemainderRay_le hstar
    _ ≤ Module.finrank ℚ k * Module.finrank (abelianSubfield k) k * P.q₀.totient *
          (2 * E6) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) + (x : ℝ) ^ (-2 : ℝ) +
          Module.finrank ℚ k * (2 * E6) * (x : ℝ) ^ (-2 : ℝ) := by
        grw [h_rem_q₀, h_rem_one, h_logB, ← hm]
    _ ≤ (64 * Module.finrank ℚ k * Module.finrank (abelianSubfield k) k * P.q₀.totient +
          2 * Module.finrank ℚ k + 1) * E36 * (x : ℝ) ^ (-1 / 2 : ℝ) := by
        have h_term3 : Module.finrank ℚ k * (2 * E6) * (x : ℝ) ^ (-2 : ℝ) ≤
            2 * Module.finrank ℚ k * (E36 * (x : ℝ) ^ (-1 / 2 : ℝ)) := by
          calc Module.finrank ℚ k * (2 * E6) * (x : ℝ) ^ (-2 : ℝ)
              = 2 * Module.finrank ℚ k * (E6 * (x : ℝ) ^ (-2 : ℝ)) := by ring
            _ ≤ 2 * Module.finrank ℚ k * (E36 * (x : ℝ) ^ (-1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left h_mul (by positivity)
        rw [mul_pow, hE6_pow6, mul_div_assoc, mul_div_assoc, h_div_half]
        linarith

/-- On the family selected by the physical ray count, the one-sided bound
requires conjugate data and regular twists only for the selected principal
pair, at its actual source and stage. -/
theorem eventually_primeRemainderRay_natCast_le_of_principal_ray_selected {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (S : ∀ Q : Parameters k, Q.SourceProfile) (B : Type) [Field B] [NumberField B] [Algebra P.F B]
    [IsGalois ℚ B] [Algebra B Ω]
    (h_div : P.HasStandardDataDivisibility (S P))
    (h_vac : P.HasIntegralVacuum) (h_lw : ERH.LowerWitness S)
    (h_selected : ∃ C : ℕ, ∀ (D : Data P), D.src = S P →
      PrincipalRayPairSpec P B D.towerExp D.logB (D.levelPrime 0) (D.levelPrime 1) D.piMBar →
      (C : ℝ) ≤ D.logX →
      ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile ∧
        ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ) :
    ∀ᶠ x : ℕ in atTop,
      primeRemainderRay k P.quadChar P.q₀ x ≤
        (64 * Module.finrank ℚ k * Module.finrank (abelianSubfield k) k * P.q₀.totient +
          2 * Module.finrank ℚ k + 1) *
          exp (36 * Real.sqrt (100 * P.q₀ * P.d + 2) *
            Real.sqrt (Real.log x * Real.log (Real.log x))) *
          (x : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := h_selected
  apply eventually_primeRemainderRay_natCast_le_of_data P
  filter_upwards [eventually_exists_data_subpower_of_rel_tents P (S P) B
      (P.eventually_levelRay_relative_counts_unconditional B),
    eventually_ge_atTop ⌈exp C⌉₊] with x ⟨D, hx, hs, hB, hm, _, hpair⟩ hxC
  have hlog : (C : ℝ) ≤ D.logX :=
    exp_le_exp.1 (((Nat.le_ceil (exp C)).trans (mod_cast hxC)).trans_eq hx.symm)
  obtain ⟨hconj, θ, hθ⟩ := hC D hs hpair hlog
  exact ⟨D, hx, hB, hm, star_inequality_of_regularFamily D (hs ▸ h_div) h_vac hconj hθ h_lw hs⟩

/-- **The `ε`-independent subpower-log one-sided bound at integers** over an arbitrary totally real
number field `k`: using a single `ε`-independent data family `D : Data P` at the subpower-log
witness-window scale `W(x) = exp (C √(log x log log x))` (`C = √(100 q₀ d + 2)`) from the
unconditional principal-ray T14 data selector (`eventually_exists_data_subpower_of_rel_tents` +
`eventually_levelRay_relative_counts_unconditional`) and the verified power-saving tail at `x₁`,
`R_{k,η,q₀}(x) ≤ C_P · exp (36 C √(log x log log x)) · x ^ (-1 / 2)` for all large integers `x`. -/
lemma eventually_primeRemainderRay_natCast_le {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (S : ∀ P : Parameters k, P.SourceProfile)
    (h_div : ∀ P : Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (h_odd : ERH.Target2_oddClasses k)
    (h_lw : ERH.LowerWitness S) :
    ∀ᶠ x : ℕ in atTop,
      primeRemainderRay k P.quadChar P.q₀ x ≤
        (64 * Module.finrank ℚ k * Module.finrank (abelianSubfield k) k * P.q₀.totient +
          2 * Module.finrank ℚ k + 1) *
          exp (36 * Real.sqrt (100 * P.q₀ * P.d + 2) *
            Real.sqrt (Real.log x * Real.log (Real.log x))) *
          (x : ℝ) ^ (-1 / 2 : ℝ) := by
  let B := galoisClosureC P.F
  let : Algebra P.F B := (toGaloisClosureC P.F P.F.val.toRingHom).toRingHom.toAlgebra
  let : Algebra (↥B) Ω := (Ω.fieldEmb B).toAlgebra
  obtain ⟨C, hreg⟩ := exists_isRegularFamily (fun Q ↦ (h_div Q).toHasStandardDataIntegrality) h_odd
  obtain ⟨s₀, hs₀⟩ := h_conj P
  apply eventually_primeRemainderRay_natCast_le_of_principal_ray_selected P S B (h_div P) (h_vac P) h_lw
  refine ⟨max C s₀, fun D hs _ hC ↦ ⟨?_, hreg D hs ((Nat.cast_le.2 (le_max_left C s₀)).trans hC)⟩⟩
  have hs₀_le : s₀ ≤ D.towerExp := by
    exact_mod_cast ((Nat.cast_le.2 (le_max_right C s₀)).trans hC).trans D.logX_le_towerExp
  simpa only [Data.sourceProfile, hs] using hs₀ D.towerExp hs₀_le

/-- Let `k` be a number field, `η` a ray-class character with `‖η(v)‖ ≤ 1`, `q > 0`, and
`R_{k,η,q} = primeRemainderRay k η q`. Then for every `y ≥ 1`,
`R_{k,η,q}(y) - R_{k,η,q}(⌊y⌋) ≤ (4 log 2 * [k : ℚ] - (cycloRelDeg k q)⁻¹) / y`. -/
lemma primeRemainderRay_sub_primeRemainderRay_floor_le {k : Type} [Field k] [NumberField k]
    {m : Ideal (NumberField.RingOfIntegers k)} {η : DedekindZetaZeroFree.RayClassCharacter k m}
    (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1) {q : ℕ} [NeZero q] {y : ℝ} (hy : 1 ≤ y) :
    primeRemainderRay k η q y - primeRemainderRay k η q ⌊y⌋₊ ≤
      (4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k q : ℝ)⁻¹) / y := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have h_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have h_lt : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have h_one : (1 : ℝ) ≤ ⌊y⌋₊ := mod_cast (Nat.one_le_floor_iff y).2 hy
  have hn_pos : (0 : ℝ) < ⌊y⌋₊ := zero_lt_one.trans_le h_one
  set S : ℝ := ∑ n ∈ Icc 1 ⌊y⌋₊, lambdaRayResidueClass k η q n
  have hS_le : S ≤ 4 * Real.log 2 * Module.finrank ℚ k * ⌊y⌋₊ := by
    have h_sub : S ≤ ∑ n ∈ Icc 0 ⌊y⌋₊, lambdaRayResidueClass k η q n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
        fun n _ _ ↦ lambdaRayResidueClass_nonneg hη_le n
    have hΛ : ∑ n ∈ Icc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log 2 * (⌊y⌋₊ : ℝ) := by
      simpa only [Nat.floor_natCast] using
        sum_Icc_vonMangoldt_le_two_mul_log_two (Nat.cast_nonneg ⌊y⌋₊)
    calc S ≤ ∑ n ∈ Icc 0 ⌊y⌋₊, lambdaRayResidueClass k η q n := h_sub
      _ ≤ 2 * Module.finrank ℚ k * ∑ n ∈ Icc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n := by
          grw [lambdaRayResidueClass_le_two_mul_finrank_mul_vonMangoldt hη_le, ← mul_sum]
      _ ≤ 2 * Module.finrank ℚ k * (2 * Real.log 2 * (⌊y⌋₊ : ℝ)) := by gcongr
      _ = 4 * Real.log 2 * Module.finrank ℚ k * ⌊y⌋₊ := by ring
  have h_sum0 : lambdaRaySum k η q 0 y = lambdaRaySum k η q 0 ⌊y⌋₊ := by
    simp [lambdaRaySum]
  have h_sum1_eq (z : ℝ) (hz : ⌊z⌋₊ = ⌊y⌋₊) : lambdaRaySum k η q 1 z = S / z := by
    simp only [lambdaRaySum, hz, pow_one, S]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Finset.mem_Icc.1 hn).1; omega)
    exact div_mul_cancel₀ _ hn_ne
  have h_diff : primeRemainderRay k η q y - primeRemainderRay k η q ⌊y⌋₊ =
      S / ⌊y⌋₊ * ((y - ⌊y⌋₊) / y) - Real.log (y / ⌊y⌋₊) / cycloRelDeg k q := by
    rw [primeRemainderRay, primeRemainderRay, h_sum0, h_sum1_eq y rfl,
      h_sum1_eq ⌊y⌋₊ (Nat.floor_natCast ⌊y⌋₊), Real.log_div hy_pos.ne' hn_pos.ne']
    field_simp [hn_pos.ne', hy_pos.ne']
    ring
  have h_log_ge : (y - ⌊y⌋₊) / y ≤ Real.log (y / ⌊y⌋₊) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hy_pos)
    rw [Real.log_div hn_pos.ne' hy_pos.ne'] at h1
    rw [Real.log_div hy_pos.ne' hn_pos.ne']
    have h2 : (y - ⌊y⌋₊) / y = 1 - ⌊y⌋₊ / y := by field_simp [hy_pos.ne']
    linarith
  have h_coeff_nn : 0 ≤ 4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k q : ℝ)⁻¹ := by
    have h_inv : (cycloRelDeg k q : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (mod_cast cycloRelDeg_pos k q)
    have h_deg : (1 : ℝ) ≤ Module.finrank ℚ k := mod_cast Module.finrank_pos (R := ℚ) (M := k)
    have : (2 : ℝ) ≤ 4 * Real.log 2 := by linarith [log_two_gt_d9]
    nlinarith
  have hS_div : S / ⌊y⌋₊ ≤ 4 * Real.log 2 * Module.finrank ℚ k := (div_le_iff₀ hn_pos).2 hS_le
  have h_frac_nn : 0 ≤ (y - ⌊y⌋₊) / y := div_nonneg (sub_nonneg.2 h_le) hy_pos.le
  have h_frac_le : (y - ⌊y⌋₊) / y ≤ 1 / y := div_le_div_of_nonneg_right (by linarith) hy_pos.le
  rw [h_diff]
  calc S / ⌊y⌋₊ * ((y - ⌊y⌋₊) / y) - Real.log (y / ⌊y⌋₊) / cycloRelDeg k q
      ≤ 4 * Real.log 2 * Module.finrank ℚ k * ((y - ⌊y⌋₊) / y) -
          (y - ⌊y⌋₊) / y / cycloRelDeg k q := by gcongr
    _ = (4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k q : ℝ)⁻¹) * ((y - ⌊y⌋₊) / y) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ (4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k q : ℝ)⁻¹) * (1 / y) :=
        mul_le_mul_of_nonneg_left h_frac_le h_coeff_nn
    _ = (4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k q : ℝ)⁻¹) / y := by ring

/-- For `y ≥ 2` and `-1 ≤ t ≤ 0` we have `⌊y⌋ ^ t ≤ 2 y ^ t`, since `y / 2 ≤ ⌊y⌋`. -/
lemma natFloor_rpow_le_two_mul_rpow {y t : ℝ} (hy : 2 ≤ y) (ht_ge : -1 ≤ t) (ht_le : t ≤ 0) :
    (⌊y⌋₊ : ℝ) ^ t ≤ 2 * y ^ t := by
  have hy_pos : 0 < y := two_pos.trans_le hy
  have h_half : y / 2 ≤ ⌊y⌋₊ := by linarith [Nat.lt_floor_add_one y]
  calc (⌊y⌋₊ : ℝ) ^ t ≤ (y / 2) ^ t := rpow_le_rpow_of_nonpos (half_pos hy_pos) h_half ht_le
    _ = y ^ t / 2 ^ t := div_rpow hy_pos.le zero_le_two t
    _ ≤ y ^ t / 2 ^ (-1 : ℝ) := by
        gcongr
        exact one_le_two
    _ = 2 * y ^ t := by
        rw [rpow_neg_one]
        field

/-- For every totally real number field `k`, `q₀ > 0` with `16 ∣ q₀`, and totally positive
`δ : 𝓞 k` with `q₀ ∣ δ - (q₀ / 2 - 1)`, both conjuncts of `Parameters.q₀_dvd_and_not_dvd` hold:
`(q₀ : 𝓞 k) ∣ 2 * (δ + 1)` and `¬q₀ ∣ (Ideal.span {δ}).absNorm + 1` (regardless of the parity of
`[k : ℚ]`). -/
lemma q₀_dvd_and_not_dvd_of_cong {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {q₀ : ℕ} (hq₀_pos : 0 < q₀) (hq₀_16 : 16 ∣ q₀)
    {δ : NumberField.RingOfIntegers k} (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
    (hδ_cong : (q₀ : NumberField.RingOfIntegers k) ∣
      δ - ((q₀ / 2 - 1 : ℕ) : NumberField.RingOfIntegers k)) :
    (q₀ : NumberField.RingOfIntegers k) ∣ 2 * (δ + 1) ∧ ¬q₀ ∣ (Ideal.span {δ}).absNorm + 1 := by
  obtain ⟨r, rfl⟩ := hq₀_16
  have hr_pos : 0 < r := by omega
  obtain ⟨t, ht⟩ := hδ_cong
  have hδ_eq : δ = ((16 * r / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) +
      ((16 * r : ℕ) : NumberField.RingOfIntegers k) * t := by linear_combination ht
  constructor
  · refine ⟨1 + 2 * t, ?_⟩
    have h2 : (2 : NumberField.RingOfIntegers k) *
        (((16 * r / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) + 1) =
        ((16 * r : ℕ) : NumberField.RingOfIntegers k) := by
      exact_mod_cast (show 2 * (16 * r / 2 - 1 + 1) = 16 * r by omega)
    calc (2 : NumberField.RingOfIntegers k) * (δ + 1)
        = 2 * (((16 * r / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) + 1) +
            ((16 * r : ℕ) : NumberField.RingOfIntegers k) * (2 * t) := by rw [hδ_eq]; ring
      _ = ((16 * r : ℕ) : NumberField.RingOfIntegers k) * (1 + 2 * t) := by rw [h2]; ring
  · have h_norm_pos : 0 < Algebra.norm ℤ δ := by
      have h_real (ψ : k →+* ℂ) : ψ (δ : k) = ((ψ (δ : k)).re : ℂ) := by
        have h_im : (ψ (δ : k)).im = 0 := by
          have hreal_pl := NumberField.IsTotallyReal.isReal (NumberField.InfinitePlace.mk ψ)
          have hreal_emb := NumberField.ComplexEmbedding.isReal_iff.1
            (NumberField.InfinitePlace.isReal_iff.1 hreal_pl)
          have hconj := RingHom.congr_fun hreal_emb (δ : k)
          have hmk := NumberField.InfinitePlace.embedding_mk_eq ψ
          rcases hmk with heq | heq
          · rw [heq] at hconj
            have := congrArg Complex.im hconj
            simp [NumberField.ComplexEmbedding.conjugate] at this
            linarith
          · rw [heq] at hconj
            have := congrArg Complex.im hconj
            simp [NumberField.ComplexEmbedding.conjugate] at this
            linarith
        exact Complex.ext rfl (by simpa using h_im)
      have h_prod : ((Algebra.norm ℚ (δ : k) : ℚ) : ℂ) = ∏ σ : k →ₐ[ℚ] ℂ, ((σ (δ : k)).re : ℂ) := by
        have h0 := Algebra.norm_eq_prod_embeddings ℚ ℂ (δ : k)
        change algebraMap ℚ ℂ (Algebra.norm ℚ (δ : k)) = _
        rw [h0]
        exact Finset.prod_congr rfl fun σ _ ↦ h_real σ.toRingHom
      have h_norm_re : (Algebra.norm ℚ (δ : k) : ℝ) = ∏ σ : k →ₐ[ℚ] ℂ, (σ (δ : k)).re := by
        rw [← Complex.ofReal_prod] at h_prod
        have h1 := congrArg Complex.re h_prod
        rwa [Complex.ofReal_re, Complex.ratCast_re] at h1
      have h_pos_rat : (0 : ℝ) < (Algebra.norm ℚ (δ : k) : ℝ) := by
        rw [h_norm_re]
        exact Finset.prod_pos fun σ _ ↦ hδ_pos σ.toRingHom
      have h_pos_int : (0 : ℝ) < (Algebra.norm ℤ δ : ℝ) := by
        rwa [← Rat.cast_intCast, Algebra.coe_norm_int]
      exact_mod_cast h_pos_int
    have h_abs_eq : ((Ideal.span {δ}).absNorm : ℤ) = Algebra.norm ℤ δ := by
      rw [Ideal.absNorm_span_singleton, Int.natAbs_of_nonneg h_norm_pos.le]
    let b := NumberField.RingOfIntegers.basis k
    let f : ℤ →+* ZMod (16 * r) := Int.castRingHom (ZMod (16 * r))
    let c : ZMod (16 * r) := ((16 * r / 2 - 1 : ℕ) : ZMod (16 * r))
    have h_mat : (Algebra.leftMulMatrix b δ).map f = c • (1 : Matrix _ _ (ZMod (16 * r))) := by
      ext i j
      rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hδ_eq, add_mul, mul_assoc, map_add,
        Finsupp.coe_add, Pi.add_apply, map_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have h_first : (b.repr (((16 * r / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) * b j)) i =
          ((16 * r / 2 - 1 : ℕ) : ℤ) * (b.repr (b j)) i := by
        have : ((16 * r / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) * b j =
            ((16 * r / 2 - 1 : ℕ) : ℤ) • b j := by simp [zsmul_eq_mul]
        rw [this, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h_second : (b.repr (((16 * r : ℕ) : NumberField.RingOfIntegers k) * (t * b j))) i =
          ((16 * r : ℕ) : ℤ) * (b.repr (t * b j)) i := by
        have : ((16 * r : ℕ) : NumberField.RingOfIntegers k) * (t * b j) =
            ((16 * r : ℕ) : ℤ) • (t * b j) := by simp [zsmul_eq_mul]
        rw [this, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hfq : f ((16 * r : ℕ) : ℤ) = 0 := by
        change (((16 * r : ℕ) : ℤ) : ZMod (16 * r)) = 0
        rw [Int.cast_natCast, ZMod.natCast_self]
      rw [h_first, h_second, map_mul, map_mul, hfq, zero_mul, add_zero, b.repr_self,
        Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp [f, c]
      · simp [hij, Ne.symm hij]
    have h_card : Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers k)) =
        Module.finrank ℚ k := by
      rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
    have h_norm_mod : ((Ideal.span {δ}).absNorm : ZMod (16 * r)) = c ^ Module.finrank ℚ k := by
      have h1 := congrArg Matrix.det h_mat
      rw [Matrix.det_smul, Matrix.det_one, mul_one, h_card] at h1
      have h_det : ((Algebra.leftMulMatrix b δ).map f).det = f (Algebra.norm ℤ δ) := by
        rw [Algebra.norm_eq_matrix_det b]
        exact (f.map_det (Algebra.leftMulMatrix b δ)).symm
      rw [h_det, ← h_abs_eq] at h1
      simpa [f] using h1
    have hc_sq : c ^ 2 = 1 := by
      have h_eq_nat : (16 * r / 2 - 1) ^ 2 = 16 * r * (4 * r - 1) + 1 := by
        have h1 : 16 * r / 2 = 8 * r := by omega
        rw [h1]
        zify [show 1 ≤ 8 * r by omega, show 1 ≤ 4 * r by omega]
        ring
      have h_cast := congrArg (fun n : ℕ ↦ (n : ZMod (16 * r))) h_eq_nat
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        Nat.cast_one] at h_cast
      exact h_cast
    intro hdvd
    have h_zero : (((Ideal.span {δ}).absNorm + 1 : ℕ) : ZMod (16 * r)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [Nat.cast_add, Nat.cast_one, h_norm_mod] at h_zero
    rcases Nat.even_or_odd (Module.finrank ℚ k) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul, pow_mul, hc_sq, one_pow] at h_zero
      have h2_zero : ((2 : ℕ) : ZMod (16 * r)) = 0 := by
        rwa [show ((2 : ℕ) : ZMod (16 * r)) = 1 + 1 by norm_num]
      have h2_dvd : 16 * r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (16 * r)).1 h2_zero
      exact absurd (Nat.le_of_dvd (by omega) h2_dvd) (by omega)
    · rw [hm, pow_succ, pow_mul, hc_sq, one_pow, one_mul] at h_zero
      have h_sum : c + 1 = ((8 * r : ℕ) : ZMod (16 * r)) := by
        have h1 : (16 * r / 2 - 1 : ℕ) + 1 = 8 * r := by omega
        simpa [c] using congrArg (fun n : ℕ ↦ (n : ZMod (16 * r))) h1
      rw [h_sum] at h_zero
      have h8_dvd : 16 * r ∣ 8 * r := (ZMod.natCast_eq_zero_iff (8 * r) (16 * r)).1 h_zero
      exact absurd (Nat.le_of_dvd (by omega) h8_dvd) (by omega)

/-- **One-sided bound** over an arbitrary totally real number field `k`: given parameters
`P : Parameters k` and the remaining open target inputs (`HasStandardDataDivisibility`,
`HasIntegralVacuum`, `ERH.HasOneSidedConjugateDatum`, `ERH.Target2_oddClasses k`,
`ERH.LowerWitness k`), `primeRemainderRay k P.quadChar P.q₀ y ≤ y ^ (-1/2 + ε)` for all large
real `y` (deduced directly from the `ε`-independent subpower-log bound
`eventually_primeRemainderRay_natCast_le`). -/
theorem eventually_primeRemainderRay_le_rpow {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (S : ∀ P : Parameters k, P.SourceProfile)
    (h_div : ∀ P : Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (h_odd : ERH.Target2_oddClasses k)
    (h_lw : ERH.LowerWitness S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainderRay k P.quadChar P.q₀ y ≤ y ^ (-1 / 2 + ε) := by
  obtain ⟨δ, hδ, hδ_lt, hδε⟩ : ∃ δ > (0 : ℝ), δ < 1 / 4 ∧ 2 * δ ≤ ε := by
    refine ⟨min (1 / 8) (ε / 2), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1 / 8) (ε / 2)]
    · linarith [min_le_right (1 / 8) (ε / 2)]
  set C : ℝ := 64 * Module.finrank ℚ k * Module.finrank (abelianSubfield k) k * P.q₀.totient +
    2 * Module.finrank ℚ k + 1
  set D_lip : ℝ := 4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k P.q₀ : ℝ)⁻¹
  have hD_lip_nn : 0 ≤ D_lip := by
    have h_inv : (cycloRelDeg k P.q₀ : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (mod_cast cycloRelDeg_pos k P.q₀)
    have h_deg : (1 : ℝ) ≤ Module.finrank ℚ k := mod_cast Module.finrank_pos (R := ℚ) (M := k)
    have : (2 : ℝ) ≤ 4 * Real.log 2 := by linarith [log_two_gt_d9]
    dsimp only [D_lip]; nlinarith
  set t : ℝ := -1 / 2 + δ with ht
  have ht_ge : -1 ≤ t := by linarith
  have ht_le : t ≤ 0 := by linarith
  have hη_le (v : FinPlace k) : ‖P.quadChar v.asIdeal‖ ≤ 1 :=
    (quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ v.asIdeal).2
  let c_sub : ℝ := 36 * Real.sqrt (100 * P.q₀ * P.d + 2)
  have hc_sub_pos : 0 < c_sub := by positivity
  have h_log : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_loglog : Tendsto (fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp h_log
  have h_sub_le_rpow : ∀ᶠ x : ℕ in atTop,
      exp (c_sub * Real.sqrt (Real.log x * Real.log (Real.log x))) ≤ (x : ℝ) ^ δ := by
    set K : ℝ := (c_sub / δ) ^ 2 + 1
    have hK_pos : 0 < K := by positivity
    have ho := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one).const_mul_left K
    filter_upwards [h_log.eventually ho.eventuallyLE, h_log.eventually_ge_atTop 1,
      h_loglog.eventually_ge_atTop 0, eventually_ge_atTop 1] with x hx hy1 hL0 hx1
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.2 (by omega)
    have hy_pos : 0 < Real.log (x : ℝ) := by linarith
    have h1 : K * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
      have h1' : ‖K * (Real.log (Real.log (x : ℝ))) ^ (1 : ℝ)‖ ≤ ‖(Real.log (x : ℝ)) ^ (1 : ℝ)‖ := hx
      rw [rpow_one, rpow_one, Real.norm_of_nonneg (mul_nonneg hK_pos.le hL0),
        Real.norm_of_nonneg (zero_le_one.trans hy1)] at h1'
      exact h1'
    have h_sq : (c_sub * Real.sqrt (Real.log x * Real.log (Real.log x))) ^ 2 ≤ (δ * Real.log x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hy_pos.le hL0), mul_pow]
      have hK_ge : (c_sub / δ) ^ 2 ≤ K := by dsimp only [K]; linarith
      have h2 : c_sub ^ 2 * Real.log (Real.log (x : ℝ)) ≤ δ ^ 2 * Real.log (x : ℝ) := by
        have h3 : (c_sub / δ) ^ 2 * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
          (mul_le_mul_of_nonneg_right hK_ge hL0).trans h1
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hδ)] at h3
        linarith
      nlinarith
    have h_lin : c_sub * Real.sqrt (Real.log x * Real.log (Real.log x)) ≤ δ * Real.log x :=
      le_of_sq_le_sq h_sq (mul_nonneg hδ.le hy_pos.le)
    rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) δ]
    exact exp_le_exp.2 h_lin
  have h_nat : ∀ᶠ x : ℕ in atTop, primeRemainderRay k P.quadChar P.q₀ x ≤ C * (x : ℝ) ^ t := by
    filter_upwards [eventually_primeRemainderRay_natCast_le P S h_div h_vac h_conj h_odd h_lw,
      h_sub_le_rpow, eventually_ge_atTop 1] with x hx hsub hx1
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.2 (by omega)
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    calc primeRemainderRay k P.quadChar P.q₀ x
        ≤ C * exp (c_sub * Real.sqrt (Real.log x * Real.log (Real.log x))) *
            (x : ℝ) ^ (-1 / 2 : ℝ) := by simpa only [C, c_sub, mul_assoc] using hx
      _ ≤ C * (x : ℝ) ^ δ * (x : ℝ) ^ (-1 / 2 : ℝ) := by gcongr
      _ = C * ((x : ℝ) ^ (-1 / 2 : ℝ) * (x : ℝ) ^ δ) := by ring
      _ = C * (x : ℝ) ^ t := by rw [← rpow_add hx_pos, ht]
  have h_floor : ∀ᶠ y : ℝ in atTop, primeRemainderRay k P.quadChar P.q₀ ⌊y⌋₊ ≤ C * (⌊y⌋₊ : ℝ) ^ t :=
    tendsto_nat_floor_atTop.eventually h_nat
  have h_large : ∀ᶠ y : ℝ in atTop, 2 * C + D_lip ≤ y ^ δ :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (2 * C + D_lip)
  filter_upwards [h_floor, h_large, eventually_ge_atTop 2] with y hy_floor hy_large hy
  have hy_one : 1 ≤ y := one_le_two.trans hy
  have hy_pos : 0 < y := one_pos.trans_le hy_one
  calc primeRemainderRay k P.quadChar P.q₀ y
      ≤ primeRemainderRay k P.quadChar P.q₀ ⌊y⌋₊ + D_lip / y :=
        sub_le_iff_le_add'.1 (primeRemainderRay_sub_primeRemainderRay_floor_le hη_le hy_one)
    _ ≤ C * (⌊y⌋₊ : ℝ) ^ t + D_lip * y ^ (-1 : ℝ) := by grw [hy_floor, rpow_neg_one, div_eq_mul_inv]
    _ ≤ C * (2 * y ^ t) + D_lip * y ^ t := by
        gcongr
        exact natFloor_rpow_le_two_mul_rpow hy ht_ge ht_le
    _ = (2 * C + D_lip) * y ^ t := by ring
    _ ≤ y ^ δ * y ^ t := by gcongr
    _ = y ^ (δ + t) := (rpow_add hy_pos δ t).symm
    _ ≤ y ^ (-1 / 2 + ε) := rpow_le_rpow_of_exponent_le hy_one (by linarith)

/-- **Closing Theorem (`ERH.main k` on the intrinsic CM host `F = k(√−δ)`):** for every totally
real number field `k` and per-place source profile family `S : ∀ P : Parameters k, P.SourceProfile`,
assuming the five listed inputs on `(P, S P)` (`h_div : ∀ P, P.HasStandardDataDivisibility (S P)`,
`h_vac : ∀ P, P.HasIntegralVacuum`,
`h_conj : ∀ P, ∃ s₀, ∀ s ≥ s₀, ERH.HasOneSidedConjugateDatum P s ((S P).val s)`,
`h_odd : ERH.Target2_oddClasses k`, and `h_lw : ERH.LowerWitness S`; Target 1
`ERH.target1_choice_of_d` is discharged unconditionally), every norm-composed Hecke `L`-function
`entireRayHeckeL k (normRayClassChar k χ)` (`χ : DirichletCharacter ℂ q`, any `q ≥ 1`) is nonzero
on the entire half-plane `Re ρ > 1 / 2`.

**Honesty note (certified branch):** every one of the five inputs is proved for `ℚ` only (at
`S P = P.ratSourceProfile`, yielding `New.grh` unconditionally), so this is a conditional theorem
beyond `ℚ`. -/
theorem _root_.ERH.main
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : Parameters k, P.SourceProfile)
    (h_div : ∀ P : Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (h_odd : ERH.Target2_oddClasses k)
    (h_lw : ERH.LowerWitness S)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 := by
  refine ERH.main_of_polar_family_uncond k (fun q₀ _ hq₀ β hβ δ hδ_pos hδ_prime _ hδ_cong ↦ ?_)
    q χ hρ
  have h16 : 16 ∣ q₀ :=
    ((by decide : 16 ∣ 18480).trans (dvd_mul_right _ _)).trans ((dvd_mul_right _ _).trans hq₀)
  let P : Parameters k :=
    { q₀ := q₀
      δ := δ
      dvd_q₀ := hq₀
      δ_totPos := hδ_pos
      norm_δ_prime := hδ_prime
      q₀_dvd_and_not_dvd := q₀_dvd_and_not_dvd_of_cong (NeZero.pos q₀) h16 hδ_pos hδ_cong }
  have hm : Ideal.span {P.δ} ≠ ⊥ := fun h ↦ by
    have hp := P.norm_δ_prime
    rw [h, Ideal.absNorm_bot] at hp
    exact hp.ne_zero rfl
  have hη_le (I : Ideal (NumberField.RingOfIntegers k)) : ‖P.quadChar I‖ ≤ 1 :=
    (quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ I).2
  have hη_im (v : FinPlace k) : (P.quadChar v.asIdeal).im = 0 :=
    (quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ v.asIdeal).1
  have h_polar := isPolar_primeRemainderRay (k := k) (η := P.quadChar) (q := q₀)
    hm hη_le hη_im P.not_isPrincipal_mul_quadChar
  have h_one_sided : ∀ᶠ y : ℝ in atTop, primeRemainderRay k P.quadChar q₀ y ≤ y ^ (β - 1) := by
    have h_exp : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
    rw [h_exp]
    exact eventually_primeRemainderRay_le_rpow P S h_div h_vac h_conj h_odd h_lw (sub_pos.2 hβ)
  refine ⟨fun v ↦ primeRemainderRay k P.quadChar q₀ (Real.exp v), _, h_polar, by simp,
    fun s _ ↦ ?_, ?_⟩
  · simp only [Parameters.quadChar, Finset.sum_sub_distrib, Nat.cast_sum, Complex.ofReal_natCast]
  · filter_upwards [tendsto_exp_atTop.eventually h_one_sided] with v hv
    rwa [mul_comm, Real.exp_mul]

/-- **Dedekind zeta non-vanishing (`ERH.dedekindZeta_ne_zero k`):** specialisation of `ERH.main k`
at `q = 1, χ = 1`, giving non-vanishing of the completed Dedekind zeta function
`entireRayHeckeL k (normRayClassChar k 1)` on `Re ρ > 1 / 2` from the same source-profile inputs. -/
theorem _root_.ERH.dedekindZeta_ne_zero
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : Parameters k, P.SourceProfile)
    (h_div : ∀ P : Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (h_odd : ERH.Target2_oddClasses k)
    (h_lw : ERH.LowerWitness S)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  ERH.main k S h_div h_vac h_conj h_odd h_lw 1 1 hρ

/-- **Main theorem in half-plane form (`New.grh`), derived directly from `ERH.main ℚ`** by
discharging all 5 remaining inputs unconditionally at `S P = P.ratSourceProfile`
(`hasStandardDataDivisibility_rat`, `hasIntegralVacuum_rat`,
`ERH.ConjugateDatum.hasOneSidedConjugateDatum_rat`, `ERH.target2_oddClasses_rat`, and
`ERH.lowerWitness_rat`; Target 1 is already discharged unconditionally for all totally real `k`
inside `ERH.main` via `ERH.target1_choice_of_d`). -/
theorem grh : DirichletLNonvanishingRightOfHalf := by
  intro q _ χ ρ hρ h_pole
  obtain rfl | hρ_ne := eq_or_ne ρ 1
  · exact χ.LFunction_ne_zero_of_one_le_re h_pole le_rfl
  have h_entire : entireRayHeckeL ℚ (normRayClassChar ℚ χ) ρ ≠ 0 :=
    ERH.main ℚ (fun P : Parameters ℚ ↦ P.ratSourceProfile)
      Parameters.hasStandardDataDivisibility_rat Parameters.hasIntegralVacuum_rat
      (fun P ↦ ⟨0, fun s _ ↦ ERH.ConjugateDatum.hasOneSidedConjugateDatum_rat P s⟩)
      ERH.target2_oddClasses_rat ERH.lowerWitness_rat q χ hρ
  rw [entireRayHeckeL_norm_rat] at h_entire
  split_ifs at h_entire with hχ
  · subst hχ
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ_ne] at h_entire
    exact right_ne_zero_of_mul h_entire
  · exact h_entire

/-! ### Scope reduction (`scope-reduction.md`, R3): from totally real fields to CM & central-conjugation fields -/

section ScopeReduction

open NumberField IsCMField Polynomial
open scoped Classical Topology

/-- The primitive quadratic Dirichlet character modulo `4` (`χ₄(1) = 1`, `χ₄(3) = -1`, `χ₄(0) = χ₄(2) = 0`). -/
private noncomputable def chiFour : DirichletCharacter ℂ 4 :=
  MulChar.ofUnitHom
    { toFun u := if (u : ZMod 4) = 1 then 1 else -1
      map_one' := by simp
      map_mul' a b := by
        have hu (u : (ZMod 4)ˣ) : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by
          have hval : (u : ZMod 4).val < 4 := ZMod.val_lt _
          have hne0 : (u : ZMod 4).val ≠ 0 := by
            intro h0
            have hu0 : (u : ZMod 4) = 0 := by
              rw [← ZMod.natCast_zmod_val (u : ZMod 4), h0]; rfl
            have h10 : (1 : ZMod 4) = 0 := by
              calc (1 : ZMod 4) = (u : ZMod 4) * (u⁻¹ : (ZMod 4)ˣ) := by simp
                _ = 0 := by rw [hu0, zero_mul]
            exact absurd h10 (by decide)
          have hne2 : (u : ZMod 4).val ≠ 2 := by
            intro h2
            have hu2 : (u : ZMod 4) = 2 := by
              rw [← ZMod.natCast_zmod_val (u : ZMod 4), h2]; rfl
            have h0 : (2 : ZMod 4) * (u : ZMod 4) = 0 := by rw [hu2]; decide
            have h2_0 : (2 : ZMod 4) = 0 := by
              calc (2 : ZMod 4) = (2 : ZMod 4) * (u : ZMod 4) * (u⁻¹ : (ZMod 4)ˣ) := by
                    rw [mul_assoc, Units.mul_inv, mul_one]
                _ = 0 := by rw [h0, zero_mul]
            exact absurd h2_0 (by decide)
          have h13 : (u : ZMod 4).val = 1 ∨ (u : ZMod 4).val = 3 := by omega
          rcases h13 with h1 | h3
          · left; simpa [h1] using (ZMod.natCast_zmod_val (u : ZMod 4)).symm
          · right; simpa [h3] using (ZMod.natCast_zmod_val (u : ZMod 4)).symm
        rcases hu a with ha | ha <;> rcases hu b with hb | hb <;>
          simp [ha, hb, show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) * 3 = 1 by decide] }

private lemma chiFour_apply_nat_of_odd {n : ℕ} (hn : Odd n) :
    chiFour n = if n % 4 = 1 then 1 else -1 := by
  have hcop : n.Coprime 4 := by
    obtain ⟨m, rfl⟩ := hn
    rw [show 4 = 2 ^ 2 by norm_num]
    exact (Nat.coprime_two_right.2 (by exact ⟨m, rfl⟩)).pow_right 2
  obtain ⟨u, hu_eq⟩ := (ZMod.isUnit_iff_coprime n 4).2 hcop
  rw [← hu_eq, chiFour]
  have h1 : (u : ZMod 4) = 1 ↔ n % 4 = 1 := by
    rw [hu_eq]
    constructor
    · intro h
      have := congrArg ZMod.val h
      simpa [ZMod.val_natCast, show (1 : ZMod 4).val = 1 by decide] using this
    · intro h
      rw [← ZMod.natCast_mod n 4, h]
      rfl
  have h1' : u = 1 ↔ n % 4 = 1 := Units.ext_iff.trans h1
  by_cases h : n % 4 = 1
  · simp [MulChar.ofUnitHom_eq, h, h1'.2 h]
  · simp [MulChar.ofUnitHom_eq, h, mt h1'.1 h]

private lemma chiFour_apply_card_eq_quadraticChar_neg_one (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽]
    (h2 : ringChar 𝔽 ≠ 2) :
    chiFour (Fintype.card 𝔽) = (quadraticChar 𝔽 (-1) : ℂ) := by
  have hchar_ne : ringChar 𝔽 ≠ 0 := CharP.ringChar_ne_zero_of_finite 𝔽
  have hp : (ringChar 𝔽).Prime := (CharP.char_is_prime_or_zero 𝔽 (ringChar 𝔽)).resolve_right hchar_ne
  obtain ⟨n, -, hcard⟩ := FiniteField.card 𝔽 (ringChar 𝔽)
  have hodd : Odd (Fintype.card 𝔽) := by
    rw [hcard]
    exact (hp.odd_of_ne_two h2).pow
  rw [chiFour_apply_nat_of_odd hodd]
  have hmod_iff : Fintype.card 𝔽 % 4 = 1 ↔ Fintype.card 𝔽 % 4 ≠ 3 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hsq : IsSquare (-1 : 𝔽) ↔ Fintype.card 𝔽 % 4 = 1 :=
    (FiniteField.isSquare_neg_one_iff (F := 𝔽)).trans hmod_iff.symm
  rw [quadraticChar_apply, quadraticCharFun]
  simp only [neg_eq_zero, one_ne_zero, ↓reduceIte, hsq]
  split_ifs <;> simp

private lemma complex_log_one_sub_sq {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.log (1 + -(z ^ 2)) = Complex.log (1 + -z) + Complex.log (1 + z) := by
  have hre_sub : 0 < (1 + -z).re := by
    have : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re]
    linarith
  have hre_add : 0 < (1 + z).re := by
    have : -z.re ≤ ‖z‖ := by simpa using Complex.re_le_norm (-z)
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hre_sq : 0 < (1 + -(z ^ 2)).re := by
    have h1 : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm (z ^ 2)
    have h2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re]
    linarith
  have h_exp : Complex.exp (Complex.log (1 + -(z ^ 2))) =
      Complex.exp (Complex.log (1 + -z) + Complex.log (1 + z)) := by
    rw [Complex.exp_add, Complex.exp_log (Complex.ne_zero_of_re_pos hre_sq),
      Complex.exp_log (Complex.ne_zero_of_re_pos hre_sub),
      Complex.exp_log (Complex.ne_zero_of_re_pos hre_add)]
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h_exp
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat] at him
  have harg_sq : |(1 + -(z ^ 2)).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre_sq)
  have harg_sub : |(1 + -z).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre_sub)
  have harg_add : |(1 + z).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre_add)
  have hk_zero : k = 0 := by
    have hpi := Real.pi_pos
    have h1 : |((k : ℝ) * (2 * Real.pi))| < 2 * Real.pi := by
      have heq : (k : ℝ) * (2 * Real.pi) =
          (1 + -(z ^ 2)).arg - ((1 + -z).arg + (1 + z).arg) := by linarith
      rw [heq, abs_lt]
      constructor <;> linarith [(abs_lt.1 harg_sq).1, (abs_lt.1 harg_sq).2,
        (abs_lt.1 harg_sub).1, (abs_lt.1 harg_sub).2, (abs_lt.1 harg_add).1, (abs_lt.1 harg_add).2]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
    have h2 : |(k : ℝ)| < 1 := by nlinarith
    have h3 : |k| < 1 := by exact_mod_cast h2
    rcases abs_lt.1 h3 with ⟨h3a, h3b⟩
    omega
  simpa [hk_zero] using hk

/-- Local Euler-factor splitting identity for any quadratic Galois extension `L / k` generated by
an algebraic integer `θ : 𝓞 L` with `θ ^ 2 = c` (`c : 𝓞 k`) at any finite place `v` of `k` not
dividing `2 * c`. -/
private lemma quadratic_fiber_log_euler_eq
    {k L : Type} [Field k] [Field L] [NumberField k] [NumberField L] [Algebra k L] [IsGalois k L]
    (h_deg : Module.finrank k L = 2)
    {c : 𝓞 k} {θ : 𝓞 L} (hθ_sq : (θ : L) ^ 2 = algebraMap k L (c : k))
    (hθ_not_mem : (θ : L) ∉ Set.range (algebraMap k L))
    {q' : ℕ} [NeZero q'] (ψ : DirichletCharacter ℂ q') {x : ℝ} (hx : 1 < x)
    {v : FinPlace k} (h2 : (2 : 𝓞 k) ∉ v.asIdeal) (hc : c ∉ v.asIdeal) :
    ∑' w : {w : FinPlace L // w.below k = v},
        Complex.log (1 + -(ψ w.1.q * (w.1.q : ℂ) ^ (-(x : ℂ)))) =
      Complex.log (1 + -(ψ v.q * (v.q : ℂ) ^ (-(x : ℂ)))) +
        Complex.log (1 + -((quadraticChar (𝓞 k ⧸ v.asIdeal)
            (Ideal.Quotient.mk v.asIdeal c) : ℂ) *
          ψ v.q * (v.q : ℂ) ^ (-(x : ℂ)))) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  let 𝔽 := 𝓞 k ⧸ v.asIdeal
  let mk : 𝓞 k →+* 𝔽 := Ideal.Quotient.mk v.asIdeal
  have h2_ne : (2 : 𝔽) ≠ 0 := by
    intro h0
    have hmk2 : mk 2 = 0 := by rw [map_ofNat]; exact h0
    exact h2 ((Ideal.Quotient.eq_zero_iff_mem).1 hmk2)
  have hc_ne : mk c ≠ 0 := fun h0 ↦ hc ((Ideal.Quotient.eq_zero_iff_mem).1 h0)
  have h2c_ne : mk (2 * c) ≠ 0 := by rw [map_mul, map_ofNat]; exact mul_ne_zero h2_ne hc_ne
  have hc0 : (c : k) ≠ 0 := by
    intro h0
    have : c = 0 := Subtype.ext h0
    exact hc (this ▸ v.asIdeal.zero_mem)
  -- At least one place of `L` lies over `v`, and finitely many do.
  have h_fin_set : {u : FinPlace L | u.below k = v}.Finite := by
    have h := tendsto_place_comap_cofinite (algebraMap k L) (Set.finite_singleton v).compl_mem_cofinite
    simpa [Set.preimage_compl, FinPlace.below, Set.preimage, Set.compl_ofPred] using h
  have h_exists_over : ∃ w₀ : FinPlace L, w₀.below k = v := by
    have hinj : Function.Injective (algebraMap (𝓞 k) (𝓞 L)) := by
      intro a b hab
      apply Subtype.ext
      exact (algebraMap k L).injective (congrArg (fun z : 𝓞 L ↦ (z : L)) hab)
    obtain ⟨P, hP_max, hP_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal
      (fun a ha ↦ by
        rw [RingHom.mem_ker] at ha
        rw [hinj (ha.trans (map_zero _).symm)]
        exact v.asIdeal.zero_mem)
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      have h_under : P.under (𝓞 k) = v.asIdeal := hP_over
      rw [hbot] at h_under
      have : v.asIdeal = ⊥ := by
        rw [← h_under]
        ext a
        simp
      exact v.ne_bot this
    let w₀ : FinPlace L := ⟨P, hP_max.isPrime, hP_ne_bot⟩
    refine ⟨w₀, IsDedekindDomain.HeightOneSpectrum.ext ?_⟩
    exact hP_over
  have h_efg (w₀ : FinPlace L) (hw₀ : w₀.below k = v) :
      {u : FinPlace L | u.below k = v}.ncard *
        (w₀.asIdeal.ramificationIdx (𝓞 k) * w₀.asIdeal.inertiaDeg (𝓞 k)) = 2 := by
    have h := w₀.ncard_mul_ramificationIdx_mul_inertiaDeg (K := k)
    rwa [hw₀, h_deg] at h
  have h_q_pow (w : FinPlace L) (hw : w.below k = v) :
      w.q = v.q ^ w.asIdeal.inertiaDeg (𝓞 k) := by
    have : w.asIdeal.LiesOver v.asIdeal :=
      ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw.symm⟩
    exact (v.asIdeal.absNorm_pow_inertiaDeg w.asIdeal).symm
  -- Split on whether `mk c` is a square in `𝔽 = 𝓞 k ⧸ v.asIdeal`.
  by_cases h_sq : IsSquare (mk c)
  · -- Split case: build two distinct homomorphisms `φ₁, φ₂ : 𝓞 L →+* 𝔽` over `v`.
    have hqchar : quadraticChar 𝔽 (mk c) = 1 := by
      rw [quadraticChar_apply, quadraticCharFun]
      simp [hc_ne, h_sq]
    obtain ⟨r_bar, hr_bar⟩ := h_sq
    have hr_sq : r_bar ^ 2 = mk c := by rw [sq, ← hr_bar]
    have hr_ne : r_bar ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hr_sq; exact hc_ne hr_sq.symm
    -- `{1, θ}` is a `k`-basis of `L`, and the nontrivial `τ ∈ Gal(L/k)` satisfies `τ θ = -θ`.
    have h_card_gal : Fintype.card (L ≃ₐ[k] L) = 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank k L, h_deg]
    have : Nontrivial (L ≃ₐ[k] L) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨τ, hτ_ne⟩ : ∃ τ : L ≃ₐ[k] L, τ ≠ 1 := exists_ne 1
    have h_span_top : Submodule.span k ({(1 : L), (θ : L)} : Set L) = ⊤ := by
      have h_lin : LinearIndependent k ![((1 : L)), (θ : L)] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum : algebraMap k L (g 0) + algebraMap k L (g 1) * (θ : L) = 0 := by
          simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
        have hg1 : g 1 = 0 := by
          by_contra h1
          apply hθ_not_mem
          refine ⟨-(g 0 / g 1), ?_⟩
          have h1L : algebraMap k L (g 1) ≠ 0 := by simpa using h1
          rw [map_neg, map_div₀]
          apply mul_left_cancel₀ h1L
          rw [mul_neg, mul_div_cancel₀ _ h1L]
          linear_combination -hsum
        have hg0 : g 0 = 0 := by
          rw [hg1, map_zero, zero_mul, add_zero] at hsum
          exact (algebraMap k L).injective (by simpa using hsum)
        intro i; fin_cases i <;> assumption
      have h_fin : Module.finrank k (Submodule.span k (Set.range ![((1 : L)), (θ : L)])) = 2 := by
        rw [finrank_span_eq_card h_lin, Fintype.card_fin]
      have h_eq_set : Set.range ![((1 : L)), (θ : L)] = {(1 : L), (θ : L)} := by
        ext z; simp; tauto
      rw [h_eq_set] at h_fin
      exact Submodule.eq_top_of_finrank_eq (h_fin.trans h_deg.symm)
    have h_decomp (y : L) : ∃ a b : k, y = algebraMap k L a + algebraMap k L b * (θ : L) := by
      have hy : y ∈ Submodule.span k ({(1 : L), (θ : L)} : Set L) := h_span_top.symm ▸ trivial
      rw [Submodule.mem_span_pair] at hy
      obtain ⟨a, b, hab⟩ := hy
      exact ⟨a, b, by simpa [Algebra.smul_def] using hab.symm⟩
    have hτ_θ : τ (θ : L) = -(θ : L) := by
      have hsq' : (τ (θ : L)) ^ 2 = (θ : L) ^ 2 := by
        rw [← map_pow, hθ_sq, AlgEquiv.commutes]
      have hmul0 : (τ (θ : L) - (θ : L)) * (τ (θ : L) + (θ : L)) = 0 := by linear_combination hsq'
      rcases mul_eq_zero.1 hmul0 with hpos | hneg
      · exfalso
        have hfix : τ (θ : L) = (θ : L) := sub_eq_zero.1 hpos
        apply hτ_ne
        ext y
        obtain ⟨a, b, rfl⟩ := h_decomp y
        simp [map_add, map_mul, AlgEquiv.commutes, hfix]
      · exact eq_neg_of_add_eq_zero_left hneg
    have h_exists_A (y : 𝓞 L) : ∃ a : 𝓞 k, algebraMap k L (a : k) = (y : L) + τ (y : L) := by
      obtain ⟨a₀, b₀, hy⟩ := h_decomp (y : L)
      have heq : (y : L) + τ (y : L) = algebraMap k L (2 * a₀) := by
        rw [hy, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hτ_θ, map_mul, map_ofNat]
        ring
      have hintL : IsIntegral ℤ ((y : L) + τ (y : L)) :=
        y.2.add (y.2.map τ.toRingHom.toIntAlgHom)
      rw [heq, isIntegral_algebraMap_iff] at hintL
      exact ⟨⟨2 * a₀, hintL⟩, heq.symm⟩
    have h_exists_B (y : 𝓞 L) : ∃ b : 𝓞 k, algebraMap k L (b : k) = (θ : L) * ((y : L) - τ (y : L)) := by
      obtain ⟨a₀, b₀, hy⟩ := h_decomp (y : L)
      have heq : (θ : L) * ((y : L) - τ (y : L)) = algebraMap k L (2 * (c : k) * b₀) := by
        rw [hy, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hτ_θ, map_mul, map_mul,
          map_ofNat, ← hθ_sq]
        ring
      have hintL : IsIntegral ℤ ((θ : L) * ((y : L) - τ (y : L))) :=
        θ.2.mul (y.2.sub (y.2.map τ.toRingHom.toIntAlgHom))
      rw [heq, isIntegral_algebraMap_iff] at hintL
      exact ⟨⟨2 * (c : k) * b₀, hintL⟩, heq.symm⟩
    let A (y : 𝓞 L) : 𝓞 k := (h_exists_A y).choose
    let B (y : 𝓞 L) : 𝓞 k := (h_exists_B y).choose
    have hA (y : 𝓞 L) : algebraMap k L (A y : k) = (y : L) + τ (y : L) := (h_exists_A y).choose_spec
    have hB (y : 𝓞 L) : algebraMap k L (B y : k) = (θ : L) * ((y : L) - τ (y : L)) :=
      (h_exists_B y).choose_spec
    have h_alg_inj (u w : 𝓞 k) (h : algebraMap k L (u : k) = algebraMap k L (w : k)) : u = w :=
      Subtype.ext ((algebraMap k L).injective h)
    have hA_one : A 1 = 2 := h_alg_inj _ _ (by
      rw [hA]
      change (1 : L) + τ 1 = algebraMap k L (2 : k)
      rw [map_one, map_ofNat]
      ring)
    have hB_one : B 1 = 0 := h_alg_inj _ _ (by rw [hB]; simp)
    have hA_add (y₁ y₂ : 𝓞 L) : A (y₁ + y₂) = A y₁ + A y₂ := h_alg_inj _ _ (by
      rw [hA]; push_cast [map_add]; rw [hA, hA]; ring)
    have hB_add (y₁ y₂ : 𝓞 L) : B (y₁ + y₂) = B y₁ + B y₂ := h_alg_inj _ _ (by
      rw [hB]; push_cast [map_add]; rw [hB, hB]; ring)
    have hA_mul (y₁ y₂ : 𝓞 L) : 2 * c * A (y₁ * y₂) = c * A y₁ * A y₂ + B y₁ * B y₂ :=
      h_alg_inj _ _ (by
        push_cast [map_add, map_mul, map_ofNat]
        rw [hA, hA, hA, hB, hB, ← hθ_sq]
        push_cast [map_mul]; ring)
    have hB_mul (y₁ y₂ : 𝓞 L) : 2 * c * B (y₁ * y₂) = c * (A y₁ * B y₂ + B y₁ * A y₂) :=
      h_alg_inj _ _ (by
        push_cast [map_add, map_mul, map_ofNat]
        rw [hB, hA, hA, hB, hB]
        push_cast [map_mul]; ring)
    have hA_alg (t : 𝓞 k) : A (algebraMap (𝓞 k) (𝓞 L) t) = 2 * t := h_alg_inj _ _ (by
      rw [hA]
      have h_eq : ((algebraMap (𝓞 k) (𝓞 L) t : 𝓞 L) : L) = algebraMap k L (t : k) := rfl
      rw [h_eq, AlgEquiv.commutes]
      push_cast [map_mul, map_ofNat]; ring)
    have hB_alg (t : 𝓞 k) : B (algebraMap (𝓞 k) (𝓞 L) t) = 0 := h_alg_inj _ _ (by
      rw [hB]
      have h_eq : ((algebraMap (𝓞 k) (𝓞 L) t : 𝓞 L) : L) = algebraMap k L (t : k) := rfl
      rw [h_eq, AlgEquiv.commutes]; simp)
    have hA_θ : A θ = 0 := h_alg_inj _ _ (by rw [hA, hτ_θ]; simp)
    have hB_θ : B θ = 2 * c := h_alg_inj _ _ (by
      rw [hB, hτ_θ]
      push_cast [map_mul, map_ofNat]
      rw [← hθ_sq]; ring)
    let mkHom (ε : 𝔽) (hε : ε ^ 2 = mk c) : 𝓞 L →+* 𝔽 :=
      { toFun y := (mk (2 * c))⁻¹ * (mk c * mk (A y) + ε * mk (B y))
        map_one' := by
          rw [hA_one, hB_one, map_zero, mul_zero, add_zero, map_ofNat, mul_comm (mk c) 2,
            ← map_ofNat mk 2, ← map_mul, inv_mul_cancel₀ h2c_ne]
        map_zero' := by
          have hA0 : A 0 = 0 := h_alg_inj _ _ (by rw [hA]; simp)
          have hB0 : B 0 = 0 := h_alg_inj _ _ (by rw [hB]; simp)
          simp [hA0, hB0]
        map_add' y₁ y₂ := by
          rw [hA_add, hB_add, map_add, map_add]
          ring
        map_mul' y₁ y₂ := by
          have h1 := congrArg mk (hA_mul y₁ y₂)
          have h2' := congrArg mk (hB_mul y₁ y₂)
          simp only [map_add, map_mul] at h1 h2'
          have h2c_eq : mk 2 * mk c = mk (2 * c) := (map_mul mk 2 c).symm
          rw [h2c_eq] at h1 h2'
          apply mul_left_cancel₀ (mul_ne_zero h2c_ne h2c_ne)
          field_simp [h2c_ne]
          calc mk (2 * c) * (mk c * mk (A (y₁ * y₂)) + ε * mk (B (y₁ * y₂)))
              = mk c * (mk (2 * c) * mk (A (y₁ * y₂))) +
                  ε * (mk (2 * c) * mk (B (y₁ * y₂))) := by ring
            _ = mk c * (mk c * mk (A y₁) * mk (A y₂) + mk (B y₁) * mk (B y₂)) +
                  ε * (mk c * (mk (A y₁) * mk (B y₂) + mk (B y₁) * mk (A y₂))) := by rw [h1, h2']
            _ = (mk c * mk (A y₁) + ε * mk (B y₁)) * (mk c * mk (A y₂) + ε * mk (B y₂)) +
                  (mk c - ε ^ 2) * (mk (B y₁) * mk (B y₂)) := by ring
            _ = (mk c * mk (A y₁) + ε * mk (B y₁)) * (mk c * mk (A y₂) + ε * mk (B y₂)) := by
                  rw [hε, sub_self, zero_mul, add_zero] }
    have h_mkHom_alg (ε : 𝔽) (hε : ε ^ 2 = mk c) (t : 𝓞 k) :
        mkHom ε hε (algebraMap (𝓞 k) (𝓞 L) t) = mk t := by
      simp only [mkHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hA_alg, hB_alg, map_zero,
        mul_zero, add_zero, map_mul, map_ofNat]
      field_simp [h2_ne, hc_ne]
    have h_mkHom_θ (ε : 𝔽) (hε : ε ^ 2 = mk c) : mkHom ε hε θ = ε := by
      simp only [mkHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hA_θ, hB_θ, map_zero,
        mul_zero, zero_add]
      rw [mul_comm ε, ← mul_assoc, inv_mul_cancel₀ h2c_ne, one_mul]
    have h_mkHom_place (ε : 𝔽) (hε : ε ^ 2 = mk c) :
        ∃ w : FinPlace L, w.asIdeal = RingHom.ker (mkHom ε hε) ∧ w.below k = v := by
      have hsurj : Function.Surjective (mkHom ε hε) := fun z ↦ by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨algebraMap (𝓞 k) (𝓞 L) t, h_mkHom_alg ε hε t⟩
      have hmax : (RingHom.ker (mkHom ε hε)).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective _ hsurj
      have h_under : (RingHom.ker (mkHom ε hε)).comap (algebraMap (𝓞 k) (𝓞 L)) = v.asIdeal := by
        ext t
        simp only [Ideal.mem_comap, RingHom.mem_ker, h_mkHom_alg]
        exact Ideal.Quotient.eq_zero_iff_mem
      have hne_bot : RingHom.ker (mkHom ε hε) ≠ ⊥ := by
        intro hbot
        have : v.asIdeal = ⊥ := by
          rw [← h_under, hbot]
          ext t
          simp only [Ideal.mem_comap, Ideal.mem_bot]
          constructor
          · intro ht
            apply Subtype.ext
            have h0 : algebraMap k L (t : k) = 0 := congrArg (fun z : 𝓞 L ↦ (z : L)) ht
            exact (algebraMap k L).injective (h0.trans (map_zero _).symm)
          · rintro rfl; simp
        exact v.ne_bot this
      exact ⟨⟨RingHom.ker (mkHom ε hε), hmax.isPrime, hne_bot⟩, rfl,
        IsDedekindDomain.HeightOneSpectrum.ext h_under⟩
    obtain ⟨w₁, hw₁_ker, hw₁_below⟩ := h_mkHom_place r_bar hr_sq
    obtain ⟨w₂, hw₂_ker, hw₂_below⟩ := h_mkHom_place (-r_bar) (by simpa using hr_sq)
    have hw_ne : w₁ ≠ w₂ := by
      intro heq
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective r_bar
      have hmem1 : θ - algebraMap (𝓞 k) (𝓞 L) r ∈ w₁.asIdeal := by
        rw [hw₁_ker, RingHom.mem_ker, map_sub, h_mkHom_θ r_bar hr_sq, h_mkHom_alg r_bar hr_sq, hr,
          sub_self]
      rw [heq, hw₂_ker, RingHom.mem_ker, map_sub, h_mkHom_θ (-r_bar) (by simpa using hr_sq),
        h_mkHom_alg (-r_bar) (by simpa using hr_sq), hr] at hmem1
      have h2r : (2 : 𝔽) * r_bar = 0 := by linear_combination -hmem1
      exact (mul_ne_zero h2_ne hr_ne) h2r
    have h_efg₁ := h_efg w₁ hw₁_below
    have h_card_ge : 2 ≤ {u : FinPlace L | u.below k = v}.ncard := by
      have hsub : ({w₁, w₂} : Set (FinPlace L)) ⊆ {u : FinPlace L | u.below k = v} := by
        rintro u (rfl | rfl) <;> assumption
      calc 2 = ({w₁, w₂} : Set (FinPlace L)).ncard := (Set.ncard_pair hw_ne).symm
        _ ≤ {u : FinPlace L | u.below k = v}.ncard := Set.ncard_le_ncard hsub h_fin_set
    have h_e1 : 1 ≤ w₁.asIdeal.ramificationIdx (𝓞 k) := w₁.asIdeal.ramificationIdx_pos (𝓞 k)
    have h_f1 : 1 ≤ w₁.asIdeal.inertiaDeg (𝓞 k) := w₁.asIdeal.inertiaDeg_pos (𝓞 k)
    have h_ef1_ge : 1 ≤ w₁.asIdeal.ramificationIdx (𝓞 k) * w₁.asIdeal.inertiaDeg (𝓞 k) :=
      Nat.mul_pos h_e1 h_f1
    have h_card_eq : {u : FinPlace L | u.below k = v}.ncard = 2 := by nlinarith
    have h_ef1_eq : w₁.asIdeal.ramificationIdx (𝓞 k) * w₁.asIdeal.inertiaDeg (𝓞 k) = 1 := by
      nlinarith
    have h_f_eq1 : w₁.asIdeal.inertiaDeg (𝓞 k) = 1 := by nlinarith
    have h_f_eq2 : w₂.asIdeal.inertiaDeg (𝓞 k) = 1 := by
      have h_efg₂ := h_efg w₂ hw₂_below
      have h_e2 : 1 ≤ w₂.asIdeal.ramificationIdx (𝓞 k) := w₂.asIdeal.ramificationIdx_pos (𝓞 k)
      have h_f2 : 1 ≤ w₂.asIdeal.inertiaDeg (𝓞 k) := w₂.asIdeal.inertiaDeg_pos (𝓞 k)
      have h_ef2_eq : w₂.asIdeal.ramificationIdx (𝓞 k) * w₂.asIdeal.inertiaDeg (𝓞 k) = 1 := by
        nlinarith
      nlinarith
    have h_set_eq : {u : FinPlace L | u.below k = v} = {w₁, w₂} := by
      have hsub : ({w₁, w₂} : Set (FinPlace L)) ⊆ {u : FinPlace L | u.below k = v} := by
        rintro u (rfl | rfl) <;> assumption
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [h_card_eq, Set.ncard_pair hw_ne])
        h_fin_set).symm
    have hq1 : w₁.q = v.q := by rw [h_q_pow w₁ hw₁_below, h_f_eq1, pow_one]
    have hq2 : w₂.q = v.q := by rw [h_q_pow w₂ hw₂_below, h_f_eq2, pow_one]
    have h_fin_eq : h_fin_set.toFinset = {w₁, w₂} := by
      ext u; simp [h_set_eq]
    rw [show (∑' w : {w : FinPlace L // w.below k = v},
        Complex.log (1 + -(ψ w.1.q * (w.1.q : ℂ) ^ (-(x : ℂ))))) =
        ∑ w ∈ h_fin_set.toFinset, Complex.log (1 + -(ψ w.q * (w.q : ℂ) ^ (-(x : ℂ)))) by
      rw [← Finset.tsum_subtype']
      exact Equiv.tsum_eq
        (Equiv.subtypeEquivRight (p := fun u : FinPlace L ↦ u.below k = v)
          (q := fun u : FinPlace L ↦ u ∈ h_fin_set.toFinset) fun u ↦ h_fin_set.mem_toFinset.symm)
        (fun w : {u : FinPlace L // u ∈ h_fin_set.toFinset} ↦
          Complex.log (1 + -(ψ w.1.q * (w.1.q : ℂ) ^ (-(x : ℂ)))))]
    rw [h_fin_eq, Finset.sum_pair hw_ne, hq1, hq2, hqchar]
    simp
  · -- Inert case: `f(w₀ / v) ≥ 2`, so `w₀` is the unique place over `v` and `w₀.q = v.q ^ 2`.
    have hqchar : quadraticChar 𝔽 (mk c) = -1 := by
      rw [quadraticChar_apply, quadraticCharFun]
      simp [hc_ne, h_sq]
    obtain ⟨w₀, hw₀_below⟩ := h_exists_over
    have h_efg₀ := h_efg w₀ hw₀_below
    have h_f_ne_one : w₀.asIdeal.inertiaDeg (𝓞 k) ≠ 1 := by
      intro hf1
      have : w₀.asIdeal.LiesOver v.asIdeal :=
        ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw₀_below.symm⟩
      have : w₀.asIdeal.IsMaximal := w₀.isMaximal
      let ι : 𝔽 →+* (𝓞 L ⧸ w₀.asIdeal) :=
        Ideal.quotientMap w₀.asIdeal (algebraMap (𝓞 k) (𝓞 L))
          (le_of_eq (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw₀_below.symm))
      have : Finite (𝓞 L ⧸ w₀.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w₀.asIdeal w₀.ne_bot
      have : Finite 𝔽 := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
      let : Fintype (𝓞 L ⧸ w₀.asIdeal) := Fintype.ofFinite _
      let : Fintype 𝔽 := Fintype.ofFinite _
      have hcard_eq : Fintype.card (𝓞 L ⧸ w₀.asIdeal) = Fintype.card 𝔽 := by
        have hq0 : w₀.q = v.q := by rw [h_q_pow w₀ hw₀_below, hf1, pow_one]
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        change Nat.card (𝓞 L ⧸ Submodule.toAddSubgroup w₀.asIdeal) =
          Nat.card (𝓞 k ⧸ Submodule.toAddSubgroup v.asIdeal)
        simpa [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
          using hq0
      have hbij : Function.Bijective ι :=
        (Fintype.bijective_iff_injective_and_card ι).2 ⟨ι.injective, hcard_eq.symm⟩
      obtain ⟨u, hu⟩ := hbij.2 (Ideal.Quotient.mk w₀.asIdeal θ)
      apply h_sq
      refine ⟨u, ?_⟩
      apply ι.injective
      rw [map_mul, hu, ← map_mul, ← sq]
      have h_eq_O : θ ^ 2 = algebraMap (𝓞 k) (𝓞 L) c := by
        apply Subtype.ext
        exact hθ_sq
      rw [h_eq_O]
      rfl
    have h_card_ge : 1 ≤ {u : FinPlace L | u.below k = v}.ncard :=
      Set.ncard_pos h_fin_set |>.2 ⟨w₀, hw₀_below⟩
    have h_e0 : 1 ≤ w₀.asIdeal.ramificationIdx (𝓞 k) := w₀.asIdeal.ramificationIdx_pos (𝓞 k)
    have h_f0 : 2 ≤ w₀.asIdeal.inertiaDeg (𝓞 k) := by
      have := w₀.asIdeal.inertiaDeg_pos (𝓞 k); omega
    have h_ef0_ge : 2 ≤ w₀.asIdeal.ramificationIdx (𝓞 k) * w₀.asIdeal.inertiaDeg (𝓞 k) := by
      nlinarith
    have h_card_eq : {u : FinPlace L | u.below k = v}.ncard = 1 := by nlinarith
    have h_ef0_eq : w₀.asIdeal.ramificationIdx (𝓞 k) * w₀.asIdeal.inertiaDeg (𝓞 k) = 2 := by
      nlinarith
    have h_f_eq : w₀.asIdeal.inertiaDeg (𝓞 k) = 2 := by nlinarith
    have h_set_eq : {u : FinPlace L | u.below k = v} = {w₀} := by
      have hsub : ({w₀} : Set (FinPlace L)) ⊆ {u : FinPlace L | u.below k = v} :=
        Set.singleton_subset_iff.2 hw₀_below
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [h_card_eq, Set.ncard_singleton])
        h_fin_set).symm
    have hq0 : w₀.q = v.q ^ 2 := by rw [h_q_pow w₀ hw₀_below, h_f_eq]
    have h_fin_eq : h_fin_set.toFinset = {w₀} := by
      ext u; simp [h_set_eq]
    rw [show (∑' w : {w : FinPlace L // w.below k = v},
        Complex.log (1 + -(ψ w.1.q * (w.1.q : ℂ) ^ (-(x : ℂ))))) =
        ∑ w ∈ h_fin_set.toFinset, Complex.log (1 + -(ψ w.q * (w.q : ℂ) ^ (-(x : ℂ)))) by
      rw [← Finset.tsum_subtype']
      exact Equiv.tsum_eq
        (Equiv.subtypeEquivRight (p := fun u : FinPlace L ↦ u.below k = v)
          (q := fun u : FinPlace L ↦ u ∈ h_fin_set.toFinset) fun u ↦ h_fin_set.mem_toFinset.symm)
        (fun w : {u : FinPlace L // u ∈ h_fin_set.toFinset} ↦
          Complex.log (1 + -(ψ w.1.q * (w.1.q : ℂ) ^ (-(x : ℂ)))))]
    rw [h_fin_eq, Finset.sum_singleton, hq0, hqchar]
    have hz_norm : ‖ψ v.q * (v.q : ℂ) ^ (-(x : ℂ))‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos v.q_pos]
      have h1 : ‖ψ v.q‖ ≤ 1 := ψ.norm_le_one _
      have h2' : (v.q : ℝ) ^ (-x) < 1 := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
        exact Or.inr (Real.one_lt_rpow (mod_cast v.one_lt_q) (by linarith))
      calc ‖ψ v.q‖ * (v.q : ℝ) ^ (-(x : ℂ)).re
          = ‖ψ v.q‖ * (v.q : ℝ) ^ (-x) := by simp
        _ ≤ 1 * (v.q : ℝ) ^ (-x) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ < 1 := by linarith
    have h_pow_eq : ψ ((v.q ^ 2 : ℕ) : ZMod q') * ((v.q ^ 2 : ℕ) : ℂ) ^ (-(x : ℂ)) =
        (ψ v.q * (v.q : ℂ) ^ (-(x : ℂ))) ^ 2 := by
      rw [Nat.cast_pow, map_pow, mul_pow, sq ((v.q : ℂ) ^ (-(x : ℂ))),
        ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 v.q_pos.ne')]
      have h2pow : ((v.q ^ 2 : ℕ) : ℂ) ^ (-(x : ℂ)) = (v.q : ℂ) ^ (-(x : ℂ) + -(x : ℂ)) := by
        have h_lhs : ((v.q ^ 2 : ℕ) : ℂ) ^ (-(x : ℂ)) = (((v.q ^ 2 : ℕ) : ℝ) ^ (-x) : ℝ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]
        have h_rhs : (v.q : ℂ) ^ (-(x : ℂ) + -(x : ℂ)) = (((v.q : ℝ) ^ (-x + -x)) : ℝ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_add,
            Complex.ofReal_cpow (Nat.cast_nonneg _)]
        rw [h_lhs, h_rhs]
        congr 1
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      rw [h2pow]
    rw [h_pow_eq, complex_log_one_sub_sq hz_norm]
    simp [neg_mul]

/-- Every CM field `K` is `k(α)` over `k = maximalRealSubfield K` with a nonzero algebraic integer
`α : 𝓞 K` whose square is `-δ` for a totally positive nonzero `δ : 𝓞 k`. -/
private lemma exists_totallyPositive_sq_neg_of_isCMField
    (K : Type) [Field K] [NumberField K] [IsCMField K] :
    ∃ (δ : 𝓞 (maximalRealSubfield K)) (α : 𝓞 K),
      δ ≠ 0 ∧ (α : K) ^ 2 = -(algebraMap (maximalRealSubfield K) K (δ : maximalRealSubfield K)) ∧
      (α : K) ∉ Set.range (algebraMap (maximalRealSubfield K) K) ∧
      ∀ φ : maximalRealSubfield K →+* ℂ, 0 < (φ (δ : maximalRealSubfield K)).re ∧
        (φ (δ : maximalRealSubfield K)).im = 0 := by
  let k := maximalRealSubfield K
  have h_fin2 : Module.finrank k K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two k K
  have h_ne_top : maximalRealSubfield K ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank k K = 1 := by
      have : Function.Bijective (algebraMap k K) :=
        ⟨(algebraMap k K).injective, fun x ↦ ⟨⟨x, by change x ∈ maximalRealSubfield K; rw [htop]; trivial⟩, rfl⟩⟩
      exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective (Algebra.linearMap k K) this) ▸
        Module.finrank_self k
    omega
  obtain ⟨x, hx_not⟩ : ∃ x : K, x ∉ maximalRealSubfield K := by
    by_contra hall; push Not at hall
    exact h_ne_top (eq_top_iff.2 fun x _ ↦ hall x)
  let β : K := x - star x
  have hβ_ne : β ≠ 0 := fun h0 ↦ hx_not (mem_maximalRealSubfield_iff_star_eq.2 (sub_eq_zero.1 h0).symm)
  have hβ_star : star β = -β := by simp [β]
  obtain ⟨⟨a, ha_nzd⟩, a', ha'⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors (𝓞 K)) β
  have ha_ne : (a : K) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero ha_nzd (Subtype.ext h0)
  have ha_eq : (a : K) * β = (a' : K) := by
    simpa [Algebra.smul_def] using ha'.symm
  have ha'_ne : (a' : K) ≠ 0 := by
    rw [← ha_eq]; exact mul_ne_zero ha_ne hβ_ne
  let α : 𝓞 K := ⟨star (a : K) * (a' : K),
    (a.2.map (complexConj K).toRingHom.toIntAlgHom).mul a'.2⟩
  have hα_ne : (α : K) ≠ 0 :=
    mul_ne_zero (by simpa using ha_ne) ha'_ne
  have hα_star : star (α : K) = -(α : K) := by
    have h_eq : (α : K) = star (a : K) * (a : K) * β := by
      simp [α, ← ha_eq, mul_assoc]
    rw [h_eq, star_mul', star_mul', star_star, hβ_star]
    ring
  have hα_not_mem : (α : K) ∉ Set.range (algebraMap k K) := by
    rintro ⟨y, hy⟩
    have h_fix : star (α : K) = (α : K) := by
      rw [← hy]; exact mem_maximalRealSubfield_iff_star_eq.1 y.2
    have h2 : (2 : K) * (α : K) = 0 := by linear_combination -(h_fix - hα_star)
    exact (mul_ne_zero two_ne_zero hα_ne) h2
  let δ_K : K := -((α : K) ^ 2)
  have hδ_star : star δ_K = δ_K := by
    simp [δ_K, sq, hα_star]
  have hδ_mem : δ_K ∈ maximalRealSubfield K := mem_maximalRealSubfield_iff_star_eq.2 hδ_star
  let δ_k : k := ⟨δ_K, hδ_mem⟩
  have hδ_int : IsIntegral ℤ δ_k := by
    rw [← isIntegral_algebraMap_iff (B := K)]
    exact (α.2.pow 2).neg
  let δ : 𝓞 k := ⟨δ_k, hδ_int⟩
  refine ⟨δ, α, ?_, by change (α : K) ^ 2 = -(-((α : K) ^ 2)); ring, hα_not_mem, fun φ ↦ ?_⟩
  · intro h0
    have : δ_K = 0 := congrArg (fun z : 𝓞 k ↦ ((z : k) : K)) h0
    exact hα_ne (eq_zero_of_pow_eq_zero (neg_eq_zero.1 this))
  · let : Algebra k ℂ := φ.toAlgebra
    obtain ⟨ψ⟩ : Nonempty (K →ₐ[k] ℂ) := ⟨IsAlgClosed.lift (R := k) (S := K) (M := ℂ)⟩
    have h_eq : φ (δ : k) = ψ (α : K) * star (ψ (α : K)) := by
      calc φ (δ : k) = ψ (algebraMap k K (δ : k)) := (ψ.commutes _).symm
        _ = ψ (-((α : K) ^ 2)) := rfl
        _ = ψ ((α : K) * star (α : K)) := by rw [hα_star, mul_neg, sq]
        _ = ψ (α : K) * star (ψ (α : K)) := by
            rw [map_mul]
            exact congrArg (ψ (α : K) * ·) (map_star_complex ψ.toRingHom (α : K))
    rw [h_eq, show star (ψ (α : K)) = starRingEnd ℂ (ψ (α : K)) from rfl,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact ⟨sq_pos_of_pos (norm_pos_iff.2 (map_ne_zero_iff _ ψ.toRingHom.injective |>.2 hα_ne)),
      Complex.ofReal_im _⟩

/-- For any finite set `S : Finset (FinPlace k)` and any extension `L / k` of number fields,
the places of `L` lying over `S` form a `Finset (FinPlace L)`. -/
private noncomputable def finPlacesOverFinset {k L : Type} [Field k] [Field L]
    [NumberField k] [NumberField L] [Algebra k L] (S : Finset (FinPlace k)) :
    Finset (FinPlace L) :=
  (show (FinPlace.below k ⁻¹' (S : Set (FinPlace k))).Finite by
    simpa [Set.preimage_compl] using
      tendsto_place_comap_cofinite (algebraMap k L) S.finite_toSet.compl_mem_cofinite).toFinset

/-- For any nonzero `a : 𝓞 k`, only finitely many places `v : FinPlace k` contain `a`. -/
private noncomputable def finPlacesDividing {k : Type} [Field k] [NumberField k]
    {a : 𝓞 k} (ha : a ≠ 0) : Finset (FinPlace k) :=
  (show {v : FinPlace k | a ∈ v.asIdeal}.Finite by
    simpa [← Ideal.dvd_span_singleton] using
      Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.2 ha)).toFinset

/-- **Scope reduction (`scope-reduction.md`, CM fields):** if for a given `q ≥ 1` and `ρ ∈ ℂ`
(`1 / 2 < ρ.re`), every norm-composed Hecke `L`-function `entireRayHeckeL F (normRayClassChar F ψ)`
of modulus `4 * q` over every totally real number field `F` is nonzero at `ρ`, then for EVERY CM
field `K` and every `χ : DirichletCharacter ℂ q`, `entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0`.

In particular at `q = 1, χ = 1`, non-vanishing of `ζ_F` and `L_F(·, χ₄ ∘ Nm)` for all totally real
fields `F` already implies non-vanishing of `ζ_K` for every CM field `K`. -/
theorem _root_.ERH.main_cm_of_totallyReal
    (K : Type) [Field K] [NumberField K] [IsCMField K]
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (h_tr : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (ψ : DirichletCharacter ℂ (4 * q)), entireRayHeckeL F (normRayClassChar F ψ) ρ ≠ 0) :
    entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0 := by
  -- If `ρ = 1`, non-vanishing is already unconditional by Cureton–Thorner.
  obtain rfl | hρ_ne := eq_or_ne ρ 1
  · exact entireNormHeckeL_ne_zero_of_re_gt K χ (by norm_num)
  let k : Type := maximalRealSubfield K
  have h_deg_K : Module.finrank k K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two k K
  have : IsGalois k K := inferInstance
  -- Lift `χ` to `q' = 4 * q` so that `χ₄` is also defined at modulus `q'`.
  let q' : ℕ := 4 * q
  have : NeZero q' := ⟨mul_ne_zero (by norm_num) (NeZero.ne q)⟩
  have hq_dvd : q ∣ q' := dvd_mul_left q 4
  have h4_dvd : 4 ∣ q' := dvd_mul_right 4 q
  let χ' : DirichletCharacter ℂ q' := χ.changeLevel hq_dvd
  let χ₄' : DirichletCharacter ℂ q' := chiFour.changeLevel h4_dvd
  -- It suffices to prove `entireRayHeckeL K (normRayClassChar K χ') ρ ≠ 0`.
  suffices h_lifted : entireRayHeckeL K (normRayClassChar K χ') ρ ≠ 0 by
    obtain ⟨-, h_ch⟩ := ERH.entireNormHeckeL_changeLevel_eq_mul_prod K hq_dvd χ
    rw [h_ch ρ] at h_lifted
    exact left_ne_zero_of_mul h_lifted
  -- Write `K = k(α)` with `α ^ 2 = -δ` for totally positive nonzero `δ : 𝓞 k`.
  obtain ⟨δ, α, hδ_ne, hα_sq, hα_not_mem, hδ_pos⟩ := exists_totallyPositive_sq_neg_of_isCMField K
  have h2δ_ne : (2 * δ : 𝓞 k) ≠ 0 := mul_ne_zero two_ne_zero hδ_ne
  let S_bad : Finset (FinPlace k) := finPlacesDividing h2δ_ne
  have h_not_bad (v : FinPlace k) (hv : v ∉ S_bad) : (2 : 𝓞 k) ∉ v.asIdeal ∧ δ ∉ v.asIdeal := by
    have hmem : (2 * δ : 𝓞 k) ∉ v.asIdeal := by simpa [S_bad, finPlacesDividing] using hv
    exact ⟨fun h2 ↦ hmem (v.asIdeal.mul_mem_right δ h2),
      fun hδ ↦ hmem (v.asIdeal.mul_mem_left 2 hδ)⟩
  -- Helper: finite Euler product over `Q` is entire and nonzero at `ρ` (`Re ρ > 1/2 > 0`).
  have h_finProd_diff_ne {M : Type} [Field M] [NumberField M]
      (ψ : DirichletCharacter ℂ q') (Q : Finset (FinPlace M)) :
      Differentiable ℂ (fun s : ℂ ↦ ∏ w ∈ Q, (1 - ψ w.q * (w.q : ℂ) ^ (-s))) ∧
      (∏ w ∈ Q, (1 - ψ w.q * (w.q : ℂ) ^ (-ρ))) ≠ 0 := by
    constructor
    · induction Q using Finset.induction with
      | empty => simp [differentiable_const]
      | insert w Q hw ih =>
        have heq : (fun s : ℂ ↦ ∏ u ∈ insert w Q, (1 - ψ u.q * (u.q : ℂ) ^ (-s))) =
            fun s ↦ (1 - ψ w.q * (w.q : ℂ) ^ (-s)) * ∏ u ∈ Q, (1 - ψ u.q * (u.q : ℂ) ^ (-s)) :=
          funext fun s ↦ Finset.prod_insert hw
        rw [heq]
        have h1 : Differentiable ℂ (fun s : ℂ ↦ 1 - ψ w.q * (w.q : ℂ) ^ (-s)) := fun s ↦
          (differentiableAt_const 1).sub ((differentiableAt_const (ψ w.q)).mul
            ((differentiableAt_const (w.q : ℂ)).cpow differentiableAt_id.neg
              (Or.inl (by simp [w.q_pos]))))
        exact h1.mul ih
    · refine Finset.prod_ne_zero_iff.2 fun w _ ↦ ?_
      intro h0
      have h1 : ‖ψ w.q * (w.q : ℂ) ^ (-ρ)‖ = 1 := by
        have : ψ w.q * (w.q : ℂ) ^ (-ρ) = 1 := (sub_eq_zero.1 h0).symm
        rw [this, norm_one]
      have hlt : ‖ψ w.q * (w.q : ℂ) ^ (-ρ)‖ < 1 := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos w.q_pos, Complex.neg_re]
        have hlt1 : (w.q : ℝ) ^ (-ρ.re) < 1 := by
          rw [Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
          exact Or.inr (Real.one_lt_rpow (mod_cast w.one_lt_q) (by linarith))
        calc ‖ψ w.q‖ * (w.q : ℝ) ^ (-ρ.re) ≤ 1 * (w.q : ℝ) ^ (-ρ.re) :=
              mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (by positivity)
          _ < 1 := by linarith
      linarith
  -- Helper: relate `entireRayHeckeL M (normRayClassChar M ψ) x` on real `x > 1` to `eulerProd`.
  have h_hecke_eq_euler {M : Type} [Field M] [NumberField M]
      (ψ : DirichletCharacter ℂ q') {x : ℝ} (hx : 1 < x) :
      entireRayHeckeL M (normRayClassChar M ψ) x =
        (if (normRayClassChar M ψ).IsPrincipal then (x : ℂ) - 1 else 1) *
          eulerProd (fun w : FinPlace M ↦ ψ w.q) x := by
    rw [(isEntireRayHeckeL_normRayClassChar M ψ).eq_exp_neg_tsum_log_norm (by simpa using hx),
      eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (fun w ↦ ψ.norm_le_one _) hx]
  -- Helper: fiberwise `tsum` of erased Euler log-sum over `M / k` at real `x > 1`.
  have h_erased_log_fiber {M : Type} [Field M] [NumberField M] [Algebra k M]
      (ψ : DirichletCharacter ℂ q') {x : ℝ} (hx : 1 < x) :
      let Q : Finset (FinPlace M) := finPlacesOverFinset S_bad
      ∑' w : FinPlace M, Complex.log
          (1 + -(Set.indicator (Q : Set (FinPlace M))ᶜ (fun u : FinPlace M ↦ ψ u.q) w *
            (w.q : ℂ) ^ (-(x : ℂ)))) =
        ∑' v : FinPlace k, if v ∈ S_bad then (0 : ℂ) else
          ∑' w : {w : FinPlace M // w.below k = v},
            Complex.log (1 + -(ψ w.1.q * (w.1.q : ℂ) ^ (-(x : ℂ)))) := by
    intro Q
    let a : FinPlace M → ℂ := Set.indicator (Q : Set (FinPlace M))ᶜ (fun u : FinPlace M ↦ ψ u.q)
    have ha : ∀ w : FinPlace M, ‖a w‖ ≤ 1 := fun w ↦ by
      by_cases hw : w ∈ (Q : Set (FinPlace M))ᶜ
      · simpa [a, hw] using ψ.norm_le_one _
      · simp [a, hw]
    have hsum := summable_log_one_add_neg_mul_cpow_of_norm_le_one ha hx
    rw [← (hsum.hasSum.tsum_fiberwise (FinPlace.below k)).tsum_eq]
    refine tsum_congr fun v ↦ ?_
    have h_mem_Q (w : FinPlace M) : w ∈ Q ↔ w.below k ∈ S_bad := by
      simp [Q, finPlacesOverFinset]
    by_cases hv : v ∈ S_bad
    · rw [ite_eq_left hv]
      rw [tsum_congr (g := fun _ ↦ (0 : ℂ)) fun w ↦ by
        have hwQ : w.1 ∈ Q := (h_mem_Q w.1).2 (w.2.symm ▸ hv)
        simp [a, hwQ], tsum_zero]
    · rw [ite_eq_right hv]
      refine tsum_congr fun w ↦ ?_
      have hwQ : w.1 ∉ Q := fun h ↦ hv (w.2 ▸ (h_mem_Q w.1).1 h)
      simp [a, hwQ]
  -- Helper: on any `v ∉ S_bad`, `χ₄'(v.q) * χ'(v.q) = quadraticChar (𝓞 k ⧸ v) (-1) * χ'(v.q)`.
  have h_chi4_mul {v : FinPlace k} (hv : v ∉ S_bad) :
      (χ₄' * χ') v.q = (quadraticChar (𝓞 k ⧸ v.asIdeal) (-1) : ℂ) * χ' v.q := by
    rw [MulChar.mul_apply]
    by_cases hcop : q'.Coprime v.q
    · have hcop4 : IsCoprime (v.q : ℤ) (q' : ℤ) := by exact_mod_cast hcop.symm
      rw [show χ₄' v.q = chiFour v.q by
        simpa [χ₄'] using DirichletCharacter.changeLevel_eq_cast_of_dvd' chiFour h4_dvd hcop4]
      have : v.asIdeal.IsMaximal := v.isMaximal
      let : Fintype (𝓞 k ⧸ v.asIdeal) := Fintype.ofFinite _
      have h2_ne : (2 : 𝓞 k ⧸ v.asIdeal) ≠ 0 := by
        intro h0
        have hmk2 : Ideal.Quotient.mk v.asIdeal 2 = 0 := by rw [map_ofNat]; exact h0
        exact (h_not_bad v hv).1 (Ideal.Quotient.eq_zero_iff_mem.1 hmk2)
      have hr2 : ringChar (𝓞 k ⧸ v.asIdeal) ≠ 2 := fun h2 ↦
        h2_ne (by simpa [h2] using (CharP.cast_eq_zero (𝓞 k ⧸ v.asIdeal) (ringChar (𝓞 k ⧸ v.asIdeal))))
      have hcard : Fintype.card (𝓞 k ⧸ v.asIdeal) = v.q := by
        rw [← Nat.card_eq_fintype_card]
        change Nat.card (𝓞 k ⧸ Submodule.toAddSubgroup v.asIdeal) = v.q
        simp [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
      rw [← hcard, chiFour_apply_card_eq_quadraticChar_neg_one (𝓞 k ⧸ v.asIdeal) hr2]
    · have hnu : ¬IsUnit ((v.q : ℕ) : ZMod q') := by
        rwa [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
      rw [MulChar.map_nonunit χ' hnu, mul_zero, mul_zero]
  -- Helper: lift real identity on `(1, ∞)` between two entire functions to all of `ℂ`.
  have h_analytic_ext {f₁ f₂ : ℂ → ℂ} (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂)
      (hreal : ∀ x : ℝ, 1 < x → f₁ x = f₂ x) : ∀ s : ℂ, f₁ s = f₂ s := by
    have h_freq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), f₁ z = f₂ z := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
      let x : ℝ := 2 + min (1 / 2) (r / 2)
      have hmin : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (half_pos hr_pos)
      refine ⟨(x : ℂ), hr_sub ⟨Metric.mem_ball.2 ?_,
        by simpa using (show (x : ℂ) ≠ (2 : ℂ) by exact_mod_cast (show x ≠ 2 by linarith))⟩,
        hreal x (by linarith)⟩
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, show x - 2 = min (1 / 2) (r / 2) by simp [x],
        abs_of_pos hmin]
      linarith [min_le_right (1 / 2 : ℝ) (r / 2)]
    exact fun s ↦ AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ ↦ hf₁.analyticAt z) (fun z _ ↦ hf₂.analyticAt z) isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) h_freq (Set.mem_univ s)
  -- Split into Case 1 (`δ` is a square in `k`, so `K = k(i)`) and Case 2 (`δ` is not a square in `k`,
  -- so `F = k(√δ)` is a totally real quadratic extension of `k`).
  by_cases hδ_sq : ∃ u : k, u ^ 2 = (δ : k)
  · -- Case 1: `δ = u ^ 2` with `u ∈ 𝓞 k`, so `L_K(χ') = L_k(χ') · L_k(χ₄' χ')` up to `S_bad`.
    obtain ⟨u_k, hu_k⟩ := hδ_sq
    have hu_int : IsIntegral ℤ u_k := by
      have h1 : IsIntegral (𝓞 k) u_k :=
        ⟨X ^ 2 - C δ, monic_X_pow_sub_C δ two_ne_zero, by
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hu_k]
          exact sub_self _⟩
      exact isIntegral_trans (A := 𝓞 k) _ h1
    let u : 𝓞 k := ⟨u_k, hu_int⟩
    have hu_sq : u ^ 2 = δ := Subtype.ext hu_k
    let Q_K : Finset (FinPlace K) := finPlacesOverFinset S_bad
    let P_K (s : ℂ) : ℂ := ∏ w ∈ Q_K, (1 - χ' w.q * (w.q : ℂ) ^ (-s))
    let P_k1 (s : ℂ) : ℂ := ∏ v ∈ S_bad, (1 - χ' v.q * (v.q : ℂ) ^ (-s))
    let P_k2 (s : ℂ) : ℂ := ∏ v ∈ S_bad, (1 - (χ₄' * χ') v.q * (v.q : ℂ) ^ (-s))
    let e_K (s : ℂ) : ℂ := if (normRayClassChar K χ').IsPrincipal then s - 1 else 1
    let e_k1 (s : ℂ) : ℂ := if (normRayClassChar k χ').IsPrincipal then s - 1 else 1
    let e_k2 (s : ℂ) : ℂ := if (normRayClassChar k (χ₄' * χ')).IsPrincipal then s - 1 else 1
    have h_real_id (x : ℝ) (hx : 1 < x) :
        e_k1 x * e_k2 x * P_K x * entireRayHeckeL K (normRayClassChar K χ') x =
          e_K x * P_k1 x * P_k2 x *
            (entireRayHeckeL k (normRayClassChar k χ') x *
              entireRayHeckeL k (normRayClassChar k (χ₄' * χ')) x) := by
      rw [h_hecke_eq_euler (M := K) χ' hx, h_hecke_eq_euler (M := k) χ' hx,
        h_hecke_eq_euler (M := k) (χ₄' * χ') hx]
      have h_erK := (eulerProd_erase (fun w : FinPlace K ↦ χ'.norm_le_one w.q) Q_K).2.2 x hx
      have h_erk1 := (eulerProd_erase (fun v : FinPlace k ↦ χ'.norm_le_one v.q) S_bad).2.2 x hx
      have h_erk2 :=
        (eulerProd_erase (fun v : FinPlace k ↦ (χ₄' * χ').norm_le_one v.q) S_bad).2.2 x hx
      have h_eq_erased :
          eulerProd (Set.indicator (Q_K : Set (FinPlace K))ᶜ fun w : FinPlace K ↦ χ' w.q) x =
            eulerProd (Set.indicator (S_bad : Set (FinPlace k))ᶜ fun v : FinPlace k ↦ χ' v.q) x *
              eulerProd (Set.indicator (S_bad : Set (FinPlace k))ᶜ
                fun v : FinPlace k ↦ (χ₄' * χ') v.q) x := by
        have h_ind_le {M : Type} [Field M] [NumberField M] (ψ : DirichletCharacter ℂ q')
            (Q : Finset (FinPlace M)) (w : FinPlace M) :
            ‖Set.indicator (Q : Set (FinPlace M))ᶜ (fun u : FinPlace M ↦ ψ u.q) w‖ ≤ 1 := by
          by_cases hw : w ∈ (Q : Set (FinPlace M))ᶜ
          · simpa [hw] using ψ.norm_le_one _
          · simp [hw]
        rw [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (h_ind_le χ' Q_K) hx,
          eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (h_ind_le χ' S_bad) hx,
          eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (h_ind_le (χ₄' * χ') S_bad) hx,
          ← Complex.exp_add, ← neg_add]
        congr 2
        rw [h_erased_log_fiber (M := K) χ' hx,
          ← (summable_log_one_add_neg_mul_cpow_of_norm_le_one (h_ind_le χ' S_bad) hx).tsum_add
            (summable_log_one_add_neg_mul_cpow_of_norm_le_one (h_ind_le (χ₄' * χ') S_bad) hx)]
        refine tsum_congr fun v ↦ ?_
        by_cases hv : v ∈ S_bad
        · simp [hv]
        · rw [ite_eq_right hv, Set.indicator_of_mem (by simpa using hv),
            Set.indicator_of_mem (by simpa using hv)]
          have h_negδ : (-δ : 𝓞 k) ∉ v.asIdeal := fun h ↦
            (h_not_bad v hv).2 (by simpa using v.asIdeal.neg_mem h)
          rw [quadratic_fiber_log_euler_eq h_deg_K (c := -δ) (θ := α)
            (by simpa [map_neg] using hα_sq) hα_not_mem χ' hx (h_not_bad v hv).1 h_negδ,
            h_chi4_mul hv]
          have : v.asIdeal.IsMaximal := v.isMaximal
          have hu_ne : Ideal.Quotient.mk v.asIdeal u ≠ 0 := by
            intro h0
            have hmem : u ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 h0
            exact (h_not_bad v hv).2 (hu_sq ▸ by rw [sq]; exact v.asIdeal.mul_mem_left u hmem)
          have h_qc_eq : quadraticChar (𝓞 k ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal (-δ)) =
              quadraticChar (𝓞 k ⧸ v.asIdeal) (-1) := by
            rw [map_neg, ← hu_sq, map_pow, sq, show -(Ideal.Quotient.mk v.asIdeal u *
              Ideal.Quotient.mk v.asIdeal u) = (-1) * (Ideal.Quotient.mk v.asIdeal u *
                Ideal.Quotient.mk v.asIdeal u) by ring, map_mul,
              quadraticChar_apply (𝓞 k ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal u * _),
              quadraticCharFun]
            simp [mul_ne_zero hu_ne hu_ne, IsSquare.mul_self]
          rw [h_qc_eq]
      calc e_k1 x * e_k2 x * P_K x * (e_K x * eulerProd (fun w : FinPlace K ↦ χ' w.q) x)
          = e_k1 x * e_k2 x * e_K x * (eulerProd (fun w : FinPlace K ↦ χ' w.q) x * P_K x) := by ring
        _ = e_k1 x * e_k2 x * e_K x *
              eulerProd (Set.indicator (Q_K : Set (FinPlace K))ᶜ fun w : FinPlace K ↦ χ' w.q) x := by
            rw [← h_erK]
        _ = e_k1 x * e_k2 x * e_K x *
              (eulerProd (Set.indicator (S_bad : Set (FinPlace k))ᶜ fun v : FinPlace k ↦ χ' v.q) x *
                eulerProd (Set.indicator (S_bad : Set (FinPlace k))ᶜ
                  fun v : FinPlace k ↦ (χ₄' * χ') v.q) x) := by rw [h_eq_erased]
        _ = e_k1 x * e_k2 x * e_K x *
              ((eulerProd (fun v : FinPlace k ↦ χ' v.q) x * P_k1 x) *
                (eulerProd (fun v : FinPlace k ↦ (χ₄' * χ') v.q) x * P_k2 x)) := by
            rw [h_erk1, h_erk2]
        _ = e_K x * P_k1 x * P_k2 x *
              (e_k1 x * eulerProd (fun v : FinPlace k ↦ χ' v.q) x *
                (e_k2 x * eulerProd (fun v : FinPlace k ↦ (χ₄' * χ') v.q) x)) := by ring
    have he_diff (P : Prop) : Differentiable ℂ (fun s : ℂ ↦ if P then s - 1 else 1) := by
      split_ifs <;> fun_prop
    have he_ne (P : Prop) : (if P then ρ - 1 else (1 : ℂ)) ≠ 0 := by
      split_ifs
      · exact sub_ne_zero.2 hρ_ne
      · exact one_ne_zero
    have h_all := h_analytic_ext
      (((he_diff _).mul (he_diff _)).mul (h_finProd_diff_ne χ' Q_K).1 |>.mul
        (differentiable_entireRayHeckeL K (normRayClassChar K χ')))
      ((((he_diff _).mul (h_finProd_diff_ne χ' S_bad).1).mul (h_finProd_diff_ne (χ₄' * χ') S_bad).1).mul
        ((differentiable_entireRayHeckeL k (normRayClassChar k χ')).mul
          (differentiable_entireRayHeckeL k (normRayClassChar k (χ₄' * χ')))))
      h_real_id ρ
    have h_rhs_ne : e_K ρ * P_k1 ρ * P_k2 ρ *
        (entireRayHeckeL k (normRayClassChar k χ') ρ *
          entireRayHeckeL k (normRayClassChar k (χ₄' * χ')) ρ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (he_ne _) (h_finProd_diff_ne χ' S_bad).2)
        (h_finProd_diff_ne (χ₄' * χ') S_bad).2)
        (mul_ne_zero (h_tr k χ') (h_tr k (χ₄' * χ')))
    simp only [Pi.mul_apply] at h_all
    rw [← h_all] at h_rhs_ne
    exact right_ne_zero_of_mul h_rhs_ne
  · -- Case 2: `δ` is not a square in `k`, so `F = AdjoinRoot (X ^ 2 - C δ)` is a totally real
    -- quadratic extension of `k`, and `L_K(χ') · L_k(χ₄' χ') = L_k(χ') · L_F(χ₄' χ')` up to `S_bad`.
    let poly : k[X] := X ^ 2 - C (δ : k)
    have hpoly_monic : poly.Monic := monic_X_pow_sub_C (δ : k) two_ne_zero
    have hpoly_deg : poly.natDegree = 2 := natDegree_X_pow_sub_C (a := (δ : k))
    have hpoly_irr : Irreducible poly := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (p := poly)
        (by rw [hpoly_deg]; decide) ?_
      intro r hr
      apply hδ_sq
      refine ⟨r, ?_⟩
      simpa [poly, Polynomial.IsRoot.def, sub_eq_zero] using hr
    have : Fact (Irreducible poly) := ⟨hpoly_irr⟩
    let F : Type := AdjoinRoot poly
    have h_deg_F : Module.finrank k F = 2 := by
      rw [(AdjoinRoot.powerBasis hpoly_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hpoly_deg]
    have : NumberField F := NumberField.of_module_finite k F
    have hθF_sq_F : (AdjoinRoot.root poly) ^ 2 = algebraMap k F (δ : k) := by
      change (AdjoinRoot.root poly) ^ 2 = AdjoinRoot.of poly (δ : k)
      have := AdjoinRoot.eval₂_root poly
      simpa [poly, sub_eq_zero] using this
    have : IsGalois k F := by
      have : Polynomial.IsSplittingField k F poly := by
        refine ⟨?_, ?_⟩
        · rw [Polynomial.splits_iff_exists_multiset]
          refine ⟨{AdjoinRoot.root poly, -(AdjoinRoot.root poly)}, ?_⟩
          have hlc : (poly.map (algebraMap k F)).leadingCoeff = 1 :=
            (hpoly_monic.map (algebraMap k F)).leadingCoeff
          rw [hlc, map_one, one_mul]
          simp only [poly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_C, ← hθF_sq_F, map_neg, map_pow,
            Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.prod_cons, Multiset.prod_singleton, sub_neg_eq_add]
          ring
        · rw [eq_top_iff]
          intro x _
          clear ‹x ∈ ⊤›
          obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := poly) x
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ hp₁ hp₂ =>
            rw [map_add]; exact Subalgebra.add_mem _ hp₁ hp₂
          | monomial n a =>
            rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
            refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
              (Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) n)
            rw [Polynomial.mem_rootSet_of_ne hpoly_monic.ne_zero]
            simp [poly, hθF_sq_F]
      have : Normal k F := Normal.of_isSplittingField poly
      exact ⟨⟩
    have : IsTotallyReal F := by
      refine ⟨fun w ↦ NumberField.InfinitePlace.isReal_iff.2 ?_⟩
      rw [NumberField.ComplexEmbedding.isReal_iff]
      apply AdjoinRoot.ringHom_ext
      · ext a
        have h_real_k := NumberField.ComplexEmbedding.isReal_iff.1
          (IsTotallyReal.complexEmbedding_isReal (w.embedding.comp (AdjoinRoot.of poly)))
        simpa [NumberField.ComplexEmbedding.conjugate] using
          congrArg (fun f : k →+* ℂ ↦ f a) h_real_k
      · have hsq : (w.embedding (AdjoinRoot.root poly)) ^ 2 =
            (w.embedding.comp (AdjoinRoot.of poly)) (δ : k) := by
          rw [← map_pow]
          exact congrArg w.embedding hθF_sq_F
        obtain ⟨hre_pos, him_eq⟩ := hδ_pos (w.embedding.comp (AdjoinRoot.of poly))
        set z := w.embedding (AdjoinRoot.root poly)
        have him_sq : 2 * z.re * z.im = 0 := by
          have := congrArg Complex.im hsq
          simp only [sq, Complex.mul_im] at this
          linarith
        have hre_sq : z.re ^ 2 - z.im ^ 2 > 0 := by
          have := congrArg Complex.re hsq
          simp only [sq, Complex.mul_re] at this
          linarith
        have hz_im : z.im = 0 := by
          rcases mul_eq_zero.1 him_sq with h2re | him0
          · have hre0 : z.re = 0 := by linarith
            rw [hre0] at hre_sq
            nlinarith
          · exact him0
        apply Complex.ext
        · simp [NumberField.ComplexEmbedding.conjugate]; rfl
        · change -z.im = z.im
          rw [hz_im, neg_zero]
    have hθF_int : IsIntegral ℤ (AdjoinRoot.root poly) := by
      have h1 : IsIntegral (𝓞 k) (AdjoinRoot.root poly) :=
        ⟨X ^ 2 - C δ, monic_X_pow_sub_C δ two_ne_zero, by
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hθF_sq_F]
          exact sub_self _⟩
      exact isIntegral_trans (A := 𝓞 k) _ h1
    let θ_F : 𝓞 F := ⟨AdjoinRoot.root poly, hθF_int⟩
    have hθF_not_mem : (θ_F : F) ∉ Set.range (algebraMap k F) := by
      rintro ⟨u, hu⟩
      apply hδ_sq
      refine ⟨u, (algebraMap k F).injective ?_⟩
      rw [map_pow, hu]; exact hθF_sq_F
    let Q_K : Finset (FinPlace K) := finPlacesOverFinset S_bad
    let Q_F : Finset (FinPlace F) := finPlacesOverFinset S_bad
    let P_K (s : ℂ) : ℂ := ∏ w ∈ Q_K, (1 - χ' w.q * (w.q : ℂ) ^ (-s))
    let P_F (s : ℂ) : ℂ := ∏ w ∈ Q_F, (1 - (χ₄' * χ') w.q * (w.q : ℂ) ^ (-s))
    let P_k1 (s : ℂ) : ℂ := ∏ v ∈ S_bad, (1 - χ' v.q * (v.q : ℂ) ^ (-s))
    let P_k2 (s : ℂ) : ℂ := ∏ v ∈ S_bad, (1 - (χ₄' * χ') v.q * (v.q : ℂ) ^ (-s))
    let e_K (s : ℂ) : ℂ := if (normRayClassChar K χ').IsPrincipal then s - 1 else 1
    let e_F (s : ℂ) : ℂ := if (normRayClassChar F (χ₄' * χ')).IsPrincipal then s - 1 else 1
    let e_k1 (s : ℂ) : ℂ := if (normRayClassChar k χ').IsPrincipal then s - 1 else 1
    let e_k2 (s : ℂ) : ℂ := if (normRayClassChar k (χ₄' * χ')).IsPrincipal then s - 1 else 1
    have h_real_id (x : ℝ) (hx : 1 < x) :
        e_k1 x * e_F x * P_K x * P_k2 x *
            (entireRayHeckeL K (normRayClassChar K χ') x *
              entireRayHeckeL k (normRayClassChar k (χ₄' * χ')) x) =
          e_K x * e_k2 x * P_k1 x * P_F x *
            (entireRayHeckeL k (normRayClassChar k χ') x *
              entireRayHeckeL F (normRayClassChar F (χ₄' * χ')) x) := by
      rw [h_hecke_eq_euler (M := K) χ' hx, h_hecke_eq_euler (M := k) (χ₄' * χ') hx,
        h_hecke_eq_euler (M := k) χ' hx, h_hecke_eq_euler (M := F) (χ₄' * χ') hx]
      have h_erK := (eulerProd_erase (fun w : FinPlace K ↦ χ'.norm_le_one w.q) Q_K).2.2 x hx
      have h_erF := (eulerProd_erase (fun w : FinPlace F ↦ (χ₄' * χ').norm_le_one w.q) Q_F).2.2 x hx
      have h_erk1 := (eulerProd_erase (fun v : FinPlace k ↦ χ'.norm_le_one v.q) S_bad).2.2 x hx
      have h_erk2 :=
        (eulerProd_erase (fun v : FinPlace k ↦ (χ₄' * χ').norm_le_one v.q) S_bad).2.2 x hx
      have h_eq_erased :
          eulerProd (Set.indicator (Q_K : Set (FinPlace K))ᶜ fun w : FinPlace K ↦ χ' w.q) x *
              eulerProd (Set.indicator (S_bad : Set (FinPlace k))ᶜ
                fun v : FinPlace k ↦ (χ₄' * χ') v.q) x =
            eulerProd (Set.indicator (S_bad : Set (FinPlace k))ᶜ fun v : FinPlace k ↦ χ' v.q) x *
              eulerProd (Set.indicator (Q_F : Set (FinPlace F))ᶜ
                fun w : FinPlace F ↦ (χ₄' * χ') w.q) x := by
        have h_ind_le {M : Type} [Field M] [NumberField M] (ψ : DirichletCharacter ℂ q')
            (Q : Finset (FinPlace M)) (w : FinPlace M) :
            ‖Set.indicator (Q : Set (FinPlace M))ᶜ (fun u : FinPlace M ↦ ψ u.q) w‖ ≤ 1 := by
          by_cases hw : w ∈ (Q : Set (FinPlace M))ᶜ
          · simpa [hw] using ψ.norm_le_one _
          · simp [hw]
        rw [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (h_ind_le χ' Q_K) hx,
          eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (h_ind_le (χ₄' * χ') S_bad) hx,
          eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (h_ind_le χ' S_bad) hx,
          eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (h_ind_le (χ₄' * χ') Q_F) hx,
          ← Complex.exp_add, ← Complex.exp_add, ← neg_add, ← neg_add]
        congr 2
        rw [h_erased_log_fiber (M := K) χ' hx, h_erased_log_fiber (M := F) (χ₄' * χ') hx]
        have h_sum_K : Summable fun v : FinPlace k ↦ if v ∈ S_bad then (0 : ℂ) else
            ∑' w : {w : FinPlace K // w.below k = v},
              Complex.log (1 + -(χ' w.1.q * (w.1.q : ℂ) ^ (-(x : ℂ)))) := by
          have h1 := ((summable_log_one_add_neg_mul_cpow_of_norm_le_one (h_ind_le χ' Q_K)
            hx).hasSum.tsum_fiberwise (FinPlace.below k)).summable
          refine h1.congr fun v ↦ ?_
          have h_mem_Q (w : FinPlace K) : w ∈ Q_K ↔ w.below k ∈ S_bad := by
            simp [Q_K, finPlacesOverFinset]
          by_cases hv : v ∈ S_bad
          · rw [ite_eq_left hv]
            rw [tsum_congr (g := fun _ ↦ (0 : ℂ)) fun w ↦ by
              have hwQ : w.1 ∈ Q_K := (h_mem_Q w.1).2 (w.2.symm ▸ hv)
              simp [hwQ], tsum_zero]
          · rw [ite_eq_right hv]
            refine tsum_congr fun w ↦ ?_
            have hwQ : w.1 ∉ Q_K := fun h ↦ hv (w.2 ▸ (h_mem_Q w.1).1 h)
            simp [hwQ]
        have h_sum_F : Summable fun v : FinPlace k ↦ if v ∈ S_bad then (0 : ℂ) else
            ∑' w : {w : FinPlace F // w.below k = v},
              Complex.log (1 + -((χ₄' * χ') w.1.q * (w.1.q : ℂ) ^ (-(x : ℂ)))) := by
          have h1 := ((summable_log_one_add_neg_mul_cpow_of_norm_le_one
            (h_ind_le (χ₄' * χ') Q_F) hx).hasSum.tsum_fiberwise (FinPlace.below k)).summable
          refine h1.congr fun v ↦ ?_
          have h_mem_Q (w : FinPlace F) : w ∈ Q_F ↔ w.below k ∈ S_bad := by
            simp [Q_F, finPlacesOverFinset]
          by_cases hv : v ∈ S_bad
          · rw [ite_eq_left hv]
            rw [tsum_congr (g := fun _ ↦ (0 : ℂ)) fun w ↦ by
              have hwQ : w.1 ∈ Q_F := (h_mem_Q w.1).2 (w.2.symm ▸ hv)
              simp [hwQ], tsum_zero]
          · rw [ite_eq_right hv]
            refine tsum_congr fun w ↦ ?_
            have hwQ : w.1 ∉ Q_F := fun h ↦ hv (w.2 ▸ (h_mem_Q w.1).1 h)
            simp [hwQ]
        rw [← h_sum_K.tsum_add
              (summable_log_one_add_neg_mul_cpow_of_norm_le_one (h_ind_le (χ₄' * χ') S_bad) hx),
          ← (summable_log_one_add_neg_mul_cpow_of_norm_le_one (h_ind_le χ' S_bad) hx).tsum_add
              h_sum_F]
        refine tsum_congr fun v ↦ ?_
        by_cases hv : v ∈ S_bad
        · simp [hv]
        · rw [ite_eq_right hv, ite_eq_right hv, Set.indicator_of_mem (by simpa using hv),
            Set.indicator_of_mem (by simpa using hv)]
          have h_negδ : (-δ : 𝓞 k) ∉ v.asIdeal := fun h ↦
            (h_not_bad v hv).2 (by simpa using v.asIdeal.neg_mem h)
          rw [quadratic_fiber_log_euler_eq h_deg_K (c := -δ) (θ := α)
              (by simpa [map_neg] using hα_sq) hα_not_mem χ' hx (h_not_bad v hv).1 h_negδ,
            quadratic_fiber_log_euler_eq h_deg_F (c := δ) (θ := θ_F) hθF_sq_F hθF_not_mem
              (χ₄' * χ') hx (h_not_bad v hv).1 (h_not_bad v hv).2]
          have : v.asIdeal.IsMaximal := v.isMaximal
          have h_qc_prod :
              (quadraticChar (𝓞 k ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal δ) : ℂ) *
                  ((χ₄' * χ') v.q) =
                (quadraticChar (𝓞 k ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal (-δ)) : ℂ) *
                  χ' v.q := by
            rw [h_chi4_mul hv, ← mul_assoc, ← Int.cast_mul,
              ← map_mul (quadraticChar (𝓞 k ⧸ v.asIdeal)), mul_comm _ (-1),
              neg_one_mul, ← map_neg (Ideal.Quotient.mk v.asIdeal)]
          rw [h_qc_prod]
          ring
      calc e_k1 x * e_F x * P_K x * P_k2 x *
              (e_K x * eulerProd (fun w : FinPlace K ↦ χ' w.q) x *
                (e_k2 x * eulerProd (fun v : FinPlace k ↦ (χ₄' * χ') v.q) x))
          = e_k1 x * e_F x * e_K x * e_k2 x *
              ((eulerProd (fun w : FinPlace K ↦ χ' w.q) x * P_K x) *
                (eulerProd (fun v : FinPlace k ↦ (χ₄' * χ') v.q) x * P_k2 x)) := by ring
        _ = e_k1 x * e_F x * e_K x * e_k2 x *
              (eulerProd (Set.indicator (Q_K : Set (FinPlace K))ᶜ fun w : FinPlace K ↦ χ' w.q) x *
                eulerProd (Set.indicator (S_bad : Set (FinPlace k))ᶜ
                  fun v : FinPlace k ↦ (χ₄' * χ') v.q) x) := by rw [← h_erK, ← h_erk2]
        _ = e_k1 x * e_F x * e_K x * e_k2 x *
              (eulerProd (Set.indicator (S_bad : Set (FinPlace k))ᶜ fun v : FinPlace k ↦ χ' v.q) x *
                eulerProd (Set.indicator (Q_F : Set (FinPlace F))ᶜ
                  fun w : FinPlace F ↦ (χ₄' * χ') w.q) x) := by rw [h_eq_erased]
        _ = e_k1 x * e_F x * e_K x * e_k2 x *
              ((eulerProd (fun v : FinPlace k ↦ χ' v.q) x * P_k1 x) *
                (eulerProd (fun w : FinPlace F ↦ (χ₄' * χ') w.q) x * P_F x)) := by
            rw [h_erk1, h_erF]
        _ = e_K x * e_k2 x * P_k1 x * P_F x *
              (e_k1 x * eulerProd (fun v : FinPlace k ↦ χ' v.q) x *
                (e_F x * eulerProd (fun w : FinPlace F ↦ (χ₄' * χ') w.q) x)) := by ring
    have he_diff (P : Prop) : Differentiable ℂ (fun s : ℂ ↦ if P then s - 1 else 1) := by
      split_ifs <;> fun_prop
    have he_ne (P : Prop) : (if P then ρ - 1 else (1 : ℂ)) ≠ 0 := by
      split_ifs
      · exact sub_ne_zero.2 hρ_ne
      · exact one_ne_zero
    have h_all := h_analytic_ext
      (((((he_diff _).mul (he_diff _)).mul (h_finProd_diff_ne χ' Q_K).1).mul
        (h_finProd_diff_ne (χ₄' * χ') S_bad).1).mul
        ((differentiable_entireRayHeckeL K (normRayClassChar K χ')).mul
          (differentiable_entireRayHeckeL k (normRayClassChar k (χ₄' * χ')))))
      (((((he_diff _).mul (he_diff _)).mul (h_finProd_diff_ne χ' S_bad).1).mul
        (h_finProd_diff_ne (χ₄' * χ') Q_F).1).mul
        ((differentiable_entireRayHeckeL k (normRayClassChar k χ')).mul
          (differentiable_entireRayHeckeL F (normRayClassChar F (χ₄' * χ')))))
      h_real_id ρ
    have h_rhs_ne : e_K ρ * e_k2 ρ * P_k1 ρ * P_F ρ *
        (entireRayHeckeL k (normRayClassChar k χ') ρ *
          entireRayHeckeL F (normRayClassChar F (χ₄' * χ')) ρ) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (he_ne _) (he_ne _))
          (h_finProd_diff_ne χ' S_bad).2) (h_finProd_diff_ne (χ₄' * χ') Q_F).2)
        (mul_ne_zero (h_tr k χ') (h_tr F (χ₄' * χ')))
    simp only [Pi.mul_apply] at h_all
    rw [← h_all] at h_rhs_ne
    exact left_ne_zero_of_mul (right_ne_zero_of_mul h_rhs_ne)

/-- **Scope reduction (`scope-reduction.md`, central complex conjugation endpoint):** any number
field `K` whose complex conjugation restricts to a self-map of `K` (equivalently, complex
conjugation is central in its Galois closure) is either totally real or CM; hence non-vanishing of
`entireRayHeckeL F (normRayClassChar F ψ)` on `Re ρ > 1 / 2` for all totally real fields `F`
implies non-vanishing of `entireRayHeckeL K (normRayClassChar K χ)` at `ρ` for every such `K` and
every `χ : DirichletCharacter ℂ q`. -/
theorem _root_.ERH.main_of_centralConj_of_totallyReal
    (K : Type) [Field K] [NumberField K]
    (h_conj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (h_tr : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (ψ : DirichletCharacter ℂ (4 * q)), entireRayHeckeL F (normRayClassChar F ψ) ρ ≠ 0) :
    entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0 := by
  by_cases hreal : ∀ (x : K) (φ : K →+* ℂ), star (φ x) = φ x
  · have : IsTotallyReal K := ⟨fun w ↦
      NumberField.InfinitePlace.isReal_iff.2
        (NumberField.ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x ↦ hreal x w.embedding))⟩
    have h4 : q ∣ 4 * q := dvd_mul_left q 4
    have : NeZero (4 * q) := ⟨mul_ne_zero (by norm_num) (NeZero.ne q)⟩
    have h_lifted := h_tr K (χ.changeLevel h4)
    obtain ⟨-, h_ch⟩ := ERH.entireNormHeckeL_changeLevel_eq_mul_prod K h4 χ
    rw [h_ch ρ] at h_lifted
    exact left_ne_zero_of_mul h_lifted
  · push Not at hreal
    obtain ⟨x, φ₀, hx_ne⟩ := hreal
    obtain ⟨y, hy⟩ := h_conj x
    have hxy_ne : x - y ≠ 0 := fun h0 ↦ hx_ne (by
      have hxy : y = x := (sub_eq_zero.1 h0).symm
      simpa [hxy] using (hy φ₀).symm)
    have : IsTotallyComplex K := ⟨fun w ↦
      NumberField.InfinitePlace.not_isReal_iff_isComplex.1 fun hrealw ↦ by
        have hrealφ := NumberField.InfinitePlace.isReal_iff.1 hrealw
        have hfix : star (w.embedding (x - y)) = w.embedding (x - y) :=
          congrArg (fun f : K →+* ℂ ↦ f (x - y)) (NumberField.ComplexEmbedding.isReal_iff.1 hrealφ)
        have hneg : star (w.embedding (x - y)) = -(w.embedding (x - y)) := by
          rw [map_sub, star_sub, hy w.embedding, star_star]; ring
        have h0 : (2 : ℂ) * w.embedding (x - y) = 0 := by linear_combination -(hfix - hneg)
        exact (mul_ne_zero two_ne_zero ((map_ne_zero_iff w.embedding w.embedding.injective).2 hxy_ne)) h0⟩
    have : IsCMField K := isCMField_of_forall_exists_conj K h_conj
    exact ERH.main_cm_of_totallyReal K q χ hρ h_tr

/-- **Closing theorem for all fields with central complex conjugation (`ERH.main_of_centralConj`):**
assuming the five listed inputs of `ERH.main` on all totally real number fields, every
norm-composed Hecke `L`-function `entireRayHeckeL K (normRayClassChar K χ)` (in particular, the
Dedekind zeta function `entireRayHeckeL K (normRayClassChar K 1)`) of ANY totally real or CM
number field `K` (equivalently, any number field whose complex conjugation restricts to a self-map)
is nonzero on `Re ρ > 1 / 2` on the per-place source profile family `S`. Note that every one of the
five inputs is proved for `ℚ` only (at `ratSourceProfile`), so this is conditional beyond `ℚ`. -/
theorem _root_.ERH.main_of_centralConj
    (S : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), P.SourceProfile)
    (h_div : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), P.HasStandardDataDivisibility (S F P))
    (h_vac : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), P.HasIntegralVacuum)
    (h_conj_vac : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
        ERH.HasOneSidedConjugateDatum P s ((S F P).val s))
    (h2 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.Target2_oddClasses F)
    (h_lw : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.LowerWitness (S F))
    (K : Type) [Field K] [NumberField K]
    (h_conj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0 := by
  have : NeZero (4 * q) := ⟨mul_ne_zero (by norm_num) (NeZero.ne q)⟩
  exact ERH.main_of_centralConj_of_totallyReal K h_conj q χ hρ
    fun F _ _ _ ψ ↦ ERH.main F (S F) (h_div F) (h_vac F) (h_conj_vac F) (h2 F) (h_lw F) (4 * q) ψ hρ

end ScopeReduction

end New
