import New.Derivatives.Divisibility.AuxPrimeObjects
import New.Derivatives.Vacuum.Divisibility

/-! # Marked Cartier radii at the distinguished norm prime

The signed Frobenius orbit gives a finite word even when ramified and unramified
rows occur at the same reading. Clearing the weights by two gives a single
integral root denominator for every mark.
-/

noncomputable section

open New NumberField Finset
open scoped Classical

namespace ERH

/-- Sum one period of the digits beginning in position one, then sum the geometric tail. -/
private theorem periodic_digit_sum {p L : ℕ} [hp : Fact p.Prime] (hL : 0 < L)
    (digit : ℕ → ℕ) (hper : ∀ j, digit (j + L) = digit j) (hle : ∀ j, digit j ≤ 2) :
    (∑' j : ℕ, (digit (j + 1) : ℝ) * (p : ℝ)⁻¹ ^ (j + 1)) =
      (↑(∑ j ∈ range L, p ^ (L - 1 - j) * digit (j + 1)) : ℝ) / (p ^ L - 1 : ℝ) := by
  let f (j : ℕ) : ℝ := digit (j + 1) * (p : ℝ)⁻¹ ^ (j + 1)
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpL : (1 : ℝ) < (p : ℝ) ^ L := one_lt_pow₀ hp1 hL.ne'
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hp1)
  have hs : Summable f := ((hg.mul_left 2).comp_injective Nat.succ_injective).of_nonneg_of_le
    (fun j ↦ by dsimp [f]; positivity)
    (fun j ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hle (j + 1)) (by positivity))
  have htail : (∑' j, f (j + L)) = (p : ℝ)⁻¹ ^ L * ∑' j, f j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [f]
    rw [show j + L + 1 = (j + 1) + L by omega, hper, pow_add]
    ring
  have hfin : (p : ℝ) ^ L * ∑ j ∈ range L, f j =
      (↑(∑ j ∈ range L, p ^ (L - 1 - j) * digit (j + 1)) : ℝ) := by
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjL := mem_range.1 hj
    dsimp [f]
    rw [show (p : ℝ) ^ L = (p : ℝ) ^ (L - 1 - j) * (p : ℝ) ^ (j + 1) by
      rw [← pow_add]; congr 1; omega, inv_pow]
    field_simp
  have ht := hs.sum_add_tsum_nat_add L
  rw [htail, inv_pow] at ht
  change (∑' j, f j) = _
  apply (eq_div_iff (sub_pos.2 hpL).ne').2
  have heq := congrArg (fun x : ℝ ↦ (p : ℝ) ^ L * x) ht
  rw [mul_add, hfin, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at heq
  linarith

namespace AuxPrimeMarked

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-- The order of the actual Frobenius element used by the endpoint. -/
def period : ℕ := orderOf (frobAtGal (p := P.d) (galoisClosureC (P.E s)))

/-- Twice the marked contribution at a positive exponent. Over the ramified prime
this digit is one. At an unramified row it is zero on exits and two on returns. -/
def digit (τ : P.Φ s) (e : ℕ) : ℕ :=
  if P.IsConjugatePartner s P.d e τ then
    if ‖ιₚ (Φ τ (P.rE s))‖ < 1 then 1 else 0
  else 2

lemma digit_add_period (τ : P.Φ s) (e : ℕ) :
    digit P s τ (e + period P s) = digit P s τ e := by
  simp only [digit, Parameters.IsConjugatePartner, period, pow_add, pow_orderOf_eq_one, mul_one]

private lemma digit_eq (τ : P.Φ s) (e : ℕ) :
    (digit P s τ e : ℝ) / 2 = 1 - P.frobPatternWeight s P.d τ e := by
  classical
  unfold digit Parameters.frobPatternWeight
  split_ifs <;> norm_num

/-- The same positive power denominator works for every mark in this reading. -/
def denom : ℕ := 2 * (P.d ^ period P s - 1)

/-- Numerator of the marked Cartier radius in the common denominator. -/
def numer (τ : P.Φ s) : ℕ :=
  ∑ j ∈ range (period P s), P.d ^ (period P s - 1 - j) * digit P s τ (j + 1)

lemma denom_pos : 0 < denom P s := by
  have hL : 0 < period P s := orderOf_pos _
  exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (one_lt_pow₀ P.d_prime.one_lt hL.ne'))

/-- The weighted exit rate required by the mixed Schur count is the complement of
the finite-word marked Cartier radius. The identity holds simultaneously for the
ramified half-weight rows and the unramified rows at the same prime. -/
theorem rate (τ : P.Φ s) :
    1 / ((P.d : ℝ) - 1) - (numer P s τ : ℝ) / denom P s =
      ∑' e : ℕ, if 0 < e then P.frobPatternWeight s P.d τ e * (P.d : ℝ)⁻¹ ^ e else 0 := by
  have hL : 0 < period P s := orderOf_pos _
  have hp1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have hdigit := periodic_digit_sum (p := P.d) hL (digit P s τ) (digit_add_period P s τ)
    (fun j ↦ by unfold digit; split_ifs <;> decide)
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ (P.d : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hp1)
  let t (j : ℕ) := (P.d : ℝ)⁻¹ ^ (j + 1)
  let w (j : ℕ) := P.frobPatternWeight s P.d τ (j + 1)
  have ht : Summable t := hg.comp_injective Nat.succ_injective
  have hw : Summable (fun j ↦ w j * t j) := ht.of_nonneg_of_le
    (fun j ↦ mul_nonneg (P.frobPatternWeight_nonneg ..) (by dsimp [t]; positivity))
    (fun j ↦ mul_le_of_le_one_left (by dsimp [t]; positivity) (P.frobPatternWeight_le_one ..))
  have hsum : (∑' j, t j) = 1 / ((P.d : ℝ) - 1) := by
    simp only [t, pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
    field_simp
  have hdiff : (∑' j, (digit P s τ (j + 1) : ℝ) * t j) =
      2 * ((∑' j, t j) - ∑' j, w j * t j) := by
    rw [← ht.tsum_sub hw, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp [w]
    have he := congrArg (fun z : ℝ ↦ (2 * z) * t j) (digit_eq P s τ (j + 1))
    linarith only [he]
  rw [hsum, hdigit] at hdiff
  rw [← Nat.succ_injective.tsum_eq (fun e he ↦ by cases e <;> simp_all)]
  simp only [Nat.succ_pos, ↓reduceIte]
  change _ = ∑' j, w j * t j
  have hpL : 1 < P.d ^ period P s := one_lt_pow₀ P.d_prime.one_lt hL.ne'
  simp only [denom, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hpL.le, Nat.cast_one, Nat.cast_pow]
  rw [div_mul_eq_div_div_swap]
  change 1 / ((P.d : ℝ) - 1) - (_ / ((P.d : ℝ) ^ period P s - 1)) / 2 = _
  dsimp [numer]
  linarith

/-- A simultaneous algebraic choice of marked scales with the specified valuations. -/
theorem exists_scales :
    ∃ t : P.Φ s → valRingCp P.d, ∀ τ,
      (t τ : ℂ_[P.d]) ^ denom P s = (P.d : ℂ_[P.d]) ^ numer P s τ ∧
      ‖(t τ : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-((numer P s τ : ℝ) / denom P s)) := by
  have hD := denom_pos P s
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (P.d : ℂ_[P.d]) hD
  have hn : ‖z‖ ^ denom P s = (P.d : ℝ)⁻¹ := by rw [← norm_pow, hz, norm_p_eq_inv]
  have hle : ‖z‖ ≤ 1 := by
    by_contra! h
    exact (not_lt_of_ge (hn.trans_le (inv_le_one_of_one_le₀ (mod_cast P.d_prime.one_le))))
      (one_lt_pow₀ h hD.ne')
  refine ⟨fun τ ↦ ⟨z ^ numer P s τ, by
    change ‖z ^ numer P s τ‖ ≤ 1
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hle⟩,
    fun τ ↦ ⟨?_, ?_⟩⟩
  · change (z ^ numer P s τ) ^ denom P s = _
    rw [← pow_mul, mul_comm, pow_mul, hz]
  · change ‖z ^ numer P s τ‖ = _
    have hroot : ‖z‖ = ((P.d : ℝ)⁻¹) ^ (denom P s : ℝ)⁻¹ := by
      rw [← hn, Real.pow_rpow_inv_natCast (norm_nonneg z) hD.ne']
    rw [norm_pow, hroot, ← Real.rpow_mul_natCast (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    congr 2
    ring

/-- Local deduction weight on exits of the given mark. -/
def exitVal (τ : P.Φ s) : ℝ := if ‖ιₚ (Φ τ (P.rE s))‖ < 1 then 1/2 else 1

lemma frobPatternWeight_eq (τ : P.Φ s) (e : ℕ) :
    P.frobPatternWeight s P.d τ e =
      if e ∈ P.frobExitSet s P.d τ then exitVal P s τ else 0 := rfl

/-- The rate in the source-labelled count, with exactly the endpoint's exit set. -/
theorem rate_exitSet (τ : P.Φ s) :
    1 / ((P.d : ℝ) - 1) - (numer P s τ : ℝ) / denom P s =
      exitVal P s τ * ∑' e : ℕ, if e ∈ P.frobExitSet s P.d τ ∧ 0 < e
        then (P.d : ℝ)⁻¹ ^ e else 0 := by
  rw [rate, ← tsum_mul_left]
  refine tsum_congr fun e ↦ ?_
  by_cases hm : e ∈ P.frobExitSet s P.d τ <;> by_cases he : 0 < e <;>
    simp only [frobPatternWeight_eq, hm, he, and_true, and_false, ite_true, ite_false,
      zero_mul, mul_zero]

/-- The two auxiliary-prime local moduli give the actual mark valuations. Multiplying
the global exponential scale by the matching class factor gives the exact convergence radius. -/
theorem localMod_spec (τ : P.Φ s) :
    let r := decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)
    auxPrimeLocalMod P.d r ∣ (P.d : valRingCp P.d) ∧
    ‖(auxPrimeLocalMod P.d r : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-exitVal P s τ) ∧
    ‖((auxPrimeClassScale P.d r : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
        (auxPrimeLocalMod P.d r : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-(1 / ((P.d : ℝ) - 1))) := by
  intro r
  refine ⟨auxPrimeLocalMod_dvd P.d r, ?_, norm_auxPrimeClassScale_mul_kappa_mul_localMod P.d r⟩
  by_cases h : ‖ιₚ (Φ τ (P.rE s))‖ < 1
  · simpa [r, h, auxPrimeLocalMod, exitVal] using norm_auxPrimePiRam P.d
  · simp [r, h, auxPrimeLocalMod, exitVal, norm_p_eq_inv, Real.rpow_neg_one]

/-- A single physical line with the ramification-class factors in its coefficients
gives a mixed-modulus normal form for every translated matrix generator. The integral
chart factor may vary with the generator. The radii keep their norms under the unit
changes of coordinates in the translated common frame. -/
theorem translated_forms {n n' : Type} [Fintype n] [Fintype n']
    {u : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d]}
    {t : P.Φ s → ℂ_[P.d]} (ht : ∀ τ, ‖t τ‖ = (P.d : ℝ) ^ (-((numer P s τ : ℝ) / denom P s)))
    {l : P.Φ s → ℕ → ℕ → valRingCp P.d}
    (hu : HasPatternForm (CouplingPattern.ofSourceExits (P.frobExitSet s P.d) (P.partner s P.d))
      t (auxPrimeCommonKappa P.d) (fun τ e j ↦
        auxPrimeClassScale P.d (decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)) * l τ e j) u)
    {ℱ : Set (MvPowerSeries (P.Φ s × n' × n) ℂ_[P.d])}
    (C : TranslatedCommonFrame P.d u t ℱ) :
    (∀ τ, ‖C.s_scale τ * t τ‖ = (P.d : ℝ) ^ (-((numer P s τ : ℝ) / denom P s))) ∧
      ∀ F ∈ ℱ, ∃ c : P.Φ s → ℕ → ℕ → valRingCp P.d,
        HasPatternForm (CouplingPattern.ofSourceExits (P.frobExitSet s P.d) (P.partner s P.d))
          (fun τ ↦ C.s_scale τ * t τ) (auxPrimeCommonKappa P.d) c F ∧
        ∀ τ e j, let r := decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)
          ‖auxPrimeCommonKappa P.d * (c τ e j : ℂ_[P.d]) * (auxPrimeLocalMod P.d r : ℂ_[P.d])‖
            ≤ (P.d : ℝ) ^ (-(1 / ((P.d : ℝ) - 1))) := by
  refine ⟨fun τ ↦ by rw [norm_mul, C.hs_unit, one_mul, ht], ?_⟩
  intro F hF
  obtain ⟨N, H, hH, hrep⟩ := C.h_rep F hF
  obtain ⟨W, hW⟩ := hu.of_prod_pow_mul (norm_auxPrimeCommonKappa_mul_p P.d).le N hH
  rw [← hrep] at hW
  refine ⟨fun τ e j ↦ N * (auxPrimeClassScale P.d (decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)) *
    l τ e j), ⟨W, ?_⟩, ?_⟩
  · rw [← hW]
    ext d
    simp only [MvPowerSeries.coeff_rescale, Finsupp.prod, mul_pow, prod_mul_distrib,
      mul_assoc, mul_left_comm]
  · intro τ e j r
    have hcoef : ‖((N : valRingCp P.d) * l τ e j : valRingCp P.d).val‖ ≤ 1 :=
      ((N : valRingCp P.d) * l τ e j).property
    calc
      _ = ‖((auxPrimeClassScale P.d r : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
              (auxPrimeLocalMod P.d r : ℂ_[P.d])‖ * ‖((N : valRingCp P.d) * l τ e j).val‖ := by
          rw [← norm_mul]
          congr 1
          simp only [Subring.coe_mul]
          ring
      _ ≤ _ := (mul_le_of_le_one_right (norm_nonneg _) hcoef).trans_eq
        (norm_auxPrimeClassScale_mul_kappa_mul_localMod P.d r)

end AuxPrimeMarked
end ERH
