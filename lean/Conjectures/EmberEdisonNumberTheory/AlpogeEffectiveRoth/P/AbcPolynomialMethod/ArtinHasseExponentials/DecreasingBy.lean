module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Isomorphic

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.PowCompXCompTheory
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def normLeN (m : ℕ) : ℚ_[p] := (rangeInProof_22 p (fun _ => (1 : ℚ_[p])) m).coeff m

variable (p) in
def decreasingByInProof : ℕ → ℚ_[p]
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), decreasingByInProof i * normLeN p (n + 1 - i)) / (n + 1)
decreasing_by exact i.2

theorem decreasingByEqOne_2 : decreasingByInProof p 0 = 1 := by rw [decreasingByInProof]

theorem valueEqZero_799 : normLeN p 0 = 0 := rangeEqZero hp.out.ne_zero _ _

theorem oneIdentity_154 : normLeN p 1 = 1 := by simp [normLeN, rangeInProof_22]

theorem decreasingByEqOne : decreasingByInProof p 1 = 1 := by
  rw [decreasingByInProof]
  simp [decreasingByEqOne_2, oneIdentity_154]

theorem coeffIdentity_162 {m J : ℕ} (h : m < p ^ J) : (rangeInProof_22 p (fun _ => (1 : ℚ_[p])) J).coeff m = normLeN p m := by
  have := X_pow_dvd_iff.1 (powDvdRange (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)) m (Nat.lt_succ_self m)
  rwa [coeff_sub, sub_eq_zero] at this

theorem decreasingByEqRange (m : ℕ) : m * decreasingByInProof p m = ∑ i ∈ Finset.range (m + 1), decreasingByInProof p i * normLeN p (m - i) := by
  rw [Finset.sum_range_succ, Nat.sub_self, valueEqZero_799, mul_zero, add_zero]
  cases m with
  | zero => simp
  | succ n =>
    rw [decreasingByInProof, Finset.sum_range (fun i => decreasingByInProof p i * normLeN p (n + 1 - i))]
    push_cast
    exact mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)

theorem decreasingByGt {N J : ℕ} (h : N ≤ p ^ J) : DerivativeCondition N (aevalEqRange (decreasingByInProof p) N) (rangeInProof_22 p (fun _ => 1) J) := by
  refine derivativeCondition fun m hm => ?_
  rw [decreasingByEqRange, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => decreasingByInProof p i * (rangeInProof_22 p (fun _ => (1 : ℚ_[p])) J).coeff j)]
  exact Finset.sum_congr rfl fun i _ => by rw [coeffIdentity_162 (by omega)]

theorem factorialGt_6 (N : ℕ) :
    DerivativeCondition N (aevalEqRange (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine derivativeCondition fun m _ => ?_
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single (m, 1)]
    · have h1 : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have h2 : (m : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [Nat.factorial_succ, coeff_natCast_mul, coeff_X_one]
      push_cast
      field_simp
      ring
    · rintro ⟨i, j⟩ hij hNeInProof
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
      have h2 : 1 ≠ j := by
        rintro rfl
        exact hNeInProof (by simp at h1 ⊢; omega)
      simp [coeff_natCast_mul, coeff_X, h2]
    · simp

theorem factorialIdentity_9 (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  refine ⟨⟨_, ?_⟩, rfl⟩
  have h1 : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have h2 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h3 := padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
  rw [PadicInt.mem_subring_iff, Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul (pow_ne_zero n h2) (inv_ne_zero h1),
    Padic.valuation_pow, Padic.valuation_inv, Padic.valuation_p, Padic.valuation_natCast]
  simp only [Nat.succ_eq_add_one] at h3
  omega

theorem factorialEqAlgebraMap (N : ℕ) : ∃ E : ℤ_[p][X],
    aevalEqRange (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) = 1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  induction N with
  | zero => exact ⟨0, by simp [aevalEqRange]⟩
  | succ N ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨e, he⟩ := factorialIdentity_9 (p := p) N
    refine ⟨E + C e * X ^ (N + 1), ?_⟩
    have h1 : (p : ℚ_[p]) ^ (N + 1) / (N + 1).factorial = p * e := by rw [he]; ring
    rw [addEqPow_9, hE, h1]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, map_natCast,
      PadicInt.algebraMap_apply]
    ring

theorem powDvdDecreasingBy (N : ℕ) : X ^ (N + 1) ∣ aevalEqRange (decreasingByInProof p) (N + 1) ^ p -
    expand ℚ_[p] p (aevalEqRange (decreasingByInProof p) (N + 1)) * aevalEqRange (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have hN : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have hN' : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have h1 := (decreasingByGt hN').pow p
  have h2 := ((decreasingByGt hN).comp 1 hp.out.ne_zero).mul (factorialGt_6 (p := p) (N + 1))
  have e : (p : ℚ_[p][X]) * (rangeInProof_22 p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) + (p : ℚ_[p][X]) * X =
      (p : ℚ_[p][X]) * rangeInProof_22 p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [rangeInProof_22, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp, ← pow_mul, ← pow_succ',
      pow_zero, pow_one, mul_add]
  rw [e, map_one, one_mul, ← expand_eq_comp_X_pow] at h2
  refine h1.isomorphicImpl h2 ?_ ?_
  · rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
    simp [coeff_expand hp.out.pos, coeffIdentity_52, decreasingByEqOne_2]
  · rw [coeff_natCast_mul, rangeEqZero hp.out.ne_zero, mul_zero]

theorem powEqExpand_2 (B : ℤ_[p][X]) : ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  have h : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self, coeff_zero]
  obtain ⟨D, hD⟩ := h
  exact ⟨D, by rw [← map_natCast C, ← hD]; ring⟩

theorem decreasingByIdentity_3 (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = decreasingByInProof p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = decreasingByInProof p (n + 1) := by
  obtain ⟨E, hE⟩ := factorialEqAlgebraMap (p := p) (n + 1)
  obtain ⟨D, hD⟩ := powEqExpand_2 (aevalEqRange b (n + 1))
  set B : ℚ_[p][X] := aevalEqRange (decreasingByInProof p) (n + 1) with hB
  have hmapImpl : (aevalEqRange b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [polynomialMapSumGt]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hD' : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    have := congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast, map_expand,
      hmapImpl] using this
  set a := decreasingByInProof p (n + 1)
  have h1 : X ^ (n + 2) ∣ (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_sub, ← constantCoeff_apply, map_pow, constantCoeff_apply, hB,
        coeffIdentity_52 _ (Nat.succ_pos n), decreasingByEqOne_2, one_pow]
      simp
    refine ⟨(p : ℚ_[p][X]) * B' * C a + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have h2 : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, map_pow, expand_X, ← pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow X (by have := hp.out.two_le; nlinarith)) _
  have h3 := powDvdDecreasingBy (p := p) (n + 1)
  rw [hE, addEqPow_9, map_add, ← hB] at h3
  have h4 : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (aevalEqRange b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert dvd_add (dvd_sub h3 h1)
      (h2.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap ℤ_[p] ℚ_[p]))) using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, hmapImpl, hD']
    ring
  have h5 := X_pow_dvd_iff.1 h4 (n + 1) (Nat.lt_succ_self _)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one, mul_eq_zero] at h5
  refine ⟨_, (sub_eq_zero.1 (h5.resolve_left ?_)).symm⟩
  exact_mod_cast hp.out.ne_zero

theorem decreasingByIdentity_2 (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = decreasingByInProof p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨1, by simp [decreasingByEqOne_2]⟩
    | succ n =>
      choose! b hb using ih
      exact decreasingByIdentity_3 n b hb

variable (p) in
theorem powIdentity_137 : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, DerivativeCondition (p ^ J) (aevalEqRange b (p ^ J)) (rangeInProof_22 p (fun _ => 1) J) := by
  choose b hb using decreasingByIdentity_2 (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans decreasingByEqOne_2), Subtype.ext ((hb 1).trans decreasingByEqOne), fun J => ?_⟩
  refine DerivativeCondition.keyMvPolynomial (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [polynomialMapSumGt, rangeIdentity_39, map_one, PadicInt.algebraMap_apply, hb] using decreasingByGt (le_refl (p ^ J))

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.PowCompXCompTheory
