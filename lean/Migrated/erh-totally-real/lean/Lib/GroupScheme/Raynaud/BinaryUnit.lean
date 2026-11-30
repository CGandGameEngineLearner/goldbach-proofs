import Lib.GroupScheme.Raynaud.CharacterComponents
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# The constant `w_{χ', χ''}` of Raynaud's formula (9) is a unit when no digit carries

Source: M. Raynaud, *Schémas en groupes de type `(p, …, p)`*, Bull. Soc. Math. France 102 (1974),
§ 1.2 (formula (9), p. 248) and § 1.3 (Proposition 1.3.1 and its proof, pp. 252–253).

Let `F` be a finite field with `q = p ^ r` elements, `D` a domain in which `q - 1` is invertible,
`𝔭` a proper ideal of `D` and `χ₁` a character of `F^*` with values in `D` which is *fundamental*
modulo `𝔭` (Définition 1.1.1 of the source): its reduction modulo `𝔭` is a ring homomorphism
`θ : F →+* D ⧸ 𝔭`.

The source proves that `w_{χ', χ''} ≡ 0` modulo `𝔭` when a digit of `χ'` and a digit of `χ''` add
up to at least `p` (p. 252, proof of Proposition 1.3.1). This file proves the complementary
statement, by the method of the computation of p. 253 of the source applied to two characters:

* `Raynaud.mk_w_pow_pow` : for `1 ≤ N'`, `1 ≤ N''`, `N' + N'' ≤ q - 1`, the constant
  `w (χ₁ ^ N') (χ₁ ^ N'')` is congruent modulo `𝔭` to the binomial coefficient
  `(N' + N'').choose N'`;
* `Raynaud.w_notMem_of_carryFree` : if the digits `a' i`, `a'' i` in base `p` of `N'`, `N''`
  satisfy `a' i + a'' i ≤ p - 1` for all `i` (no carry), then `w (χ₁ ^ N') (χ₁ ^ N'') ∉ 𝔭`;
* `Raynaud.isUnit_algebraMap_w_of_carryFree` : hence its image is a unit in every `D`-algebra
  in which the elements outside `𝔭` become units.

The integer with digits `a` is written `∑ i, a i * p ^ (i : ℕ)` throughout.
-/

open Finset

namespace Raynaud

/-! ### Digits in base `p` -/

section Digits

/-- The integer with digits `a 0, a 1, …, a r` in base `p` is `a 0` plus `p` times the integer
with digits `a 1, …, a r`. -/
theorem digitSum_succ (p : ℕ) {r : ℕ} (a : Fin (r + 1) → ℕ) :
    ∑ i, a i * p ^ (i : ℕ) = a 0 + p * ∑ i : Fin r, a i.succ * p ^ (i : ℕ) := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An integer with `r` digits `a i ≤ p - 1` in base `p` is at most `p ^ r - 1`. -/
theorem digitSum_le {p : ℕ} (hp : 1 ≤ p) :
    ∀ {r : ℕ} (a : Fin r → ℕ), (∀ i, a i ≤ p - 1) → ∑ i, a i * p ^ (i : ℕ) ≤ p ^ r - 1 := by
  intro r
  induction r with
  | zero => intro a _; simp
  | succ r ih =>
    intro a ha
    rw [digitSum_succ]
    have h1 := Nat.mul_le_mul_left p (ih (fun i => a i.succ) fun i => ha i.succ)
    have h2 := ha 0
    have h3 : p * 1 ≤ p * p ^ r := Nat.mul_le_mul_left p (Nat.one_le_pow _ _ hp)
    rw [Nat.mul_sub, mul_one] at h1
    rw [mul_one] at h3
    rw [pow_succ, mul_comm (p ^ r) p]
    omega

/-- If the digits of two integers add up without carry in base `p`, the sum of the two integers
is at most `p ^ r - 1`. -/
theorem digitSum_add_le {p : ℕ} (hp : 1 ≤ p) {r : ℕ} (a' a'' : Fin r → ℕ)
    (h : ∀ i, a' i + a'' i ≤ p - 1) :
    ∑ i, a' i * p ^ (i : ℕ) + ∑ i, a'' i * p ^ (i : ℕ) ≤ p ^ r - 1 := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul]
  exact digitSum_le hp (fun i => a' i + a'' i) h

/-- An integer with a non-zero digit in base `p` is at least `1`. -/
theorem one_le_digitSum {p : ℕ} (hp : 1 ≤ p) {r : ℕ} (a : Fin r → ℕ) (ha : ∃ i, a i ≠ 0) :
    1 ≤ ∑ i, a i * p ^ (i : ℕ) := by
  obtain ⟨i, hi⟩ := ha
  refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
  rw [Finset.sum_eq_zero_iff] at h
  rcases Nat.mul_eq_zero.mp (h i (mem_univ _)) with h' | h'
  · exact hi h'
  · exact (pow_pos hp _).ne' h'

/-- **Lucas' theorem, the case without carry.** If the digits `a' i` and `a'' i` in base `p` of
two integers `N'` and `N''` satisfy `a' i + a'' i ≤ p - 1` for all `i`, then `p` does not divide
the binomial coefficient `(N' + N'').choose N'`. This is the arithmetic input of the proof of
Proposition 1.3.1 of the source (p. 253, "aucune retenue"). -/
theorem not_dvd_choose_of_carryFree (p : ℕ) [Fact p.Prime] :
    ∀ {r : ℕ} (a' a'' : Fin r → ℕ), (∀ i, a' i + a'' i ≤ p - 1) →
      ¬ p ∣ (∑ i, a' i * p ^ (i : ℕ) + ∑ i, a'' i * p ^ (i : ℕ)).choose
        (∑ i, a' i * p ^ (i : ℕ)) := by
  have hpp : p.Prime := Fact.out
  have hp2 := hpp.two_le
  intro r
  induction r with
  | zero =>
    intro a' a'' _
    simpa using hpp.ne_one
  | succ r ih =>
    intro a' a'' h
    have h0 := h 0
    have hlt : a' 0 + a'' 0 < p := by omega
    have hlt' : a' 0 < p := by omega
    have e : ∀ A' A'' : ℕ, a' 0 + p * A' + (a'' 0 + p * A'') =
        a' 0 + a'' 0 + p * (A' + A'') := fun A' A'' => by ring
    rw [digitSum_succ, digitSum_succ, e,
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)).dvd_iff dvd_rfl,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt hlt', Nat.add_mul_div_left _ _ hpp.pos, Nat.add_mul_div_left _ _ hpp.pos,
      Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hlt', zero_add, zero_add, hpp.dvd_mul]
    rintro (h1 | h1)
    · have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (a' 0) (a'' 0))
      rw [mul_assoc] at h2
      have h3 := (Nat.Prime.dvd_factorial (n := a' 0 + a'' 0) hpp).mp (h1.trans (Dvd.intro _ h2))
      omega
    · exact ih (fun i => a' i.succ) (fun i => a'' i.succ) (fun i => h i.succ) h1

end Digits

/-! ### The sum over two variables in the finite field -/

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Orthogonality of powers on the units of a finite field with `q` elements: for `e ≤ q - 1`
and `1 ≤ m < q - 1`, the sum of `(u⁻¹) ^ m * u ^ e` over the non-zero `u` is `-1` if `e = m`
and `0` otherwise. -/
theorem sum_units_inv_pow_mul_pow {e m : ℕ} (he : e ≤ Fintype.card F - 1) (hm : 1 ≤ m)
    (hm' : m < Fintype.card F - 1) :
    ∑ u : Fˣ, ((u⁻¹ : Fˣ) : F) ^ m * (u : F) ^ e = if e = m then -1 else 0 := by
  have key : ∀ u : Fˣ, ((u⁻¹ : Fˣ) : F) ^ m * (u : F) ^ e =
      (u : F) ^ (Fintype.card F - 1 - m + e) := by
    intro u
    have h1 : u ^ (Fintype.card F - 1) = 1 := by
      rw [← Fintype.card_units]
      exact pow_card_eq_one
    have h2 : (u⁻¹) ^ m = u ^ (Fintype.card F - 1 - m) := by
      rw [inv_pow]
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← pow_add, Nat.sub_add_cancel hm'.le, h1]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, h2, ← pow_add,
      Units.val_pow_eq_pow_val]
  simp_rw [key]
  rw [FiniteField.sum_pow_units]
  have hiff : Fintype.card F - 1 ∣ Fintype.card F - 1 - m + e ↔ e = m := by
    constructor
    · intro h
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
      omega
    · rintro rfl
      rw [Nat.sub_add_cancel hm'.le]
  simp only [hiff]

/-- **The sum over two variables** (the computation of p. 253 of the source, for two
characters). For integers `N' ≥ 1`, `N'' ≥ 1` with `N' + N'' ≤ q - 1`, the sum over
`λ, μ ∈ F^*` of `λ^(-N') μ^(-N'') (λ + μ)^(N' + N'')` is the binomial coefficient
`(N' + N'').choose N'`: in the expansion of `(λ + μ)^(N' + N'')` only the monomial
`λ^N' μ^N''` contributes. -/
theorem sum_sum_inv_pow_mul_add_pow {N' N'' : ℕ} (h' : 1 ≤ N') (h'' : 1 ≤ N'')
    (h : N' + N'' ≤ Fintype.card F - 1) :
    ∑ l : Fˣ, ∑ m : Fˣ, ((l⁻¹ : Fˣ) : F) ^ N' * ((m⁻¹ : Fˣ) : F) ^ N'' *
      ((l : F) + m) ^ (N' + N'') = (((N' + N'').choose N' : ℕ) : F) := by
  have key : ∀ l m : Fˣ, ((l⁻¹ : Fˣ) : F) ^ N' * ((m⁻¹ : Fˣ) : F) ^ N'' *
      ((l : F) + m) ^ (N' + N'') = ∑ k ∈ range (N' + N'' + 1),
        (((N' + N'').choose k : ℕ) : F) * ((((l⁻¹ : Fˣ) : F) ^ N' * (l : F) ^ k) *
          (((m⁻¹ : Fˣ) : F) ^ N'' * (m : F) ^ (N' + N'' - k))) := by
    intro l m
    rw [add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  calc ∑ l : Fˣ, ∑ m : Fˣ, ((l⁻¹ : Fˣ) : F) ^ N' * ((m⁻¹ : Fˣ) : F) ^ N'' *
        ((l : F) + m) ^ (N' + N'')
      = ∑ l : Fˣ, ∑ m : Fˣ, ∑ k ∈ range (N' + N'' + 1),
          (((N' + N'').choose k : ℕ) : F) * ((((l⁻¹ : Fˣ) : F) ^ N' * (l : F) ^ k) *
            (((m⁻¹ : Fˣ) : F) ^ N'' * (m : F) ^ (N' + N'' - k))) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => key l m
    _ = ∑ k ∈ range (N' + N'' + 1), ∑ l : Fˣ, ∑ m : Fˣ,
          (((N' + N'').choose k : ℕ) : F) * ((((l⁻¹ : Fˣ) : F) ^ N' * (l : F) ^ k) *
            (((m⁻¹ : Fˣ) : F) ^ N'' * (m : F) ^ (N' + N'' - k))) := by
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ k ∈ range (N' + N'' + 1), (((N' + N'').choose k : ℕ) : F) *
          ((if k = N' then (-1 : F) else 0) * (if N' + N'' - k = N'' then (-1 : F) else 0)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ N' + N'' := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have s1 : ∑ u : Fˣ, ((u⁻¹ : Fˣ) : F) ^ N' * (u : F) ^ k = if k = N' then -1 else 0 :=
          sum_units_inv_pow_mul_pow (by omega) h' (by omega)
        have s2 : ∑ u : Fˣ, ((u⁻¹ : Fˣ) : F) ^ N'' * (u : F) ^ (N' + N'' - k) =
            if N' + N'' - k = N'' then -1 else 0 :=
          sum_units_inv_pow_mul_pow (by omega) h'' (by omega)
        rw [← s1, ← s2, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
    _ = (((N' + N'').choose N' : ℕ) : F) := by
        rw [Finset.sum_eq_single N']
        · rw [ite_eq_left rfl, ite_eq_left (by omega : N' + N'' - N' = N''), neg_one_mul, neg_neg, mul_one]
        · intro k _ hk
          rw [ite_eq_right hk, zero_mul, mul_zero]
        · intro hN
          exact absurd (mem_range.mpr (by omega)) hN

end FiniteField

/-! ### Fundamental characters -/

section Fundamental

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {D : Type*} [CommRing D]

/-- **A fundamental character has no non-trivial small power** (Raynaud, Définition 1.1.1 and
the remark that the fundamental characters generate the characters of `F^*`). If the reduction
of `χ₁` modulo a proper ideal `𝔭` is a ring homomorphism `θ : F →+* D ⧸ 𝔭`, then `χ₁ ^ N ≠ 1`
for `1 ≤ N ≤ q - 2`: the homomorphism `θ` is injective and `F^*` is cyclic of order `q - 1`. -/
theorem pow_ne_one_of_fundamental (𝔭 : Ideal D) (h𝔭 : 𝔭 ≠ ⊤) (χ₁ : MulChar F D)
    (θ : F →+* D ⧸ 𝔭) (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) {N : ℕ} (hN : 1 ≤ N)
    (hN' : N < Fintype.card F - 1) : χ₁ ^ N ≠ 1 := by
  have : Nontrivial (D ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭
  intro h
  have hu : ∀ u : Fˣ, u ^ N = 1 := by
    intro u
    have h1 : χ₁ (u : F) ^ N = 1 := by
      rw [← MulChar.pow_apply' _ (by omega), h, MulChar.one_apply_coe]
    have h2 : θ ((u : F) ^ N) = θ 1 := by
      rw [map_pow, ← hθ u, ← map_pow, h1, map_one, map_one]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, θ.injective h2, Units.val_one])
  have hd : Fintype.card F - 1 ∣ N := by
    rw [← Fintype.card_units, ← Nat.card_eq_fintype_card, ← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one hu
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- **A fundamental character has order `q - 1`** (Raynaud, § 1.1, p. 243). -/
theorem orderOf_fundamental (𝔭 : Ideal D) (h𝔭 : 𝔭 ≠ ⊤) (χ₁ : MulChar F D)
    (θ : F →+* D ⧸ 𝔭) (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) :
    orderOf χ₁ = Fintype.card F - 1 := by
  have h1 := Fintype.one_lt_card (α := F)
  refine (orderOf_eq_iff (by omega)).mpr ⟨?_, fun m hm hm0 =>
    pow_ne_one_of_fundamental 𝔭 h𝔭 χ₁ θ hθ hm0 hm⟩
  rw [← Fintype.card_units]
  exact χ₁.pow_card_eq_one

/-- **Every character is a power of a fundamental character** (Raynaud, § 1.1, p. 243: the
`p`-adic expansion `χ = ∏ χ_i ^ a_i`). If `D` is a domain containing a primitive `(q - 1)`-th
root of unity, every character of `F^*` with values in `D` is `χ₁ ^ N` with `N < q - 1`. -/
theorem exists_pow_eq_of_fundamental [IsDomain D] (𝔭 : Ideal D) (h𝔭 : 𝔭 ≠ ⊤)
    (χ₁ : MulChar F D) (θ : F →+* D ⧸ 𝔭) (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) {ζ : D}
    (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) (χ : MulChar F D) :
    ∃ N, N < Fintype.card F - 1 ∧ χ = χ₁ ^ N := by
  have h1 := Fintype.one_lt_card (α := F)
  have hexp : Monoid.exponent Fˣ = Fintype.card F - 1 := by
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have : HasEnoughRootsOfUnity D (Monoid.exponent Fˣ) :=
    ⟨⟨ζ, hexp ▸ hζ⟩, rootsOfUnity.isCyclic D _⟩
  have hcard : Nat.card (MulChar F D) = Fintype.card F - 1 := by
    rw [MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F D, Nat.card_eq_fintype_card,
      Fintype.card_units]
  have : Finite (MulChar F D) := Nat.finite_of_card_ne_zero (by omega)
  have hord := orderOf_fundamental 𝔭 h𝔭 χ₁ θ hθ
  have htop : Subgroup.zpowers χ₁ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  have hmem : χ ∈ Submonoid.powers χ₁ := by
    rw [mem_powers_iff_mem_zpowers, htop]
    exact Subgroup.mem_top χ
  obtain ⟨n, hn⟩ := hmem
  refine ⟨n % orderOf χ₁, ?_, ?_⟩
  · rw [hord]
    exact Nat.mod_lt _ (by omega)
  · rw [pow_mod_orderOf]
    exact hn.symm

end Fundamental

/-! ### The constant `w` as a Fourier coefficient and its reduction modulo `𝔭` -/

section Reduction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {D : Type*} [CommRing D] [IsDomain D]

/-- **The constant of formula (9) as a Fourier coefficient in two variables** (Raynaud, p. 248,
the substitution `λ = ν u`, `μ = ν v`, `u + v = 1`). For non-trivial characters `χ'`, `χ''`,
`w_{χ', χ''}` is `(q - 1)⁻²` times the sum over `λ, μ ∈ F^*` of
`χ'⁻¹(λ) χ''⁻¹(μ) (χ' χ'')(λ + μ)`. -/
theorem w_eq_sum_sum (hq : IsUnit ((Fintype.card F : D) - 1)) {χ' χ'' : MulChar F D}
    (h' : χ' ≠ 1) (h'' : χ'' ≠ 1) :
    w χ' χ'' = qinv F D ^ 2 *
      ∑ l : Fˣ, ∑ m : Fˣ, χ'⁻¹ l * χ''⁻¹ m * (χ' * χ'') ((l : F) + m) := by
  have hJ : jacobiSum χ'⁻¹ χ''⁻¹ = ∑ u : F, χ'⁻¹ u * χ''⁻¹ (1 - u) := rfl
  rw [sum_sum_add, w_eq_jacobiSum h' h'', hJ]
  linear_combination (-(qinv F D * ∑ u : F, χ'⁻¹ u * χ''⁻¹ (1 - u))) * qinv_mul F D hq

/-- **Reduction of `w` modulo `𝔭`** (the method of Raynaud, Proposition 1.3.1, 1°, pp. 252–253,
for two characters). Let `χ₁` be fundamental modulo the ideal `𝔭`, with reduction the ring
homomorphism `θ`, and let `q - 1` be a unit of `D`. For `1 ≤ N'`, `1 ≤ N''` and
`N' + N'' ≤ q - 1`, the constant `w (χ₁ ^ N') (χ₁ ^ N'')` is congruent modulo `𝔭` to the
binomial coefficient `(N' + N'').choose N'`. -/
theorem mk_w_pow_pow (hq : IsUnit ((Fintype.card F : D) - 1)) (𝔭 : Ideal D) (χ₁ : MulChar F D)
    (θ : F →+* D ⧸ 𝔭) (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) {N' N'' : ℕ}
    (h' : 1 ≤ N') (h'' : 1 ≤ N'') (h : N' + N'' ≤ Fintype.card F - 1) :
    Ideal.Quotient.mk 𝔭 (w (χ₁ ^ N') (χ₁ ^ N'')) =
      Ideal.Quotient.mk 𝔭 (((N' + N'').choose N' : ℕ) : D) := by
  by_cases h𝔭 : 𝔭 = ⊤
  · have : Subsingleton (D ⧸ 𝔭) := Ideal.Quotient.subsingleton_iff.mpr h𝔭
    exact Subsingleton.elim _ _
  have hqD : Ideal.Quotient.mk 𝔭 (Fintype.card F : D) = 0 := by
    rw [map_natCast, ← map_natCast θ, FiniteField.cast_card_eq_zero, map_zero]
  have hinv : Ideal.Quotient.mk 𝔭 (qinv F D) = -1 := by
    have h := congrArg (Ideal.Quotient.mk 𝔭) (qinv_mul F D hq)
    rw [map_mul, map_sub, hqD, map_one] at h
    linear_combination (-1 : D ⧸ 𝔭) * h
  have e1 : ∀ (N : ℕ) (_ : N ≠ 0) (x : F),
      Ideal.Quotient.mk 𝔭 ((χ₁ ^ N) x) = θ (x ^ N) := fun N hN x => by
    rw [MulChar.pow_apply' _ hN, map_pow (Ideal.Quotient.mk 𝔭), hθ, map_pow]
  have e2 : ∀ (N : ℕ) (_ : N ≠ 0) (u : Fˣ),
      Ideal.Quotient.mk 𝔭 ((χ₁ ^ N)⁻¹ (u : F)) = θ (((u⁻¹ : Fˣ) : F) ^ N) := fun N hN u => by
    rw [MulChar.inv_apply', ← Units.val_inv_eq_inv_val, e1 N hN]
  have key : ∀ l m : Fˣ, Ideal.Quotient.mk 𝔭
      ((χ₁ ^ N')⁻¹ l * (χ₁ ^ N'')⁻¹ m * (χ₁ ^ N' * χ₁ ^ N'') ((l : F) + m)) =
      θ (((l⁻¹ : Fˣ) : F) ^ N' * ((m⁻¹ : Fˣ) : F) ^ N'' * ((l : F) + m) ^ (N' + N'')) := by
    intro l m
    rw [← pow_add, map_mul, map_mul, e2 N' (by omega), e2 N'' (by omega), e1 _ (by omega),
      ← map_mul, ← map_mul]
  have hsum : Ideal.Quotient.mk 𝔭 (∑ l : Fˣ, ∑ m : Fˣ,
      (χ₁ ^ N')⁻¹ l * (χ₁ ^ N'')⁻¹ m * (χ₁ ^ N' * χ₁ ^ N'') ((l : F) + m)) =
      θ (∑ l : Fˣ, ∑ m : Fˣ, ((l⁻¹ : Fˣ) : F) ^ N' * ((m⁻¹ : Fˣ) : F) ^ N'' *
        ((l : F) + m) ^ (N' + N'')) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun m _ => key l m
  rw [w_eq_sum_sum hq (pow_ne_one_of_fundamental 𝔭 h𝔭 χ₁ θ hθ h' (by omega))
    (pow_ne_one_of_fundamental 𝔭 h𝔭 χ₁ θ hθ h'' (by omega)), map_mul, map_pow, hinv, hsum,
    sum_sum_inv_pow_mul_add_pow h' h'' h, map_natCast, map_natCast, neg_one_sq, one_mul]

variable {p r : ℕ} [Fact p.Prime] [CharP F p]

/-- **The constant `w` is not in `𝔭` when no digit carries** (complement to the proof of
Raynaud, Proposition 1.3.1, p. 252, where `w_{χ', χ''} ≡ 0` is obtained when a digit carries).
Let `χ₁` be fundamental modulo the proper ideal `𝔭` and `q - 1 = p ^ r - 1` a unit of `D`. If
`a'`, `a''` are digit vectors, both non-zero, with `a' i + a'' i ≤ p - 1` for all `i`, and
`N' = ∑ i, a' i * p ^ i`, `N'' = ∑ i, a'' i * p ^ i`, then `w (χ₁ ^ N') (χ₁ ^ N'') ∉ 𝔭`. -/
theorem w_notMem_of_carryFree (hF : Fintype.card F = p ^ r)
    (hq : IsUnit ((Fintype.card F : D) - 1)) (𝔭 : Ideal D) (h𝔭 : 𝔭 ≠ ⊤) (χ₁ : MulChar F D)
    (θ : F →+* D ⧸ 𝔭) (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) (a' a'' : Fin r → ℕ)
    (h : ∀ i, a' i + a'' i ≤ p - 1) (h0' : ∃ i, a' i ≠ 0) (h0'' : ∃ i, a'' i ≠ 0) :
    w (χ₁ ^ (∑ i, a' i * p ^ (i : ℕ))) (χ₁ ^ (∑ i, a'' i * p ^ (i : ℕ))) ∉ 𝔭 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have : Nontrivial (D ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭
  intro hmem
  have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [mk_w_pow_pow hq 𝔭 χ₁ θ hθ (one_le_digitSum hp1 a' h0') (one_le_digitSum hp1 a'' h0'')
    (hF ▸ digitSum_add_le hp1 a' a'' h), map_natCast, ← map_natCast θ] at h0
  have h1 := θ.injective (h0.trans (map_zero θ).symm)
  rw [CharP.cast_eq_zero_iff F p] at h1
  exact not_dvd_choose_of_carryFree p a' a'' h h1

/-- **The constant `w` is a unit when no digit carries.** In the situation of
`Raynaud.w_notMem_of_carryFree`, the image of `w (χ₁ ^ N') (χ₁ ^ N'')` is a unit in every
`D`-algebra `R` in which the elements of `D` outside `𝔭` become units (for instance when `D` is
local with maximal ideal `𝔭`, as for the ring `D` of the source localised at `𝔭`). This is the
statement about `w_{χ', χ''}` which the proof of Raynaud's Proposition 1.3.1 and Théorème 1.4.1
use for a product `χ' χ''` whose `p`-adic expansion is obtained without carry. -/
theorem isUnit_algebraMap_w_of_carryFree {R : Type*} [CommRing R] [Algebra D R]
    (hF : Fintype.card F = p ^ r) (hq : IsUnit ((Fintype.card F : D) - 1)) (𝔭 : Ideal D)
    (h𝔭 : 𝔭 ≠ ⊤) (hR : ∀ x : D, x ∉ 𝔭 → IsUnit (algebraMap D R x)) (χ₁ : MulChar F D)
    (θ : F →+* D ⧸ 𝔭) (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) (a' a'' : Fin r → ℕ)
    (h : ∀ i, a' i + a'' i ≤ p - 1) (h0' : ∃ i, a' i ≠ 0) (h0'' : ∃ i, a'' i ≠ 0) :
    IsUnit (algebraMap D R
      (w (χ₁ ^ (∑ i, a' i * p ^ (i : ℕ))) (χ₁ ^ (∑ i, a'' i * p ^ (i : ℕ))))) :=
  hR _ (w_notMem_of_carryFree hF hq 𝔭 h𝔭 χ₁ θ hθ a' a'' h h0' h0'')

end Reduction

/-- An instance of the hypothesis on `R` in `Raynaud.isUnit_algebraMap_w_of_carryFree`: if `D`
is a local ring, every element of `D` outside the maximal ideal becomes a unit in every
`D`-algebra. -/
theorem isUnit_algebraMap_of_notMem_maximalIdeal {D R : Type*} [CommRing D] [IsLocalRing D]
    [CommRing R] [Algebra D R] (x : D) (hx : x ∉ IsLocalRing.maximalIdeal D) :
    IsUnit (algebraMap D R x) :=
  (IsLocalRing.notMem_maximalIdeal.mp hx).map _

end Raynaud
