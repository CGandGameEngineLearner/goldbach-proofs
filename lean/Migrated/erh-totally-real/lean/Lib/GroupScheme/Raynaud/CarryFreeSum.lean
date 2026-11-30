import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The finite-field identity behind Raynaud's Proposition 1.3.1, 1°

Source: M. Raynaud, *Schémas en groupes de type (p, …, p)*, Bull. Soc. Math. France 102 (1974),
Proposition 1.3.1, 1° and its proof (pp. 252–253): "le coefficient de
`ε_{χ₁}^{⊗a₁} ⊗ … ⊗ ε_{χ_r}^{⊗a_r}` dans `c_n(ε_χ)` est congru à `a₁! … a_r!` (mod `p`)".

Let `F` be a finite field with `q = p ^ r` elements and let `a : Fin r → ℕ` be digits,
`a i ≤ p - 1`. Put `N = ∑ i, a i * p ^ i` and `n = ∑ i, a i`. A *token* is a pair `(i, c)` with
`c < a i`; it has weight `p ^ i`. The file proves

* `Raynaud.sum_pow_mul_prod_inv_pow`: in `F`,
  `∑ x, (∑ t, x t) ^ N * ∏ t, (x t)⁻¹ ^ p ^ t.1 = (-1) ^ n * ∏ i, (a i)!`,
  the sum being over all families `x` of non-zero elements of `F` indexed by the tokens;
* `Raynaud.mk_sum_mulChar`: the same statement for a fundamental character `χ₁` with values in a
  commutative ring `D`, modulo an ideal `𝔭` (Raynaud's Définition 1.1.1, p. 243);
* `Raynaud.mk_fourierCoeff` and `Raynaud.fourierCoeff_notMem`: the Fourier coefficient
  `(q - 1)⁻¹ ^ n * ∑ x, …` is congruent to `∏ i, (a i)!` modulo `𝔭` and is not in `𝔭`.

The proof is the one of the source: by additivity of Frobenius, `(∑ t, x t) ^ N` is a product
over the tokens `s` of `∑ t, x t ^ p ^ s.1`; one expands it as a sum over the maps `f` from tokens
to tokens, and sums each monomial over `x` with the orthogonality of powers on `Fˣ`. Only the
maps `f` whose fibre over each token `t` has total weight `p ^ t.1` survive. Such a `f` is
onto, hence a bijection, and then it preserves the index `i`; there are `∏ i, (a i)!` of them.
The bound `a i ≤ p - 1` is used through `N ≤ q - 1`.
-/

open Finset

open scoped Nat

namespace Raynaud

/-- The tokens of a family of digits `a`: the pairs `(i, c)` with `c < a i`. The token `(i, c)`
has weight `p ^ i`. -/
abbrev Token {r : ℕ} (a : Fin r → ℕ) : Type := Σ i : Fin r, Fin (a i)

variable {p r : ℕ}

/-- The total weight of the tokens of `a` is the integer `∑ i, a i * p ^ i` with digits `a`. -/
theorem sum_token_weight (a : Fin r → ℕ) :
    ∑ s : Token a, p ^ (s.1 : ℕ) = ∑ i, a i * p ^ (i : ℕ) := by
  rw [Fintype.sum_sigma]
  simp

/-- The number of tokens of `a` is the sum of the digits. -/
theorem card_token (a : Fin r → ℕ) : Fintype.card (Token a) = ∑ i, a i := by
  simp

/-- An integer with `r` digits `a i ≤ p - 1` in base `p` is at most `p ^ r - 1`. -/
theorem sum_digits_le (hp : 1 ≤ p) (a : Fin r → ℕ) (ha : ∀ i, a i ≤ p - 1) :
    ∑ i, a i * p ^ (i : ℕ) ≤ p ^ r - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ha ⊢
  have hgeom : ∀ k, m * ∑ i ∈ range k, (m + 1) ^ i + 1 = (m + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, pow_succ]
      linarith [ih]
  calc ∑ i, a i * (m + 1) ^ (i : ℕ) ≤ ∑ i : Fin r, m * (m + 1) ^ (i : ℕ) :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (ha i)
    _ = m * ∑ i ∈ range r, (m + 1) ^ i := by
        rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => m * (m + 1) ^ i) r]
    _ = (m + 1) ^ r - 1 := Nat.eq_sub_of_add_eq (hgeom r)

/-- A map `f` from tokens to tokens has, over each token `t`, a fibre of total weight `p ^ t.1`
if and only if it is a bijection which preserves the index. This replaces the "no carry"
argument of the source: every fibre is non-empty, so `f` is onto, hence one-to-one. -/
theorem fiber_weight_iff (hp : 2 ≤ p) (a : Fin r → ℕ) (f : Token a → Token a) :
    (∀ t, ∑ s with f s = t, p ^ (s.1 : ℕ) = p ^ (t.1 : ℕ)) ↔
      Function.Bijective f ∧ ∀ s, (f s).1 = s.1 := by
  have hsing : Function.Injective f → ∀ s, (univ.filter fun s' => f s' = f s) = {s} := by
    intro hinj s
    ext s'
    simp [hinj.eq_iff]
  constructor
  · intro h
    have hsurj : Function.Surjective f := by
      intro t
      by_contra hne
      have hempty : (univ.filter fun s => f s = t) = ∅ := by
        ext s
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hs => hne ⟨s, hs⟩
      have h' := h t
      rw [hempty, sum_empty] at h'
      exact absurd h'.symm (pow_pos (by omega) _).ne'
    have hinj := Finite.injective_iff_surjective.mpr hsurj
    refine ⟨⟨hinj, hsurj⟩, fun s => ?_⟩
    have h' := h (f s)
    rw [hsing hinj s, sum_singleton] at h'
    exact Fin.ext (Nat.pow_right_injective hp h').symm
  · rintro ⟨⟨hinj, hsurj⟩, hfst⟩ t
    obtain ⟨s, rfl⟩ := hsurj t
    rw [hsing hinj s, sum_singleton, hfst]

/-- The number of maps `f` from tokens to tokens whose fibre over each token `t` has total weight
`p ^ t.1` is `∏ i, (a i)!`: they are the permutations of the tokens which preserve the index. -/
theorem card_fiber_weight (hp : 2 ≤ p) (a : Fin r → ℕ) :
    (univ.filter fun f : Token a → Token a =>
      ∀ t, ∑ s with f s = t, p ^ (s.1 : ℕ) = p ^ (t.1 : ℕ)).card = ∏ i, (a i)! := by
  have h1 : Fintype.card
      {g : Equiv.Perm (Token a) // (Sigma.fst : Token a → Fin r) ∘ g = Sigma.fst} =
        ∏ i, (a i)! := by
    rw [DomMulAct.stabilizer_card]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]
  rw [← Fintype.card_subtype, ← h1]
  symm
  refine Fintype.card_congr (Equiv.ofBijective (fun g => ⟨⇑g.1, ?_⟩) ⟨?_, ?_⟩)
  · exact (fiber_weight_iff hp a _).mpr ⟨g.1.bijective, fun s => congrFun g.2 s⟩
  · intro g g' h
    exact Subtype.ext (Equiv.ext fun s => congrFun (congrArg Subtype.val h) s)
  · rintro ⟨f, hf⟩
    obtain ⟨hb, hf⟩ := (fiber_weight_iff hp a f).mp hf
    exact ⟨⟨Equiv.ofBijective f hb, funext hf⟩, rfl⟩

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Orthogonality of powers on the units of a finite field with `q` elements, in the form
used below: for `e ≤ q - 1` and `1 ≤ m < q - 1`, the sum of `u ^ e * (u⁻¹) ^ m` over the
non-zero `u` is `-1` if `e = m` and `0` otherwise. -/
theorem sum_units_pow_mul_inv_pow {e m : ℕ} (he : e ≤ Fintype.card F - 1) (hm : 1 ≤ m)
    (hm' : m < Fintype.card F - 1) :
    ∑ u : Fˣ, (u : F) ^ e * ((u⁻¹ : Fˣ) : F) ^ m = if e = m then -1 else 0 := by
  classical
  have key : ∀ u : Fˣ, (u : F) ^ e * ((u⁻¹ : Fˣ) : F) ^ m =
      (u : F) ^ (e + (Fintype.card F - 1 - m)) := by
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
  have hiff : Fintype.card F - 1 ∣ e + (Fintype.card F - 1 - m) ↔ e = m := by
    constructor
    · intro h
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
      omega
    · rintro rfl
      rw [Nat.add_sub_cancel' hm'.le]
  simp only [hiff]

variable [Fact p.Prime] [CharP F p]

/-- The identity of `Raynaud.sum_pow_mul_prod_inv_pow` when the field has more than two
elements. Source: Raynaud 1974, proof of Proposition 1.3.1, 1° (p. 253). -/
theorem sum_pow_mul_prod_inv_pow_of_two_lt (hF : Fintype.card F = p ^ r)
    (hq : 2 < Fintype.card F) (a : Fin r → ℕ) (ha : ∀ i, a i ≤ p - 1) :
    ∑ x : Token a → Fˣ, (∑ t, (x t : F)) ^ (∑ i, a i * p ^ (i : ℕ)) *
        ∏ t, (((x t)⁻¹ : Fˣ) : F) ^ p ^ (t.1 : ℕ)
      = (-1) ^ (∑ i, a i) * ((∏ i, (a i)! : ℕ) : F) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- the Frobenius expansion
  have hA : ∀ x : Token a → Fˣ, (∑ t, (x t : F)) ^ (∑ i, a i * p ^ (i : ℕ)) =
      ∑ f : Token a → Token a, ∏ t, (x t : F) ^ (∑ s with f s = t, p ^ (s.1 : ℕ)) := by
    intro x
    rw [← sum_token_weight, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [sum_pow_char_pow]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.prod_fiberwise univ f]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
  -- the exponents are at most `q - 1`
  have hle : ∀ (f : Token a → Token a) (t : Token a),
      ∑ s with f s = t, p ^ (s.1 : ℕ) ≤ Fintype.card F - 1 := by
    intro f t
    calc ∑ s with f s = t, p ^ (s.1 : ℕ) ≤ ∑ s : Token a, p ^ (s.1 : ℕ) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ i, a i * p ^ (i : ℕ) := sum_token_weight a
      _ ≤ p ^ r - 1 := sum_digits_le (by omega) a ha
      _ = Fintype.card F - 1 := by rw [hF]
  -- the weights are less than `q - 1`
  have hlt : ∀ i : Fin r, p ^ (i : ℕ) < Fintype.card F - 1 := by
    intro i
    have h1 : p ^ (i : ℕ) ≤ p ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : p ^ r = p ^ (r - 1) * p := by
      rw [← pow_succ]
      congr 1
      have := i.2
      omega
    have h3 : p ^ (r - 1) * 2 ≤ p ^ (r - 1) * p := Nat.mul_le_mul_left _ hp
    have h4 : 1 ≤ p ^ (r - 1) := Nat.pow_pos (by omega)
    rw [hF] at hq ⊢
    rw [h2] at hq ⊢
    generalize p ^ (r - 1) * p = B at *
    generalize p ^ (r - 1) = A at *
    omega
  have hB : ∀ f : Token a → Token a,
      ∑ x : Token a → Fˣ, (∏ t, (x t : F) ^ (∑ s with f s = t, p ^ (s.1 : ℕ))) *
        ∏ t, (((x t)⁻¹ : Fˣ) : F) ^ p ^ (t.1 : ℕ) =
      if (∀ t, ∑ s with f s = t, p ^ (s.1 : ℕ) = p ^ (t.1 : ℕ)) then (-1) ^ (∑ i, a i)
        else 0 := by
    intro f
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (t : Token a) (u : Fˣ) =>
      (u : F) ^ (∑ s with f s = t, p ^ (s.1 : ℕ)) * ((u⁻¹ : Fˣ) : F) ^ p ^ (t.1 : ℕ))]
    refine (Finset.prod_congr rfl fun t _ => sum_units_pow_mul_inv_pow (hle f t)
      (Nat.pow_pos (by omega)) (hlt t.1)).trans ?_
    rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, card_token]
  simp_rw [hA, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [hB]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_fiber_weight hp a,
    nsmul_eq_mul, mul_comm]

/-- The identity of `Raynaud.sum_pow_mul_prod_inv_pow` when the field has two elements: then
`p = 2`, `r = 1`, the only unit is `1`, and both sides are `1`. -/
theorem sum_pow_mul_prod_inv_pow_of_card_eq_two (hF : Fintype.card F = p ^ r)
    (hq : Fintype.card F = 2) (a : Fin r → ℕ) (ha : ∀ i, a i ≤ p - 1) :
    ∑ x : Token a → Fˣ, (∑ t, (x t : F)) ^ (∑ i, a i * p ^ (i : ℕ)) *
        ∏ t, (((x t)⁻¹ : Fˣ) : F) ^ p ^ (t.1 : ℕ)
      = (-1) ^ (∑ i, a i) * ((∏ i, (a i)! : ℕ) : F) := by
  classical
  have hpr : p ^ r = 2 := hF ▸ hq
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hpr
  have hp2 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp (hpr ▸ dvd_pow_self p hr)
  subst hp2
  obtain rfl : r = 1 := Nat.pow_right_injective le_rfl (by simpa using hpr)
  have : Subsingleton Fˣ := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_units, hq]
  rw [Fintype.sum_subsingleton _ (fun _ => (1 : Fˣ))]
  have h0 : a 0 ≤ 1 := ha 0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0 with h | h
  · simp [h]
  · simp [h, CharTwo.neg_eq]

/-- **The finite-field identity behind Raynaud's Proposition 1.3.1, 1°.** Let `F` be a finite
field with `p ^ r` elements, `a i ≤ p - 1` digits, `N = ∑ i, a i * p ^ i` and `n = ∑ i, a i`.
Summing over the families `x` of non-zero elements of `F` indexed by the tokens of `a`,
`∑ x, (∑ t, x t) ^ N * ∏ t, (x t)⁻¹ ^ p ^ t.1 = (-1) ^ n * ∏ i, (a i)!` in `F`.
Source: Raynaud 1974, proof of Proposition 1.3.1, 1° (p. 253). -/
theorem sum_pow_mul_prod_inv_pow (hF : Fintype.card F = p ^ r) (a : Fin r → ℕ)
    (ha : ∀ i, a i ≤ p - 1) :
    ∑ x : Token a → Fˣ, (∑ t, (x t : F)) ^ (∑ i, a i * p ^ (i : ℕ)) *
        ∏ t, (((x t)⁻¹ : Fˣ) : F) ^ p ^ (t.1 : ℕ)
      = (-1) ^ (∑ i, a i) * ((∏ i, (a i)! : ℕ) : F) := by
  rcases Nat.lt_or_eq_of_le (Fintype.one_lt_card : 1 < Fintype.card F) with h | h
  · exact sum_pow_mul_prod_inv_pow_of_two_lt hF h a ha
  · exact sum_pow_mul_prod_inv_pow_of_card_eq_two hF h.symm a ha

variable {D : Type*} [CommRing D]

/-- **Character form of the identity** (Raynaud 1974, Proposition 1.3.1, 1°, p. 252, with the
fundamental characters of Définition 1.1.1, p. 243). Let `χ₁` be a multiplicative character of
`F` with values in `D` which is fundamental modulo the ideal `𝔭`: its reduction is a ring
homomorphism `θ : F →+* D ⧸ 𝔭`. With `χ = χ₁ ^ N`, `N = ∑ i, a i * p ^ i ≠ 0`, the sum
`∑ x, χ (∑ t, x t) * ∏ t, (χ₁ ^ p ^ t.1)⁻¹ (x t)` is congruent to `(-1) ^ n * ∏ i, (a i)!`
modulo `𝔭`. -/
theorem mk_sum_mulChar (𝔭 : Ideal D) (χ₁ : MulChar F D) (θ : F →+* D ⧸ 𝔭)
    (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) (hF : Fintype.card F = p ^ r)
    (a : Fin r → ℕ) (ha : ∀ i, a i ≤ p - 1) (ha0 : ∃ i, a i ≠ 0) :
    Ideal.Quotient.mk 𝔭 (∑ x : Token a → Fˣ,
        (χ₁ ^ (∑ i, a i * p ^ (i : ℕ))) (∑ t, (x t : F)) *
          ∏ t, (χ₁ ^ p ^ (t.1 : ℕ))⁻¹ (x t : F))
      = Ideal.Quotient.mk 𝔭 ((-1) ^ (∑ i, a i) * ((∏ i, (a i)! : ℕ) : D)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hN : ∑ i, a i * p ^ (i : ℕ) ≠ 0 := by
    obtain ⟨i, hi⟩ := ha0
    intro h
    rw [Finset.sum_eq_zero_iff] at h
    rcases Nat.mul_eq_zero.mp (h i (mem_univ _)) with h' | h'
    · exact hi h'
    · exact (pow_pos hp0 _).ne' h'
  have key : ∀ x : Token a → Fˣ,
      Ideal.Quotient.mk 𝔭 ((χ₁ ^ (∑ i, a i * p ^ (i : ℕ))) (∑ t, (x t : F)) *
          ∏ t, (χ₁ ^ p ^ (t.1 : ℕ))⁻¹ (x t : F)) =
        θ ((∑ t, (x t : F)) ^ (∑ i, a i * p ^ (i : ℕ)) *
          ∏ t, (((x t)⁻¹ : Fˣ) : F) ^ p ^ (t.1 : ℕ)) := by
    intro x
    rw [map_mul, map_mul, map_prod, map_prod, MulChar.pow_apply' _ hN, map_pow, hθ, map_pow]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [MulChar.inv_apply', MulChar.pow_apply' _ (pow_pos hp0 _).ne', map_pow, hθ, map_pow,
      Units.val_inv_eq_inv_val]
  rw [map_sum]
  simp_rw [key]
  rw [← map_sum, sum_pow_mul_prod_inv_pow hF a ha]
  simp

/-- The Fourier coefficient of Raynaud's Proposition 1.3.1, 1°: with `q` the number of
elements of `F`, `n = ∑ i, a i` and `χ = χ₁ ^ N`, `N = ∑ i, a i * p ^ i`, it is
`(q - 1)⁻¹ ^ n * ∑ x, χ (∑ t, x t) * ∏ t, (χ₁ ^ p ^ t.1)⁻¹ (x t)`, the sum being over the
families `x` of non-zero elements of `F` indexed by the tokens of `a`. The inverse is
`Ring.inverse`, so it is meaningful when `q - 1` is a unit of `D`. -/
noncomputable def fourierCoeff (χ₁ : MulChar F D) (p : ℕ) {r : ℕ} (a : Fin r → ℕ) : D :=
  Ring.inverse ((Fintype.card F : D) - 1) ^ (∑ i, a i) *
    ∑ x : Token a → Fˣ, (χ₁ ^ (∑ i, a i * p ^ (i : ℕ))) (∑ t, (x t : F)) *
      ∏ t, (χ₁ ^ p ^ (t.1 : ℕ))⁻¹ (x t : F)

/-- **Raynaud's congruence `w_χ ≡ a₁! … a_r!`** (Raynaud 1974, Proposition 1.3.1, 1°, p. 252).
If `χ₁` is fundamental modulo `𝔭` and `q - 1` is a unit of `D`, the Fourier coefficient is
congruent to `∏ i, (a i)!` modulo `𝔭`. -/
theorem mk_fourierCoeff (𝔭 : Ideal D) (χ₁ : MulChar F D) (θ : F →+* D ⧸ 𝔭)
    (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) (hF : Fintype.card F = p ^ r)
    (hu : IsUnit ((Fintype.card F : D) - 1))
    (a : Fin r → ℕ) (ha : ∀ i, a i ≤ p - 1) (ha0 : ∃ i, a i ≠ 0) :
    Ideal.Quotient.mk 𝔭 (fourierCoeff χ₁ p a) =
      Ideal.Quotient.mk 𝔭 ((∏ i, (a i)! : ℕ) : D) := by
  have hr : r ≠ 0 := by
    obtain ⟨i, -⟩ := ha0
    exact (Fin.pos i).ne'
  have hpD : Ideal.Quotient.mk 𝔭 (p : D) = 0 := by
    rw [map_natCast, ← map_natCast θ, CharP.cast_eq_zero F p, map_zero]
  have hqD : Ideal.Quotient.mk 𝔭 (Fintype.card F : D) = 0 := by
    rw [hF, Nat.cast_pow, map_pow, hpD, zero_pow hr]
  have hinv : Ideal.Quotient.mk 𝔭 (Ring.inverse ((Fintype.card F : D) - 1)) = -1 := by
    have h := congrArg (Ideal.Quotient.mk 𝔭) (Ring.inverse_mul_cancel _ hu)
    rw [map_mul, map_sub, hqD, map_one] at h
    linear_combination (-1 : D ⧸ 𝔭) * h
  rw [fourierCoeff, map_mul, map_pow, hinv, mk_sum_mulChar 𝔭 χ₁ θ hθ hF a ha ha0, map_mul,
    map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- **Raynaud's `w_χ` is non-zero modulo `𝔭`** (Raynaud 1974, Proposition 1.3.1, 1°, p. 252).
If `χ₁` is fundamental modulo a proper ideal `𝔭` and `q - 1` is a unit of `D`, the Fourier
coefficient is not in `𝔭`: the digits are less than `p`, so `p` does not divide
`∏ i, (a i)!`. -/
theorem fourierCoeff_notMem (𝔭 : Ideal D) (h𝔭 : 𝔭 ≠ ⊤) (χ₁ : MulChar F D) (θ : F →+* D ⧸ 𝔭)
    (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) (hF : Fintype.card F = p ^ r)
    (hu : IsUnit ((Fintype.card F : D) - 1))
    (a : Fin r → ℕ) (ha : ∀ i, a i ≤ p - 1) (ha0 : ∃ i, a i ≠ 0) :
    fourierCoeff χ₁ p a ∉ 𝔭 := by
  have hpp : p.Prime := Fact.out
  intro hmem
  have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [mk_fourierCoeff 𝔭 χ₁ θ hθ hF hu a ha ha0, map_natCast, ← map_natCast θ] at h0
  have : Nontrivial (D ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭
  have h1 : ((∏ i, (a i)! : ℕ) : F) = 0 := θ.injective (by rw [h0, map_zero])
  rw [CharP.cast_eq_zero_iff F p, Prime.dvd_finsetProd_iff hpp.prime] at h1
  obtain ⟨i, -, hi⟩ := h1
  have := hpp.dvd_factorial.mp hi
  have := ha i
  have := hpp.two_le
  omega

end Raynaud
