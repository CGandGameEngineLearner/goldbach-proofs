import Lib.ClassField.Grunwald

/-!
# The character of order four of a square root in a quadratic extension

Let `E ⊆ Ω` be a number field, `y₀ ∈ Ω` with `y₀ ^ 2 ∈ E`, and `β`, `β' ∈ Ω` with
`β ^ 2 = u + v y₀`, `β' ^ 2 = u - v y₀` and `β β' = c y₀` for `u`, `v`, `c ∈ E`. Then every
`g ∈ Gal(Ω/E)` sends `β` to one of `β`, `β'`, `-β`, `-β'`, and this defines a character of
`Gal(Ω/E)` with values in `¼ℤ/ℤ` (`New.GaloisRep.exists_qzChar_of_quartic`): the field `E(β)` is
cyclic of degree dividing four over `E`. This replaces the quadratic Kummer character in the
construction of quadratic steps over CM fields that do not contain a square root of `-1`.

The file also contains local statements at a place of `Ω`: a decomposition group that fixes `e`
fixes a square root `c` of an element close to `e ^ 2`
(`New.GaloisRep.apply_eq_self_of_valuation_sub_sq_lt`,
`New.GaloisRep.apply_eq_self_of_sq_eq_mul_of_close`), a square root of `1 - m` is close to `1` or
to `-1` (`New.GaloisRep.valuation_two_mul_sub_le_or`), and the chosen complex conjugation negates
the square roots of negative integers (`New.GaloisRep.cmConj_eq_neg_of_sq_eq_neg`).

## Relation to the literature

Elementary Galois theory of cyclic quartic extensions; see `Lib.GaloisRep.Main.QuadraticStep` for
the use.
-/

namespace New.GaloisRep

open NumberField QZChar

/-- The chosen complex conjugation `cmConj` of `Ω` negates every square root of `-D`, for a
natural number `D ≠ 0`. -/
lemma cmConj_eq_neg_of_sq_eq_neg {y : Ω} {D : ℕ} (hD : D ≠ 0) (hy : y ^ 2 = -(D : Ω)) :
    cmConj y = -y := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Ω →+* ℂ, ∀ x : Ω, φ (cmConj x) = star (φ x) := isComplexConj_cmConj
  have hz : φ y * φ y = -(D : ℂ) := by rw [← map_mul, ← sq, hy]; simp
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  -- the real part of `φ y` vanishes: otherwise the imaginary part does, and the square is `≥ 0`
  have h_re : (φ y).re = 0 := by
    by_contra h_ne
    have h_im : (φ y).im = 0 := by
      have h := congrArg Complex.im hz
      simp only [Complex.mul_im, Complex.neg_im, Complex.natCast_im, neg_zero] at h
      have h2 : 2 * ((φ y).re * (φ y).im) = 0 := by linarith
      rcases mul_eq_zero.1 (mul_eq_zero.1 h2 |>.resolve_left two_ne_zero) with h0 | h0
      · exact absurd h0 h_ne
      · exact h0
    have h := congrArg Complex.re hz
    simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re, h_im, mul_zero, sub_zero] at h
    nlinarith [mul_self_nonneg (φ y).re]
  refine φ.injective ?_
  rw [hφ, map_neg]
  apply Complex.ext <;> simp [h_re]

/-- Local test at a place `A` of `Ω`: let `g` lie in the decomposition group at `A`, fix `e`, and
send `c` to `c` or to `-c`. If `c ^ 2 - e ^ 2` has smaller absolute value at `A` than `4 e ^ 2`,
then `g` fixes `c`. -/
lemma apply_eq_self_of_valuation_sub_sq_lt {E : Type*} [Field E] [EmbeddedNumberField E]
    {A : ClosurePlace}
    {g : Gal(Ω/E)} (hg : g ∈ decompGroup Gal(Ω/E) A) {c e : Ω} (hc : g c = c ∨ g c = -c)
    (he : g e = e) (h : A.valuation (c ^ 2 - e ^ 2) < A.valuation (4 * e ^ 2)) : g c = c := by
  refine hc.resolve_right fun h_neg ↦ ?_
  -- Otherwise `g` exchanges `a = e + c` and `a' = e - c`, so these have the same valuation.
  let a : Ω := e + c
  let a' : Ω := e - c
  have h_swap : g • a = a' := by simp [a, a', h_neg, he, sub_eq_add_neg]
  have h_val : A.valuation a' = A.valuation a := by rw [← h_swap]; exact decompGroup.val_smul hg a
  have h_two : A.valuation (a' + a) ≤ A.valuation a := A.valuation.map_add_le h_val.le le_rfl
  -- Since `(a' + a) ^ 2 = 4 e ^ 2` and `a * a' = e ^ 2 - c ^ 2`, this contradicts `h`.
  have h1 : A.valuation (4 * e ^ 2) = A.valuation (a' + a) * A.valuation (a' + a) := by
    rw [← map_mul]
    congr 1
    simp only [a, a']
    ring
  have h2 : A.valuation (c ^ 2 - e ^ 2) = A.valuation a * A.valuation a' := by
    rw [← map_mul, ← Valuation.map_neg]
    congr 1
    simp only [a, a']
    ring
  rw [h1, h2, h_val] at h
  exact absurd h (not_lt.mpr (mul_le_mul' h_two h_two))

/-- At a place `A` of `Ω`, a square root `y₀` of `1 - m` is close to `1` or to `-1`:
`2 (y₀ - 1)` or `2 (y₀ + 1)` is at most as large as `m`. -/
lemma valuation_two_mul_sub_le_or {A : ClosurePlace} {y₀ m : Ω} (hy : y₀ ^ 2 = 1 - m) :
    A.valuation (2 * (y₀ - 1)) ≤ A.valuation m ∨ A.valuation (2 * (y₀ + 1)) ≤ A.valuation m := by
  have h_prod : A.valuation m = A.valuation (y₀ - 1) * A.valuation (y₀ + 1) := by
    rw [← map_mul, ← Valuation.map_neg]
    congr 1
    linear_combination -hy
  have h_two : A.valuation 2 ≤ max (A.valuation (y₀ + 1)) (A.valuation (y₀ - 1)) := by
    have h := A.valuation.map_sub (y₀ + 1) (y₀ - 1)
    rwa [show y₀ + 1 - (y₀ - 1) = 2 by ring] at h
  rcases le_max_iff.1 h_two with h | h
  · left
    rw [map_mul, h_prod, mul_comm (A.valuation (y₀ - 1))]
    exact mul_le_mul' h le_rfl
  · right
    rw [map_mul, h_prod]
    exact mul_le_mul' h le_rfl

/-- Local test at a place `A` of `Ω`, in the form used for quadratic steps. Let `g` in the
decomposition group at `A` fix the unit `e` and send `c` to `±c`, where `c ^ 2 = τ ζ` with `τ`
close to `e` and `ζ = e + r s`, `ζ` and `r` integral and `s` small: `τ - e` and `2 s` are smaller
than `8` at `A`. Then `g` fixes `c`. -/
lemma apply_eq_self_of_sq_eq_mul_of_close {E : Type*} [Field E] [EmbeddedNumberField E]
    {A : ClosurePlace} {g : Gal(Ω/E)} (hg : g ∈ decompGroup Gal(Ω/E) A) {c τ ζ e r s : Ω}
    (hc2 : c ^ 2 = τ * ζ) (hgc : g c = c ∨ g c = -c) (hge : g e = e)
    (he : A.valuation e = 1) (hζ : A.valuation ζ ≤ 1) (hr : A.valuation r ≤ 1)
    (hζe : ζ - e = r * s) (hτ : A.valuation (τ - e) < A.valuation 8)
    (hs : A.valuation (2 * s) < A.valuation 8) : g c = c := by
  have h2_le : A.valuation (2 : Ω) ≤ 1 := (A.valuation_le_one_iff _).2 (ofNat_mem A 2)
  have h2_ne : A.valuation (2 : Ω) ≠ 0 := (A.valuation.ne_zero_iff).2 two_ne_zero
  have h8 : A.valuation (8 : Ω) = A.valuation 2 * A.valuation 4 := by
    rw [← map_mul]
    norm_num
  have h8_le : A.valuation (8 : Ω) ≤ A.valuation 4 := by
    rw [h8]
    exact mul_le_of_le_one_left' h2_le
  have hs' : A.valuation s < A.valuation 4 := by
    rw [map_mul, h8] at hs
    exact lt_of_mul_lt_mul_left' hs
  refine apply_eq_self_of_valuation_sub_sq_lt hg hgc hge ?_
  have h_eq : c ^ 2 - e ^ 2 = (τ - e) * ζ + e * (r * s) := by
    rw [hc2, ← hζe]
    ring
  rw [h_eq, map_mul _ 4, map_pow, he, one_pow, mul_one]
  refine A.valuation.map_add_lt ?_ ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_right' hζ).trans_lt (hτ.trans_le h8_le)
  · rw [map_mul, map_mul, he, one_mul]
    exact (mul_le_of_le_one_left' hr).trans_lt hs'

section PlaceOver

variable {E : Type*} [Field E] [NumberField E] [Algebra E Ω] {A : ClosurePlace} {w : FinPlace E}

/-- If the place `A` of `Ω` lies over the place `w` of `E`, integers of `E` are integral at `A`. -/
lemma _root_.New.IsPlaceOver.valuation_algebraMap_le_one (hA : IsPlaceOver A w) (z : 𝓞 E) :
    A.valuation (algebraMap E Ω z) ≤ 1 :=
  hA.isEquiv.le_one_iff_le_one.2 (w.valuation_le_one z)

/-- If the place `A` of `Ω` lies over the place `w` of `E`, an integer of `E` outside `w` is a
unit at `A`. -/
lemma _root_.New.IsPlaceOver.valuation_algebraMap_eq_one (hA : IsPlaceOver A w) {z : 𝓞 E}
    (hz : z ∉ w.asIdeal) : A.valuation (algebraMap E Ω z) = 1 :=
  le_antisymm (hA.valuation_algebraMap_le_one z) (not_lt.1 fun h ↦ hz ((hA z).1 h))

/-- If the place `A` of `Ω` lies over the place `w` of `E`, an integer of `E` in `w ^ k` is
smaller at `A` than an integer outside `w ^ k`. -/
lemma _root_.New.IsPlaceOver.valuation_algebraMap_lt_of_mem_pow (hA : IsPlaceOver A w) {k : ℕ} {z c : 𝓞 E}
    (hz : z ∈ w.asIdeal ^ k) (hc : c ∉ w.asIdeal ^ k) :
    A.valuation (algebraMap E Ω z) < A.valuation (algebraMap E Ω c) := by
  rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem,
    ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := E)] at hz hc
  exact hA.isEquiv.lt_iff_lt.2 (hz.trans_lt (not_le.1 hc))

end PlaceOver

section Quartic

variable {E : Type} [Field E] [EmbeddedNumberField E] {β β' y₀ : Ω} {u v c d : E}

/-- Let `y₀ ^ 2 = d`, `β ^ 2 = u + v y₀`, `β' ^ 2 = u - v y₀` and `β β' = c y₀` with `u`, `v`, `c`,
`d` in `E`, `β ≠ 0`. Then each `g ∈ Gal(Ω/E)` acts on `(y₀, β, β')` in one of four ways: it fixes
`y₀` and multiplies `β`, `β'` by a common sign, or it negates `y₀` and sends `(β, β')` to
`(β', -β)` or to `(-β', β)`. -/
lemma quartic_apply_cases (hy₀ : y₀ ^ 2 = algebraMap E Ω d)
    (hβ : β ^ 2 = algebraMap E Ω u + algebraMap E Ω v * y₀)
    (hβ' : β' ^ 2 = algebraMap E Ω u - algebraMap E Ω v * y₀)
    (h_mul : β * β' = algebraMap E Ω c * y₀) (hβ0 : β ≠ 0) (hβ'0 : β' ≠ 0) (g : Gal(Ω/E)) :
    (g y₀ = y₀ ∧ g β = β ∧ g β' = β') ∨ (g y₀ = y₀ ∧ g β = -β ∧ g β' = -β') ∨
      (g y₀ = -y₀ ∧ g β = β' ∧ g β' = -β) ∨ (g y₀ = -y₀ ∧ g β = -β' ∧ g β' = β) := by
  have h_prod : g β * g β' = algebraMap E Ω c * g y₀ := by
    rw [← map_mul, h_mul, map_mul, AlgEquiv.commutes]
  rcases eq_or_eq_neg_of_sq_eq_sq (g y₀) y₀ (by simp [← map_pow, hy₀]) with hy | hy
  · have h_sq : g β ^ 2 = β ^ 2 := by
      rw [← map_pow, hβ, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hy]
    rw [hy, ← h_mul] at h_prod
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h_sq with h | h
    · rw [h] at h_prod
      exact .inl ⟨hy, h, mul_left_cancel₀ hβ0 h_prod⟩
    · rw [h] at h_prod
      exact .inr (.inl ⟨hy, h, mul_left_cancel₀ hβ0 (by linear_combination -h_prod)⟩)
  · have h_sq : g β ^ 2 = β' ^ 2 := by
      rw [← map_pow, hβ, hβ', map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hy]
      ring
    rw [hy, mul_neg, ← h_mul] at h_prod
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h_sq with h | h
    · rw [h] at h_prod
      exact .inr (.inr (.inl ⟨hy, h, mul_left_cancel₀ hβ'0 (by linear_combination h_prod)⟩))
    · rw [h] at h_prod
      exact .inr (.inr (.inr ⟨hy, h, mul_left_cancel₀ hβ'0 (by linear_combination -h_prod)⟩))

open scoped Classical in
/-- Let `y₀ ^ 2 = d`, `β ^ 2 = u + v y₀`, `β' ^ 2 = u - v y₀` and `β β' = c y₀` with `u`, `v`, `c`,
`d` in `E`, and `β`, `β'`, `v y₀` nonzero. There are a character `χ` of `Gal(Ω/E)` with values in
`¼ℤ/ℤ` and a function `M : Ω → ℤ/4` with `M β = 0`, `M β' = 1`, `M (-β) = 2`, `M (-β') = 3` such
that `χ g` is the class of `M (g β) / 4`. By `New.GaloisRep.quartic_apply_cases`, `g β` is always
one of these four elements. -/
lemma exists_qzChar_of_quartic (hy₀ : y₀ ^ 2 = algebraMap E Ω d)
    (hβ : β ^ 2 = algebraMap E Ω u + algebraMap E Ω v * y₀)
    (hβ' : β' ^ 2 = algebraMap E Ω u - algebraMap E Ω v * y₀)
    (h_mul : β * β' = algebraMap E Ω c * y₀) (hβ0 : β ≠ 0) (hβ'0 : β' ≠ 0)
    (hv : algebraMap E Ω v * y₀ ≠ 0) :
    ∃ (χ : QZChar Gal(Ω/E)) (M : Ω → ZMod 4), M β = 0 ∧ M β' = 1 ∧ M (-β) = 2 ∧ M (-β') = 3 ∧
      ∀ g : Gal(Ω/E), χ.val g = QZ.ofZMod 4 (M (g β)) := by
  -- the four elements `β`, `β'`, `-β`, `-β'` are distinct
  have h_sq_ne : β ^ 2 ≠ β' ^ 2 := by
    rw [hβ, hβ']
    intro h
    exact hv (by linear_combination h / 2)
  have h1 : β ≠ β' := fun h ↦ h_sq_ne (by rw [h])
  have h2 : β ≠ -β' := fun h ↦ h_sq_ne (by rw [h, neg_sq])
  have h3 : β ≠ -β := fun h ↦ hβ0 (self_eq_neg.1 h)
  have h4 : β' ≠ -β' := fun h ↦ hβ'0 (self_eq_neg.1 h)
  have h5 : β' ≠ -β := fun h ↦ h2 (by rw [h, neg_neg])
  have h6 : -β ≠ -β' := fun h ↦ h1 (neg_injective h)
  let M (z : Ω) : ZMod 4 := if z = β then 0 else if z = β' then 1 else if z = -β then 2 else 3
  have hM0 : M β = 0 := by simp [M]
  have hM1 : M β' = 1 := by simp [M, Ne.symm h1]
  have hM2 : M (-β) = 2 := by simp [M, Ne.symm h3, Ne.symm h5]
  have hM3 : M (-β') = 3 := by simp [M, Ne.symm h2, Ne.symm h4, h6.symm]
  have h_cases := quartic_apply_cases hy₀ hβ hβ' h_mul hβ0 hβ'0
  have h_add (g h : Gal(Ω/E)) : M ((g * h) β) = M (g β) + M (h β) := by
    rw [AlgEquiv.mul_apply]
    rcases h_cases g with ⟨-, hg, hg'⟩ | ⟨-, hg, hg'⟩ | ⟨-, hg, hg'⟩ | ⟨-, hg, hg'⟩ <;>
      rcases h_cases h with ⟨-, hh, -⟩ | ⟨-, hh, -⟩ | ⟨-, hh, -⟩ | ⟨-, hh, -⟩ <;>
      simp only [hh, hg, hg', map_neg, neg_neg, hM0, hM1, hM2, hM3] <;> decide
  exact ⟨⟨fun g ↦ QZ.ofZMod 4 (M (g β)),
      ((isLocallyConstant_smul β).comp fun z ↦ QZ.ofZMod 4 (M z)).continuous,
      fun g h ↦ by simpa using congrArg (QZ.ofZMod 4) (h_add g h)⟩, M, hM0, hM1, hM2, hM3,
    fun g ↦ rfl⟩

end Quartic

end New.GaloisRep
