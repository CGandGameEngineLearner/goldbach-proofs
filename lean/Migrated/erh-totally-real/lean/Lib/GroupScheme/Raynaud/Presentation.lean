import Lib.GroupScheme.Raynaud.CharacterComponents
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Schemes in `F`-vector spaces: the presentation of the algebra

This file formalises the forward direction of Théorème 1.4.1 of
M. Raynaud, *Schémas en groupes de type `(p, …, p)`*, Bull. Soc. Math. France 102 (1974),
§1.4, pp. 253–255, formulas (18), (19), (19 bis), in the affine case and in free form.

The setting is that of `Lib.GroupScheme.Raynaud.CharacterComponents`. In addition `χ₁` is a
fundamental character with respect to an ideal `𝔭 ≠ ⊤` of `D` (Définition 1.1.1: modulo `𝔭` it
is a morphism of fields `θ`), the cardinal of `F` is `p ^ r`, every component `I_χ` is free of
rank one (hypothesis (★★) in free form, `hfree`), and the constants `w χ' χ''` of formula (9) are
units of `R` for the pairs of characters whose `p`-adic digits add without carry (`hw`, which is
Proposition 1.3.1, 1° of the source).

* `Raynaud.N p a` is the integer `∑ a i * p ^ i` of digits `a i`.
* `Raynaud.orderOf_eq_of_fundamental`, `Raynaud.exists_digits_of_fundamental`,
  `Raynaud.pow_N_injective_of_fundamental`: a fundamental character has order `q - 1`, and the
  characters are, without repetition, the `χ₁ ^ N p a` for the non-zero digit vectors `a`.
* `Raynaud.VectorSpaceAction.component_mul` (p. 253): `I_{χ' χ''} = I_χ' I_χ''` if `w χ' χ''` is
  a unit.
* `Raynaud.VectorSpaceAction.component_pow_N` (formula (19)): if `x i` generates `I_{χ_i}`, then
  the monomial `∏ x i ^ a i` generates `I_χ` for `χ = ∏ χ_i ^ a i`, `0 ≤ a i ≤ p - 1`.
* `Raynaud.VectorSpaceAction.exists_pow_eq_smul` (formula (19 bis)): `x i ^ p = δ i • x (i + 1)`.
* `Raynaud.VectorSpaceAction.linearIndependent_monomials`,
  `Raynaud.VectorSpaceAction.span_monomials` (p. 255): the monomials are a basis of `A`.
* `Raynaud.VectorSpaceAction.exists_presentation`: the algebra `A` is
  `R[X_1, …, X_r] / (X_i ^ p - δ_i X_{i+1})`.

The indices are in `Fin r`, used cyclically: the successor of `i` is `i + 1` in `Fin r`, and
`χ_i = χ₁ ^ p ^ i`.
-/

open scoped TensorProduct

open Coalgebra MvPolynomial

namespace Raynaud

/-! ### Digit vectors -/

section Digits

variable {r : ℕ}

/-- The integer `∑ a i * p ^ i` with digits `a i`: the exponent of `χ₁` in the `p`-adic writing
`χ = ∏ χ_i ^ a i` of a character (Raynaud, p. 252), where `χ_i = χ₁ ^ p ^ i`. -/
def N (p : ℕ) {r : ℕ} (a : Fin r → ℕ) : ℕ := ∑ i, a i * p ^ (i : ℕ)

/-- The integer `N p a` is additive in the digit vector `a`. -/
lemma N_add (p : ℕ) (a b : Fin r → ℕ) : N p (a + b) = N p a + N p b := by
  simp only [N, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The digit vector with the only non-zero digit `1` at the place `i` gives `p ^ i`. -/
lemma N_single (p : ℕ) (i : Fin r) : N p (Pi.single i 1) = p ^ (i : ℕ) := by
  rw [N, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]

/-- A digit vector which is not zero gives a positive integer. -/
lemma N_pos {p : ℕ} (hp : 0 < p) {a : Fin r → ℕ} (ha : ∃ i, a i ≠ 0) : 0 < N p a := by
  obtain ⟨i, hi⟩ := ha
  exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hi) (pow_pos hp _))
    (Finset.single_le_sum (f := fun i => a i * p ^ (i : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))

/-- A vector of `r` digits at most `p - 1` gives an integer less than `p ^ r`. -/
lemma N_lt {p : ℕ} (hp : 0 < p) {a : Fin r → ℕ} (ha : ∀ i, a i ≤ p - 1) : N p a < p ^ r := by
  have h := (finFunctionFinEquiv fun i => (⟨a i, by have := ha i; omega⟩ : Fin p)).isLt
  rw [finFunctionFinEquiv_apply] at h
  exact h

/-- Uniqueness of the writing in base `p`: two vectors of digits at most `p - 1` which give the
same integer are equal. -/
lemma N_injective {p : ℕ} (hp : 0 < p) {a b : Fin r → ℕ} (ha : ∀ i, a i ≤ p - 1)
    (hb : ∀ i, b i ≤ p - 1) (h : N p a = N p b) : a = b := by
  have ha' : ∀ i, a i < p := fun i => by have := ha i; omega
  have hb' : ∀ i, b i < p := fun i => by have := hb i; omega
  have h' : finFunctionFinEquiv (fun i => (⟨a i, ha' i⟩ : Fin p)) =
      finFunctionFinEquiv (fun i => (⟨b i, hb' i⟩ : Fin p)) :=
    Fin.ext (by rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]; exact h)
  funext i
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.injective h') i)

/-- Existence of the writing in base `p`: every integer less than `p ^ r` is given by a vector
of `r` digits at most `p - 1`. -/
lemma exists_N_eq {p n : ℕ} (hn : n < p ^ r) : ∃ a : Fin r → ℕ, (∀ i, a i ≤ p - 1) ∧ N p a = n := by
  refine ⟨fun i => (finFunctionFinEquiv.symm ⟨n, hn⟩ i : ℕ),
    fun i => Nat.le_sub_one_of_lt (Fin.isLt _), ?_⟩
  have h := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm (⟨n, hn⟩ : Fin (p ^ r)))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- A product of powers with the exponent vector which is `k` at `i` and zero elsewhere. -/
lemma prod_pow_single {M : Type*} [CommMonoid M] (x : Fin r → M) (i : Fin r) (k : ℕ) :
    ∏ j, x j ^ (Pi.single i k : Fin r → ℕ) j = x i ^ k := by
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]

/-- A product of powers with a sum of two exponent vectors. -/
lemma prod_pow_add {M : Type*} [CommMonoid M] (x : Fin r → M) (a b : Fin r → ℕ) :
    ∏ j, x j ^ (a + b) j = (∏ j, x j ^ a j) * ∏ j, x j ^ b j := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Every exponent vector with a non-zero entry at `i` is the sum of an exponent vector and of
the vector which is `k` at `i` and zero elsewhere, if `k` is at most the entry at `i`. -/
lemma exists_eq_add_single (a : Fin r → ℕ) (i : Fin r) {k : ℕ} (hk : k ≤ a i) :
    ∃ a' : Fin r → ℕ, a = a' + Pi.single i k := by
  refine ⟨Function.update a i (a i - k), funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [Pi.add_apply, Function.update_self, Pi.single_eq_same]
    omega
  · rw [Pi.add_apply, Function.update_of_ne hj, Pi.single_eq_of_ne hj, add_zero]

/-- The sum of the entries of an exponent vector to which `k` is added at the place `i`. -/
lemma sum_add_single (a : Fin r → ℕ) (i : Fin r) (k : ℕ) :
    ∑ j, (a + (Pi.single i k : Fin r → ℕ)) j = ∑ j, a j + k := by
  have h : ∑ j, (Pi.single i k : Fin r → ℕ) j = k := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  simp only [Pi.add_apply, Finset.sum_add_distrib, h]

end Digits

/-! ### Fundamental characters (Définition 1.1.1) -/

section Fundamental

variable {F D : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing D] [IsDomain D]

omit [DecidableEq F] [IsDomain D] in
/-- The `(q - 1)`-th power of a character of `F^*` is trivial. -/
lemma pow_card_sub_one (χ : MulChar F D) : χ ^ (Fintype.card F - 1) = 1 :=
  orderOf_dvd_iff_pow_eq_one.1 χ.orderOf_dvd_card_sub_one

omit [DecidableEq F] [IsDomain D] in
/-- The `q`-th power of a character of `F^*` is the character. -/
lemma pow_card (χ : MulChar F D) : χ ^ Fintype.card F = χ := by
  have h : Fintype.card F = Fintype.card F - 1 + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  rw [h, pow_succ, pow_card_sub_one, one_mul]

omit [DecidableEq F] [IsDomain D] in
/-- If `q = p ^ r`, the character `χ_{i+1} = χ ^ p ^ (i + 1)`, with `i + 1` taken in `Fin r`
(so that `χ_r = χ_0`), is the `p`-th power of `χ_i = χ ^ p ^ i` (Raynaud, Définition 1.1.1 and
p. 244). -/
lemma pow_p_pow_succ {p r : ℕ} [NeZero r] (hcard : Fintype.card F = p ^ r) (χ : MulChar F D)
    (i : Fin r) : χ ^ p ^ ((i + 1 : Fin r) : ℕ) = (χ ^ p ^ (i : ℕ)) ^ p := by
  rw [← pow_mul, ← pow_succ]
  have h : ((i + 1 : Fin r) : ℕ) = ((i : ℕ) + 1) % r := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [h]
  rcases Nat.lt_or_ge ((i : ℕ) + 1) r with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
  · have he : (i : ℕ) + 1 = r := le_antisymm i.isLt hge
    rw [he, Nat.mod_self, pow_zero, pow_one, ← hcard, pow_card]

omit [IsDomain D] in
/-- A fundamental character (Raynaud, Définition 1.1.1: a character `χ₁` of `F^*` with values in
`D` whose reduction modulo an ideal `𝔭 ≠ ⊤` is a morphism of rings `θ : F → D ⧸ 𝔭`) has order
exactly `q - 1`. -/
theorem orderOf_eq_of_fundamental {𝔭 : Ideal D} (h𝔭 : 𝔭 ≠ ⊤) (θ : F →+* D ⧸ 𝔭)
    {χ₁ : MulChar F D} (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) :
    orderOf χ₁ = Fintype.card F - 1 := by
  have : Nontrivial (D ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 h𝔭
  refine Nat.dvd_antisymm χ₁.orderOf_dvd_card_sub_one ?_
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg' : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [← hg']
  refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
  have h1 : χ₁ ((g : F) ^ orderOf χ₁) = 1 := by
    rw [map_pow, ← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  have h2 : θ ((g : F) ^ orderOf χ₁) = θ 1 := by rw [← hθ, h1, map_one, map_one]
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact θ.injective h2

/-- If `D` contains a primitive `(q - 1)`-th root of unity, there are `q - 1` characters of
`F^*` with values in `D`. -/
lemma card_mulChar [Fintype (MulChar F D)] {ζ : D}
    (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) :
    Fintype.card (MulChar F D) = Fintype.card F - 1 := by
  have hexp : Monoid.exponent Fˣ = Fintype.card F - 1 := by
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have : HasEnoughRootsOfUnity D (Monoid.exponent Fˣ) :=
    ⟨⟨ζ, hexp ▸ hζ⟩, rootsOfUnity.isCyclic D _⟩
  rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F D,
    Nat.card_eq_fintype_card, Fintype.card_units]

/-- Every character of `F^*` is a power `χ₁ ^ n`, `1 ≤ n ≤ q - 1`, of a fundamental character
`χ₁` (Raynaud, p. 244). -/
theorem exists_pos_pow_eq_of_fundamental [Fintype (MulChar F D)] {ζ : D}
    (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) {𝔭 : Ideal D} (h𝔭 : 𝔭 ≠ ⊤) (θ : F →+* D ⧸ 𝔭)
    {χ₁ : MulChar F D} (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) (χ : MulChar F D) :
    ∃ n, 1 ≤ n ∧ n ≤ Fintype.card F - 1 ∧ χ₁ ^ n = χ := by
  have ho := orderOf_eq_of_fundamental h𝔭 θ hθ
  have hinj : Function.Injective fun k : Fin (Fintype.card F - 1) => χ₁ ^ (k : ℕ) :=
    fun k l h => Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, ho]; exact k.isLt)
      (by rw [Set.mem_Iio, ho]; exact l.isLt) h)
  have hbij := (Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, by rw [Fintype.card_fin, card_mulChar hζ]⟩
  obtain ⟨k, rfl⟩ := hbij.2 χ
  by_cases hk : (k : ℕ) = 0
  · refine ⟨Fintype.card F - 1, ?_, le_rfl, ?_⟩
    · have := k.isLt
      omega
    · simp only [hk, pow_zero]
      exact pow_card_sub_one χ₁
  · exact ⟨k, Nat.pos_of_ne_zero hk, k.isLt.le, rfl⟩

variable {p r : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- If `q = p ^ r`, every character of `F^*` is `χ₁ ^ N p a = ∏ χ_i ^ a i` for a vector `a` of
`r` digits at most `p - 1`, not all zero, where `χ₁` is a fundamental character: the `p`-adic
writing of a character (Raynaud, pp. 244 and 252). -/
theorem exists_digits_of_fundamental [Fintype (MulChar F D)] (hcard : Fintype.card F = p ^ r)
    {ζ : D} (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) {𝔭 : Ideal D} (h𝔭 : 𝔭 ≠ ⊤)
    (θ : F →+* D ⧸ 𝔭) {χ₁ : MulChar F D} (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x)
    (χ : MulChar F D) :
    ∃ a : Fin r → ℕ, (∀ i, a i ≤ p - 1) ∧ (∃ i, a i ≠ 0) ∧ χ₁ ^ N p a = χ := by
  obtain ⟨n, hn1, hn2, rfl⟩ := exists_pos_pow_eq_of_fundamental hζ h𝔭 θ hθ χ
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  obtain ⟨a, ha, rfl⟩ := exists_N_eq (p := p) (r := r) (n := n) (by omega)
  refine ⟨a, ha, ?_, rfl⟩
  by_contra h0
  push Not at h0
  simp [N, h0] at hn1

omit [IsDomain D] in
/-- If `q = p ^ r`, the characters `χ₁ ^ N p a`, for the vectors `a` of `r` digits at most
`p - 1`, not all zero, are different, where `χ₁` is a fundamental character: uniqueness of the
`p`-adic writing of a character (Raynaud, pp. 244 and 252). -/
theorem pow_N_injective_of_fundamental (hcard : Fintype.card F = p ^ r) {𝔭 : Ideal D}
    (h𝔭 : 𝔭 ≠ ⊤) (θ : F →+* D ⧸ 𝔭) {χ₁ : MulChar F D}
    (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) {a b : Fin r → ℕ} (ha : ∀ i, a i ≤ p - 1)
    (ha' : ∃ i, a i ≠ 0) (hb : ∀ i, b i ≤ p - 1) (hb' : ∃ i, b i ≠ 0)
    (h : χ₁ ^ N p a = χ₁ ^ N p b) : a = b := by
  have hp := (Fact.out : p.Prime).pos
  rw [pow_eq_pow_iff_modEq, orderOf_eq_of_fundamental h𝔭 θ hθ, hcard] at h
  have h1 := N_pos hp ha'
  have h2 := N_lt hp ha
  have h3 := N_pos hp hb'
  have h4 := N_lt hp hb
  refine N_injective hp ha hb ?_
  rcases le_total (N p a) (N p b) with hle | hle
  · have h5 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hle).1 h) (by omega)
    omega
  · have h5 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hle).1 h.symm) (by omega)
    omega

end Fundamental

/-! ### Two lemmas of linear algebra -/

/-- The product of the image of an element of `M ⊗ N` in `A ⊗ A`, for two submodules `M`, `N`
of an algebra `A`, is in the product `M N`. -/
lemma mul'_map_subtype_mem {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (M N : Submodule R A) (y : M ⊗[R] N) :
    LinearMap.mul' R A (TensorProduct.map M.subtype N.subtype y) ∈ M * N := by
  induction y using TensorProduct.inductionOn with
  | tmul b c => exact Submodule.mul_mem_mul b.2 c.2
  | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz

/-- If a module is generated by an element `v` without torsion and also by an element `m`, then
`m` is without torsion. -/
lemma eq_zero_of_smul_eq_zero_of_span_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {v m : M} (hv : ∀ c : R, c • v = 0 → c = 0) (h : R ∙ v = R ∙ m) {c : R} (hc : c • m = 0) :
    c = 0 := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1
    (show m ∈ R ∙ v by rw [h]; exact Submodule.mem_span_singleton_self m)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
    (show v ∈ R ∙ m by rw [← h]; exact Submodule.mem_span_singleton_self v)
  have h1 : t * s = 1 := by
    have h' : (t * s - 1) • v = 0 := by rw [sub_smul, mul_smul, hs, ht, one_smul, sub_self]
    exact sub_eq_zero.1 (hv _ h')
  have h2 : c * s = 0 := hv _ (by rw [mul_smul, hs, hc])
  calc c = c * (t * s) := by rw [h1, mul_one]
    _ = c * s * t := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- The constants are embedded in a bialgebra: the counit is a retraction of the structural
morphism (Raynaud, p. 255: `𝒜 = 𝒪_S ⊕ (⊕ I_χ)`). -/
theorem algebraMap_injective_of_bialgebra (R A : Type*) [CommRing R] [CommRing A]
    [Bialgebra R A] : Function.Injective (algebraMap R A) :=
  Function.LeftInverse.injective (g := counit (R := R) (A := A)) fun c => by
    rw [Bialgebra.counit_algebraMap]

/-! ### The quotient `R[X_1, …, X_r] / (X_i ^ p - δ_i X_{i+1})` -/

section Quotient

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {p r : ℕ} [NeZero r]

/-- The ideal of `R[X_1, …, X_r]` generated by the `X_i ^ p - δ_i X_{i+1}`, the indices being
taken cyclically (Raynaud, Théorème 1.4.1 and Corollaire 1.5.1). -/
noncomputable abbrev relationIdeal (p : ℕ) (δ : Fin r → R) : Ideal (MvPolynomial (Fin r) R) :=
  Ideal.span (Set.range fun i : Fin r => X i ^ p - C (δ i) * X (i + 1))

variable (δ : Fin r → R)

local notation "𝔪" => Ideal.Quotient.mk (relationIdeal p δ)

/-- In the quotient by the relations, `X_i ^ p = δ_i X_{i+1}`. -/
lemma mk_X_pow (i : Fin r) : 𝔪 (X i) ^ p = δ i • 𝔪 (X (i + 1)) := by
  have h : 𝔪 (X i ^ p) = 𝔪 (C (δ i) * X (i + 1)) :=
    Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
  rw [← map_pow, h, map_mul, Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap,
    MvPolynomial.algebraMap_eq]

/-- In the quotient by the relations, every monomial in the `X_i` is an `R`-linear combination
of the monomials with all exponents less than `p`: an exponent which is at least `p` is lowered
by `X_i ^ p = δ_i X_{i+1}`, and the total degree decreases. -/
lemma prod_mk_X_pow_mem_span (hp : 2 ≤ p) (e : Fin r → ℕ) :
    ∏ i, 𝔪 (X i) ^ e i ∈
      Submodule.span R (Set.range fun a : Fin r → Fin p => ∏ i, 𝔪 (X i) ^ (a i : ℕ)) := by
  induction hn : ∑ i, e i using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    by_cases h : ∀ i, e i < p
    · exact Submodule.subset_span ⟨fun i => ⟨e i, h i⟩, rfl⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨e', rfl⟩ := exists_eq_add_single e i hi
      have hs : ∑ j, (e' + (Pi.single (i + 1) 1 : Fin r → ℕ)) j < n := by
        rw [← hn, sum_add_single, sum_add_single]
        omega
      have h1 := ih _ hs (e' + Pi.single (i + 1) 1) rfl
      rw [prod_pow_add, prod_pow_single, pow_one] at h1
      rw [prod_pow_add, prod_pow_single, mk_X_pow, mul_smul_comm]
      exact Submodule.smul_mem _ _ h1

/-- The quotient by the relations is generated, as an `R`-module, by the monomials in the `X_i`
with all exponents less than `p`. -/
lemma span_prod_mk_X_pow (hp : 2 ≤ p) :
    Submodule.span R (Set.range fun a : Fin r → Fin p => ∏ i, 𝔪 (X i) ^ (a i : ℕ)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    have h : 𝔪 (monomial u c) = c • ∏ i, 𝔪 (X i) ^ u i := by
      rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
        Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
      simp only [map_pow]
    rw [h]
    exact Submodule.smul_mem _ _ (prod_mk_X_pow_mem_span δ hp _)
  | add f g hf hg =>
    rw [map_add]
    exact add_mem hf hg

/-- If `x_i ^ p = δ_i x_{i+1}` in an `R`-algebra `A`, there is a morphism of `R`-algebras
from the quotient by the relations to `A` which sends `X_i` to `x_i`. -/
theorem exists_algHom_of_pow_eq_smul (x : Fin r → A) (h : ∀ i, x i ^ p = δ i • x (i + 1)) :
    ∃ φ : (MvPolynomial (Fin r) R ⧸ relationIdeal p δ) →ₐ[R] A, ∀ i, φ (𝔪 (X i)) = x i := by
  have hker : relationIdeal p δ ≤
      RingHom.ker (aeval x : MvPolynomial (Fin r) R →ₐ[R] A) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp [h i, Algebra.smul_def]
  exact ⟨Ideal.Quotient.liftₐ _ (aeval x) fun f hf => RingHom.mem_ker.1 (hker hf), fun i =>
    (Ideal.Quotient.liftₐ_apply _ _ _ _).trans ((Ideal.Quotient.lift_mk _ _ _).trans (aeval_X x i))⟩

/-- If the monomials `∏ x_i ^ a_i`, `0 ≤ a_i < p`, are a basis of the `R`-module `A`, a
morphism of `R`-algebras from the quotient by the relations to `A` which sends `X_i` to `x_i`
is bijective. -/
theorem bijective_of_basis (hp : 2 ≤ p) (x : Fin r → A)
    (hli : LinearIndependent R fun a : Fin r → Fin p => ∏ i, x i ^ (a i : ℕ))
    (hsp : Submodule.span R (Set.range fun a : Fin r → Fin p => ∏ i, x i ^ (a i : ℕ)) = ⊤)
    (φ : (MvPolynomial (Fin r) R ⧸ relationIdeal p δ) →ₐ[R] A) (hφ : ∀ i, φ (𝔪 (X i)) = x i) :
    Function.Bijective φ := by
  have hφm : ∀ a : Fin r → Fin p, φ (∏ i, 𝔪 (X i) ^ (a i : ℕ)) = ∏ i, x i ^ (a i : ℕ) :=
    fun a => by simp only [map_prod, map_pow, hφ]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have hy' : y ∈ Submodule.span R
        (Set.range fun a : Fin r → Fin p => ∏ i, 𝔪 (X i) ^ (a i : ℕ)) := by
      rw [span_prod_mk_X_pow δ hp]
      exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hy'
    rw [map_sum] at hy
    simp only [map_smul, hφm] at hy
    have hc := Fintype.linearIndependent_iff.1 hli c hy
    simp only [hc, zero_smul, Finset.sum_const_zero]
  · have h : LinearMap.range φ.toLinearMap = ⊤ := by
      rw [eq_top_iff, ← hsp, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨∏ i, 𝔪 (X i) ^ (a i : ℕ), hφm a⟩
    exact LinearMap.range_eq_top.1 h

end Quotient

/-! ### The algebra of a scheme in `F`-vector spaces which satisfies (★★) -/

namespace VectorSpaceAction

variable {F D R A : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing D] [IsDomain D]
  [CommRing R] [Algebra D R] [CommRing A] [Bialgebra R A] (V : VectorSpaceAction F R A)

local notation "ι" => algebraMap D R

omit [IsDomain D] in
/-- The projection `p_χ` vanishes on the constant `1`. -/
lemma p_one (χ : MulChar F D) : V.p χ 1 = 0 := by
  rw [p_apply, aug_apply, Bialgebra.counit_one, map_one, sub_self, map_zero]

/-- If `a ∈ I_χ`, then `a ^ n ∈ I_{χ ^ n}` for `n ≠ 0`. -/
theorem pow_mem_component (hq : IsUnit ((Fintype.card F : D) - 1)) {χ : MulChar F D} {a : A}
    (ha : a ∈ V.component χ) {n : ℕ} (hn : n ≠ 0) : a ^ n ∈ V.component (χ ^ n) := by
  have h : ∀ k : ℕ, a ^ (k + 1) ∈ V.component (χ ^ (k + 1)) := fun k => by
    induction k with
    | zero => rwa [zero_add, pow_one, pow_one]
    | succ k ih =>
      rw [pow_succ a, pow_succ χ]
      exact V.mul_mem_component hq ih ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact h k

/-- The binary step of Théorème 1.4.1 (Raynaud, p. 253: "`c̄_χ d̄_χ = w_χ`, de sorte que `d̄_χ`
et `c̄_χ` sont des isomorphismes"): if the constant `w χ' χ''` of formula (9) is a unit of `R`,
then `I_{χ' χ''} = I_χ' I_χ''`, because `d ∘ c_{χ',χ''}` is the multiplication by `w χ' χ''` on
`I_{χ' χ''}` and factors through `I_χ' ⊗ I_χ''`. -/
theorem component_mul (hq : IsUnit ((Fintype.card F : D) - 1)) {χ' χ'' : MulChar F D}
    (h : IsUnit (ι (w χ' χ''))) :
    V.component (χ' * χ'') = V.component χ' * V.component χ'' := by
  refine le_antisymm (fun a ha => ?_)
    (Submodule.mul_le.2 fun b hb c hc => V.mul_mem_component hq hb hc)
  have h1 : ι (w χ' χ'') • a ∈ V.component χ' * V.component χ'' := by
    rw [← V.T_apply_eq_w_smul hq rfl ha]
    obtain ⟨y, hy⟩ := V.comulComponent_mem_range χ' χ'' a
    rw [T, LinearMap.comp_apply, ← hy]
    exact mul'_map_subtype_mem _ _ y
  obtain ⟨u, hu⟩ := h
  have h2 : a = (↑u⁻¹ : R) • ι (w χ' χ'') • a := by
    rw [← hu, smul_smul, Units.inv_mul, one_smul]
  rw [h2]
  exact Submodule.smul_mem _ _ h1

variable {p r : ℕ} [Fact p.Prime] [NeZero r] {χ₁ : MulChar F D}
  (hw : ∀ a' a'' : Fin r → ℕ, (∀ i, a' i + a'' i ≤ p - 1) → (∃ i, a' i ≠ 0) →
    (∃ i, a'' i ≠ 0) → IsUnit (algebraMap D R (w (χ₁ ^ N p a') (χ₁ ^ N p a''))))

omit [Fact p.Prime] [NeZero r] in
include hw in
/-- Formula (19) of the source: if `x i` generates `I_{χ_i}`, `χ_i = χ₁ ^ p ^ i`, then for every
vector `a` of digits at most `p - 1`, not all zero, the monomial `∏ x i ^ a i` generates `I_χ`,
where `χ = χ₁ ^ N p a = ∏ χ_i ^ a i`. The hypothesis `hw` is Proposition 1.3.1, 1° of the
source for the pairs of characters whose digits add without carry. -/
theorem component_pow_N (hq : IsUnit ((Fintype.card F : D) - 1)) (x : Fin r → A)
    (hx : ∀ i : Fin r, V.component (χ₁ ^ p ^ (i : ℕ)) = R ∙ x i) (a : Fin r → ℕ)
    (ha : ∀ i, a i ≤ p - 1) (ha' : ∃ i, a i ≠ 0) :
    V.component (χ₁ ^ N p a) = R ∙ ∏ i, x i ^ a i := by
  induction hn : ∑ i, a i using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    obtain ⟨i, hi⟩ := ha'
    obtain ⟨a', rfl⟩ := exists_eq_add_single a i (Nat.one_le_iff_ne_zero.2 hi)
    rw [N_add, N_single, pow_add, prod_pow_add, prod_pow_single, pow_one]
    by_cases h0 : ∃ j, a' j ≠ 0
    · have hu := hw a' (Pi.single i 1) ha h0 ⟨i, by rw [Pi.single_eq_same]; exact one_ne_zero⟩
      rw [N_single] at hu
      have hs : ∑ j, a' j < n := by
        rw [← hn, sum_add_single]
        omega
      rw [V.component_mul hq hu,
        ih _ hs a' (fun j => le_trans (Nat.le_add_right _ _) (ha j)) h0 rfl, hx i,
        Submodule.span_mul_span, Set.singleton_mul_singleton]
    · push Not at h0
      obtain rfl : a' = 0 := funext h0
      simp only [N, Pi.zero_apply, zero_mul, Finset.sum_const_zero, pow_zero,
        Finset.prod_const_one, one_mul]
      exact hx i

/-- Formula (19 bis) of the source: if `x i` generates `I_{χ_i}`, `χ_i = χ₁ ^ p ^ i`, then
`x i ^ p = δ i • x (i + 1)` for some `δ i ∈ R`, because `x i ^ p ∈ I_{χ_i ^ p} = I_{χ_{i+1}}`
(the indices are taken cyclically in `Fin r`). -/
theorem exists_pow_eq_smul (hcard : Fintype.card F = p ^ r)
    (hq : IsUnit ((Fintype.card F : D) - 1)) (x : Fin r → A)
    (hx : ∀ i : Fin r, V.component (χ₁ ^ p ^ (i : ℕ)) = R ∙ x i) (i : Fin r) :
    ∃ δ : R, x i ^ p = δ • x (i + 1) := by
  have h1 : x i ∈ V.component (χ₁ ^ p ^ (i : ℕ)) := by
    rw [hx i]
    exact Submodule.mem_span_singleton_self _
  have h2 := V.pow_mem_component hq h1 (Fact.out : p.Prime).ne_zero
  rw [← pow_p_pow_succ hcard, hx (i + 1), Submodule.mem_span_singleton] at h2
  obtain ⟨δ, hδ⟩ := h2
  exact ⟨δ, hδ.symm⟩

omit [NeZero r] in
include hw in
/-- The monomials `∏ x i ^ a i`, `0 ≤ a i ≤ p - 1`, in generators `x i` of the `I_{χ_i}`, are
linearly independent over `R`, if every `I_χ` is free of rank one (Raynaud, p. 255:
`𝒜 = ⊕ ∏ L_i ^ a_i = 𝒪_S ⊕ (⊕ I_χ)`). -/
theorem linearIndependent_monomials (hcard : Fintype.card F = p ^ r)
    (hq : IsUnit ((Fintype.card F : D) - 1)) {𝔭 : Ideal D} (h𝔭 : 𝔭 ≠ ⊤) (θ : F →+* D ⧸ 𝔭)
    (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x)
    (hfree : ∀ χ : MulChar F D, ∃ v : A, V.component χ = R ∙ v ∧ ∀ c : R, c • v = 0 → c = 0)
    (x : Fin r → A) (hx : ∀ i : Fin r, V.component (χ₁ ^ p ^ (i : ℕ)) = R ∙ x i) :
    LinearIndependent R fun a : Fin r → Fin p => ∏ i, x i ^ (a i : ℕ) := by
  classical
  have hle : ∀ (a : Fin r → Fin p) (i : Fin r), (a i : ℕ) ≤ p - 1 :=
    fun a i => Nat.le_sub_one_of_lt (a i).isLt
  have hm : ∀ a : Fin r → Fin p, (∃ i, (a i : ℕ) ≠ 0) →
      V.component (χ₁ ^ N p fun i => (a i : ℕ)) = R ∙ ∏ i, x i ^ (a i : ℕ) :=
    fun a ha => V.component_pow_N hw hq x hx _ (hle a) ha
  have hmem : ∀ a : Fin r → Fin p, (∃ i, (a i : ℕ) ≠ 0) →
      ∏ i, x i ^ (a i : ℕ) ∈ V.component (χ₁ ^ N p fun i => (a i : ℕ)) := fun a ha => by
    rw [hm a ha]
    exact Submodule.mem_span_singleton_self _
  have hm0 : ∀ a : Fin r → Fin p, (¬ ∃ i, (a i : ℕ) ≠ 0) → ∏ i, x i ^ (a i : ℕ) = 1 :=
    fun a ha => by
      push Not at ha
      simp only [ha, pow_zero, Finset.prod_const_one]
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  by_cases hb : ∃ i, (b i : ℕ) ≠ 0
  · have hoff : ∀ a ∈ (Finset.univ : Finset (Fin r → Fin p)), a ≠ b →
        V.p (χ₁ ^ N p fun i => (b i : ℕ)) (c a • ∏ i, x i ^ (a i : ℕ)) = 0 := by
      intro a _ hab
      rw [map_smul]
      by_cases ha : ∃ i, (a i : ℕ) ≠ 0
      · have hne : χ₁ ^ N p (fun i => (b i : ℕ)) ≠ χ₁ ^ N p fun i => (a i : ℕ) := fun h' =>
          hab (funext fun i => Fin.ext (congrFun
            (pow_N_injective_of_fundamental hcard h𝔭 θ hθ (hle b) hb (hle a) ha h') i)).symm
        rw [V.p_apply_of_mem hq _ (hmem a ha), ite_eq_right hne, smul_zero]
      · rw [hm0 a ha, V.p_one, smul_zero]
    have h := congrArg (V.p (χ₁ ^ N p fun i => (b i : ℕ))) hc
    rw [map_sum, map_zero, Finset.sum_eq_single b hoff (fun h => absurd (Finset.mem_univ _) h),
      map_smul, V.p_apply_of_mem hq _ (hmem b hb), ite_eq_left rfl] at h
    obtain ⟨v, hv, hv'⟩ := hfree (χ₁ ^ N p fun i => (b i : ℕ))
    exact eq_zero_of_smul_eq_zero_of_span_eq hv' (hv.symm.trans (hm b hb)) h
  · have hoff : ∀ a ∈ (Finset.univ : Finset (Fin r → Fin p)), a ≠ b →
        counit (R := R) (c a • ∏ i, x i ^ (a i : ℕ)) = 0 := by
      intro a _ hab
      by_cases ha : ∃ i, (a i : ℕ) ≠ 0
      · rw [map_smul, mem_augmentation.1 (V.component_le hq _ (hmem a ha)), smul_zero]
      · exfalso
        push Not at ha hb
        exact hab (funext fun i => Fin.ext ((ha i).trans (hb i).symm))
    have h := congrArg (counit (R := R) (A := A)) hc
    rw [map_sum, map_zero, Finset.sum_eq_single b hoff (fun h => absurd (Finset.mem_univ _) h),
      map_smul, hm0 b hb, Bialgebra.counit_one, smul_eq_mul, mul_one] at h
    exact h

omit [NeZero r] in
include hw in
/-- The monomials `∏ x i ^ a i`, `0 ≤ a i ≤ p - 1`, in generators `x i` of the `I_{χ_i}`,
generate the `R`-module `A` (Raynaud, p. 255: `𝒜 = ⊕ ∏ L_i ^ a_i = 𝒪_S ⊕ (⊕ I_χ)`). -/
theorem span_monomials [Fintype (MulChar F D)] (hcard : Fintype.card F = p ^ r)
    (hq : IsUnit ((Fintype.card F : D) - 1)) {ζ : D}
    (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) {𝔭 : Ideal D} (h𝔭 : 𝔭 ≠ ⊤) (θ : F →+* D ⧸ 𝔭)
    (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x) (x : Fin r → A)
    (hx : ∀ i : Fin r, V.component (χ₁ ^ p ^ (i : ℕ)) = R ∙ x i) :
    Submodule.span R (Set.range fun a : Fin r → Fin p => ∏ i, x i ^ (a i : ℕ)) = ⊤ := by
  have hp := (Fact.out : p.Prime).pos
  rw [eq_top_iff]
  rintro y -
  have hy : y = counit (R := R) y • (1 : A) + aug R A y := by
    rw [aug_apply, Algebra.algebraMap_eq_smul_one]
    abel
  rw [hy]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ => ⟨0, hp⟩, ?_⟩)) ?_
  · simp only [pow_zero, Finset.prod_const_one]
  · have h : aug R A y ∈ ⨆ χ : MulChar F D, V.component χ := by
      rw [V.iSup_component hq hζ]
      exact aug_mem y
    refine (iSup_le fun χ => ?_ : ⨆ χ : MulChar F D, V.component χ ≤ _) h
    obtain ⟨a, ha, ha', rfl⟩ := exists_digits_of_fundamental hcard hζ h𝔭 θ hθ χ
    rw [V.component_pow_N hw hq x hx a ha ha', Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨fun i => ⟨a i, by have := ha i; omega⟩, rfl⟩

include hw in
/-- Théorème 1.4.1 of the source, forward direction, in free form (formulas (18), (19),
(19 bis) and p. 255; the shape of Corollaire 1.5.1). Let `G = Spec A` be a scheme in `F`-vector
spaces over `R`, `q = p ^ r`, `χ₁` a fundamental character, and suppose that every `I_χ` is free
of rank one (`hfree`) and that the constants `w` are units for the pairs of characters whose
digits add without carry (`hw`). Then there are generators `x i` of the `I_{χ_i}`,
`χ_i = χ₁ ^ p ^ i`, and constants `δ i ∈ R` such that: `x i ^ p = δ i • x (i + 1)`; for every
character `χ = ∏ χ_i ^ a i` the monomial `∏ x i ^ a i` generates `I_χ`; the monomials with
`0 ≤ a i ≤ p - 1` are a basis of the `R`-module `A`; and the morphism of `R`-algebras
`R[X_1, …, X_r] / (X_i ^ p - δ_i X_{i+1}) → A`, `X_i ↦ x i`, is bijective. -/
theorem exists_presentation [Fintype (MulChar F D)] (hcard : Fintype.card F = p ^ r)
    (hq : IsUnit ((Fintype.card F : D) - 1)) {ζ : D}
    (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) {𝔭 : Ideal D} (h𝔭 : 𝔭 ≠ ⊤) (θ : F →+* D ⧸ 𝔭)
    (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x)
    (hfree : ∀ χ : MulChar F D, ∃ v : A, V.component χ = R ∙ v ∧ ∀ c : R, c • v = 0 → c = 0) :
    ∃ (x : Fin r → A) (δ : Fin r → R),
      (∀ i : Fin r, V.component (χ₁ ^ p ^ (i : ℕ)) = R ∙ x i) ∧
      (∀ i, x i ^ p = δ i • x (i + 1)) ∧
      (∀ a : Fin r → ℕ, (∀ i, a i ≤ p - 1) → (∃ i, a i ≠ 0) →
        V.component (χ₁ ^ N p a) = R ∙ ∏ i, x i ^ a i) ∧
      LinearIndependent R (fun a : Fin r → Fin p => ∏ i, x i ^ (a i : ℕ)) ∧
      Submodule.span R (Set.range fun a : Fin r → Fin p => ∏ i, x i ^ (a i : ℕ)) = ⊤ ∧
      ∃ φ : (MvPolynomial (Fin r) R ⧸ Ideal.span (Set.range fun i : Fin r =>
          (X i ^ p - C (δ i) * X (i + 1) : MvPolynomial (Fin r) R))) →ₐ[R] A,
        (∀ i, φ (Ideal.Quotient.mk _ (X i)) = x i) ∧ Function.Bijective φ := by
  choose x hx _ using fun i : Fin r => hfree (χ₁ ^ p ^ (i : ℕ))
  choose δ hδ using fun i => V.exists_pow_eq_smul hcard hq x hx i
  have hli := V.linearIndependent_monomials hw hcard hq h𝔭 θ hθ hfree x hx
  have hsp := V.span_monomials hw hcard hq hζ h𝔭 θ hθ x hx
  obtain ⟨φ, hφ⟩ := exists_algHom_of_pow_eq_smul δ x hδ
  exact ⟨x, δ, hx, hδ, fun a ha ha' => V.component_pow_N hw hq x hx a ha ha', hli, hsp, φ, hφ,
    bijective_of_basis δ (Fact.out : p.Prime).two_le x hli hsp φ hφ⟩

end VectorSpaceAction

end Raynaud
