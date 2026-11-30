import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quotient characters of two-dimensional representations, in determinantal form

Let `ρ : D → M₂(R)` and `δ : D → R` be functions. Over a field, "`ρ` has the quotient character
`δ`" means that there is a nonzero linear functional `l` with `l ∘ ρ(g) = δ(g) • l` for all `g`.
Over a general commutative ring we use the determinantal form: any two rows of the matrices
`ρ(g)ᵀ - δ(g)` are proportional, that is, every `2 × 2` minor formed by two such rows vanishes
(`ERH.DKRibet.HasQuotientCharacter`).

* `ERH.DKRibet.hasQuotientCharacter_iff_exists_functional`: over a field the determinantal
  condition is the existence of a nonzero functional.
* `ERH.DKRibet.HasQuotientCharacter.map`: the condition is preserved by ring homomorphisms.
* `ERH.DKRibet.hasQuotientCharacter_of_forall_map`: the condition is reflected by a jointly
  injective family of ring homomorphisms.
* `ERH.DKRibet.hasQuotientCharacter_iff_exists_triangular`: over a field, for a group
  representation, the condition is the existence of a basis in which every `ρ(g)` is upper
  triangular with lower right entry `δ(g)`.
* `ERH.DKRibet.upperLeft_eq_of_triangular`: the upper left entry is then `det ρ(g) / δ(g)`.
* `ERH.DKRibet.exists_triangular_of_forall_specialization`: the triangular form passes from a
  jointly injective family of specialisations to any field receiving the base ring.

Reference: A. Wiles, *On ordinary λ-adic representations associated to modular forms*,
Invent. Math. 94 (1988), §2.2.
-/

namespace ERH.DKRibet

open Matrix

variable {D R S : Type*} [CommRing R] [CommRing S]

/-- The rows of `ρ(g)ᵀ - δ(g)`: their common kernel is the space of functionals through which
`ρ` acts by `δ`. -/
def quotientRow (ρ : D → Matrix (Fin 2) (Fin 2) R) (δ : D → R) (g : D) (i : Fin 2) : Fin 2 → R :=
  fun j ↦ (ρ g) j i - if i = j then δ g else 0

/-- `ρ` has the quotient character `δ`, in determinantal form: any two rows of the matrices
`ρ(g)ᵀ - δ(g)` are proportional. -/
def HasQuotientCharacter (ρ : D → Matrix (Fin 2) (Fin 2) R) (δ : D → R) : Prop :=
  ∀ (g h : D) (i j : Fin 2),
    quotientRow ρ δ g i 0 * quotientRow ρ δ h j 1 - quotientRow ρ δ g i 1 * quotientRow ρ δ h j 0 = 0

/-- A functional `l` satisfies `l ∘ ρ(g) = δ(g) • l` iff it is killed by the rows of
`ρ(g)ᵀ - δ(g)`. -/
theorem vecMul_eq_smul_iff_quotientRow (ρ : D → Matrix (Fin 2) (Fin 2) R) (δ : D → R)
    (l : Fin 2 → R) (g : D) :
    l ᵥ* ρ g = δ g • l ↔
      ∀ i, quotientRow ρ δ g i 0 * l 0 + quotientRow ρ δ g i 1 * l 1 = 0 := by
  constructor
  · intro h i
    have h' := congrFun h i
    fin_cases i
    · simp [vecMul, dotProduct, Fin.sum_univ_two] at h'
      simp [quotientRow]
      linear_combination h'
    · simp [vecMul, dotProduct, Fin.sum_univ_two] at h'
      simp [quotientRow]
      linear_combination h'
  · intro h
    funext i
    fin_cases i
    · have h' := h 0
      simp [quotientRow] at h'
      simp [vecMul, dotProduct, Fin.sum_univ_two]
      linear_combination h'
    · have h' := h 1
      simp [quotientRow] at h'
      simp [vecMul, dotProduct, Fin.sum_univ_two]
      linear_combination h'

/-- (a) Over a field: the determinantal condition is the existence of a nonzero functional. -/
theorem hasQuotientCharacter_iff_exists_functional {K : Type*} [Field K]
    (ρ : D → Matrix (Fin 2) (Fin 2) K) (δ : D → K) :
    HasQuotientCharacter ρ δ ↔ ∃ l : Fin 2 → K, l ≠ 0 ∧ ∀ g, l ᵥ* ρ g = δ g • l := by
  constructor
  · intro H
    by_cases hz : ∀ g i j, quotientRow ρ δ g i j = 0
    · refine ⟨![1, 0], fun h ↦ ?_, fun g ↦ ?_⟩
      · simpa using congrFun h 0
      · rw [vecMul_eq_smul_iff_quotientRow]
        intro i
        simp [hz]
    · simp only [not_forall] at hz
      obtain ⟨g₀, i₀, j₀, hne⟩ := hz
      refine ⟨![-(quotientRow ρ δ g₀ i₀ 1), quotientRow ρ δ g₀ i₀ 0], fun h ↦ ?_, fun g ↦ ?_⟩
      · have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp at h0 h1
        fin_cases j₀
        · exact hne h1
        · exact hne h0
      · rw [vecMul_eq_smul_iff_quotientRow]
        intro i
        have := H g₀ g i₀ i
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination this
  · rintro ⟨l, hl, h⟩ g g' i j
    have h1 := (vecMul_eq_smul_iff_quotientRow ρ δ l g).1 (h g) i
    have h2 := (vecMul_eq_smul_iff_quotientRow ρ δ l g').1 (h g') j
    have e0 : (quotientRow ρ δ g i 0 * quotientRow ρ δ g' j 1 -
        quotientRow ρ δ g i 1 * quotientRow ρ δ g' j 0) * l 0 = 0 := by
      linear_combination quotientRow ρ δ g' j 1 * h1 - quotientRow ρ δ g i 1 * h2
    have e1 : (quotientRow ρ δ g i 0 * quotientRow ρ δ g' j 1 -
        quotientRow ρ δ g i 1 * quotientRow ρ δ g' j 0) * l 1 = 0 := by
      linear_combination quotientRow ρ δ g i 0 * h2 - quotientRow ρ δ g' j 0 * h1
    by_contra hm
    apply hl
    funext k
    fin_cases k
    · exact (mul_eq_zero.1 e0).resolve_left hm
    · exact (mul_eq_zero.1 e1).resolve_left hm

/-- The rows of `ρ(g)ᵀ - δ(g)` commute with base change. -/
theorem quotientRow_map (ρ : D → Matrix (Fin 2) (Fin 2) R) (δ : D → R) (f : R →+* S)
    (g : D) (i j : Fin 2) :
    quotientRow (fun g ↦ (ρ g).map f) (fun g ↦ f (δ g)) g i j = f (quotientRow ρ δ g i j) := by
  simp [quotientRow, apply_ite f]

/-- (b) Base change. -/
theorem HasQuotientCharacter.map {ρ : D → Matrix (Fin 2) (Fin 2) R} {δ : D → R}
    (h : HasQuotientCharacter ρ δ) (f : R →+* S) :
    HasQuotientCharacter (fun g ↦ (ρ g).map f) (fun g ↦ f (δ g)) := by
  intro g g' i j
  simp only [quotientRow_map]
  rw [← map_mul, ← map_mul, ← map_sub, h g g' i j, map_zero]

/-- (c) Reflection along a jointly injective family of ring homomorphisms. -/
theorem hasQuotientCharacter_of_forall_map {ι : Type*} {T : ι → Type*} [∀ i, CommRing (T i)]
    (f : ∀ i, R →+* T i) (hf : ∀ x : R, (∀ i, f i x = 0) → x = 0)
    {ρ : D → Matrix (Fin 2) (Fin 2) R} {δ : D → R}
    (h : ∀ i, HasQuotientCharacter (fun g ↦ (ρ g).map (f i)) (fun g ↦ f i (δ g))) :
    HasQuotientCharacter ρ δ := by
  intro g g' i j
  apply hf
  intro k
  have := h k g g' i j
  simp only [quotientRow_map] at this
  rw [map_sub, map_mul, map_mul]
  exact this

/-- For invertible `P` and `A`, the second row of `P A P⁻¹` is `(0, d)` iff the second row of
`P` is a functional through which `A` acts by `d`. -/
theorem triangular_iff_vecMul_eq_smul {K : Type*} [Field K] (P A : GL (Fin 2) K) (d : K) :
    ((P * A * P⁻¹).val 1 0 = 0 ∧ (P * A * P⁻¹).val 1 1 = d) ↔
      P.val 1 ᵥ* A.val = d • P.val 1 := by
  have key : (P * A * P⁻¹).val 1 = (P.val 1 ᵥ* A.val) ᵥ* (P⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul]
  have hone : P.val 1 ᵥ* (P⁻¹).val = (1 : Matrix (Fin 2) (Fin 2) K) 1 := by
    rw [← Matrix.mul_apply_eq_vecMul, Units.mul_inv]
  constructor
  · rintro ⟨h0, h1⟩
    have hrow : (P * A * P⁻¹).val 1 = ![0, d] := by
      funext j
      fin_cases j
      · simpa using h0
      · simpa using h1
    have : P.val 1 ᵥ* A.val = ((P.val 1 ᵥ* A.val) ᵥ* (P⁻¹).val) ᵥ* P.val := by
      rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    rw [this, ← key, hrow]
    funext j
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  · intro h
    rw [h, Matrix.smul_vecMul, hone] at key
    constructor
    · rw [key]; simp
    · rw [key]; simp

/-- (d) The triangular form over a field, for a group representation: `ρ` has the quotient
character `δ` iff in a suitable basis every `ρ(g)` is upper triangular with lower right entry
`δ(g)`. -/
theorem hasQuotientCharacter_iff_exists_triangular {G K : Type*} [Group G] [Field K]
    (ρ : G →* GL (Fin 2) K) (δ : G → K) :
    HasQuotientCharacter (fun g ↦ (ρ g).val) δ ↔
      ∃ M : GL (Fin 2) K, ∀ g, (M⁻¹ * ρ g * M).val 1 0 = 0 ∧ (M⁻¹ * ρ g * M).val 1 1 = δ g := by
  rw [hasQuotientCharacter_iff_exists_functional]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨P, hP⟩ : ∃ P : GL (Fin 2) K, P.val 1 = l := by
      by_cases h1 : l 1 = 0
      · have h0 : l 0 ≠ 0 := by
          intro h0
          apply hl
          funext k
          fin_cases k
          · exact h0
          · exact h1
        refine ⟨Matrix.nonsingInvUnit !![0, 1; l 0, l 1]
          (isUnit_iff_ne_zero.2 (by simpa [Matrix.det_fin_two] using h0)), ?_⟩
        funext k
        fin_cases k <;> rfl
      · refine ⟨Matrix.nonsingInvUnit !![1, 0; l 0, l 1]
          (isUnit_iff_ne_zero.2 (by simpa [Matrix.det_fin_two] using h1)), ?_⟩
        funext k
        fin_cases k <;> rfl
    refine ⟨P⁻¹, fun g ↦ ?_⟩
    have := (triangular_iff_vecMul_eq_smul P (ρ g) (δ g)).2 (by rw [hP]; exact h g)
    simpa only [inv_inv] using this
  · rintro ⟨M, hM⟩
    refine ⟨(M⁻¹).val 1, fun h0 ↦ ?_, fun g ↦ ?_⟩
    · have h1 : ((M⁻¹).val * (M⁻¹)⁻¹.val) 1 1 = 1 := by
        rw [Units.mul_inv]; simp
      rw [Matrix.mul_apply_eq_vecMul, h0] at h1
      simp at h1
    · exact (triangular_iff_vecMul_eq_smul M⁻¹ (ρ g) (δ g)).1
        (by simpa only [inv_inv] using hM g)

/-- (d') In the triangular form of (d) the upper left entry is `det ρ(g) / δ(g)` wherever
`δ(g) ≠ 0`. -/
theorem upperLeft_eq_of_triangular {K : Type*} [Field K] (A : GL (Fin 2) K) {d : K}
    (h10 : A.val 1 0 = 0) (h11 : A.val 1 1 = d) : A.val 0 0 * d = A.val.det := by
  rw [Matrix.det_fin_two, h10, h11]
  ring

/-- (e) Density: if the family of specialisations `f i` is jointly injective and each
specialisation has the quotient character, then so does the representation over any field
containing `R`. -/
theorem exists_triangular_of_forall_specialization {G ι L : Type*} [Group G] [Field L]
    {T : ι → Type*} [∀ i, CommRing (T i)]
    (f : ∀ i, R →+* T i) (hf : ∀ x : R, (∀ i, f i x = 0) → x = 0)
    (ρ : G → Matrix (Fin 2) (Fin 2) R) (δ : G → R)
    (h : ∀ i, HasQuotientCharacter (fun g ↦ (ρ g).map (f i)) (fun g ↦ f i (δ g)))
    (e : R →+* L) (ρL : G →* GL (Fin 2) L) (hρL : ∀ g, (ρL g).val = (ρ g).map e) :
    ∃ M : GL (Fin 2) L, ∀ g, (M⁻¹ * ρL g * M).val 1 0 = 0 ∧ (M⁻¹ * ρL g * M).val 1 1 = e (δ g) := by
  have h2 := (hasQuotientCharacter_of_forall_map f hf h).map e
  have h3 : (fun g ↦ (ρ g).map e) = fun g ↦ (ρL g).val := funext fun g ↦ (hρL g).symm
  rw [h3] at h2
  exact (hasQuotientCharacter_iff_exists_triangular ρL fun g ↦ e (δ g)).1 h2

/-- Scaling: the rows of `(z • ρ(g))ᵀ - z δ(g)` are `z` times those of `ρ(g)ᵀ - δ(g)`. -/
theorem quotientRow_smul (ρ : D → Matrix (Fin 2) (Fin 2) R) (δ : D → R) (z : R) (g : D)
    (i j : Fin 2) :
    quotientRow (fun g ↦ z • ρ g) (fun g ↦ z * δ g) g i j = z * quotientRow ρ δ g i j := by
  unfold quotientRow
  by_cases h : i = j <;> simp [h, mul_sub]

/-- The quotient character condition for `(ρ, δ)` gives it for the scaled pair `(z ρ, z δ)`:
a common numerator `N = z ρ` of a representation with denominators carries the condition. -/
theorem HasQuotientCharacter.smul {ρ : D → Matrix (Fin 2) (Fin 2) R} {δ : D → R}
    (h : HasQuotientCharacter ρ δ) (z : R) :
    HasQuotientCharacter (fun g ↦ z • ρ g) (fun g ↦ z * δ g) := by
  intro g k i j
  rw [quotientRow_smul, quotientRow_smul, quotientRow_smul, quotientRow_smul]
  linear_combination z * z * h g k i j

/-- Conversely, if `z` is not a zero divisor, the condition for the scaled pair `(z ρ, z δ)`
gives it for `(ρ, δ)`. -/
theorem hasQuotientCharacter_of_smul {ρ : D → Matrix (Fin 2) (Fin 2) R} {δ : D → R} {z : R}
    (hz : ∀ x : R, z * x = 0 → x = 0)
    (h : HasQuotientCharacter (fun g ↦ z • ρ g) (fun g ↦ z * δ g)) :
    HasQuotientCharacter ρ δ := by
  intro g k i j
  have h1 := h g k i j
  rw [quotientRow_smul, quotientRow_smul, quotientRow_smul, quotientRow_smul] at h1
  apply hz
  apply hz
  linear_combination h1


end ERH.DKRibet
