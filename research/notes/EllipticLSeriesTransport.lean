/-
SPDX-License-Identifier: Apache-2.0
Adapted from constantterm/gln, revision 9924a353b78b2920c20fdf585ae0e302d6206451.
Source: https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/EllipticCurves
See lean/Migrated/constantterm/gln/LICENSE and NOTICE.
Original authors retain their rights.
Modifications: selected the local polynomial dependencies, ported to Lean 4.36,
isolated the namespace, replaced the group equivalence by two injections,
renamed the type III* constructor and retained the residue cardinality
comparison alongside the polynomial.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Elliptic L-series under a number field isomorphism

* `transport_coefficients` identifies the two integer arithmetic functions.
* `transport` identifies their Dirichlet series at every complex argument.
* `EllipticLSeries.of_models` reduces a predicate on these functions to number
  fields inside the fixed algebraic closure of the rationals.
* `analytic_of_model` and `meromorphic_of_model` have an explicit hypothesis
  `EntireOnModels`. This file does not assume modularity or add axioms.

The labelled local calculations are adapted from the eight named modules of
constantterm/gln. The prime reindexing and the global comparison follow below.
-/

/- AbelianVarieties.EllipticCurves.Defs -/

namespace EllipticLSeries
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
noncomputable section

section Tate
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

inductive Kodaira
  | I (n : ℕ) | II | III | IV | Istar (n : ℕ) | IVstar | IIIstar | IIstar

def Kodaira.components : Kodaira → ℕ
  | .I 0 => 1 | .I (n + 1) => n + 1 | .II => 1 | .III => 2 | .IV => 3
  | .Istar n => n + 5 | .IVstar => 7 | .IIIstar => 8 | .IIstar => 9

def redPoly (a b c d : R) : (ResidueField R)[X] :=
  (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).map (residue R)

inductive Tate (π : R) : WeierstrassCurve R → Kodaira → ℕ → Prop
  | good (V) : ¬π ∣ V.Δ → Tate π V (.I 0) 1
  | mult (V n) : π ∣ V.a₃ → π ∣ V.a₄ → π ∣ V.a₆ → ¬π ∣ V.b₂ → π ^ n ∣ V.Δ → ¬π ^ (n + 1) ∣ V.Δ →
      Tate π V (.I n) (if (redPoly 0 1 V.a₁ (-V.a₂)).Splits then n else if Odd n then 1 else 2)
  | two (V) : π ∣ V.a₃ → π ∣ V.a₄ → π ∣ V.a₆ → π ∣ V.b₂ → ¬π ^ 2 ∣ V.a₆ → Tate π V .II 1
  | three (V) : π ∣ V.a₃ → π ∣ V.a₄ → π ^ 2 ∣ V.a₆ → π ∣ V.b₂ → ¬π ^ 3 ∣ V.b₈ → Tate π V .III 2
  | four (V a₃ a₆) : V.a₃ = π * a₃ → π ∣ V.a₄ → V.a₆ = π ^ 2 * a₆ → π ∣ V.b₂ → π ^ 3 ∣ V.b₈ →
      ¬π ^ 3 ∣ V.b₆ → Tate π V .IV (if (redPoly 0 1 a₃ (-a₆)).Splits then 3 else 1)
  | star0 (a₁ a₂ a₃ a₄ a₆) : (redPoly 1 a₂ a₄ a₆).Separable →
      Tate π ⟨π * a₁, π * a₂, π ^ 2 * a₃, π ^ 2 * a₄, π ^ 3 * a₆⟩ (.Istar 0)
        (1 + (redPoly 1 a₂ a₄ a₆).roots.card)
  | starOdd (k a₁ a₂ a₃ a₄ a₆) : ¬π ∣ a₂ → (redPoly 0 1 a₃ (-a₆)).Separable →
      Tate π ⟨π * a₁, π * a₂, π ^ (k + 2) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 4) * a₆⟩
        (.Istar (2 * k + 1)) (if (redPoly 0 1 a₃ (-a₆)).Splits then 4 else 2)
  | starEven (k a₁ a₂ a₃ a₄ a₆) : ¬π ∣ a₂ → (redPoly 0 a₂ a₄ a₆).Separable →
      Tate π ⟨π * a₁, π * a₂, π ^ (k + 3) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 5) * a₆⟩
        (.Istar (2 * k + 2)) (if (redPoly 0 a₂ a₄ a₆).Splits then 4 else 2)
  | fourStar (a₁ a₂ a₃ a₄ a₆) : (redPoly 0 1 a₃ (-a₆)).Separable →
      Tate π ⟨π * a₁, π ^ 2 * a₂, π ^ 2 * a₃, π ^ 3 * a₄, π ^ 4 * a₆⟩ .IVstar
        (if (redPoly 0 1 a₃ (-a₆)).Splits then 3 else 1)
  | threeStar (a₁ a₂ a₃ a₄ a₆) : ¬π ∣ a₄ →
      Tate π ⟨π * a₁, π ^ 2 * a₂, π ^ 3 * a₃, π ^ 3 * a₄, π ^ 5 * a₆⟩ .IIIstar 2
  | twoStar (a₁ a₂ a₃ a₄ a₆) : ¬π ∣ a₆ →
      Tate π ⟨π * a₁, π ^ 2 * a₂, π ^ 3 * a₃, π ^ 4 * a₄, π ^ 5 * a₆⟩ .IIstar 1
  | change (V T c) (γ : VariableChange R) : Tate π (γ • V) T c → Tate π V T c
  | rescale (a₁ a₂ a₃ a₄ a₆ T c) : Tate π ⟨a₁, a₂, a₃, a₄, a₆⟩ T c →
      Tate π ⟨π * a₁, π ^ 2 * a₂, π ^ 3 * a₃, π ^ 4 * a₄, π ^ 6 * a₆⟩ T c

end Tate

end
end EllipticLSeries
/- AbelianVarieties.EllipticCurves.ExtensionFieldPoints -/

namespace EllipticLSeries
open WeierstrassCurve Polynomial
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : WeierstrassCurve K}

@[scoped simp] lemma baseChange_a {R : Type*} [CommRing R] [Algebra R K] (V : WeierstrassCurve R) :
    (V.baseChange K).a₁ = algebraMap R K V.a₁ ∧ (V.baseChange K).a₂ = algebraMap R K V.a₂ ∧
      (V.baseChange K).a₃ = algebraMap R K V.a₃ ∧ (V.baseChange K).a₄ = algebraMap R K V.a₄ ∧
      (V.baseChange K).a₆ = algebraMap R K V.a₆ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

scoped instance instIsEllipticMinimal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] : (W.minimal R).IsElliptic :=
  inferInstanceAs (_ • W).IsElliptic

scoped instance instIsEllipticBaseChange_abelianVarieties [W.IsElliptic] :
    (W.baseChange F).IsElliptic := inferInstanceAs (W.map _).IsElliptic

lemma exists_pow_eq [PerfectField K] {p : ℕ} (hp : p.Prime) (h : (p : K) = 0) (a : K) :
    ∃ s, s ^ p = a :=
  have := (CharP.charP_iff_prime_eq_zero hp).2 h
  have : ExpChar K p := .prime hp
  surjective_frobenius K p a

section
variable {A : Type*} [CommRing A]

def nodeX (W : WeierstrassCurve A) : A := 18 * W.b₆ - W.b₂ * W.b₄

def nodeY (W : WeierstrassCurve A) : A :=
  W.b₂ * (W.a₁ * W.a₄ - 2 * W.a₂ * W.a₃) + 3 * (W.a₁ * (W.a₃ ^ 2 - 12 * W.a₆) + 8 * W.a₃ * W.a₄)

lemma node_eq {W : WeierstrassCurve A} {x y : A} (hx : nodeX W = W.c₄ * x)
    (hy : nodeY W = W.c₄ * y) :
    let W₀ := (⟨1, x, 0, y⟩ : VariableChange A) • W
    W.c₄ * W₀.a₃ = 0 ∧ W.c₄ ^ 2 * W₀.a₄ = -36 * W.Δ ∧ W.c₄ ^ 3 * W₀.a₆ = W.c₆ * W.Δ := by
  have : W.c₄ * W.a₃ + W.a₁ * nodeX W + 2 * nodeY W = 0 ∧ W.c₄ ^ 2 * W.a₄ +
      W.c₄ * (2 * W.a₂ * nodeX W - W.a₁ * nodeY W) + 3 * nodeX W ^ 2 = -36 * W.Δ ∧
      W.c₄ ^ 3 * W.a₆ + W.c₄ ^ 2 * (W.a₄ * nodeX W - W.a₃ * nodeY W) + W.c₄ * (W.a₂ * nodeX W ^ 2 -
      nodeY W ^ 2 - W.a₁ * nodeX W * nodeY W) + nodeX W ^ 3 = W.c₆ * W.Δ := by
    simp only [nodeX, nodeY, Δ, c₄, c₆, b₂, b₄, b₆, b₈]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [hx, hy] at this
  simp only [variableChange_def, inv_one, Units.val_one]
  exact ⟨by linear_combination this.1, by linear_combination this.2.1,
    by linear_combination this.2.2⟩
end

theorem exists_singular [PerfectField K] (h : W.Δ = 0) :
    ∃ x y, W.toAffine.Equation x y ∧ ¬W.toAffine.Nonsingular x y := by
  suffices ∃ x y, W.toAffine.Equation x y ∧ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 ∧
      2 * y + W.a₁ * x + W.a₃ = 0 from
    have ⟨x, y, h, h'⟩ := this
    ⟨x, y, h, by simp [Affine.nonsingular_iff', h']⟩
  simp only [Affine.equation_iff]
  obtain h₄ | h₄ := ne_or_eq W.c₄ 0
  · obtain ⟨x, hx⟩ := mul_left_surjective₀ h₄ (nodeX W)
    obtain ⟨y, hy⟩ := mul_left_surjective₀ h₄ (nodeY W)
    have := node_eq hx.symm hy.symm
    simp [h, h₄, variableChange_def] at this
    exact ⟨x, y, by linear_combination -this.2.2, by linear_combination -this.2.1,
      by linear_combination this.1⟩
  by_cases h2 : (2 : K) = 0
  · simp only [c₄, Δ, b₂, b₄, b₆, b₈] at h h₄
    obtain ⟨x, hx⟩ := exists_pow_eq Nat.prime_two h2 W.a₄
    obtain ⟨y, hy⟩ := exists_pow_eq Nat.prime_two h2 (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have : W.a₁ = 0 := pow_eq_zero_iff four_ne_zero |>.1 (by grind)
    have : W.a₃ = 0 := pow_eq_zero_iff four_ne_zero |>.1 (by grind)
    exact ⟨x, y, by grind⟩
  suffices ∃ x, 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 ∧
      6 * x ^ 2 + W.b₂ * x + W.b₄ = 0 by
    obtain ⟨x, h₁, h₂⟩ := this
    obtain ⟨y, hy⟩ := mul_left_surjective₀ h2 (-(W.a₁ * x + W.a₃))
    simp only [b₂, b₄, b₆] at h₁ h₂
    exact ⟨x, y, mul_left_cancel₀ (pow_ne_zero 2 h2) (by grind), mul_left_cancel₀ h2 (by grind),
      by grind⟩
  have h₆ : W.c₆ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by grind [W.c_relation])
  simp only [c₄, c₆, Δ] at h h₄ h₆
  by_cases h3 : (3 : K) = 0
  · obtain ⟨x, hx⟩ := exists_pow_eq Nat.prime_three h3 (-W.b₆)
    have : W.b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by grind)
    have : W.b₄ = 0 := pow_eq_zero_iff three_ne_zero |>.1 (by grind)
    exact ⟨x, by grind⟩
  have h6 := mul_ne_zero h2 h3
  obtain ⟨x, hx⟩ := mul_left_surjective₀ (mul_ne_zero h2 h6) (-W.b₂)
  exact ⟨x, mul_left_cancel₀ (pow_ne_zero 3 h6) (by grind),
    mul_left_cancel₀ (pow_ne_zero 3 h6) (by grind)⟩

end EllipticLSeries

/- AbelianVarieties.EllipticCurves.TateAlgorithmTermination -/

namespace EllipticLSeries
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

def Scales {A : Type*} [CommRing A] (u r s t : A) (V W : WeierstrassCurve A) : Prop :=
  u * W.a₁ = V.a₁ + 2 * s ∧ u ^ 2 * W.a₂ = V.a₂ - s * V.a₁ + 3 * r - s ^ 2 ∧
  u ^ 3 * W.a₃ = V.a₃ + r * V.a₁ + 2 * t ∧
  u ^ 4 * W.a₄ = V.a₄ - s * V.a₃ + 2 * r * V.a₂ - (t + r * s) * V.a₁ + 3 * r ^ 2 - 2 * s * t ∧
  u ^ 6 * W.a₆ = V.a₆ + r * V.a₄ + r ^ 2 * V.a₂ + r ^ 3 - t * V.a₃ - t ^ 2 - r * t * V.a₁

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma smul_a (γ : VariableChange R) (V : WeierstrassCurve R) :
    Scales ↑γ.u γ.r γ.s γ.t V (γ • V) := by
  simp [Scales, variableChange_def, ← mul_assoc, ← mul_pow]

lemma isLocalHom_of (hπ : Irreducible π) {A : Type*} [CommRing A] {f : R →+* A}
    (h : ¬IsUnit (f π)) : IsLocalHom f :=
  ⟨fun _ ha => by_contra fun h' => h (isUnit_of_dvd_unit
    (map_dvd f (Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ h'))) ha)⟩

lemma dvd_iff_residue (hπ : Irreducible π) {r : R} : π ∣ r ↔ residue R r = 0 := by
  rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]

lemma exists_shear [PerfectField (ResidueField R)] (hπ : Irreducible π) (h : π ∣ V.b₂) :
    ∃ s : R, π ∣ V.a₁ + 2 * s ∧ π ∣ V.a₂ - s * V.a₁ - s ^ 2 := by
  simp only [dvd_iff_residue hπ, b₂, map_add, map_sub, map_mul, map_pow, map_ofNat] at h ⊢
  refine (residue_surjective.exists (p := fun s => _ + 2 * s = 0 ∧ _ - s * _ - s ^ 2 = 0)).1 ?_
  by_cases h2 : (2 : ResidueField R) = 0
  · obtain ⟨s, hs⟩ := exists_pow_eq Nat.prime_two h2 (residue R V.a₂)
    have : residue R V.a₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by grind)
    exact ⟨s, by grind⟩
  obtain ⟨s, hs⟩ := mul_left_surjective₀ h2 (-residue R V.a₁)
  exact ⟨s, by grind, mul_left_cancel₀ (pow_ne_zero 2 h2) (by grind)⟩

lemma exists_double_root [PerfectField (ResidueField R)] (hπ : Irreducible π) {a b c d : R}
    (h0 : ¬π ∣ a ∨ ¬π ∣ b) (h : ¬(redPoly a b c d).Separable) : ∃ z e f : R,
      a * z ^ 3 + b * z ^ 2 + c * z + d = π * e ∧ 3 * a * z ^ 2 + 2 * b * z + c = π * f := by
  have p0 : redPoly a b c d ≠ 0 := fun e => h0.elim
    (· ((dvd_iff_residue hπ).2 (by simpa [redPoly, coeff_X] using congrArg (fun p : (ResidueField R)[X] => p.coeff 3) e)))
    (· ((dvd_iff_residue hπ).2 (by simpa [redPoly, coeff_X] using congrArg (fun p : (ResidueField R)[X] => p.coeff 2) e)))
  rw [PerfectField.separable_iff_squarefree, squarefree_iff_irreducible_sq_not_dvd_of_ne_zero p0]
    at h
  push Not at h
  obtain ⟨g, hg, hd⟩ := h
  have d3 : (redPoly a b c d).natDegree ≤ 3 := natDegree_map_le.trans (by compute_degree)
  have := natDegree_mul hg.ne_zero hg.ne_zero ▸ natDegree_le_of_dvd hd p0
  obtain ⟨z, hz⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).2
    (show g.natDegree = 1 by have := hg.natDegree_pos; omega))
  obtain ⟨z, rfl⟩ := residue_surjective z
  obtain ⟨k, hk⟩ := hd
  obtain ⟨e, he⟩ := (dvd_iff_residue hπ (r := a * z ^ 3 + b * z ^ 2 + c * z + d)).2
    (by simpa [redPoly, hz.eq_zero] using congrArg (eval (residue R z)) hk)
  obtain ⟨f, hf⟩ := (dvd_iff_residue hπ (r := 3 * a * z ^ 2 + 2 * b * z + c)).2 (by
    have := congrArg (fun p => eval (residue R z) (derivative p)) hk
    simp [redPoly, hz.eq_zero, map_ofNat] at this ⊢
    linear_combination this)
  exact ⟨z, e, f, he, hf⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma dvd_Δ {d : R} (h₃ : d ∣ V.a₃) (h₄ : d ∣ V.a₄) (h₆ : d ∣ V.a₆) : d ∣ V.Δ := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at *
  simp [Δ, b₂, b₄, b₆, b₈, *]

lemma dvd_b₈_iff (hπ : Irreducible π) {a₁ a₂ a₃ a₄ a₆ : R} :
    π ^ 3 ∣ b₈ ⟨π * a₁, π * a₂, π * a₃, π * a₄, π ^ 2 * a₆⟩ ↔ π ∣ a₄ := by
  rw [show b₈ _ = π ^ 3 * (π * a₁ ^ 2 * a₆ + 4 * a₂ * a₆ - a₁ * a₃ * a₄ + a₂ * a₃ ^ 2) -
      π ^ 2 * a₄ ^ 2 by simp only [b₈]; ring, dvd_sub_right (dvd_mul_right ..), pow_succ π 2,
    mul_dvd_mul_iff_left (pow_ne_zero 2 hπ.ne_zero), hπ.prime.dvd_pow_iff_dvd two_ne_zero]

variable (π V) in
def Stops (n : ℕ) : Prop := ¬π ^ n ∣ V.Δ → ∃ T c, Tate π V T c

lemma Stops.shift {n} (r s t : R) {V'} (h : Stops π V' n)
    (e : (⟨1, r, s, t⟩ : VariableChange R) • V = V') : Stops π V n := fun hV =>
  have ⟨T, c, h⟩ := h (by simpa [← e, variableChange_Δ])
  ⟨T, c, .change _ _ _ _ (e ▸ h)⟩

section
variable [PerfectField (ResidueField R)] (hπ : Irreducible π) {n : ℕ}
include hπ

lemma stops_y {k a₁ a₂ a₃ a₄ a₆} (hs : ¬(redPoly 0 1 a₃ (-a₆)).Separable) (h : ∀ a₃ a₄ a₆,
    Stops π ⟨π * a₁, a₂, π ^ (k + 3) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 5) * a₆⟩ n) :
    Stops π ⟨π * a₁, a₂, π ^ (k + 2) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 4) * a₆⟩ n := by
  obtain ⟨z, e, f, he, hf⟩ := exists_double_root hπ (.inr hπ.not_dvd_one) hs
  refine (h f (a₄ - z * a₁) (-e)).shift 0 0 (π ^ (k + 2) * z) ?_
  ext <;> simp [variableChange_def]
  exacts [by linear_combination π ^ (k + 2) * hf, by ring,
    by linear_combination -π ^ (2 * k + 4) * he]

omit [PerfectField (ResidueField R)] hπ in
lemma stops_x {k a₁ a₂ a₃ a₄ a₆ z e f} (he : π ^ k * z ^ 3 + a₂ * z ^ 2 + a₄ * z + a₆ = π * e)
    (hf : 3 * π ^ k * z ^ 2 + 2 * a₂ * z + a₄ = π * f) (h : ∀ a₃, Stops π ⟨π * a₁,
      π * (a₂ + 3 * π ^ k * z), π ^ (k + 2) * a₃, π ^ (k + 3) * f, π ^ (2 * k + 4) * e⟩ n) :
    Stops π ⟨π * a₁, π * a₂, π ^ (k + 2) * a₃, π ^ (k + 2) * a₄, π ^ (2 * k + 3) * a₆⟩ n := by
  refine (h (a₃ + z * a₁)).shift (π ^ (k + 1) * z) 0 0 ?_
  ext <;> simp [variableChange_def]
  exacts [by ring, by ring, by linear_combination π ^ (k + 2) * hf,
    by linear_combination π ^ (2 * k + 3) * he]

lemma stops_star (m : ℕ) : ∀ k a₁ a₂ a₃ a₄ a₆, n ≤ k + m → ¬π ∣ a₂ →
    Stops π ⟨π * a₁, π * a₂, π ^ (k + 2) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 4) * a₆⟩ n := by
  induction m with
  | zero =>
    refine fun k _ _ _ _ _ hk _ h => (h (dvd_Δ ?_ ?_ ?_)).elim <;>
      exact (pow_dvd_pow π (by omega)).mul_right _
  | succ m ih =>
    intro k a₁ a₂ a₃ a₄ a₆ hk h₂
    refine (em _).elim (fun h _ => ⟨_, _, .starOdd _ _ _ _ _ _ h₂ h⟩) fun h =>
      stops_y hπ h fun a₃ a₄ a₆ => (em _).elim (fun h _ => ⟨_, _, .starEven _ _ _ _ _ _ h₂ h⟩) fun h => ?_
    obtain ⟨z, e, f, he, hf⟩ := exists_double_root hπ (.inr h₂) h
    exact stops_x (k := k + 1) (z := z) (e := e + π ^ k * z ^ 3) (f := f + 3 * π ^ k * z ^ 2)
      (by linear_combination he) (by linear_combination hf) fun _ => ih _ _ _ _ _ _ (by omega)
        fun ⟨c, hc⟩ => h₂ ⟨c - 3 * π ^ k * z, by linear_combination hc⟩

lemma stops_six (ih : ∀ V, Stops π V n) (a₁ a₂ a₃ a₄ a₆) :
    Stops π ⟨π * a₁, π * a₂, π ^ 2 * a₃, π ^ 2 * a₄, π ^ 3 * a₆⟩ (n + 1) := by
  refine (em _).elim (fun h _ => ⟨_, _, .star0 _ _ _ _ _ h⟩) fun h => ?_
  obtain ⟨z, e, f, he, hf⟩ := exists_double_root hπ (.inl hπ.not_dvd_one) h
  refine stops_x (k := 0) (z := z) (by rwa [pow_zero]) (by rwa [pow_zero]) fun a₃ =>
    (em _).elim (fun ⟨a₂, h⟩ => ?_) (stops_star hπ _ 0 _ _ _ _ _ (zero_add _).ge)
  rw [h, ← mul_assoc, ← sq]
  refine (em _).elim (fun h _ => ⟨_, _, .fourStar _ _ _ _ _ h⟩) fun h =>
    stops_y (k := 0) hπ h fun a₃ a₄ a₆ hΔ => ?_
  by_cases! h₄ : ¬π ∣ a₄
  · exact ⟨_, _, .threeStar _ _ _ _ _ h₄⟩
  obtain ⟨a₄, rfl⟩ := h₄
  rw [← mul_assoc, ← pow_succ] at hΔ ⊢
  by_cases! h₆ : ¬π ∣ a₆
  · exact ⟨_, _, .twoStar _ _ _ _ _ h₆⟩
  obtain ⟨a₆, rfl⟩ := h₆
  rw [← mul_assoc, ← pow_succ] at hΔ ⊢
  obtain ⟨T, c, h⟩ := ih ⟨a₁, a₂, a₃, a₄, a₆⟩ fun ⟨c, hc⟩ => hΔ ⟨π ^ 11 * c, by
    simp only [Δ, b₂, b₄, b₆, b₈] at hc ⊢
    linear_combination π ^ 12 * hc⟩
  exact ⟨T, c, .rescale _ _ _ _ _ _ _ h⟩

lemma stops_three (ih : ∀ V, Stops π V n) (a₁ a₂ a₃ a₄ a₆) :
    Stops π ⟨π * a₁, π * a₂, π * a₃, π * a₄, π * a₆⟩ (n + 1) := by
  have hb (a₄ a₆) : π ∣ b₂ ⟨π * a₁, π * a₂, π * a₃, a₄, a₆⟩ :=
    ⟨π * a₁ ^ 2 + 4 * a₂, by simp only [b₂]; ring⟩
  refine (em _).elim (fun h₆ => ?_) fun h _ =>
    ⟨_, _, .two _ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ (hb _ _) h⟩
  refine (em _).elim (fun h₈ => ?_) fun h _ => ⟨_, _, .three _ ⟨_, rfl⟩ ⟨_, rfl⟩ h₆ (hb _ _) h⟩
  obtain ⟨a₆, h₆ : π * _ = _⟩ := h₆
  rw [h₆] at h₈ ⊢
  refine (em _).elim (fun ⟨d, hd⟩ => ?_) fun h _ =>
    ⟨_, _, .four _ _ _ rfl ⟨_, rfl⟩ rfl (hb _ _) h₈ h⟩
  simp only [b₆] at hd
  obtain ⟨a₄, rfl⟩ := (dvd_b₈_iff hπ).1 h₈
  obtain ⟨s, ⟨f, hf⟩, e, he⟩ := exists_shear (V := ⟨a₃, a₆, 0, 0, 0⟩) hπ
    ⟨d, mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) (by simp only [b₂]; linear_combination hd)⟩
  refine (stops_six hπ ih a₁ a₂ f (a₄ - s * a₁) e).shift 0 0 (π * s) ?_
  ext <;> simp [variableChange_def]
  exacts [by linear_combination π * hf, by ring, by linear_combination π ^ 2 * he]

lemma stops (n : ℕ) : ∀ V, Stops π V n := by
  induction n with
  | zero => exact fun V h => (h (by simp)).elim
  | succ n ih =>
    suffices h : ∀ V : WeierstrassCurve R, π ∣ V.a₃ → π ∣ V.a₄ → π ∣ V.a₆ → Stops π V (n + 1) by
      refine fun V => (em _).elim (fun hΔ => ?_) fun h _ => ⟨_, _, .good _ h⟩
      obtain ⟨x, y, he, hs⟩ := exists_singular (W := V.map (residue R))
        (by rwa [map_Δ, ← dvd_iff_residue hπ])
      obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (residue_surjective x) (residue_surjective y)
      simp only [Affine.nonsingular_iff', he, true_and, not_or, not_not] at hs
      rw [Affine.equation_iff] at he
      refine (h _ ?_ ?_ ?_).shift x 0 y rfl <;>
        simp [dvd_iff_residue hπ, variableChange_def, map_ofNat] at he hs ⊢
      exacts [by linear_combination hs.2, by linear_combination -hs.1, by linear_combination -he]
    intro V h₃ h₄ h₆
    refine (em _).elim (fun hb => ?_) fun hb hΔ => ⟨_, _, .mult V _ h₃ h₄ h₆ hb
      (pow_multiplicity_dvd _ _) (FiniteMultiplicity.not_pow_dvd_of_multiplicity_lt ⟨n, hΔ⟩
        (Nat.lt_succ_self _))⟩
    obtain ⟨s, ⟨a₁, h₁⟩, a₂, h₂⟩ := exists_shear hπ hb
    obtain ⟨⟨a₃, h₃⟩, ⟨a₄, h₄⟩, a₆, h₆⟩ := And.intro h₃ (And.intro h₄ h₆)
    refine (stops_three hπ ih a₁ a₂ a₃ (a₄ - s * a₃) a₆).shift 0 s 0 ?_
    ext <;> simp [variableChange_def, *]
    ring

end

theorem tate_exists [PerfectField (ResidueField R)] (hπ : Irreducible π) (h : V.Δ ≠ 0) :
    ∃ T c, Tate π V T c :=
  have ⟨_, h⟩ := FiniteMultiplicity.of_prime_left hπ.prime h
  stops hπ _ V h

end EllipticLSeries

/- AbelianVarieties.EllipticCurves.TateBadReductionPoints -/

namespace EllipticLSeries
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

variable (R K) in
noncomputable abbrev val := (IsDiscreteValuationRing.maximalIdeal R).valuation K
lemma nonsingular_smul (W : WeierstrassCurve K) (γ : VariableChange K) {x y : K}
    (h : (γ • W).toAffine.Nonsingular x y) :
    W.toAffine.Nonsingular (γ.u ^ 2 * x + γ.r) (γ.u ^ 3 * y + γ.u ^ 2 * γ.s * x + γ.t) := by
  have hu := γ.u.ne_zero
  simp only [Affine.nonsingular_iff', Affine.equation_iff, ← not_and_or, variableChange_def,
    Units.val_inv_eq_inv_val, ne_eq] at h ⊢
  refine ⟨?_, fun ⟨h₁, h₂⟩ => h.2 ⟨?_, ?_⟩⟩
  · have := h.1
    field_simp at this
    linear_combination this
  · field_simp
    linear_combination h₁ + γ.s * h₂
  · field_simp
    linear_combination h₂

lemma val_lt_one (hπ : Irreducible π) {r : R} : val R K (algebraMap R K r) < 1 ↔ π ∣ r := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem, ← Ideal.mem_span_singleton,
    ← hπ.maximalIdeal_eq]
  rfl

lemma mem_val {x : K} : x ∈ (val R K).integer ↔ ∃ r, x = algebraMap R K r :=
  ⟨fun h => (IsDiscreteValuationRing.exists_lift_of_le_one h).imp fun _ => Eq.symm,
    fun ⟨_, h⟩ => h ▸ IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _⟩

end EllipticLSeries
/- AbelianVarieties.EllipticCurves.CoordinateScaling -/

namespace EllipticLSeries
open WeierstrassCurve Polynomial IsLocalRing
variable {R A : Type*} [CommRing R] [CommRing A]

section Laws
variable {u r s t : A} {V W : WeierstrassCurve A}

lemma scales_iff : Scales u r s t V W ↔ (⟨1, r, s, t⟩ : VariableChange A) • V =
    ⟨u * W.a₁, u ^ 2 * W.a₂, u ^ 3 * W.a₃, u ^ 4 * W.a₄, u ^ 6 * W.a₆⟩ := by
  simp [Scales, variableChange_def, eq_comm]

lemma Scales.eq (h : Scales u r s t V W) : V = (⟨1, -r, -s, r * s - t⟩ : VariableChange A) •
    ⟨u * W.a₁, u ^ 2 * W.a₂, u ^ 3 * W.a₃, u ^ 4 * W.a₄, u ^ 6 * W.a₆⟩ := by
  rw [← scales_iff.1 h]
  ext <;> simp [variableChange_def] <;> ring

lemma Scales.Δ (h : Scales u r s t V W) : u ^ 12 * W.Δ = V.Δ := by
  rw [h.eq, variableChange_Δ]
  simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

lemma Scales.c₄ (h : Scales u r s t V W) : u ^ 4 * W.c₄ = V.c₄ := by
  rw [h.eq, variableChange_c₄]
  simp [WeierstrassCurve.c₄, b₂, b₄]
  ring

lemma Scales.b (h : Scales u r s t V W) :
    V.b₂ = u ^ 2 * W.b₂ - 12 * r ∧ V.b₄ = u ^ 4 * W.b₄ - r * u ^ 2 * W.b₂ + 6 * r ^ 2 ∧
    V.b₆ = u ^ 6 * W.b₆ - 2 * r * u ^ 4 * W.b₄ + r ^ 2 * u ^ 2 * W.b₂ - 4 * r ^ 3 ∧
    V.b₈ = u ^ 8 * W.b₈ - 3 * r * u ^ 6 * W.b₆ + 3 * r ^ 2 * u ^ 4 * W.b₄ - r ^ 3 * u ^ 2 * W.b₂ +
      3 * r ^ 4 := by
  rw [h.eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [variableChange_def, b₂, b₄, b₆, b₈] <;> ring

lemma Scales.monic (h : Scales u r s t V W) :
    r ^ 4 = V.b₄ * r ^ 2 + (u ^ 6 * W.b₆ + 2 * V.b₆) * r + (V.b₈ - u ^ 8 * W.b₈) := by
  linear_combination -h.b.2.2.2 - 2 * r * h.b.2.2.1 - r ^ 2 * h.b.2.1

lemma Scales.map (h : Scales u r s t V W) (g : A →+* R) :
    Scales (g u) (g r) (g s) (g t) (V.map g) (W.map g) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  apply_fun g at h₁ h₂ h₃ h₄ h₆
  simp_all [Scales, map_ofNat]

variable [IsDomain A] [IsIntegrallyClosed A]

lemma dvd_of_monic {u z : A} (hu : u ≠ 0) (a b c d : A)
    (h : z ^ 4 = a * u * z ^ 3 + b * u ^ 2 * z ^ 2 + c * u ^ 3 * z + d * u ^ 4) : u ∣ z := by
  have hu' : algebraMap A (FractionRing A) u ≠ 0 := by simpa using hu
  have : IsIntegral A (algebraMap A (FractionRing A) z / algebraMap A _ u) := by
    refine ⟨X ^ 4 - (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d), by monicity!, ?_⟩
    have := congrArg (algebraMap A (FractionRing A)) h
    simp [field] at this ⊢
    linear_combination this
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨y, IsFractionRing.injective A (FractionRing A) (by rw [map_mul, hy]; field_simp)⟩

lemma Scales.cancel {ς : A} (hς : ς ≠ 0) (h : Scales (ς * u) r s t
    ⟨ς * V.a₁, ς ^ 2 * V.a₂, ς ^ 3 * V.a₃, ς ^ 4 * V.a₄, ς ^ 6 * V.a₆⟩ W) :
    ∃ r₁ s₁ t₁, r = ς ^ 2 * r₁ ∧ s = ς * s₁ ∧ t = ς ^ 3 * t₁ ∧ Scales u r₁ s₁ t₁ V W := by
  obtain ⟨r, rfl⟩ := dvd_of_monic (pow_ne_zero 2 hς) (z := r) 0 V.b₄ (2 * V.b₆ + u ^ 6 * W.b₆)
    (V.b₈ - u ^ 8 * W.b₈) (by rw [h.monic]; simp only [b₄, b₆, b₈]; ring)
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨s, rfl⟩ := dvd_of_monic hς (z := s) (-V.a₁) (V.a₂ + 3 * r - u ^ 2 * W.a₂) 0 0
    (by linear_combination s ^ 2 * h₂)
  obtain ⟨t, rfl⟩ := dvd_of_monic (pow_ne_zero 3 hς) (z := t) (-V.a₃ - r * V.a₁)
    (V.a₆ + r * V.a₄ + r ^ 2 * V.a₂ + r ^ 3 - u ^ 6 * W.a₆) 0 0 (by linear_combination t ^ 2 * h₆)
  exact ⟨r, s, t, rfl, rfl, rfl, mul_left_cancel₀ hς (by linear_combination h₁),
    mul_left_cancel₀ (pow_ne_zero 2 hς) (by linear_combination h₂),
    mul_left_cancel₀ (pow_ne_zero 3 hς) (by linear_combination h₃),
    mul_left_cancel₀ (pow_ne_zero 4 hς) (by linear_combination h₄),
    mul_left_cancel₀ (pow_ne_zero 6 hς) (by linear_combination h₆)⟩

end Laws
end EllipticLSeries
/- AbelianVarieties.EllipticCurves.TateKodairaType -/

namespace EllipticLSeries
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical nonZeroDivisors
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

variable (π V) in
def Reach (i j k l m : ℕ) : Prop := ∃ γ : VariableChange R, π ^ i ∣ (γ • V).a₁ ∧
  π ^ j ∣ (γ • V).a₂ ∧ π ^ k ∣ (γ • V).a₃ ∧ π ^ l ∣ (γ • V).a₄ ∧ π ^ m ∣ (γ • V).a₆

variable (π V) in
def Depth (e : ℕ) : Prop :=
  Reach π V ((e + 11) / 12) ((2 * e + 11) / 12) ((3 * e + 11) / 12) ((4 * e + 11) / 12)
    ((6 * e + 11) / 12)

variable (π V) in
def Star (n : ℕ) : Prop := Reach π V 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3)

def Kodaira.depth : Kodaira → ℕ
  | .I _ => 0 | .II => 2 | .III => 3 | .IV => 4 | .Istar _ => 6 | .IVstar => 8 | .IIIstar => 9
  | .IIstar => 10

variable (π V) in
def IsType (T : Kodaira) : Prop := Depth π V T.depth ∧ ¬Depth π V (T.depth + 1) ∧
  ∀ n, (T = .I n → π ^ n ∣ V.Δ ∧ ¬π ^ (n + 1) ∣ V.Δ) ∧
    (T = .Istar n → Star π V n ∧ ¬Star π V (n + 1))

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma Reach.mono {i j k l m i' j' k' l' m' : ℕ} (h : Reach π V i j k l m) (hi : i' ≤ i)
    (hj : j' ≤ j) (hk : k' ≤ k) (hl : l' ≤ l) (hm : m' ≤ m) : Reach π V i' j' k' l' m' :=
  have ⟨γ, h₁, h₂, h₃, h₄, h₆⟩ := h
  ⟨γ, (pow_dvd_pow π hi).trans h₁, (pow_dvd_pow π hj).trans h₂, (pow_dvd_pow π hk).trans h₃,
    (pow_dvd_pow π hl).trans h₄, (pow_dvd_pow π hm).trans h₆⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma Depth.mono {e e' : ℕ} (h : Depth π V e) (he : e' ≤ e) : Depth π V e' := by
  apply Reach.mono h <;> omega

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma Star.mono {n n' : ℕ} (h : Star π V n) (hn : n' ≤ n) : Star π V n' := by
  apply Reach.mono h <;> omega

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma reach_smul {i j k l m : ℕ} (γ : VariableChange R) :
    Reach π (γ • V) i j k l m ↔ Reach π V i j k l m :=
  ⟨fun ⟨δ, h⟩ => ⟨δ * γ, mul_smul δ γ V ▸ h⟩,
    fun ⟨δ, h⟩ => ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma isType_smul {T} (γ : VariableChange R) : IsType π (γ • V) T ↔ IsType π V T := by
  simp only [IsType, Depth, Star, reach_smul, variableChange_Δ, ← Units.val_pow_eq_pow_val,
    Units.dvd_mul_left]

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma IsType.not_depth {T} (h : IsType π V T) : ¬Depth π V 12 := fun h' =>
  h.2.1 (h'.mono (by cases T <;> simp [Kodaira.depth]))

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma IsType.unique {T T'} (h : IsType π V T) (h' : IsType π V T') : T = T' := by
  have key {p : ℕ → Prop} (hp : ∀ {a b}, p a → b ≤ a → p b) {a b} (ha : p a ∧ ¬p (a + 1))
      (hb : p b ∧ ¬p (b + 1)) : a = b :=
    le_antisymm (not_lt.1 fun h => hb.2 (hp ha.1 h)) (not_lt.1 fun h => ha.2 (hp hb.1 h))
  have e := key Depth.mono ⟨h.1, h.2.1⟩ ⟨h'.1, h'.2.1⟩
  cases T <;> cases T' <;> simp only [Kodaira.depth, reduceCtorEq] at e ⊢ <;> try omega
  · exact congrArg _ (key (p := (π ^ · ∣ V.Δ)) (fun h l => (pow_dvd_pow π l).trans h)
      ((h.2.2 _).1 rfl) ((h'.2.2 _).1 rfl))
  · exact congrArg _ (key Star.mono ((h.2.2 _).2 rfl) ((h'.2.2 _).2 rfl))

theorem exists_smul_of_not_depth (hπ : Irreducible π) {V' : WeierstrassCurve R}
    (h : ¬Depth π V 12) (h' : ¬Depth π V' 12) {γ : VariableChange K}
    (e : γ • V.baseChange K = V'.baseChange K) : ∃ δ : VariableChange R, δ • V = V' := by
  wlog hu : ∃ u : R, algebraMap R K u = γ.u generalizing V V' γ
  · obtain ⟨δ, rfl⟩ := this h' h (γ := γ⁻¹) (by rw [← e, inv_smul_smul]) (by
      simpa [VariableChange.inv_def] using!
        (ValuationRing.isInteger_or_isInteger R (γ.u : K)).resolve_left hu)
    exact ⟨δ⁻¹, inv_smul_smul ..⟩
  obtain ⟨u, hu⟩ := hu
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ {γ.r, γ.s, γ.t}
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, t, ht⟩ := And.intro (hd γ.r (by simp))
    (And.intro (hd γ.s (by simp)) (hd γ.t (by simp)))
  obtain ⟨r, s, t, -, -, -, k₁, k₂, k₃, k₄, k₆⟩ := Scales.cancel (u := u) (r := d * r) (s := s)
      (t := d ^ 2 * t) (V := V) (W := V') (nonZeroDivisors.coe_ne_zero d) (by
    obtain ⟨k₁, k₂, k₃, k₄, k₆⟩ := smul_a γ (V.baseChange K)
    simp only [e, ← hu, baseChange_a] at k₁ k₂ k₃ k₄ k₆
    simp only [Scales, ← (IsFractionRing.injective R K).eq_iff, map_add, map_sub, map_mul, map_pow,
      map_ofNat, hr, hs, ht, Algebra.smul_def]
    generalize algebraMap R K d = d
    exact ⟨by linear_combination d * k₁, by linear_combination d ^ 2 * k₂,
      by linear_combination d ^ 3 * k₃, by linear_combination d ^ 4 * k₄,
      by linear_combination d ^ 6 * k₆⟩)
  obtain ⟨u, rfl⟩ : IsUnit u := by
    by_contra hu
    obtain ⟨w, rfl⟩ : π ∣ u := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ hu)
    refine h ⟨⟨1, r, s, t⟩, ?_⟩
    simp only [variableChange_def, ← k₁, ← k₂, ← k₃, ← k₄, ← k₆]
    simp [mul_pow, mul_assoc]
  refine ⟨⟨u, r, s, t⟩, ?_⟩
  ext <;> simp [variableChange_def, ← k₁, ← k₂, ← k₃, ← k₄, ← k₆, ← mul_assoc, ← mul_pow]

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma rescale_smul (hπ : π ≠ 0) (a₁ a₂ a₃ a₄ a₆ : R) :
    (⟨.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ), 0, 0, 0⟩ :
      VariableChange K) • baseChange ⟨π * a₁, π ^ 2 * a₂, π ^ 3 * a₃, π ^ 4 * a₄, π ^ 6 * a₆⟩ K =
      baseChange ⟨a₁, a₂, a₃, a₄, a₆⟩ K := by
  have := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ
  ext <;> simp [variableChange_def, this]

lemma not_depth_of_isMinimal (hπ : Irreducible π) (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal R] : ¬Depth π (W.integralModel R) 12 := by
  rintro ⟨γ, ⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, ⟨a₄, h₄⟩, a₆, h₆⟩
  have e := rescale_smul (K := K) hπ.ne_zero a₁ a₂ a₃ a₄ a₆
  rw [← show γ • W.integralModel R = ⟨_, _, _, _, _⟩ from WeierstrassCurve.ext
    (h₁.trans (by simp)) h₂ h₃ h₄ h₆, baseChange, ← map_variableChange, ← baseChange,
    baseChange_integralModel_eq, ← mul_smul] at e
  have hI : WeierstrassCurve.IsIntegral R _ := ⟨_, e⟩
  have : IsIntegral R ((1 : VariableChange K) • W) := IsMinimal.val_Δ_maximal.1
  have lt : val R K (algebraMap R K π) ^ 12 < 1 :=
    pow_lt_one' ((val_lt_one hπ).2 dvd_rfl) (by norm_num)
  have u1 : val R K (algebraMap R K γ.u) = 1 := (mem_val.2 ⟨_, rfl⟩).eq_of_not_lt
    fun h => hπ.not_isUnit (isUnit_of_dvd_unit ((val_lt_one hπ).1 h) γ.u.isUnit)
  refine (IsMinimal.val_Δ_maximal (R := R) (W := W)).not_gt hI (Subtype.coe_lt_coe.1 ?_)
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
    variableChange_Δ, map_mul]
  refine lt_mul_of_one_lt_left (by simpa [zero_lt_iff] using W.isUnit_Δ.ne_zero) ?_
  simpa [VariableChange.mul_def, VariableChange.map, u1] using
    (one_lt_inv₀ (by simpa [zero_lt_iff] using hπ.ne_zero)).2 lt

section Ladder
variable (hπ : Irreducible π) {γ : VariableChange R} {d l m : ℕ} {a₁ a₂ a₃ a₄ a₆ : R}
include hπ

omit [IsDiscreteValuationRing R] in
lemma dvd_lead {n : ℕ} {a b u : R} (c : R) (e : u * a = π ^ n * (b + π * c))
    (h : π ^ (n + 1) ∣ a) : π ∣ b := by
  have := h.mul_left u
  rwa [e, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero),
    dvd_add_left (dvd_mul_right ..)] at this

lemma dvd_r_t (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄) (h₆ : π ∣ V.a₆) (k₃ : π ∣ (γ • V).a₃)
    (k₄ : π ∣ (γ • V).a₄) (k₆ : π ∣ (γ • V).a₆) : π ∣ γ.r ∧ π ∣ γ.t := by
  obtain ⟨-, -, e₃, e₄, e₆⟩ := smul_a γ V
  simp only [dvd_iff_residue hπ] at *
  apply_fun residue R at e₃ e₄ e₆
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, h₃, h₄, h₆, k₃, k₄, k₆] at e₃ e₄ e₆
  grind

lemma dvd_s (h₁ : π ∣ V.a₁) (h₂ : π ∣ V.a₂) (k₂ : π ∣ (γ • V).a₂) (hr : π ∣ γ.r) : π ∣ γ.s := by
  obtain ⟨-, e₂, -⟩ := smul_a γ V
  rw [dvd_iff_residue hπ] at *
  apply_fun residue R at e₂
  simpa [h₁, h₂, k₂, hr] using e₂

omit [IsDiscreteValuationRing R] in
lemma y_step (hV : V = ⟨π * a₁, π * a₂, π ^ (d + 1) * a₃, π ^ (d + 2) * a₄, π ^ (2 * d + 2) * a₆⟩)
    (h : π ^ (d + 1) ∣ γ.r ∧ π ^ (d + 1) ∣ γ.t) : ∃ z, γ.t = π ^ (d + 1) * z ∧
      (π ^ (2 * d + 3) ∣ (γ • V).a₆ → π ∣ z ^ 2 + a₃ * z - a₆) ∧
      (π ^ (d + 2) ∣ (γ • V).a₃ → π ∣ 2 * z + a₃) := by
  obtain ⟨⟨r, hr⟩, z, hz⟩ := h
  obtain ⟨-, -, e₃, -, e₆⟩ := smul_a γ V
  refine ⟨z, hz, dvd_lead hπ (u := -γ.u ^ 6) (r * z * a₁ - r * a₄ - r ^ 2 * a₂ - π ^ d * r ^ 3) ?_,
    dvd_lead hπ (r * a₁) (e₃.trans ?_)⟩
  · rw [neg_mul, e₆, hV, hr, hz]
    ring
  · rw [hV, hr, hz]
    ring

lemma x_step (hV : V = ⟨π * a₁, π * a₂, π ^ (d + 2) * a₃, π ^ (d + 2) * a₄, π ^ (2 * d + 3) * a₆⟩)
    (h : π ^ (d + 1) ∣ γ.r ∧ π ^ (d + 1) ∣ γ.t) (k₂ : π ∣ (γ • V).a₂)
    (k₆ : π ^ (2 * d + 3) ∣ (γ • V).a₆) : π ^ (d + 2) ∣ γ.t ∧ ∃ z, γ.r = π ^ (d + 1) * z ∧
      (π ^ (2 * d + 4) ∣ (γ • V).a₆ → π ∣ π ^ d * z ^ 3 + a₂ * z ^ 2 + a₄ * z + a₆) ∧
      (π ^ (d + 3) ∣ (γ • V).a₄ → π ∣ 3 * π ^ d * z ^ 2 + 2 * a₂ * z + a₄) := by
  obtain ⟨t, ht, h₆, -⟩ :=
    y_step hπ (a₃ := π * a₃) (a₆ := π * a₆) (hV.trans (by congr 1 <;> ring)) h
  obtain ⟨e, he⟩ := h₆ k₆
  obtain ⟨t, rfl⟩ : π ∣ t :=
    hπ.prime.dvd_of_dvd_pow (n := 2) ⟨e + a₆ - a₃ * t, by linear_combination he⟩
  obtain ⟨z, hz⟩ := h.1
  obtain ⟨s, hs⟩ := dvd_s hπ (by simp [hV]) (by simp [hV]) k₂ ⟨π ^ d * z, by rw [hz]; ring⟩
  obtain ⟨-, -, -, e₄, e₆⟩ := smul_a γ V
  refine ⟨⟨t, by rw [ht]; ring⟩, z, hz, dvd_lead hπ (-t * a₃ - t ^ 2 - z * t * a₁) (e₆.trans ?_),
    dvd_lead hπ (-s * a₃ - (t + z * s) * a₁ - 2 * s * t) (e₄.trans ?_)⟩
  · rw [hV, ht, hz]
    ring
  · rw [hV, ht, hz, hs]
    ring

lemma ladder (hd : d ≤ 1 ∨ ¬π ∣ a₂)
    (hV : V = ⟨π * a₁, π * a₂, π ^ (d + 1) * a₃, π ^ (d + 2) * a₄, π ^ (2 * d + 2) * a₆⟩)
    (k₂ : π ∣ (γ • V).a₂) (k₃ : π ∣ (γ • V).a₃) (k₄ : π ^ (d + 2) ∣ (γ • V).a₄)
    (k₆ : π ^ (2 * d + 2) ∣ (γ • V).a₆) : π ^ (d + 1) ∣ γ.r ∧ π ^ (d + 1) ∣ γ.t := by
  induction d generalizing a₃ a₄ a₆ with
  | zero =>
    simpa using dvd_r_t hπ (by simp [hV]) (by simp [hV, sq, mul_assoc])
      (by simp [hV, sq, mul_assoc]) k₃ ((dvd_pow_self π two_ne_zero).trans k₄)
      ((dvd_pow_self π two_ne_zero).trans k₆)
  | succ d ih =>
    obtain ⟨ht, z, hz, h₆, h₄⟩ := x_step hπ (d := d) (a₄ := π * a₄) (a₆ := π * a₆)
      (hV.trans (by congr 1 <;> ring))
      (ih (a₃ := π * a₃) (a₄ := π * a₄) (a₆ := π ^ 2 * a₆) (hd.imp_left (by omega))
        (hV.trans (by congr 1 <;> ring)) ((pow_dvd_pow π (by omega)).trans k₄)
        ((pow_dvd_pow π (by omega)).trans k₆)) k₂ ((pow_dvd_pow π (by omega)).trans k₆)
    obtain ⟨⟨e, he⟩, f, hf⟩ := And.intro (h₆ k₆) (h₄ k₄)
    refine ⟨hz ▸ pow_succ π (d + 1) ▸ mul_dvd_mul_left _ ?_, ht⟩
    obtain hd | hd := hd
    · obtain rfl : d = 0 := by omega
      exact hπ.prime.dvd_of_dvd_pow (n := 3)
        ⟨z * f - 2 * e + a₄ * z + 2 * a₆, by linear_combination z * hf - 2 * he⟩
    · exact hπ.prime.dvd_of_dvd_pow (n := 2) ((hπ.prime.dvd_or_dvd
        ⟨3 * e - z * f - 2 * a₄ * z - 3 * a₆, by linear_combination 3 * he - z * hf⟩).resolve_left hd)

lemma Reach.y_stop (h : Reach π V 1 1 (d + 2) (d + 2) (2 * d + 3)) (hd : d ≤ 1 ∨ ¬π ∣ a₂)
    (hV : V = ⟨π * a₁, π * a₂, π ^ (d + 1) * a₃, π ^ (d + 2) * a₄, π ^ (2 * d + 2) * a₆⟩) :
    ∃ z, π ∣ z ^ 2 + a₃ * z - a₆ ∧ π ∣ 2 * z + a₃ :=
  have ⟨_, _, k₂, k₃, k₄, k₆⟩ := h
  have ⟨z, _, h₆, h₃⟩ := y_step hπ hV (ladder hπ hd hV (pow_one π ▸ k₂)
    ((dvd_pow_self π (by omega)).trans k₃) k₄ ((pow_dvd_pow π (by omega)).trans k₆))
  ⟨z, h₆ k₆, h₃ k₃⟩

lemma Reach.x_stop (h : Reach π V 1 1 1 (d + 3) (2 * d + 3 + m)) (hd : d ≤ 1 ∨ ¬π ∣ a₂)
    (hV : V = ⟨π * a₁, π * a₂, π ^ (d + 2) * a₃, π ^ (d + 2) * a₄, π ^ (2 * d + 3) * a₆⟩) :
    ∃ z, (m = 1 → π ∣ π ^ d * z ^ 3 + a₂ * z ^ 2 + a₄ * z + a₆) ∧
      π ∣ 3 * π ^ d * z ^ 2 + 2 * a₂ * z + a₄ :=
  have ⟨_, _, k₂, k₃, k₄, k₆⟩ := h
  have ⟨_, z, _, h₆, h₄⟩ := x_step hπ hV (ladder hπ (a₃ := π * a₃) (a₆ := π * a₆) hd
    (hV.trans (by congr 1 <;> ring)) (pow_one π ▸ k₂) (pow_one π ▸ k₃)
    ((pow_dvd_pow π (by omega)).trans k₄) ((pow_dvd_pow π (by omega)).trans k₆)) (pow_one π ▸ k₂)
    ((pow_dvd_pow π (by omega)).trans k₆)
  ⟨z, fun hm => h₆ (by simpa [hm] using k₆), h₄ k₄⟩

lemma Reach.low_stop (h : Reach π V 1 1 1 (1 + l) 2)
    (hV : V = ⟨π * a₁, π * a₂, π * a₃, π * a₄, π * a₆⟩) : π ∣ a₆ ∧ (l = 1 → π ∣ a₄) := by
  obtain ⟨γ, -, k₂, k₃, k₄, k₆⟩ := h
  obtain ⟨⟨r, hr⟩, t, ht⟩ := dvd_r_t hπ (by simp [hV]) (by simp [hV]) (by simp [hV])
    (pow_one π ▸ k₃) ((dvd_pow_self π (by omega)).trans k₄) ((dvd_pow_self π two_ne_zero).trans k₆)
  obtain ⟨s, hs⟩ := dvd_s hπ (by simp [hV]) (by simp [hV]) (pow_one π ▸ k₂) ⟨r, hr⟩
  obtain ⟨-, -, -, e₄, e₆⟩ := smul_a γ V
  refine ⟨dvd_lead hπ (r * a₄ + π * r ^ 2 * (a₂ + r) - t * a₃ - t ^ 2 - π * r * t * a₁)
    (e₆.trans ?_) k₆, fun hl => dvd_lead hπ (n := 1)
      (2 * r * a₂ - s * a₃ - (t + π * r * s) * a₁ + 3 * r ^ 2 - 2 * s * t) (e₄.trans ?_) (hl ▸ k₄)⟩
  · rw [hV, hr, ht]
    ring
  · rw [hV, hr, ht, hs]
    ring

lemma Depth.star_stop (h : Depth π V 7)
    (hV : V = ⟨π * a₁, π * a₂, π ^ 2 * a₃, π ^ 3 * a₄, π ^ 4 * a₆⟩) : π ∣ a₂ := by
  obtain ⟨γ, -, k₂, k₃, k₄, k₆⟩ := h
  have k := (dvd_pow_self π two_ne_zero).trans k₂
  obtain ⟨⟨r, hr⟩, -⟩ := ladder hπ (d := 1) (.inl le_rfl) hV k
    ((dvd_pow_self π two_ne_zero).trans k₃) k₄ k₆
  obtain ⟨s, hs⟩ := dvd_s hπ (by simp [hV]) (by simp [hV]) k ⟨π * r, by rw [hr]; ring⟩
  refine dvd_lead hπ (n := 1) (3 * r - s * a₁ - s ^ 2) ((smul_a γ V).2.1.trans ?_) k₂
  rw [hV, hr, hs]
  ring

lemma Depth.dvd_b₂ (h : Depth π V 1) (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄) (h₆ : π ∣ V.a₆) :
    π ∣ V.b₂ := by
  obtain ⟨γ, ⟨c₁, k₁⟩, ⟨c₂, k₂⟩, k₃, k₄, k₆⟩ := h
  obtain ⟨⟨r, hr⟩, -⟩ := dvd_r_t hπ h₃ h₄ h₆ (pow_one π ▸ k₃) (pow_one π ▸ k₄) (pow_one π ▸ k₆)
  obtain ⟨e₁, e₂, -⟩ := smul_a γ V
  exact ⟨γ.u ^ 2 * (π * c₁ ^ 2 + 4 * c₂) - 12 * r, by grind [b₂]⟩

lemma exists_shape [PerfectField (ResidueField R)] (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄)
    (h : π ∣ V.b₂) : ∃ (γ : VariableChange R) (a₁ a₂ a₃ a₄ : R),
      γ • V = ⟨π * a₁, π * a₂, π * a₃, π * a₄, V.a₆⟩ ∧ (γ • V).b₆ = V.b₆ ∧ (γ • V).b₈ = V.b₈ := by
  obtain ⟨s, ⟨a₁, h₁⟩, a₂, h₂⟩ := exists_shear hπ h
  obtain ⟨⟨a₃, h₃⟩, a₄, h₄⟩ := And.intro h₃ h₄
  refine ⟨⟨1, 0, s, 0⟩, a₁, a₂, a₃, a₄ - s * a₃, ?_, by simp [variableChange_b₆],
    by simp [variableChange_b₈]⟩
  ext <;> simp [variableChange_def, *]
  ring
end Ladder

section
variable {R' : Type*} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] (f : R →+* R')
  (hπ : Irreducible π) (hπ' : Irreducible (f π))
include hπ hπ'

omit [IsDiscreteValuationRing R'] in
lemma map_pow_dvd {n : ℕ} {a : R} : f π ^ n ∣ f a ↔ π ^ n ∣ a := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  simp [(u.isUnit.map f).dvd_mul_left, pow_dvd_pow_iff, hπ.ne_zero, hπ'.ne_zero, hπ.not_isUnit,
    hπ'.not_isUnit]

lemma not_separable {a b c d : R} {z : R'} (h : f π ∣ f a * z ^ 3 + f b * z ^ 2 + f c * z + f d)
    (h' : f π ∣ 3 * f a * z ^ 2 + 2 * f b * z + f c) : ¬(redPoly a b c d).Separable := fun hs => by
  have := isLocalHom_of hπ hπ'.not_isUnit
  rw [dvd_iff_residue hπ'] at h h'
  apply hs.eval₂_derivative_ne_zero (ResidueField.map f) (x := residue R' z)
    (by simpa [redPoly] using h)
  simp [redPoly, map_ofNat] at h' ⊢
  linear_combination h'

variable (K) in
theorem Tate.isType_map [PerfectField (ResidueField R)] {T c} (h : Tate π V T c) :
    ∃ (V₀ : WeierstrassCurve R) (γ : VariableChange K),
      γ • V.baseChange K = V₀.baseChange K ∧ Tate π V₀ T c ∧ IsType (f π) (V₀.map f) T := by
  have dv {a} (h : f π ∣ f a) : π ∣ a := by simpa [h] using map_pow_dvd f hπ hπ' (n := 1) (a := a)
  have mk {j k l m a₁ a₂ a₃ a₄ a₆} : Reach (f π) (.map ⟨π * a₁, π ^ j * a₂, π ^ k * a₃, π ^ l * a₄,
      π ^ m * a₆⟩ f) 1 j k l m := ⟨1, by simp⟩
  have mk' {k l m a₁ a₂ a₃ a₄ a₆} := pow_one π ▸ @mk 1 k l m a₁ a₂ a₃ a₄ a₆
  have h₀ {V} : Depth (f π) V 0 := ⟨1, by simp⟩
  have sh {V : WeierstrassCurve R} {T} (γ : VariableChange R) (h : IsType (f π) ((γ • V).map f) T) :
      IsType (f π) (V.map f) T := by rwa [← map_variableChange, isType_smul] at h
  have h' := h
  induction h' with
  | change V T c γ h' ih =>
    obtain ⟨V₀, δ, e, h⟩ := ih h'
    exact ⟨V₀, δ * γ.map (algebraMap R K), by rwa [mul_smul, baseChange, map_variableChange], h⟩
  | rescale a₁ a₂ a₃ a₄ a₆ T c h' ih =>
    obtain ⟨V₀, δ, e, h⟩ := ih h'
    exact ⟨V₀, δ * _, by rwa [mul_smul, rescale_smul hπ.ne_zero], h⟩
  | good V hΔ =>
    refine ⟨V, 1, one_smul .., h, h₀, fun ⟨γ, _, _, k₃, k₄, k₆⟩ => hΔ (dv ?_), ?_⟩
    · simpa [variableChange_Δ, IsUnit.dvd_mul_left, Kodaira.depth] using dvd_Δ k₃ k₄ k₆
    · simpa using mt dv hΔ
  | mult V n h₃ h₄ h₆ hb hn hn' =>
    refine ⟨V, 1, one_smul .., h, h₀, fun k => hb (dv ?_), by simp [map_pow_dvd f hπ hπ', *]⟩
    simpa using k.dvd_b₂ hπ' (map_dvd f h₃) (map_dvd f h₄) (map_dvd f h₆)
  | two V h₃ h₄ h₆ hb h₆' =>
    obtain ⟨γ, a₁, a₂, a₃, a₄, e, -⟩ := exists_shape hπ h₃ h₄ hb
    obtain ⟨a₆, h₆⟩ := h₆
    refine ⟨V, 1, one_smul .., h, sh γ ?_⟩
    rw [e, h₆]
    refine ⟨⟨1, by simp [Kodaira.depth]⟩, fun k => h₆' ?_, by simp⟩
    rw [h₆, sq]
    exact mul_dvd_mul_left π (dv (Reach.low_stop hπ' (l := 0) k (by simp only [WeierstrassCurve.map, map_mul]; rfl)).1)
  | three V h₃ h₄ h₆ hb h₈ =>
    obtain ⟨γ, a₁, a₂, a₃, a₄, e, -, e₈⟩ := exists_shape hπ h₃ h₄ hb
    obtain ⟨a₆, h₆⟩ := h₆
    refine ⟨V, 1, one_smul .., h, sh γ ?_⟩
    rw [e, h₆] at e₈ ⊢
    refine ⟨⟨1, by simp [Kodaira.depth]⟩, fun k => h₈ ?_, by simp⟩
    exact e₈ ▸ (dvd_b₈_iff hπ).2 (dv ((Reach.low_stop hπ' (l := 1) k
      (by simp only [WeierstrassCurve.map, map_mul, sq, mul_assoc]; rfl)).2 rfl))
  | four V _ a₆ h₃ h₄ h₆ hb h₈ hb₆ =>
    obtain ⟨γ, a₁, a₂, a₃, a₄, e, e₆, e₈⟩ := exists_shape hπ ⟨_, h₃⟩ h₄ hb
    refine ⟨V, 1, one_smul .., h, sh γ ?_⟩
    rw [e, h₆] at e₆ e₈ ⊢
    obtain ⟨a₄, rfl⟩ := (dvd_b₈_iff hπ).1 (e₈ ▸ h₈)
    refine ⟨⟨1, by simp [Kodaira.depth, sq, ← mul_assoc]⟩, fun k => hb₆ ?_, by simp⟩
    obtain ⟨z, ⟨p, hp⟩, q, hq⟩ := Reach.y_stop hπ' (d := 0) (a₃ := f a₃) (a₄ := f a₄) (a₆ := f a₆) k
      (by simp) (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1 <;> ring)
    obtain ⟨w, hw⟩ := dv (a := a₃ ^ 2 + 4 * a₆) ⟨f π * q ^ 2 - 4 * p, by simp [map_ofNat]; grind⟩
    exact ⟨w, by rw [← e₆, b₆]; linear_combination π ^ 2 * hw⟩
  | star0 a₁ a₂ a₃ a₄ a₆ hs =>
    have no (k : Star (f π) (.map ⟨π * a₁, π * a₂, π ^ 2 * a₃, π ^ 2 * a₄, π ^ 3 * a₆⟩ f) 1) :
        False := by
      obtain ⟨z, hz, hz'⟩ := Reach.x_stop hπ' (d := 0) (m := 1) (by apply Reach.mono k <;> omega)
        (by simp)
        (by simp only [WeierstrassCurve.map, map_mul, map_pow]; rfl)
      exact not_separable f hπ hπ' (by simpa using hz) (by simpa using hz') hs
    exact ⟨_, 1, one_smul .., h, mk', fun k => no (by apply Reach.mono k <;> decide),
      by simpa using ⟨mk', no⟩⟩
  | starOdd k a₁ a₂ a₃ a₄ a₆ h₂ hs =>
    refine ⟨_, 1, one_smul .., h, by apply mk'.mono <;> simp [Kodaira.depth], fun k' => h₂ (dv
      (k'.star_stop hπ' (a₃ := f (π ^ k * a₃)) (a₄ := f (π ^ k * a₄)) (a₆ := f (π ^ (2 * k) * a₆))
        (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1 <;> ring))), fun n => ⟨nofun, ?_⟩⟩
    rintro ⟨⟩
    refine ⟨by apply mk'.mono <;> omega, fun k' => ?_⟩
    obtain ⟨z, hz, hz'⟩ := Reach.y_stop hπ' (d := k + 1) (by apply Reach.mono k' <;> omega)
      (.inr (mt dv h₂)) (by simp only [WeierstrassCurve.map, map_mul, map_pow]; rfl)
    exact not_separable f hπ hπ' (by simpa [sub_eq_add_neg] using hz) (by simpa using hz') hs
  | starEven k a₁ a₂ a₃ a₄ a₆ h₂ hs =>
    refine ⟨_, 1, one_smul .., h, by apply mk'.mono <;> simp [Kodaira.depth], fun k' => h₂ (dv
      (k'.star_stop hπ' (a₃ := f (π ^ (k + 1) * a₃)) (a₄ := f (π ^ k * a₄))
        (a₆ := f (π ^ (2 * k + 1) * a₆))
        (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1 <;> ring))), fun n => ⟨nofun, ?_⟩⟩
    rintro ⟨⟩
    refine ⟨by apply mk'.mono <;> omega, fun k' => ?_⟩
    obtain ⟨z, hz, p, hp⟩ := Reach.x_stop hπ' (d := k + 1) (m := 1) (by apply Reach.mono k' <;> omega)
      (.inr (mt dv h₂)) (by simp only [WeierstrassCurve.map, map_mul, map_pow]; rfl)
    obtain ⟨q, hq⟩ := hz rfl
    exact not_separable f hπ hπ' (z := z) ⟨q - f π ^ k * z ^ 3, by simp; linear_combination hq⟩
      ⟨p - 3 * f π ^ k * z ^ 2, by simp; linear_combination hp⟩ hs
  | fourStar a₁ a₂ a₃ a₄ a₆ hs =>
    refine ⟨_, 1, one_smul .., h, mk, fun k => ?_, by simp⟩
    obtain ⟨z, hz, hz'⟩ := Reach.y_stop hπ' (d := 1) (a₂ := f π * f a₂)
      (by apply Reach.mono k <;> decide) (by simp)
      (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1; ring)
    exact not_separable f hπ hπ' (by simpa [sub_eq_add_neg] using hz) (by simpa using hz') hs
  | threeStar a₁ a₂ a₃ a₄ a₆ h₄ =>
    refine ⟨_, 1, one_smul .., h, mk, fun k => ?_, by simp⟩
    obtain ⟨z, -, p, hp⟩ := Reach.x_stop hπ' (d := 1) (m := 0) (a₂ := f π * f a₂)
      (by apply Reach.mono k <;> decide) (by simp)
      (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1; ring)
    exact h₄ (dv ⟨p - 3 * z ^ 2 - 2 * f a₂ * z, by linear_combination hp⟩)
  | twoStar a₁ a₂ a₃ a₄ a₆ h₆ =>
    refine ⟨_, 1, one_smul .., h, mk, fun k => ?_, by simp⟩
    obtain ⟨z, hz, -⟩ := Reach.x_stop hπ' (d := 1) (m := 1) (a₂ := f π * f a₂) (a₄ := f π * f a₄)
      (by apply Reach.mono k <;> decide) (by simp)
      (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1 <;> ring)
    obtain ⟨p, hp⟩ := hz rfl
    exact h₆ (dv ⟨p - z ^ 3 - f a₂ * z ^ 2 - f a₄ * z, by linear_combination hp⟩)

theorem not_depth_map [PerfectField (ResidueField R)] (hΔ : V.Δ ≠ 0) (h : ¬Depth π V 12) :
    ¬Depth (f π) (V.map f) 12 := by
  obtain ⟨T, c, hT⟩ := tate_exists hπ hΔ
  obtain ⟨V₀, γ, e, -, hT⟩ := hT.isType_map (FractionRing R) f hπ hπ'
  obtain ⟨δ, rfl⟩ := exists_smul_of_not_depth hπ h (fun ⟨δ, h⟩ => hT.not_depth
    ⟨δ.map f, by simpa only [map_variableChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_pow_dvd f hπ hπ'] using h⟩) e
  rw [← map_variableChange, isType_smul] at hT
  exact hT.not_depth
end

end EllipticLSeries
/- AbelianVarieties.EllipticCurves.LocalPolynomial -/

namespace EllipticLSeries
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

noncomputable def lpoly {k : Type*} [Field k] (W : WeierstrassCurve k) : ℤ[X] :=
  if W.Δ = 0 then 1 - C (Nat.card k - Nat.card W.toAffine.Point : ℤ) * X
  else 1 - C (Nat.card k + 1 - Nat.card W.toAffine.Point : ℤ) * X + C (Nat.card k : ℤ) * X ^ 2

section
variable {k : Type*} [Field k]

lemma card_smul (W : WeierstrassCurve k) (γ : VariableChange k) :
    Nat.card (γ • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have inj (U : WeierstrassCurve k) (δ : VariableChange k) :
      ∃ f : (δ • U).toAffine.Point → U.toAffine.Point, Function.Injective f := by
    refine ⟨(fun | .zero => .zero | .some x y h => .some _ _ (nonsingular_smul U δ h)), ?_⟩
    rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) heq <;> simp at heq ⊢
    have hu := δ.u.ne_zero
    have hx : x = x' := heq.1
    exact ⟨hx, mul_left_cancel₀ (pow_ne_zero 3 hu)
      (by linear_combination heq.2 - δ.u ^ 2 * δ.s * hx)⟩
  have i := inj (γ • W) γ⁻¹
  rw [inv_smul_smul] at i
  obtain ⟨f, hf⟩ := inj W γ
  obtain ⟨g, hg⟩ := i
  obtain ⟨u, hu⟩ := Function.Embedding.schroeder_bernstein hf hg
  exact Nat.card_congr (Equiv.ofBijective u hu)

lemma card_node [Finite k] (a b : k) :
    Nat.card (⟨a, b, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Point +
      {l : k | l ^ 2 + a * l - b = 0}.ncard = Nat.card k + 1 := by
  have h (l : ↥{l : k | l ^ 2 + a * l - b = 0}ᶜ) :
      (⟨a, b, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Nonsingular
        (l ^ 2 + a * l - b) (l * (l ^ 2 + a * l - b)) := by
    have : l.1 ^ 2 + a * l - b ≠ 0 := l.2
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    grind
  have e := Nat.card_eq_of_bijective
    (fun l => l.elim Affine.Point.zero fun l => .some _ _ (h l) : Option _ → _) <| by
    constructor
    · rintro (_ | l) (_ | m) e <;> simp at e ⊢
      have : l.1 ^ 2 + a * l - b ≠ 0 := l.2
      grind
    · rintro (_ | ⟨x, y, hP⟩)
      · exact ⟨none, rfl⟩
      rw [Affine.nonsingular_iff, Affine.equation_iff] at hP
      have hx : x ≠ 0 := by grind
      have e : (y / x) ^ 2 + a * (y / x) - b = x := by grind
      exact ⟨some ⟨y / x, fun h => hx (e.symm.trans h)⟩, by simp [e, hx]⟩
  rw [← e, Finite.card_option, ← Set.ncard_add_ncard_compl {l : k | l ^ 2 + a * l - b = 0},
    Nat.card_coe_set_eq]
  ring

lemma exists_node [PerfectField k] {W : WeierstrassCurve k} (h : W.Δ = 0) :
    ∃ a b r t, W = (⟨1, r, 0, t⟩ : VariableChange k) • (⟨a, b, 0, 0, 0⟩ : WeierstrassCurve k) := by
  obtain ⟨x, y, he, hs⟩ := exists_singular h
  rw [Affine.nonsingular_iff, not_and] at hs
  replace hs := hs he
  rw [Affine.equation_iff] at he
  refine ⟨W.a₁, W.a₂ + 3 * x, -x, -y, ?_⟩
  ext <;> simp [variableChange_def] <;> grind

lemma lpoly_of_Δ_eq_zero [Finite k] {W : WeierstrassCurve k} (h : W.Δ = 0) : lpoly W =
    if W.c₄ = 0 then 1 else if (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
      C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits then 1 - X else 1 + X := by
  rw [lpoly, ite_eq_left h]
  obtain ⟨a, b, r, t, hW⟩ := exists_node h
  have hc : W.c₄ = (a ^ 2 + 4 * b) ^ 2 := by
    simp [hW, c₄, b₂, b₄, variableChange_def]
    ring
  have hb : 54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ = W.c₄ * b := by
    simp [hW, c₄, b₂, b₄, b₆, variableChange_def]
    ring
  have ha : W.a₁ = a := by simp [hW, variableChange_def]
  have hn := congrArg (Nat.cast : ℕ → ℤ) (card_node a b)
  rw [← card_smul _ ⟨1, r, 0, t⟩, ← hW] at hn
  rw [hb, ha, hc]
  clear hW hb hc ha h
  by_cases hl : ∃ l, l ^ 2 + a * l - b = 0
  · obtain ⟨l, hl⟩ := hl
    obtain rfl : b = l ^ 2 + a * l := (sub_eq_zero.1 hl).symm
    have e : {m : k | m ^ 2 + a * m - (l ^ 2 + a * l) = 0} = {l, -a - l} := by
      ext
      grind
    rw [e] at hn
    split_ifs with h hs
    · rw [show -a - l = l by grind] at hn
      simp at hn
      simp [hn]
    · rw [Set.ncard_pair (by grind)] at hn
      rw [show (Nat.card k : ℤ) - _ = 1 by push_cast at hn; linarith]
      simp
    · refine (hs ?_).elim
      refine Eq.subst ?_ (((Splits.X_sub_C l).mul (.X_sub_C (-a - l))).C_mul
        ((a ^ 2 + 4 * (l ^ 2 + a * l)) ^ 2))
      generalize (a ^ 2 + 4 * (l ^ 2 + a * l)) ^ 2 = c
      simp only [map_mul, map_add, map_sub, map_neg, map_pow]
      ring
  · have h0 : (a ^ 2 + 4 * b) ^ 2 ≠ 0 := fun h => by
      by_cases h2 : (2 : k) = 0
      · obtain ⟨s, rfl⟩ := exists_pow_eq Nat.prime_two (by exact_mod_cast h2) b
        exact hl ⟨s, by grind⟩
      · refine hl ⟨-a / 2, ?_⟩
        field_simp
        linear_combination -(pow_eq_zero_iff two_ne_zero).1 h
    rw [show {l | l ^ 2 + a * l - b = 0} = ∅ from
      Set.eq_empty_of_forall_notMem (not_exists.1 hl)] at hn
    rw [ite_eq_right h0, ite_eq_right fun hs => ?_, show (Nat.card k : ℤ) - _ = -1 by simp at hn; linarith]
    · simp
    obtain ⟨l, h⟩ := hs.exists_eval_eq_zero
      (by rw [show degree _ = 2 by compute_degree!; simpa using h0]; norm_num)
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
    exact hl ⟨l, mul_left_cancel₀ h0 (by linear_combination h)⟩
end

theorem localPolynomial_eq [Finite (ResidueField R)] (W : WeierstrassCurve K) :
    W.localPolynomial R = lpoly ((W.minimal R).reduction R) := by
  have key (r : R) : val R K (algebraMap R K r) = 1 ↔ residue R r ≠ 0 := by
    rw [ne_eq, residue_eq_zero_iff]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem _
  have hΔ := key ((W.minimal R).integralModel R).Δ
  have hc := key ((W.minimal R).integralModel R).c₄
  have hle : val R K _ ≤ 1 := mem_val.2 ⟨((W.minimal R).integralModel R).Δ, rfl⟩
  rw [integralModel_Δ_eq, ← map_Δ] at hΔ
  rw [integralModel_c₄_eq, ← map_c₄] at hc
  rw [integralModel_Δ_eq] at hle
  have hm : (W.minimal R).IsMinimal R := inferInstance
  by_cases h : ((W.minimal R).reduction R).Δ = 0
  · rw [lpoly_of_Δ_eq_zero h]
    have hlt := hle.lt_of_ne (mt hΔ.1 (not_not.2 h))
    simp only [localPolynomial, hasGoodReduction_iff, hasSplitMultiplicativeReduction_iff,
      hasMultiplicativeReduction_iff, hm, hlt, hlt.ne, hc, true_and, ite_false, reduction]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, map_C, map_X, ResidueField.algebraMap_eq, map_a₁, map_a₂, map_b₂, map_b₄,
      map_b₆, map_c₄, map_sub (residue R), map_add (residue R), map_mul (residue R), map_ofNat]
    split_ifs <;> simp_all
  · rw [lpoly, ite_eq_right h, localPolynomial, ite_eq_left ⟨hΔ.2 h⟩]

end EllipticLSeries

/- AbelianVarieties.EllipticCurves.UnramifiedBaseChange -/

namespace EllipticLSeries
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical

lemma lpoly_smul {k : Type*} [Field k] (W : WeierstrassCurve k) (γ : VariableChange k) :
    lpoly (γ • W) = lpoly W := by
  simp [lpoly, variableChange_Δ, card_smul]

lemma lpoly_map {k k' : Type*} [Field k] [Field k'] (W : WeierstrassCurve k) (e : k ≃+* k') :
    lpoly (W.map (e : k →+* k')) = lpoly W := by
  have h : Nat.card W.toAffine.Point = Nat.card (W.map (e : k →+* k')).toAffine.Point :=
    Nat.card_congr <| (Affine.nonsingularPointEquiv _).trans <| .trans (Equiv.optionCongr <|
      (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun p =>
        (W.toAffine.map_nonsingular (f := (e : k →+* k')) e.injective p.1 p.2).symm)
      (Affine.nonsingularPointEquiv _).symm
  simp [lpoly, h, Nat.card_congr e.toEquiv]

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {R' : Type*} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
  {K' : Type*} [Field K'] [Algebra R' K'] [IsFractionRing R' K'] [Algebra K K']

theorem localPolynomial_baseChange [Finite (ResidueField R)] (f : R →+* R')
    (hf : ∀ r, algebraMap R' K' (f r) = algebraMap K K' (algebraMap R K r)) (hπ : Irreducible π)
    (hπ' : Irreducible (f π)) (hs : ∀ x, ∃ r, f π ∣ x - f r) (W : WeierstrassCurve K)
    [W.IsElliptic] : Nat.card (ResidueField R) = Nat.card (ResidueField R') ∧
      (W.baseChange K').localPolynomial R' = W.localPolynomial R := by
  have := isLocalHom_of hπ hπ'.not_isUnit
  have hb : Function.Bijective (ResidueField.map f) := ⟨RingHom.injective _, fun x => by
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨r, hr⟩ := hs x
    rw [dvd_iff_residue hπ', map_sub, sub_eq_zero] at hr
    exact ⟨residue R r, hr.symm⟩⟩
  refine ⟨Nat.card_congr (Equiv.ofBijective _ hb), ?_⟩
  have : Finite (ResidueField R') := .of_surjective _ hb.2
  have e : (((W.minimal R).integralModel R).map f).baseChange K' = (W.minimal R).baseChange K' := by
    conv_rhs => rw [← baseChange_integralModel_eq R (W.minimal R)]
    ext <;> exact hf _
  obtain ⟨δ, hδ⟩ := exists_smul_of_not_depth hπ' (not_depth_map f hπ hπ'
    (fun h => (W.minimal R).isUnit_Δ.ne_zero (by rw [← integralModel_Δ_eq R, h, map_zero]))
    (not_depth_of_isMinimal hπ _)) (not_depth_of_isMinimal hπ' ((W.baseChange K').minimal R'))
    (γ := ((W.baseChange K').exists_isMinimal R').choose *
      ((W.exists_isMinimal R).choose.map (algebraMap K K'))⁻¹) (by
      rw [baseChange_integralModel_eq, e, mul_smul]
      exact congrArg _ (inv_smul_eq_iff.2 (map_variableChange ..).symm))
  rw [localPolynomial_eq, localPolynomial_eq, reduction, reduction, ← hδ, ← map_variableChange,
    lpoly_smul, ← lpoly_map _ (RingEquiv.ofBijective _ hb)]
  rfl

open NumberField IsDedekindDomain in
theorem localPolynomial_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Finite (ResidueField (v.valuation K).integer) ∧
    ∀ (W : WeierstrassCurve K) [W.IsElliptic],
      Nat.card (ResidueField (v.valuation K).integer) =
        Nat.card (ResidueField (v.adicCompletionIntegers K)) ∧
      (W.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
        W.localPolynomial (v.valuation K).integer := by
  have hK (k : K) : Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
    v.valuedAdicCompletion_eq_valuation' k
  have hm (x : (v.valuation K).integer) : residue _ x = 0 ↔ v.valuation K x < 1 :=
    (residue_eq_zero_iff x).trans Valuation.Integer.not_isUnit_iff_valuation_lt_one
  have fin : Finite (ResidueField (v.valuation K).integer) := by
    let g : 𝓞 K →+* (v.valuation K).integer :=
      (algebraMap _ K).codRestrict _ v.valuation_le_one
    have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
    refine .of_surjective (Ideal.Quotient.lift v.asIdeal ((residue _).comp g) fun a ha =>
      (hm _).2 ((v.valuation_lt_one_iff_mem a).2 ha)) fun x => ?_
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer x.2 1
    exact ⟨Ideal.Quotient.mk _ a, sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((hm (g a - x)).2 ha))⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.valuation K).integer
  obtain ⟨f, hf⟩ : ∃ f : (v.valuation K).integer →+* v.adicCompletionIntegers K,
      ∀ x, (f x).1 = algebraMap K (v.adicCompletion K) x :=
    ⟨((algebraMap K (v.adicCompletion K)).comp (v.valuation K).integer.subtype).codRestrict _
      fun x : (v.valuation K).integer => (hK x).trans_le x.2, fun _ => rfl⟩
  have H (x : v.adicCompletionIntegers K) : Valued.v x.1 < 1 ↔ f π ∣ x := by
    obtain ⟨k, hk⟩ := v.valuation_surjective K (Valued.v x.1)
    have := (hm ⟨k, hk.trans_le x.2⟩).symm.trans ((dvd_iff_residue hπ).symm.trans
      (Valuation.integer.integers _).le_iff_dvd.symm)
    refine .trans ?_ (Valuation.valuationSubring.integers Valued.v).le_iff_dvd
    change _ ↔ Valued.v x.1 ≤ Valued.v (f π).1
    rw [hf, hK, ← hk]
    exact this
  refine ⟨fin, fun W _ => localPolynomial_baseChange f hf hπ
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (Ideal.ext fun x =>
      (Valuation.mem_maximalIdeal_iff _ _).trans ((H x).trans Ideal.mem_span_singleton.symm)))
    (fun x => ?_) W⟩
  obtain ⟨a, ha⟩ := (v.denseRange_algebraMap K).exists_dist_lt x.1 one_pos
  rw [dist_eq_norm, Valued.toNormedField.norm_lt_one_iff] at ha
  have : v.valuation K a ≤ 1 := by simpa [← hK] using Valued.v.map_sub_le x.2 ha.le
  exact ⟨⟨a, this⟩, (H _).1 (by simpa [hf] using ha)⟩

end EllipticLSeries

/-! ## Reindexing and comparison at every finite place -/

/-! Transport of prime ideals and their valuation rings along a field isomorphism. -/
open NumberField IsDedekindDomain
namespace EllipticLSeries

noncomputable section
variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]

def primes (σ : K ≃+* F) : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 F) :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)

omit [NumberField K] [NumberField F] in
theorem prime_mem (σ : K ≃+* F) (v : HeightOneSpectrum (𝓞 K)) (d : 𝓞 K) :
    RingOfIntegers.mapRingEquiv σ d ∈ (primes σ v).asIdeal ↔ d ∈ v.asIdeal := by
  change (RingOfIntegers.mapRingEquiv σ).symm (RingOfIntegers.mapRingEquiv σ d) ∈
    v.asIdeal ↔ d ∈ v.asIdeal
  rw [RingEquiv.symm_apply_apply]

theorem integral_to (σ : K ≃+* F) (v : HeightOneSpectrum (𝓞 K)) (x : K)
    (hx : v.valuation K x ≤ 1) : (primes σ v).valuation F (σ x) ≤ 1 := by
  obtain ⟨n, d, hd⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  let w := primes σ v
  let g := RingOfIntegers.mapRingEquiv σ
  have h : σ x * algebraMap (𝓞 F) F (g d) = algebraMap (𝓞 F) F (g n) :=
    (map_mul σ x (algebraMap (𝓞 K) K d)).symm.trans (congrArg σ hd)
  have hu : w.valuation F (algebraMap (𝓞 F) F (g d)) = 1 :=
    (w.valuation_eq_one_iff_notMem (K := F)).2 (mt (prime_mem σ v d).1 d.prop)
  change w.valuation F (σ x) ≤ 1
  conv_lhs => rw [← mul_one (w.valuation F (σ x)), ← hu, ← map_mul, h]
  exact w.valuation_le_one _

theorem integral_iff (σ : K ≃+* F) (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (primes σ v).valuation F (σ x) ≤ 1 ↔ v.valuation K x ≤ 1 := by
  refine ⟨fun h => ?_, integral_to σ v x⟩
  have hinv : primes σ.symm (primes σ v) = v := by
    change (primes σ).symm (primes σ v) = v
    exact (primes σ).symm_apply_apply v
  have ht := integral_to σ.symm (primes σ v) (σ x) h
  rwa [hinv, RingEquiv.symm_apply_apply] at ht

def intEquiv (σ : K ≃+* F) (v : HeightOneSpectrum (𝓞 K)) :
    (v.valuation K).integer ≃+* ((primes σ v).valuation F).integer where
  toFun x := ⟨σ x.1, (integral_iff σ v x.1).2 x.2⟩
  invFun y := ⟨σ.symm y.1, (integral_iff σ v _).1 (by rw [RingEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply _)
  right_inv x := Subtype.ext (σ.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add σ _ _)
  map_mul' x y := Subtype.ext (map_mul σ _ _)

theorem intEquiv_spec (σ : K ≃+* F) (v : HeightOneSpectrum (𝓞 K)) (r : (v.valuation K).integer) :
    ((intEquiv σ v r).1 : F) = σ r.1 := rfl

end
end EllipticLSeries

open NumberField IsDedekindDomain IsLocalRing
namespace EllipticLSeries

theorem polynomial_equiv {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    (σ : K ≃+* F) (E : WeierstrassCurve K) [E.IsElliptic] (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (ResidueField (v.adicCompletionIntegers K)) =
      Nat.card (ResidueField ((primes σ v).adicCompletionIntegers F)) ∧
    (E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
      ((E.map (σ : K →+* F)).baseChange ((primes σ v).adicCompletion F)).localPolynomial
        ((primes σ v).adicCompletionIntegers F) := by
  let φ := intEquiv σ v
  let : Algebra K F := σ.toRingHom.toAlgebra
  have fin : Finite (ResidueField (v.valuation K).integer) :=
    (localPolynomial_adicCompletion v).1
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.valuation K).integer
  have h := localPolynomial_baseChange (K := K) (K' := F) φ.toRingHom
    (fun r => intEquiv_spec σ v r) hπ (hπ.map φ)
    (fun x => ⟨φ.symm x, by change φ π ∣ x - φ (φ.symm x); rw [φ.apply_symm_apply, sub_self]; exact dvd_zero _⟩) E
  obtain ⟨ck, pk⟩ := (localPolynomial_adicCompletion v).2 E
  obtain ⟨cf, pf⟩ := (localPolynomial_adicCompletion (primes σ v)).2 (E.map (σ : K →+* F))
  exact ⟨ck.symm.trans (h.1.trans cf), pk.trans (h.2.symm.trans pf.symm)⟩

theorem congrEuler {ι κ : Type*} (e : ι ≃ κ)
    (f : ι → ArithmeticFunction ℤ) (g : κ → ArithmeticFunction ℤ)
    (h : ∀ i, f i = g (e i)) :
    ArithmeticFunction.eulerProduct f = ArithmeticFunction.eulerProduct g := by
  let _ := ArithmeticFunction.uniformSpace (R := ℤ)
  have he : f = (fun i => g (e i)) := funext h
  rw [he]
  exact e.tprod_eq g

theorem congrCoefficients {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    (E : WeierstrassCurve K) (W : WeierstrassCurve F)
    (e : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 F))
    (hq : ∀ v, Nat.card (ResidueField (v.adicCompletionIntegers K)) =
      Nat.card (ResidueField ((e v).adicCompletionIntegers F)))
    (hp : ∀ v, (E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
      (W.baseChange ((e v).adicCompletion F)).localPolynomial ((e v).adicCompletionIntegers F)) :
    E.LFunction = W.LFunction := by
    unfold WeierstrassCurve.LFunction
    refine congrEuler e _ _ fun v => ?_
    simp only [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries, hq v, hp v]

theorem congrSeries {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    (E : WeierstrassCurve K) (W : WeierstrassCurve F)
    (e : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 F))
    (hq : ∀ v, Nat.card (ResidueField (v.adicCompletionIntegers K)) =
      Nat.card (ResidueField ((e v).adicCompletionIntegers F)))
    (hp : ∀ v, (E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
      (W.baseChange ((e v).adicCompletion F)).localPolynomial ((e v).adicCompletionIntegers F)) :
    E.LSeries = W.LSeries := by
  have h := congrCoefficients E W e hq hp
  funext s
  unfold WeierstrassCurve.LSeries
  rw [h]

/-- All integral coefficients agree, including at primes of bad reduction. -/
theorem transport_coefficients {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    (σ : K ≃+* F) (E : WeierstrassCurve K) [E.IsElliptic] :
    (E.map (σ : K →+* F)).LFunction = E.LFunction :=
  (congrCoefficients E _ (primes σ) (fun v => (polynomial_equiv σ E v).1)
    (fun v => (polynomial_equiv σ E v).2)).symm

/-- Transport of the function defined by Mathlib's Dirichlet series, at every argument. -/

theorem transport {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    (σ : K ≃+* F) (E : WeierstrassCurve K) [E.IsElliptic] :
    (E.map (σ : K →+* F)).LSeries = E.LSeries :=
  (congrSeries E _ (primes σ) (fun v => (polynomial_equiv σ E v).1)
    (fun v => (polynomial_equiv σ E v).2)).symm

end EllipticLSeries

/-! ## Arbitrary number fields via models in an algebraic closure -/

namespace EllipticLSeries

/-- A universe-zero algebraic model suffices for any number field. -/
theorem model (K : Type*) [Field K] [NumberField K] :
    ∃ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField k), Nonempty (K ≃+* k) := by
  let f : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  exact ⟨f.fieldRange, NumberField.of_ringEquiv K _ f.equivFieldRange.toRingEquiv,
    ⟨f.equivFieldRange.toRingEquiv⟩⟩

/-- Transfer any predicate on the full Dirichlet series.
    No summability or good reduction assumption is needed for transport. -/
theorem of_models (S : (ℂ → ℂ) → Prop)
    (h : ∀ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField k]
      (W : WeierstrassCurve k) [W.IsElliptic], S W.LSeries)
    (K : Type*) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] :
    S E.LSeries := by
  obtain ⟨k, _, ⟨σ⟩⟩ := model K
  rw [← transport σ E]
  exact h k (E.map (σ : K →+* k))

/-- The interface needed from a modularity result over algebraic models. -/
def EntireOnModels : Prop :=
  ∀ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField k]
    (W : WeierstrassCurve k) [W.IsElliptic],
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s

theorem analytic_of_model (h : EntireOnModels)
    (K : Type*) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s := by
  obtain ⟨L, hL, he⟩ := of_models
    (fun g => ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = g s) h K E
  exact ⟨L, fun z => hL.analyticAt z, he⟩

theorem meromorphic_of_model (h : EntireOnModels)
    (K : Type*) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s := by
  obtain ⟨L, hL, he⟩ := analytic_of_model h K E
  exact ⟨L, fun z => (hL z).meromorphicAt, he⟩

/-- A weaker input suffices when only a meromorphic extension is required. -/
def MeromorphicOnModels : Prop :=
  ∀ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField k]
    (W : WeierstrassCurve k) [W.IsElliptic],
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s

theorem meromorphic_from_models (h : MeromorphicOnModels)
    (K : Type*) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s :=
  of_models (fun g => ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = g s) h K E

end EllipticLSeries
