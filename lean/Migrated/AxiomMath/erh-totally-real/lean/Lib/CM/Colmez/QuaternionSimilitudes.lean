import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

/-!
# The linear similitudes of the quaternionic skew form (Yuan–Zhang §3.3, p. 25)

Source: X. Yuan and S. Zhang, *On the averaged Colmez conjecture* (arXiv:1507.06903v3), §3.3:
"`ψ(u, v) = tr_{F/ℚ} tr_{B/F}(γ u v̄)`, `u, v ∈ V = B`. The group `G′` can be identified with the
group of `E`-linear symplectic similitudes of `(V, ψ)` by right action on `V`: `(b, e) x = e x b`."

Here `B = ℍ[F, a, 0, c]` (`i² = a`, `j² = c`, `ij = −ji`), `E = F + F i` and `γ = i`. The
`F`-bilinear form is `skewForm x y = re (i x ȳ)` (half of `tr_{B/F}(γ x ȳ)`); the form `ψ` of the
source is its trace to `ℚ`.

* `skewForm_mul_mul`: `x ↦ e x b` with `e ∈ E` multiplies the form by `N(e) · nrd(b)`
  (and it commutes with left multiplication by `i`).
* `exists_eq_mul_mul_of_similitude`: conversely, an `F`-linear map `g` of `B` that commutes with
  left multiplication by `i` and multiplies the form by `ν ≠ 0` is `x ↦ e x b` for some `e ∈ E`
  and `b ∈ B`, and `ν = N(e) · nrd(b)`. Hypotheses: `a ≠ 0`, `c ≠ 0`, `2 ≠ 0`; `E` need not be
  a field.

So the group of `E`-linear similitudes of `(B, tr(γ x ȳ))` with multiplier in `F^×` is the image
of `E^× × B^×`, with multiplier `ν₁(b, e) = q(b) e ē` — the map `ν₁` of §3.1; the subgroup with
rational multiplier is the group `G′` of the source.

The proof: with `P = g 1` and `Q = g j`, the similitude condition gives `nrd P = ν`,
`nrd Q = −c ν` and `Q P̄ ∈ E j`, hence `Q = u j P` with `u ∈ E` of norm one; by Hilbert 90 in the
explicit form `u = e / ē` with `e = 1 + u` (or `e = i` when `u = −1`), `g x = e x (e⁻¹ P)`.
-/

namespace New.Colmez

open Quaternion

variable {F : Type*} [Field F] {a c : F}

/-- The element `u + v i` of `E = F + F i ⊆ ℍ[F, a, 0, c]`. -/
def quadElem (a c u v : F) : ℍ[F,a,0,c] := ⟨u, v, 0, 0⟩

/-- The element `j`. -/
def unitJ (a c : F) : ℍ[F,a,0,c] := ⟨0, 0, 1, 0⟩

/-- The reduced norm of `ℍ[F, a, 0, c]`. -/
def nrd (x : ℍ[F,a,0,c]) : F := x.re ^ 2 - a * x.imI ^ 2 - c * x.imJ ^ 2 + a * c * x.imK ^ 2

/-- The form `re (i x ȳ)`, half of `tr_{B/F}(γ x ȳ)` for `γ = i`. -/
def skewForm (x y : ℍ[F,a,0,c]) : F := (quadElem a c 0 1 * x * star y).re

lemma skewForm_eq (x y : ℍ[F,a,0,c]) :
    skewForm x y = a * (x.imI * y.re - x.re * y.imI) + a * c * (x.imJ * y.imK - x.imK * y.imJ) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [skewForm, quadElem, QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk]
  ring

lemma nrd_mul (x y : ℍ[F,a,0,c]) : nrd (x * y) = nrd x * nrd y := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [nrd, QuaternionAlgebra.mk_mul_mk]
  ring

lemma nrd_star (x : ℍ[F,a,0,c]) : nrd (star x) = nrd x := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [nrd, QuaternionAlgebra.star_mk]
  ring

lemma nrd_quadElem (u v : F) : nrd (quadElem a c u v) = u ^ 2 - a * v ^ 2 := by
  simp only [nrd, quadElem]
  ring

lemma mul_star_self_eq (x : ℍ[F,a,0,c]) : x * star x = quadElem a c (nrd x) 0 := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [nrd, quadElem, QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk]
  ext <;> simp <;> ring

lemma star_mul_self_eq (x : ℍ[F,a,0,c]) : star x * x = quadElem a c (nrd x) 0 := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [nrd, quadElem, QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk]
  ext <;> simp <;> ring

lemma quadElem_mul (u v u' v' : F) :
    quadElem a c u v * quadElem a c u' v' = quadElem a c (u * u' + a * v * v') (u * v' + v * u') := by
  simp only [quadElem, QuaternionAlgebra.mk_mul_mk]
  ext <;> simp

lemma quadElem_add (u v u' v' : F) :
    quadElem a c u v + quadElem a c u' v' = quadElem a c (u + u') (v + v') := by
  simp only [quadElem, QuaternionAlgebra.mk_add_mk, add_zero]

lemma quadElem_one : quadElem a c 1 0 = 1 := by
  ext <;> simp [quadElem]

lemma star_quadElem (u v : F) : star (quadElem a c u v) = quadElem a c u (-v) := by
  simp only [quadElem, QuaternionAlgebra.star_mk]
  ext <;> simp

/-- `j e = ē j` for `e ∈ E`. -/
lemma unitJ_mul_quadElem (u v : F) :
    unitJ a c * quadElem a c u v = quadElem a c u (-v) * unitJ a c := by
  simp only [quadElem, unitJ, QuaternionAlgebra.mk_mul_mk]
  ext <;> simp

/-- Every element is `x₁ + x₂ j` with `x₁, x₂ ∈ E`. -/
lemma eq_quadElem_add (x : ℍ[F,a,0,c]) :
    x = quadElem a c x.re x.imI + quadElem a c x.imJ x.imK * unitJ a c := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [quadElem, unitJ, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk_add_mk]
  ext <;> simp

lemma smul_eq_quadElem_mul (r : F) (x : ℍ[F,a,0,c]) : r • x = quadElem a c r 0 * x := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [quadElem, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.smul_mk]
  ext <;> simp

/-- An element with vanishing `1`- and `i`-components is in `E j`. -/
lemma eq_quadElem_mul_unitJ {w : ℍ[F,a,0,c]} (h0 : w.re = 0) (h1 : w.imI = 0) :
    w = quadElem a c w.imJ w.imK * unitJ a c := by
  have h := eq_quadElem_add w
  rw [h0, h1] at h
  rw [h]
  ext <;> simp [quadElem, unitJ]

/-- Elements of `F` are central. -/
lemma mul_quadElem_zero (r : F) (x : ℍ[F,a,0,c]) :
    x * quadElem a c r 0 = quadElem a c r 0 * x := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [quadElem, QuaternionAlgebra.mk_mul_mk]
  ext <;> simp <;> ring

lemma skewForm_unitI_mul_self (x : ℍ[F,a,0,c]) :
    skewForm (quadElem a c 0 1 * x) x = a * nrd x := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [skewForm_eq, nrd, quadElem, QuaternionAlgebra.mk_mul_mk]
  ring

lemma skewForm_unitI_mul (x y : ℍ[F,a,0,c]) :
    skewForm (quadElem a c 0 1 * x) y = a * (y * star x).re := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [skewForm_eq, quadElem, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.star_mk]
  ring

lemma skewForm_eq_imI (x y : ℍ[F,a,0,c]) : skewForm x y = -a * (y * star x).imI := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [skewForm_eq, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.star_mk]
  ring

lemma unitJ_mul_star_one : (unitJ a c * star (1 : ℍ[F,a,0,c])) = unitJ a c := by
  rw [star_one, mul_one]

lemma nrd_one : nrd (1 : ℍ[F,a,0,c]) = 1 := by
  rw [← quadElem_one, nrd_quadElem]
  ring

lemma nrd_unitJ : nrd (unitJ a c) = -c := by
  simp only [nrd, unitJ]
  ring

/-- **`x ↦ e x b` is a similitude** with multiplier `N(e) · nrd(b)`. -/
theorem skewForm_mul_mul (e₁ e₂ : F) (b x y : ℍ[F,a,0,c]) :
    skewForm (quadElem a c e₁ e₂ * x * b) (quadElem a c e₁ e₂ * y * b) =
      (e₁ ^ 2 - a * e₂ ^ 2) * nrd b * skewForm x y := by
  obtain ⟨b0, b1, b2, b3⟩ := b
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [skewForm_eq, nrd, quadElem, QuaternionAlgebra.mk_mul_mk]
  ring

/-- Hilbert 90 for `E = F + F i`, explicitly: an element `u` of norm one is `e / ē`, in the form
`e² = N(e) u`. -/
lemma exists_sq_eq_norm_mul (ha : a ≠ 0) (h2 : (2 : F) ≠ 0) {u₁ u₂ : F}
    (hu : u₁ ^ 2 - a * u₂ ^ 2 = 1) :
    ∃ e₁ e₂ : F, e₁ ^ 2 - a * e₂ ^ 2 ≠ 0 ∧ e₁ ^ 2 + a * e₂ ^ 2 = (e₁ ^ 2 - a * e₂ ^ 2) * u₁ ∧
      2 * e₁ * e₂ = (e₁ ^ 2 - a * e₂ ^ 2) * u₂ := by
  by_cases h : 1 + u₁ = 0
  · have hu₁ : u₁ = -1 := by linear_combination h
    have hu₂ : u₂ = 0 := by
      have h0 : a * u₂ ^ 2 = 0 := by rw [hu₁] at hu; linear_combination -hu
      exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h0).resolve_left ha)
    refine ⟨0, 1, ?_, ?_, ?_⟩
    · simpa using ha
    · rw [hu₁]; ring
    · rw [hu₂]; ring
  · refine ⟨1 + u₁, u₂, ?_, ?_, ?_⟩
    · have h_eq : (1 + u₁) ^ 2 - a * u₂ ^ 2 = 2 * (1 + u₁) := by linear_combination hu
      rw [h_eq]
      exact mul_ne_zero h2 h
    · linear_combination (-(1 : F) - u₁) * hu
    · linear_combination (-u₂) * hu

/-- **The `E`-linear similitudes of `(B, re (i x ȳ))` are the maps `x ↦ e x b`.** Let `g` be an
`F`-linear endomorphism of `B = ℍ[F, a, 0, c]` that commutes with left multiplication by `i` and
multiplies the form `re (i x ȳ)` by `ν ≠ 0`. Then `g x = e x b` for some `e = e₁ + e₂ i` and
`b ∈ B`, and `ν = N(e) · nrd(b)`. -/
theorem exists_eq_mul_mul_of_similitude (ha : a ≠ 0) (hc : c ≠ 0) (h2 : (2 : F) ≠ 0)
    (g : ℍ[F,a,0,c] →ₗ[F] ℍ[F,a,0,c])
    (hg : ∀ x, g (quadElem a c 0 1 * x) = quadElem a c 0 1 * g x) {ν : F} (hν : ν ≠ 0)
    (h : ∀ x y, skewForm (g x) (g y) = ν * skewForm x y) :
    ∃ (e₁ e₂ : F) (b : ℍ[F,a,0,c]), (∀ x, g x = quadElem a c e₁ e₂ * x * b) ∧
      ν = (e₁ ^ 2 - a * e₂ ^ 2) * nrd b := by
  obtain ⟨P, hP⟩ : ∃ P, g 1 = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, g (unitJ a c) = Q := ⟨_, rfl⟩
  -- `g` is `E`-linear: `g (x₁ + x₂ j) = x₁ P + x₂ Q`
  have hgE (u v : F) (x : ℍ[F,a,0,c]) : g (quadElem a c u v * x) = quadElem a c u v * g x := by
    have h_split : quadElem a c u v = quadElem a c u 0 + quadElem a c v 0 * quadElem a c 0 1 := by
      rw [quadElem_mul, quadElem_add]
      congr 1 <;> ring
    rw [h_split, add_mul, add_mul, map_add, mul_assoc, ← smul_eq_quadElem_mul,
      ← smul_eq_quadElem_mul, map_smul, map_smul, hg, smul_eq_quadElem_mul, smul_eq_quadElem_mul,
      mul_assoc]
  have hg_eq (x : ℍ[F,a,0,c]) :
      g x = quadElem a c x.re x.imI * P + quadElem a c x.imJ x.imK * Q := by
    have h1 := hgE x.re x.imI 1
    have h2 := hgE x.imJ x.imK (unitJ a c)
    rw [mul_one, hP] at h1
    rw [hQ] at h2
    conv_lhs => rw [eq_quadElem_add x]
    rw [map_add, h1, h2]
  -- the similitude condition on `1`, `i`, `j`, `ij`
  have hI1 : g (quadElem a c 0 1) = quadElem a c 0 1 * P := by
    have h1 := hg 1
    rwa [mul_one, hP] at h1
  have hIJ : g (quadElem a c 0 1 * unitJ a c) = quadElem a c 0 1 * Q := by
    rw [hg, hQ]
  have h_nP : nrd P = ν := by
    have h1 := h (quadElem a c 0 1) 1
    rw [hI1, hP, skewForm_unitI_mul_self, ← mul_one (quadElem a c 0 1),
      skewForm_unitI_mul_self, nrd_one] at h1
    have h1' : a * (nrd P - ν) = 0 := by linear_combination h1
    linear_combination (mul_eq_zero.1 h1').resolve_left ha
  have h_nQ : nrd Q = -c * ν := by
    have h1 := h (quadElem a c 0 1 * unitJ a c) (unitJ a c)
    rw [hIJ, hQ, skewForm_unitI_mul_self, skewForm_unitI_mul_self, nrd_unitJ] at h1
    have h1' : a * (nrd Q + c * ν) = 0 := by linear_combination h1
    linear_combination (mul_eq_zero.1 h1').resolve_left ha
  -- `W = Q P̄` lies in `E j`
  obtain ⟨W, hW⟩ : ∃ W, Q * star P = W := ⟨_, rfl⟩
  have hW_re : W.re = 0 := by
    have h1 := h (quadElem a c 0 1) (unitJ a c)
    rw [hI1, hQ, skewForm_unitI_mul, hW, ← mul_one (quadElem a c 0 1), skewForm_unitI_mul,
      unitJ_mul_star_one] at h1
    have h_j : (unitJ a c).re = 0 := rfl
    rw [h_j, mul_zero, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left ha
  have hW_imI : W.imI = 0 := by
    have h1 := h 1 (unitJ a c)
    rw [hP, hQ, skewForm_eq_imI, hW, skewForm_eq_imI, unitJ_mul_star_one] at h1
    have h_j : (unitJ a c).imI = 0 := rfl
    rw [h_j, mul_zero, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 ha)
  have hW_eq : W = quadElem a c W.imJ W.imK * unitJ a c := eq_quadElem_mul_unitJ hW_re hW_imI
  -- `ν Q = W P`, so `Q = u j P` with `u = W / ν`
  have hWP : W * P = quadElem a c ν 0 * Q := by
    rw [← hW, mul_assoc, star_mul_self_eq, h_nP, mul_quadElem_zero]
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, W.imJ / ν = u₁ := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u₂, W.imK / ν = u₂ := ⟨_, rfl⟩
  have hQ_eq : Q = quadElem a c u₁ u₂ * unitJ a c * P := by
    have h_inv : quadElem a c ν⁻¹ 0 * quadElem a c ν 0 = (1 : ℍ[F,a,0,c]) := by
      rw [quadElem_mul, ← quadElem_one]
      congr 1
      · field_simp
        ring
      · ring
    have h_u : quadElem a c ν⁻¹ 0 * quadElem a c W.imJ W.imK = quadElem a c u₁ u₂ := by
      rw [quadElem_mul, ← hu₁, ← hu₂]
      congr 1
      · field_simp
        ring
      · field_simp
        ring
    calc Q = quadElem a c ν⁻¹ 0 * (quadElem a c ν 0 * Q) := by
          rw [← mul_assoc, h_inv, one_mul]
      _ = quadElem a c ν⁻¹ 0 * (quadElem a c W.imJ W.imK * unitJ a c * P) := by
          rw [← hWP, ← hW_eq]
      _ = quadElem a c u₁ u₂ * unitJ a c * P := by
          rw [← mul_assoc, ← mul_assoc, h_u]
  -- `u` has norm one
  have hu : u₁ ^ 2 - a * u₂ ^ 2 = 1 := by
    have h_nW : nrd W = -c * ν * ν := by rw [← hW, nrd_mul, nrd_star, h_nQ, h_nP]
    have h_nW' : nrd W = -c * (W.imJ ^ 2 - a * W.imK ^ 2) := by
      simp only [nrd, hW_re, hW_imI]
      ring
    have h3 : W.imJ ^ 2 - a * W.imK ^ 2 = ν * ν := by
      have h4 : c * (W.imJ ^ 2 - a * W.imK ^ 2 - ν * ν) = 0 := by
        linear_combination h_nW' - h_nW
      linear_combination (mul_eq_zero.1 h4).resolve_left hc
    rw [← hu₁, ← hu₂]
    field_simp
    linear_combination h3
  obtain ⟨e₁, e₂, hn, he1, he2⟩ := exists_sq_eq_norm_mul ha h2 hu
  obtain ⟨n, hn_def⟩ : ∃ n, e₁ ^ 2 - a * e₂ ^ 2 = n := ⟨_, rfl⟩
  rw [hn_def] at hn he1 he2
  have h_comm (p q r s : F) : quadElem a c p q * quadElem a c r s =
      quadElem a c r s * quadElem a c p q := by
    rw [quadElem_mul, quadElem_mul]
    congr 1 <;> ring
  have h_e2 : quadElem a c e₁ e₂ * quadElem a c e₁ e₂ * quadElem a c n⁻¹ 0 =
      quadElem a c u₁ u₂ := by
    rw [quadElem_mul, quadElem_mul]
    congr 1
    · field_simp
      linear_combination he1
    · field_simp
      linear_combination he2
  have h_ee : quadElem a c e₁ e₂ * quadElem a c e₁ (-e₂) * quadElem a c n⁻¹ 0 =
      (1 : ℍ[F,a,0,c]) := by
    rw [quadElem_mul, quadElem_mul, ← quadElem_one]
    congr 1
    · field_simp
      linear_combination hn_def
    · ring
  refine ⟨e₁, e₂, quadElem a c n⁻¹ 0 * (star (quadElem a c e₁ e₂) * P), fun x ↦ ?_, ?_⟩
  · -- `e x ē = n (x₁ + x₂ u j)`
    have h_conj : quadElem a c e₁ e₂ * x * (quadElem a c n⁻¹ 0 * star (quadElem a c e₁ e₂)) =
        quadElem a c x.re x.imI + quadElem a c x.imJ x.imK * (quadElem a c u₁ u₂ * unitJ a c) := by
      conv_lhs => rw [eq_quadElem_add x]
      rw [star_quadElem, mul_add, add_mul]
      congr 1
      · calc quadElem a c e₁ e₂ * quadElem a c x.re x.imI *
              (quadElem a c n⁻¹ 0 * quadElem a c e₁ (-e₂))
            = quadElem a c x.re x.imI *
              (quadElem a c e₁ e₂ * quadElem a c e₁ (-e₂) * quadElem a c n⁻¹ 0) := by
              rw [h_comm e₁ e₂ x.re x.imI, h_comm n⁻¹ 0 e₁ (-e₂)]
              simp only [mul_assoc]
          _ = quadElem a c x.re x.imI := by rw [h_ee, mul_one]
      · have h_j : unitJ a c * (quadElem a c n⁻¹ 0 * quadElem a c e₁ (-e₂)) =
            quadElem a c n⁻¹ 0 * quadElem a c e₁ e₂ * unitJ a c := by
          rw [← mul_assoc, unitJ_mul_quadElem, mul_assoc, unitJ_mul_quadElem, neg_neg, neg_zero,
            mul_assoc]
        calc quadElem a c e₁ e₂ * (quadElem a c x.imJ x.imK * unitJ a c) *
              (quadElem a c n⁻¹ 0 * quadElem a c e₁ (-e₂))
            = quadElem a c e₁ e₂ * quadElem a c x.imJ x.imK *
              (unitJ a c * (quadElem a c n⁻¹ 0 * quadElem a c e₁ (-e₂))) := by
              simp only [mul_assoc]
          _ = quadElem a c x.imJ x.imK *
              (quadElem a c e₁ e₂ * quadElem a c e₁ e₂ * quadElem a c n⁻¹ 0 * unitJ a c) := by
              rw [h_j, h_comm e₁ e₂ x.imJ x.imK, h_comm n⁻¹ 0 e₁ e₂]
              simp only [mul_assoc]
          _ = quadElem a c x.imJ x.imK * (quadElem a c u₁ u₂ * unitJ a c) := by rw [h_e2]
    have h_assoc : quadElem a c e₁ e₂ * x *
        (quadElem a c n⁻¹ 0 * (star (quadElem a c e₁ e₂) * P)) =
        quadElem a c e₁ e₂ * x * (quadElem a c n⁻¹ 0 * star (quadElem a c e₁ e₂)) * P := by
      simp only [mul_assoc]
    rw [h_assoc, h_conj, hg_eq x, hQ_eq, add_mul]
    simp only [mul_assoc]
  · rw [nrd_mul, nrd_mul, nrd_star, nrd_quadElem, nrd_quadElem, h_nP, hn_def]
    field_simp
    ring

end New.Colmez
