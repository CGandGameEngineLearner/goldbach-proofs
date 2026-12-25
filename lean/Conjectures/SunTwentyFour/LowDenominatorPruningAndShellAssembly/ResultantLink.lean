import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Parameters

noncomputable section
open Polynomial Finset
open scoped Classical
namespace SunLow

variable {K : Type} [Field K]

def cubicPoly (A B C₂ D : K[X]) : Polynomial K[X] :=
  C A + C B * X + C C₂ * X ^ 2 + C D * X ^ 3

def sectionPoly {d : ℕ} (f : K[X]) (ell : K) (v : BoxCoeffs K d) : Polynomial K[X] :=
  cubicPoly (pA f v) (pB f ell v) (rowPoly v 0) (rowPoly v 1)

theorem model_resultant_cubic (f A B C₂ D : K[X]) :
    (model f).resultant (cubicPoly A B C₂ D) = normPoly f A B C₂ D := by
  let L := AlgebraicClosure (FractionRing K[X])
  let φ : K[X] →+* L :=
    (algebraMap (FractionRing K[X]) L).comp (algebraMap K[X] (FractionRing K[X]))
  have hφ : Function.Injective φ :=
    (RingHom.injective (algebraMap (FractionRing K[X]) L)).comp
      (IsFractionRing.injective K[X] (FractionRing K[X]))
  have hdeg4 : (X ^ 4 - C (φ f) : L[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by norm_num : 0 < 4)]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 4 - C (φ f) : L[X]) hdeg4
  have hy4 : y ^ 4 = φ f := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy
    exact hy
  have hdeg2 : (X ^ 2 + 1 : L[X]).degree ≠ 0 := by
    have hnd : (X ^ 2 + 1 : L[X]).natDegree = 2 := by compute_degree!
    rw [degree_eq_natDegree (by intro h; simp [h] at hnd), hnd]
    decide
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : L[X]) hdeg2
  have hi2 : i ^ 2 = -1 := by
    rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one, add_eq_zero_iff_eq_neg] at hi
    exact hi
  apply hφ
  let H := cubicPoly A B C₂ D
  have hres : ((model f).map φ).resultant (H.map φ) = φ ((model f).resultant H) := by
    rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, resultant_map_map]
  rw [← hres]
  let r : Fin 4 → L := ![y, -y, i * y, -(i * y)]
  let u : Fin 4 → L[X] := fun j => X - C (r j)
  have hprod : (model f).map φ = ∏ j : Fin 4, u j := by
    simp only [model, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hy4]
    rw [Fin.prod_univ_four]
    have hci : (C i : L[X]) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
    simp only [u, r, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_neg, map_mul]
    calc
      X ^ 4 - C (y ^ 4) = X ^ 4 - (C y) ^ 4 := by rw [map_pow]
      _ = (X ^ 2 - (C y) ^ 2) * (X ^ 2 - (-1) * (C y) ^ 2) := by ring
      _ = (X ^ 2 - (C y) ^ 2) * (X ^ 2 - (C i) ^ 2 * (C y) ^ 2) := by rw [hci]
      _ = (X - C y) * (X - -C y) * (X - C i * C y) * (X - -(C i * C y)) := by ring
  have hres_prod : ((model f).map φ).resultant (H.map φ) = ∏ j : Fin 4, (H.map φ).eval (r j) := by
    rw [hprod, resultant_prod_left _ _ _ _ (by simp [u]) le_rfl]
    refine prod_congr rfl fun j _ => ?_
    dsimp only [u]
    rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
  rw [hres_prod, Fin.prod_univ_four]
  have heval : ∀ z : L, (H.map φ).eval z =
      φ A + φ B * z + φ C₂ * z ^ 2 + φ D * z ^ 3 := by
    intro z
    simp [H, cubicPoly]
  have hq := quartic_norm_factor (φ A) (φ B) (φ C₂) (φ D) y i hi2
  dsimp only at hq
  calc
    (H.map φ).eval (r 0) * (H.map φ).eval (r 1) * (H.map φ).eval (r 2) * (H.map φ).eval (r 3)
        = (φ A + φ B * y + φ C₂ * y ^ 2 + φ D * y ^ 3) *
          (φ A + φ B * (-y) + φ C₂ * (-y) ^ 2 + φ D * (-y) ^ 3) *
          ((φ A + φ B * (i * y) + φ C₂ * (i * y) ^ 2 + φ D * (i * y) ^ 3) *
           (φ A + φ B * (-(i * y)) + φ C₂ * (-(i * y)) ^ 2 + φ D * (-(i * y)) ^ 3)) := by
            simp only [heval, r, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            ring
    _ = ((φ A) ^ 2 + y ^ 4 * ((φ C₂) ^ 2 - 2 * φ B * φ D)) ^ 2 -
          y ^ 4 * (2 * φ A * φ C₂ - (φ B) ^ 2 - y ^ 4 * (φ D) ^ 2) ^ 2 := hq
    _ = φ (normPoly f A B C₂ D) := by
          rw [hy4]
          have h2 : φ 2 = 2 := by rw [show (2 : K[X]) = 1 + 1 by ring, map_add, map_one]; ring
          simp [normPoly, evenPart, oddPart, h2]

theorem model_resultant_section {d : ℕ} (f : K[X]) (ell : K) (v : BoxCoeffs K d) :
    (model f).resultant (sectionPoly f ell v) = pointNorm f ell v :=
  model_resultant_cubic f (pA f v) (pB f ell v) (rowPoly v 0) (rowPoly v 1)

theorem sectionPoly_eval_on_curve {R : Type} [CommRing R] {d : ℕ}
    (f : K[X]) (ell : K) (v : BoxCoeffs K d) (ψ : K[X] →+* R) (y : R)
    (hy : y ^ 4 = ψ f) :
    ((sectionPoly f ell v).map ψ).eval y =
      ψ (X ^ (d + 64) + (1 - X ^ (d + 64) % f)) + ψ (C ell) * y +
        y ^ 2 * ∑ j : Fin 4, ψ (rowPoly v j) * y ^ j.val := by
  rw [Fin.sum_univ_four]
  simp only [sectionPoly, cubicPoly, pA, pB, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_C, map_X, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one, pow_one]
  have hf : ψ f = y ^ 4 := hy.symm
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [h3]
  simp only [map_add, map_sub, map_mul, hf]
  ring

lemma map_mod_eq {L : Type} [Field L] (σ : K →+* L) (p q : K[X]) :
    (p % q).map σ = p.map σ % q.map σ := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hq' : q.map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr hq
    have hd1 : ((p % q).map σ).degree < (q.map σ).degree := by
      rw [degree_map_eq_of_injective σ.injective, degree_map_eq_of_injective σ.injective]
      exact degree_mod_lt p hq
    have hd2 : (p.map σ % q.map σ).degree < (q.map σ).degree := degree_mod_lt _ hq'
    have hdiv : q.map σ ∣ (p % q).map σ - p.map σ % q.map σ := by
      have h1 := congrArg (Polynomial.map σ) (EuclideanDomain.div_add_mod p q)
      have h2 := EuclideanDomain.div_add_mod (p.map σ) (q.map σ)
      simp only [Polynomial.map_add, Polynomial.map_mul] at h1
      refine ⟨p.map σ / q.map σ - (p / q).map σ, ?_⟩
      linear_combination h1 - h2
    by_contra hne
    have hne' : (p % q).map σ - p.map σ % q.map σ ≠ 0 := sub_ne_zero.mpr hne
    have hle : (q.map σ).degree ≤ ((p % q).map σ - p.map σ % q.map σ).degree :=
      Polynomial.degree_le_of_dvd hdiv hne'
    have hlt : ((p % q).map σ - p.map σ % q.map σ).degree < (q.map σ).degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt hd1 hd2)
    exact not_lt_of_ge hle hlt

def mapBox {L : Type} [Semiring L] {d : ℕ} (σ : K →+* L) (v : BoxCoeffs K d) : BoxCoeffs L d :=
  fun j i => σ (v j i)

lemma rowPoly_map {L : Type} [Field L] {d : ℕ} (σ : K →+* L) (v : BoxCoeffs K d) (j : Fin 4) :
    (rowPoly v j).map σ = rowPoly (mapBox σ v) j := by
  simp [rowPoly, mapBox, Polynomial.map_sum]

lemma pA_map {L : Type} [Field L] {d : ℕ} (σ : K →+* L) (f : K[X]) (v : BoxCoeffs K d) :
    (pA f v).map σ = pA (f.map σ) (mapBox σ v) := by
  simp [pA, map_mod_eq, rowPoly_map]

lemma pB_map {L : Type} [Field L] {d : ℕ} (σ : K →+* L) (f : K[X]) (ell : K)
    (v : BoxCoeffs K d) :
    (pB f ell v).map σ = pB (f.map σ) (σ ell) (mapBox σ v) := by
  simp [pB, rowPoly_map]

lemma normPoly_map {L : Type} [Field L] (σ : K →+* L) (f A B C₂ D : K[X]) :
    (normPoly f A B C₂ D).map σ = normPoly (f.map σ) (A.map σ) (B.map σ) (C₂.map σ) (D.map σ) := by
  simp [normPoly, evenPart, oddPart]

lemma pointNorm_map {L : Type} [Field L] {d : ℕ} (σ : K →+* L) (f : K[X]) (ell : K)
    (v : BoxCoeffs K d) :
    (pointNorm f ell v).map σ = pointNorm (f.map σ) (σ ell) (mapBox σ v) := by
  simp [pointNorm, normPoly_map, pA_map, pB_map, rowPoly_map]

lemma sectionPoly_map {L : Type} [Field L] {d : ℕ} (σ : K →+* L) (f : K[X]) (ell : K)
    (v : BoxCoeffs K d) :
    (sectionPoly f ell v).map (Polynomial.mapRingHom σ) =
      sectionPoly (f.map σ) (σ ell) (mapBox σ v) := by
  simp [sectionPoly, cubicPoly, pA_map, pB_map, rowPoly_map]

end SunLow
