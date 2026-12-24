import Mathlib
import Conjectures.CenterManuscripts.ModelPaddedExistence.Core
import Conjectures.CenterManuscripts.ModelPaddedExistence.PGL3
import Conjectures.CenterManuscripts.ModelPaddedExistence.FromWeierstrass
import Conjectures.CenterManuscripts.PlaneCubicPunctures
import Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization

/-!
`ModelOpenExistence/GeneralPuncture.lean`:
1. `weierstrass_to_cubic_m0`: transforms a short Weierstrass curve `E : y² = x³ + a x + b` via
   `pgl3_transform` to a smooth cubic `w0` with ZERO rational points at infinity
   (`(X E p).ncard + 1 = (X w0 q).ncard`).
2. `puncture_weierstrass_general`: punctures a short Weierstrass curve `E` at a nodup list
   `B0` of rational points PLUS `t ≥ 2` non-rational conjugate points (from `q2` vertical
   lines `x = x_i` with `x_i³ + a x_i + b` non-square and `q3 ∈ {0, 1}` horizontal line
   `y = v_0` with `x³ + a x + b - v_0²` irreducible), producing a degree `3 + B0.length + t`
   curve `w` with `one w`, `∀ u, ¬ bad w u`, `iso E w p q`, and
   `(X E p).ncard = (X w q).ncard + B0.length`.
-/

noncomputable section

namespace Conjectures.CenterManuscripts.ModelOpenExistencePuncture

open Conjectures.CenterManuscripts.ModelPaddedExistenceCore hiding X
open Conjectures.CenterManuscripts.ModelPaddedExistencePGL3
open Conjectures.CenterManuscripts.ModelPaddedExistenceToWeierstrass
open Polynomial
open scoped Classical

/-! ### Section 1: Irreducible specializations for horizontal and vertical lines on `y² = x³ + a x + b` -/

private lemma poly_X3_add_aX_add_b_natDegree (a b : ℚ) :
    (X ^ 3 + C a * X + C b : ℚ[X]).natDegree = 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))
      (by simp))
  · simp

private lemma exists_irred_horizontal_line (a b : ℚ) (S_bad : Finset ℚ) :
    ∃ v0 : ℚ, v0 ∉ S_bad ∧ Irreducible (X ^ 3 + C a * X + C (b - v0 ^ 2) : ℚ[X]) := by
  -- Consider P(T; v) = T^3 + a T + (b - v^2) ∈ ℚ[v][T].
  -- Under Bivariate.swap it becomes -v^2 + (T^3 + a T + b) ∈ ℚ[T][v], irreducible since
  -- T^3 + a T + b has odd degree 3 (not a square in ℚ[T]).
  let f_v : Polynomial (Polynomial ℚ) :=
    -(X ^ 2) + C (X ^ 3 + C a * X + C b)
  have hf_neg : -f_v = X ^ 2 - C (X ^ 3 + C a * X + C b) := by dsimp only [f_v]; ring
  have hdeg_f : (X ^ 2 - C (X ^ 3 + C a * X + C b) : ℚ[X][X]).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; decide),
      natDegree_X_pow]
  have hmon : (-f_v).Monic := by
    rw [hf_neg]
    exact (monic_X_pow 2).sub_of_left (degree_C_le.trans_lt (by rw [degree_X_pow]; decide))
  have hneg_irred : Irreducible (-f_v) := by
    rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := FractionRing ℚ[X])]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hmon.natDegree_map, hf_neg, hdeg_f]; decide
    · intro r hr
      have hint : IsIntegral ℚ[X] r := ⟨-f_v, hmon, by
        simpa [IsRoot, eval_map] using hr⟩
      obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      have hq2 : q ^ 2 = X ^ 3 + C a * X + C b := by
        apply IsFractionRing.injective ℚ[X] (FractionRing ℚ[X])
        have h0 : r ^ 2 - algebraMap ℚ[X] (FractionRing ℚ[X]) (X ^ 3 + C a * X + C b) = 0 := by
          rw [hf_neg] at hr; simpa [IsRoot, eval_map] using hr
        rw [← hq] at h0; rw [map_pow]; exact sub_eq_zero.mp h0
      have hd : (q ^ 2).natDegree = 3 := by
        rw [hq2]; exact poly_X3_add_aX_add_b_natDegree a b
      rw [natDegree_pow] at hd
      omega
  have hf_irred : Irreducible f_v := Associated.irreducible ⟨-1, by simp⟩ hneg_irred
  let Q_biv : Polynomial (Polynomial ℚ) := Bivariate.swap f_v
  have hQ_irred : Irreducible Q_biv := hf_irred.map Bivariate.swap
  -- Embed Polynomial ℚ ≃ₐ[ℚ] MvPolynomial (Fin 1) ℚ.
  let e1 : Polynomial ℚ ≃ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).symm
  let P_mv : Polynomial (MvPolynomial (Fin 1) ℚ) := Q_biv.map e1.toRingHom
  have hP_irred : Irreducible P_mv :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e1.toRingEquiv).toMulEquiv).mpr hQ_irred
  have hQ_eq : Q_biv = X ^ 3 + C (C a) * X + C (C b - X ^ 2) := by
    dsimp only [Q_biv, f_v]
    simp only [map_add, map_neg, map_pow, map_mul, Bivariate.swap_C, Bivariate.swap_Y,
      Polynomial.map_X, Polynomial.map_C]
    rw [map_sub, map_pow]
    ring
  have hP_eq : P_mv = X ^ 3 + C (MvPolynomial.C a) * X +
      C (MvPolynomial.C b - MvPolynomial.X 0 ^ 2) := by
    have he1X : e1.toRingEquiv.toRingHom Polynomial.X = MvPolynomial.X 0 := by
      change e1 Polynomial.X = MvPolynomial.X 0
      apply e1.symm.injective
      simp [e1]
    have he1C : ∀ q : ℚ, e1.toRingEquiv.toRingHom (C q) = MvPolynomial.C q := fun q =>
      e1.commutes q
    dsimp only [P_mv]
    rw [hQ_eq]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, map_sub, map_pow, he1X, he1C]
  have hP_deg : P_mv.natDegree = 3 := by
    rw [hP_eq]
    have h1 : (X ^ 3 + C (MvPolynomial.C a) * X : (MvPolynomial (Fin 1) ℚ)[X]).natDegree = 3 := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 3
      · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X, natDegree_X_pow]; decide)
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [natDegree_C, h1]; decide
  let b_avoid : MvPolynomial (Fin 1) ℚ := ∏ s ∈ S_bad, (MvPolynomial.X 0 - MvPolynomial.C s)
  have hb_ne : b_avoid ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _ h0
    have := congrArg (MvPolynomial.eval (fun _ => s + 1)) h0
    simp at this
  obtain ⟨xv, hxv_b, hspec_irred, _, _⟩ :=
    Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization 1 P_mv b_avoid
      hP_irred (by omega) hb_ne
  refine ⟨xv 0, ?_, ?_⟩
  · intro hmem
    apply hxv_b
    dsimp only [b_avoid]
    rw [map_prod]
    exact Finset.prod_eq_zero hmem (by simp)
  · have hmap : P_mv.map (MvPolynomial.eval xv) = X ^ 3 + C a * X + C (b - (xv 0) ^ 2) := by
      rw [hP_eq]
      simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X]
    rwa [← hmap]

private lemma exists_nonsquare_weierstrass_x (a b : ℚ) (S_bad : Finset ℚ) :
    ∃ x0 : ℚ, x0 ∉ S_bad ∧ Irreducible (X ^ 2 - C (x0 ^ 3 + a * x0 + b) : ℚ[X]) := by
  let p_v : Polynomial (Polynomial ℚ) := X ^ 2 - C (X ^ 3 + C a * X + C b)
  have hdeg_p : p_v.natDegree = 2 := by
    dsimp only [p_v]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; decide),
      natDegree_X_pow]
  have hmon : p_v.Monic :=
    (monic_X_pow 2).sub_of_left (degree_C_le.trans_lt (by rw [degree_X_pow]; decide))
  have hp_irred : Irreducible p_v := by
    rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := FractionRing ℚ[X])]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hmon.natDegree_map, hdeg_p]; decide
    · intro r hr
      have hint : IsIntegral ℚ[X] r := ⟨p_v, hmon, by simpa [IsRoot, eval_map] using hr⟩
      obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      have hq2 : q ^ 2 = X ^ 3 + C a * X + C b := by
        apply IsFractionRing.injective ℚ[X] (FractionRing ℚ[X])
        have h0 : r ^ 2 - algebraMap ℚ[X] (FractionRing ℚ[X]) (X ^ 3 + C a * X + C b) = 0 := by
          simpa [p_v, IsRoot, eval_map] using hr
        rw [← hq] at h0; rw [map_pow]; exact sub_eq_zero.mp h0
      have hd : (q ^ 2).natDegree = 3 := by
        rw [hq2]; exact poly_X3_add_aX_add_b_natDegree a b
      rw [natDegree_pow] at hd
      omega
  let e1 : Polynomial ℚ ≃ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).symm
  let P_mv : Polynomial (MvPolynomial (Fin 1) ℚ) := p_v.map e1.toRingHom
  have hP_irred : Irreducible P_mv :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e1.toRingEquiv).toMulEquiv).mpr hp_irred
  have hP_eq : P_mv = X ^ 2 - C (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b) := by
    have he1X : e1.toRingEquiv.toRingHom Polynomial.X = MvPolynomial.X 0 := by
      change e1 Polynomial.X = MvPolynomial.X 0
      apply e1.symm.injective; simp [e1]
    have he1C : ∀ q : ℚ, e1.toRingEquiv.toRingHom (C q) = MvPolynomial.C q := fun q =>
      e1.commutes q
    dsimp only [P_mv, p_v]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, map_add, map_mul, map_pow, he1X, he1C]
  have hP_deg : P_mv.natDegree = 2 := by
    rw [hP_eq, natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; decide),
      natDegree_X_pow]
  let b_avoid : MvPolynomial (Fin 1) ℚ := ∏ s ∈ S_bad, (MvPolynomial.X 0 - MvPolynomial.C s)
  have hb_ne : b_avoid ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _ h0
    have := congrArg (MvPolynomial.eval (fun _ => s + 1)) h0
    simp at this
  obtain ⟨xv, hxv_b, hspec_irred, _, _⟩ :=
    Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization 1 P_mv b_avoid
      hP_irred (by omega) hb_ne
  refine ⟨xv 0, ?_, ?_⟩
  · intro hmem
    apply hxv_b
    dsimp only [b_avoid]
    rw [map_prod]
    exact Finset.prod_eq_zero hmem (by simp)
  · have hmap : P_mv.map (MvPolynomial.eval xv) = X ^ 2 - C ((xv 0) ^ 3 + a * (xv 0) + b) := by
      rw [hP_eq]
      simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X]
    rwa [← hmap]

/-! ### Section 2: `weierstrass_to_cubic_m0` via `pgl3_transform` -/

theorem weierstrass_to_cubic_m0 {E : L} {ce a b : ℚ}
    (hce : 0 < ce) (hE_one : one E) (hE_deg : (poly E).totalDegree = 3)
    (hrat_E : rat E = MvPolynomial.C ce *
      (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
        MvPolynomial.C b))) :
    ∃ (w0 : L) (p q : M),
      one w0 ∧ (poly w0).totalDegree = 3 ∧ iso E w0 p q ∧
      (ModelPaddedExistenceCore.X E p).ncard + 1 = (ModelPaddedExistenceCore.X w0 q).ncard := by
  obtain ⟨v0, _, hirred⟩ := exists_irred_horizontal_line a b ∅
  have hno_root : ∀ x : ℚ, x ^ 3 + a * x + (b - v0 ^ 2) ≠ 0 := by
    intro x hx
    have hdeg3 : (X ^ 3 + C a * X + C (b - v0 ^ 2) : ℚ[X]).natDegree = 3 :=
      poly_X3_add_aX_add_b_natDegree a (b - v0 ^ 2)
    have hroot : (X ^ 3 + C a * X + C (b - v0 ^ 2) : ℚ[X]).IsRoot x := by
      simpa [IsRoot] using hx
    exact hirred.not_isRoot_of_natDegree_ne_one (by omega) hroot
  -- A sends (X', Y', Z') ↦ (X', v0 Y' + Z', Y'); B is its exact inverse.
  let A : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 0, 0], ![0, v0, 1], ![0, 1, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 0, 0], ![0, 0, 1], ![0, 1, -v0]]
  have hAB : A * B = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.one_apply]
  have hBA : B * A = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.one_apply]
  obtain ⟨w0, c_pos, p, q, hc_pos, hrat_w0, hw0_one, hw0_deg, hiso, hcard⟩ :=
    pgl3_transform hE_one hE_deg A B hAB hBA
  -- Compute homog3 (rat E) explicitly.
  have hhomE : ∀ u0 u1 u2 : ℚ, MvPolynomial.eval ![u0, u1, u2] (homog3 (rat E)) =
      ce * (u1 ^ 2 * u2 - (u0 ^ 3 + a * u0 * u2 ^ 2 + b * u2 ^ 3)) := by
    intro u0 u1 u2
    have hE_hom : homog3 (rat E) = MvPolynomial.C ce *
        (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
          (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 +
            MvPolynomial.C b * MvPolynomial.X 2 ^ 3)) := by
      have h1 : (homog3 (rat E)).IsHomogeneous 3 :=
        homog3_isHomogeneous (rat E) (by rw [rat_totalDegree, hE_deg])
      have h2 : (MvPolynomial.C ce *
          (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
            (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 +
              MvPolynomial.C b * MvPolynomial.X 2 ^ 3)) : MvPolynomial (Fin 3) ℚ).IsHomogeneous 3 := by
        have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 1 :=
          MvPolynomial.isHomogeneous_X ℚ 0
        have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 1 :=
          MvPolynomial.isHomogeneous_X ℚ 1
        have hX2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 1 :=
          MvPolynomial.isHomogeneous_X ℚ 2
        have hC : ∀ r : ℚ, (MvPolynomial.C r : MvPolynomial (Fin 3) ℚ).IsHomogeneous 0 :=
          MvPolynomial.isHomogeneous_C _
        have t1 : (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 3 := by
          simpa using (hX1.pow 2).mul hX2
        have t2 : (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 3 := by
          simpa using hX0.pow 3
        have t3 : (MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 3 := by
          simpa using ((hC a).mul hX0).mul (hX2.pow 2)
        have t4 : (MvPolynomial.C b * MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 3 := by
          simpa using (hC b).mul (hX2.pow 3)
        simpa using (hC ce).mul (t1.sub ((t2.add t3).add t4))
      -- Compare by mapping to K and using eq_of_isHomogeneous_aeval_one!
      apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
      apply eq_of_isHomogeneous_aeval_one
      · exact h1.map (algebraMap ℚ K)
      · exact h2.map (algebraMap ℚ K)
      · have hmap_eq : MvPolynomial.map (algebraMap ℚ K) (homog3 (rat E)) =
            homogDeg (MvPolynomial.map (algebraMap ℚ K) (rat E)) 3 := by
          rw [map_homog3 (algebraMap ℚ K) (algebraMap ℚ K).injective]; rfl
        rw [hmap_eq, aeval_homogDeg_one, hrat_E]
        simp [map_mul, map_sub, map_add, map_pow]
    rw [hE_hom]
    simp [MvPolynomial.eval_C, MvPolynomial.eval_X]
  -- Dset E = {none}, so (Dset E).ncard = 1.
  have hDset_E : Dset E = {none} := by
    ext t
    cases t with
    | none =>
      simp only [Set.mem_singleton_iff, iff_true]
      rw [(Dset_iff_homog3 hE_deg).2, hhomE]
      ring
    | some s =>
      simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false]
      rw [(Dset_iff_homog3 hE_deg).1, hhomE]
      intro h0
      have : ce * -1 = 0 := by simpa using h0
      linarith
  have hDE_card : (Dset E).ncard = 1 := by rw [hDset_E, Set.ncard_singleton]
  -- Dset w0 = ∅, so (Dset w0).ncard = 0!
  have hhom_w0 : homog3 (rat w0) = MvPolynomial.C c_pos * actMat A (homog3 (rat E)) := by
    have h1 : (homog3 (rat w0)).IsHomogeneous 3 :=
      homog3_isHomogeneous (rat w0) (by rw [rat_totalDegree, hw0_deg])
    have h2 : (MvPolynomial.C c_pos * actMat A (homog3 (rat E))).IsHomogeneous 3 := by
      have hE1 : (homog3 (rat E)).IsHomogeneous 3 :=
        homog3_isHomogeneous (rat E) (by rw [rat_totalDegree, hE_deg])
      simpa using (MvPolynomial.isHomogeneous_C _ c_pos).mul (actMat_isHomogeneous A hE1)
    apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
    apply eq_of_isHomogeneous_aeval_one
    · exact h1.map (algebraMap ℚ K)
    · exact h2.map (algebraMap ℚ K)
    · have hmap_eq : MvPolynomial.map (algebraMap ℚ K) (homog3 (rat w0)) =
          homogDeg (MvPolynomial.map (algebraMap ℚ K) (rat w0)) 3 := by
        rw [map_homog3 (algebraMap ℚ K) (algebraMap ℚ K).injective]; rfl
      rw [hmap_eq, aeval_homogDeg_one, hrat_w0]
      simp only [map_mul, MvPolynomial.map_C, MvPolynomial.aeval_C]
      congr 1
      have hcomm : ∀ q : MvPolynomial (Fin 3) ℚ, MvPolynomial.map (algebraMap ℚ K)
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : QP)] q) =
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)]
            (MvPolynomial.map (algebraMap ℚ K) q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C r => simp
        | add p1 p2 ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]
        | mul_X p1 i ih =>
          rw [map_mul, map_mul, map_mul, map_mul, ih]
          fin_cases i <;> simp
      exact hcomm (actMat A (homog3 (rat E)))
  have hDset_w0 : Dset w0 = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    cases t with
    | none =>
      rw [(Dset_iff_homog3 hw0_deg).2, hhom_w0, map_mul, MvPolynomial.eval_C, eval_actMat]
      have hvec : A.mulVec ![0, 1, 0] = ![0, v0, 1] := by
        ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hvec, hhomE]
      intro h0
      have h1 : v0 ^ 2 - b = 0 := by
        have := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc_pos.ne')).resolve_left hce.ne'
        linarith
      exact hno_root 0 (by linarith)
    | some s =>
      rw [(Dset_iff_homog3 hw0_deg).1, hhom_w0, map_mul, MvPolynomial.eval_C, eval_actMat]
      have hvec : A.mulVec ![1, s, 0] = ![1, v0 * s, s] := by
        ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hvec, hhomE]
      intro h0
      have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc_pos.ne')).resolve_left hce.ne'
      by_cases hs : s = 0
      · subst hs; norm_num at h1
      · apply hno_root (1 / s)
        have hmul : s ^ 3 * ((1 / s) ^ 3 + a * (1 / s) + (b - v0 ^ 2)) = 0 := by
          field_simp [hs]
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hs)
  have hDw0_card : (Dset w0).ncard = 0 := by rw [hDset_w0, Set.ncard_empty]
  rw [hDE_card, hDw0_card, add_zero] at hcard
  exact ⟨w0, p, q, hw0_one, hw0_deg, hiso, hcard⟩

/-! ### Section 3: CRT in `ℚ[X]` and generalized perturbation with `IsCoprime d H` -/

private lemma isCoprime_list_prod_right {f : ℚ[X]} {ls : List ℚ[X]}
    (h : ∀ g ∈ ls, IsCoprime f g) : IsCoprime f ls.prod := by
  induction ls with
  | nil => simpa using isCoprime_one_right
  | cons a ls ih =>
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul_right (ih fun g hg => h g (List.mem_cons_of_mem a hg))

private lemma isCoprime_list_prod_left {ls : List ℚ[X]} {g : ℚ[X]}
    (h : ∀ f ∈ ls, IsCoprime f g) : IsCoprime ls.prod g :=
  (isCoprime_list_prod_right fun f hf => (h f hf).symm).symm

private lemma crt_list :
    ∀ (fs gs : List ℚ[X]) (hlen : fs.length = gs.length),
      fs.Pairwise IsCoprime →
      ∃ r : ℚ[X], ∀ i : Fin fs.length, fs.get i ∣ (r - gs.get ⟨i.1, by omega⟩) := by
  intro fs
  induction fs with
  | nil =>
    intro gs _ _
    exact ⟨0, fun i => Fin.elim0 i⟩
  | cons f fs ih =>
    intro gs hlen hpw
    cases gs with
    | nil => simp at hlen
    | cons g gs =>
      have hlen' : fs.length = gs.length := by simpa using hlen
      rw [List.pairwise_cons] at hpw
      obtain ⟨r', hr'⟩ := ih gs hlen' hpw.2
      have hcop : IsCoprime f fs.prod := by
        have haux : ∀ l : List ℚ[X], (∀ q ∈ l, IsCoprime f q) → IsCoprime f l.prod := by
          intro l hl
          induction l with
          | nil => simpa using isCoprime_one_right
          | cons a l ihl =>
            rw [List.prod_cons]
            exact (hl a (List.mem_cons_self ..)).mul_right (ihl fun q hq => hl q (List.mem_cons_of_mem a hq))
        exact haux fs hpw.1
      obtain ⟨u, v, huv⟩ := hcop
      let r : ℚ[X] := g + f * u * (r' - g)
      refine ⟨r, fun i => ?_⟩
      cases i using Fin.cases with
      | zero =>
        change f ∣ (r - g)
        refine ⟨u * (r' - g), ?_⟩
        dsimp only [r]; ring
      | succ j =>
        change fs.get j ∣ (r - gs.get ⟨j.1, by omega⟩)
        have h1 : r - r' = -(fs.prod * v * (r' - g)) := by
          dsimp only [r]
          linear_combination (r' - g) * huv
        have hdvd1 : fs.get j ∣ (r - r') := by
          rw [h1, dvd_neg]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (List.dvd_prod (List.get_mem fs j)) _) _
        have hdvd2 : fs.get j ∣ (r' - gs.get ⟨j.1, by omega⟩) := hr' j
        have hsum : r - gs.get ⟨j.1, by omega⟩ = (r - r') + (r' - gs.get ⟨j.1, by omega⟩) := by ring
        rw [hsum]
        exact dvd_add hdvd1 hdvd2

private lemma exists_distinct_nonsquare_xs (a b : ℚ) (n : ℕ) :
    ∃ xs : List ℚ, xs.length = n ∧ xs.Nodup ∧
      ∀ x ∈ xs, Irreducible (X ^ 2 - C (x ^ 3 + a * x + b) : ℚ[X]) := by
  induction n with
  | zero => exact ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | succ n ih =>
    obtain ⟨xs, hlen, hnd, hirr⟩ := ih
    obtain ⟨x0, hx0_not, hx0_irr⟩ := exists_nonsquare_weierstrass_x a b xs.toFinset
    refine ⟨x0 :: xs, by simp [hlen], List.nodup_cons.mpr ⟨fun h => hx0_not (List.mem_toFinset.mpr h), hnd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hx0_irr
    · exact hirr x hmem

set_option maxHeartbeats 800000 in
private lemma perturb_coprime {E : L} (ha : CubicPunctureProof.Abs E) {c m : ℚ} (hm : m ≠ 0)
    (A B_c C₀ r d h : ℚ[X]) (fs : List ℚ[X])
    (hd_prod : d = fs.prod) (hfs_irr : ∀ f ∈ fs, Irreducible f)
    (hd : 0 < d.natDegree)
    (he : r ^ 3 + A * r ^ 2 + B_c * r + C₀ = d * h)
    (ef : MvPolynomial.C m * CubicPunctureProof.shear c (CubicPunctureProof.rat E) =
      CubicPunctureProof.bv (CubicPunctureProof.cub 1 A B_c C₀))
    (hk : IsCoprime d (3 * r ^ 2 + 2 * A * r + B_c))
    (hr : r.natDegree ≤ d.natDegree) :
    ∃ p H : ℚ[X], p.natDegree ≤ d.natDegree ∧
      (∀ x : ℚ, d.eval x = 0 → p.eval x = r.eval x) ∧
      p ^ 3 + A * p ^ 2 + B_c * p + C₀ = d * H ∧
      (∀ x : ℚ, H.eval x ≠ 0) ∧
      IsCoprime d H := by
  let j := 3 * r + A
  let k := 3 * r ^ 2 + 2 * A * r + B_c
  -- Step 1: For each irreducible factor f ∈ fs, f ∣ (h + C lam * k) for AT MOST ONE lam ∈ ℚ!
  have hbad_lam_f : ∀ f ∈ fs, ∃ S_f : Finset ℚ, ∀ lam : ℚ, lam ∉ S_f → ¬ f ∣ (h + C lam * k) := by
    intro f hf
    have hcop_f : IsCoprime f k := by
      have hf_dvd_d : f ∣ d := by rw [hd_prod]; exact List.dvd_prod hf
      obtain ⟨q, rfl⟩ := hf_dvd_d
      exact hk.of_mul_left_left
    by_cases hex : ∃ lam0 : ℚ, f ∣ (h + C lam0 * k)
    · obtain ⟨lam0, hlam0⟩ := hex
      refine ⟨{lam0}, fun lam hlam hdvd => ?_⟩
      have hne : lam - lam0 ≠ 0 := sub_ne_zero.mpr (fun h0 => hlam (Finset.mem_singleton.mpr h0))
      have hdiff : f ∣ C (lam - lam0) * k := by
        have : C (lam - lam0) * k = (h + C lam * k) - (h + C lam0 * k) := by rw [map_sub]; ring
        rw [this]; exact dvd_sub hdvd hlam0
      have hunit : IsUnit (C (lam - lam0) : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)
      have hf_dvd_k : f ∣ k := hunit.dvd_mul_left.mp hdiff
      exact (hfs_irr f hf).not_isUnit (hcop_f.isUnit_of_dvd' dvd_rfl hf_dvd_k)
    · push_neg at hex
      exact ⟨∅, fun lam _ => hex lam⟩
  let S_bad : Finset ℚ := fs.toFinset.biUnion fun f =>
    if hf : f ∈ fs then (hbad_lam_f f hf).choose else ∅
  have havoid : ∀ lam : ℚ, lam ∉ S_bad → ∀ f ∈ fs, ¬ f ∣ (h + C lam * k) := by
    intro lam hlam f hf
    apply (hbad_lam_f f hf).choose_spec lam
    intro hmem
    apply hlam
    refine Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf, ?_⟩
    rw [dif_pos hf]
    exact hmem
  -- Step 2: Apply HilbertIrreducibleSpecialization to Bivariate.swap (cub (d^2) (j*d) k h)
  -- with b_avoid avoiding S_bad!
  have hi := CubicPunctureProof.absShear ha c m hm
  rw [ef, CubicPunctureProof.translateForm _ _ _ _ _ _ he] at hi
  have hirr_in : Irreducible (CubicPunctureProof.cub 1 j k (d * h)) := by
    apply (CubicPunctureProof.cubM j k (d * h)).isPrimitive.irreducible_of_irreducible_map_of_injective
      CubicPunctureProof.extInject
    rw [CubicPunctureProof.cubMap, map_one, map_mul]
    exact CubicPunctureProof.absIn hi
  let p_biv : Polynomial (Polynomial ℚ) := CubicPunctureProof.cub (d ^ 2) (j * d) k h
  have hp_biv_irred : Irreducible p_biv :=
    CubicPunctureProof.paramIrred hirr_in (ne_zero_of_natDegree_gt hd) hk
  let q_biv : Polynomial (Polynomial ℚ) := Bivariate.swap p_biv
  have hq_biv_irred : Irreducible q_biv := hp_biv_irred.map Bivariate.swap
  have hq_deg : 2 ≤ q_biv.natDegree := by
    have hd2_ne : (d ^ 2).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (pow_ne_zero 2 (ne_zero_of_natDegree_gt hd))
    have hc_ne : q_biv.coeff (d ^ 2).natDegree ≠ 0 := by
      intro hc0
      have h3 := congrArg (fun u : ℚ[X] => u.coeff 3) hc0
      rw [CubicPunctureProof.swapCoeff] at h3
      simp only [p_biv, CubicPunctureProof.cub3, coeff_zero] at h3
      exact hd2_ne h3
    have hle := le_natDegree_of_ne_zero hc_ne
    rw [natDegree_pow] at hle
    omega
  let e1 : Polynomial ℚ ≃ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).symm
  let P_mv : Polynomial (MvPolynomial (Fin 1) ℚ) := q_biv.map e1.toRingHom
  have hP_irred : Irreducible P_mv :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e1.toRingEquiv).toMulEquiv).mpr hq_biv_irred
  have hP_deg : 2 ≤ P_mv.natDegree := by
    rw [natDegree_map_eq_of_injective e1.injective]; exact hq_deg
  let b_avoid : MvPolynomial (Fin 1) ℚ := ∏ s ∈ S_bad, (MvPolynomial.X 0 - MvPolynomial.C s)
  have hb_ne : b_avoid ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _ h0
    have := congrArg (MvPolynomial.eval (fun _ => s + 1)) h0
    simp at this
  obtain ⟨xv, hxv_b, hspec_irred, hspec_deg, hspec_noroot⟩ :=
    Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization 1 P_mv b_avoid
      hP_irred hP_deg hb_ne
  let lam : ℚ := xv 0
  have hlam_good : lam ∉ S_bad := by
    intro hmem; apply hxv_b
    dsimp only [b_avoid]; rw [map_prod]
    exact Finset.prod_eq_zero hmem (by simp [lam])
  let p : ℚ[X] := r + C lam * d
  let H : ℚ[X] := d ^ 2 * C lam ^ 3 + j * d * C lam ^ 2 + k * C lam + h
  have hH_eq_map : P_mv.map (MvPolynomial.eval xv) = H := by
    have hev_e1 : (MvPolynomial.eval xv).comp e1.toRingHom = Polynomial.evalRingHom lam := by
      ext
      · simp [e1]
      · have he1X : e1 Polynomial.X = MvPolynomial.X 0 := by
          apply e1.symm.injective; simp [e1]
        simp [he1X, lam]
    have hcomp : P_mv.map (MvPolynomial.eval xv) = q_biv.map (Polynomial.evalRingHom lam) := by
      dsimp only [P_mv]; rw [Polynomial.map_map, hev_e1]
    rw [hcomp]
    have hmap_id : ∀ u : ℚ[X], (u.map C).map (Polynomial.evalRingHom lam) = u := fun u => by
      rw [Polynomial.map_map]
      have hid : (Polynomial.evalRingHom lam).comp (C : ℚ →+* ℚ[X]) = RingHom.id ℚ := by
        ext q; simp
      rw [hid, Polynomial.map_id]
    have hq_exp : q_biv = (d ^ 2).map C * C X ^ 3 +
        (j * d).map C * C X ^ 2 + k.map C * C X + h.map C := by
      dsimp only [q_biv, p_biv, CubicPunctureProof.cub]
      simp only [map_add, map_mul, map_pow, Bivariate.swap_C, Bivariate.swap_Y,
        Polynomial.map_pow, Polynomial.map_mul]
    rw [hq_exp]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      hmap_id, coe_evalRingHom, eval_X]
    rfl
  have hp_deg : p.natDegree ≤ d.natDegree :=
    (natDegree_add_le _ _).trans (max_le hr (natDegree_C_mul_le _ _))
  have hp_eq : p ^ 3 + A * p ^ 2 + B_c * p + C₀ = d * H := by
    dsimp only [p, H, j, k]
    linear_combination he
  have hH_free : ∀ x : ℚ, H.eval x ≠ 0 := by
    rw [← hH_eq_map]; exact hspec_noroot
  have hcop_dH : IsCoprime d H := by
    rw [hd_prod]
    apply isCoprime_list_prod_left
    intro f hf
    rw [(hfs_irr f hf).coprime_iff_not_dvd]
    intro hfH
    apply havoid lam hlam_good f hf
    have hf_dvd_d : f ∣ d := by rw [hd_prod]; exact List.dvd_prod hf
    have hdiff : H - (h + C lam * k) = d * (d * C lam ^ 3 + j * C lam ^ 2) := by
      dsimp only [H]; ring
    have hf_diff : f ∣ (H - (h + C lam * k)) := by
      rw [hdiff]; exact dvd_mul_of_dvd_left hf_dvd_d _
    have hrewrite : h + C lam * k = H - (H - (h + C lam * k)) := by ring
    rw [hrewrite]
    exact dvd_sub hfH hf_diff
  refine ⟨p, H, hp_deg, ?_, hp_eq, hH_free, hcop_dH⟩
  intro x hdx
  dsimp only [p]
  rw [eval_add, eval_mul, eval_C, hdx, mul_zero, add_zero]

/-! ### Section 4: Generalized puncture of a short Weierstrass curve -/

private lemma dual_regular_of_chart {E w : L} {c m n : ℚ} {j k d h p u : ℚ[X]}
    (hm : m ≠ 0) (hn : n ≠ 0) (hfree : ∀ x : ℚ, h.eval x ≠ 0)
    (hsrc : MvPolynomial.C m * CubicPunctureProof.shear c (CubicPunctureProof.rat E) =
      CubicPunctureProof.inputForm j k d h p)
    (htgt : CubicPunctureProof.rat w = MvPolynomial.C n * CubicPunctureProof.outputForm j k d h u)
    (hregE : CubicPunctureProof.Reg (CubicPunctureProof.rat E)) :
    CubicPunctureProof.Reg (CubicPunctureProof.rat w) := by
  open TrivSqZeroExt in
  have atIn : ∀ {S : Type} [CommRing S] [Algebra ℚ S] (x y : S),
      algebraMap ℚ S m * MvPolynomial.aeval ![x + algebraMap ℚ S c * y, y]
        (CubicPunctureProof.rat E) =
      CubicPunctureProof.leftEq (aeval x j) (aeval x k) (aeval x d) (aeval x h)
        (y - aeval x p) := by
    intro S _ _ x y
    have e := congrArg (MvPolynomial.aeval ![x, y]) hsrc
    simpa only [CubicPunctureProof.inputForm, CubicPunctureProof.leftEq, map_mul, map_pow,
      map_add, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      CubicPunctureProof.atShear, CubicPunctureProof.atInc, Matrix.cons_val_one,
      Matrix.cons_val_zero] using e
  have atOut : ∀ {S : Type} [CommRing S] [Algebra ℚ S] (x t : S),
      MvPolynomial.aeval ![x, t] (CubicPunctureProof.rat w) =
      algebraMap ℚ S n * CubicPunctureProof.rightEq (aeval x j) (aeval x k) (aeval x d)
        (aeval x h) (t + aeval x u) := by
    intro S _ _ x t
    have e := congrArg (MvPolynomial.aeval ![x, t]) htgt
    simpa only [CubicPunctureProof.outputForm, CubicPunctureProof.rightEq, map_mul, map_pow,
      map_add, map_neg, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      CubicPunctureProof.atInc, Matrix.cons_val_one, Matrix.cons_val_zero] using e
  intro x t hbad
  have ht0 : CubicPunctureProof.rightEq (j.eval x) (k.eval x) (d.eval x) (h.eval x)
      (t + u.eval x) = 0 := by
    have hz := (CubicPunctureProof.jetZero _ _ _ hbad).1
    have ho := atOut (S := ℚ) x t
    rw [hz] at ho
    exact (mul_eq_zero.mp ho.symm).resolve_left hn
  have hw : t + u.eval x ≠ 0 := by
    intro he; simp [CubicPunctureProof.rightEq, he, hfree x] at ht0
  let y : ℚ := CubicPunctureProof.recip (h.eval x) (t + u.eval x) + p.eval x
  have hy : y - p.eval x = CubicPunctureProof.recip (h.eval x) (t + u.eval x) :=
    (by ring)
  have hrecNZ := CubicPunctureProof.recipNZ (hfree x) hw
  apply hregE (x + c * y) y
  intro A Y hA hY
  let ac := algebraMap ℚ CubicPunctureProof.Dual c
  let X_d := A - ac * Y
  have hx : X_d.fst = x := by simp [X_d, ac, algebraMap_eq_inl, hA, hY]
  let Z1 := Y - aeval X_d p
  have hz : Z1.fst = CubicPunctureProof.recip (h.eval x) (t + u.eval x) := by
    dsimp only [Z1]; rw [fst_sub, hY, CubicPunctureProof.fstEval, hx, hy]
  let H_d := aeval X_d h
  have he : H_d.fst = h.eval x := (CubicPunctureProof.fstEval _ _).trans (by rw [hx])
  let W_d := -H_d * Z1⁻¹
  have ew : W_d.fst = t + u.eval x := by
    dsimp only [W_d]
    rw [fst_mul, fst_neg, he, fst_inv, hz, ← div_eq_mul_inv]
    exact CubicPunctureProof.recipTwice (hfree x) hw
  let T_d := W_d - aeval X_d u
  have et : T_d.fst = t := by
    dsimp only [T_d]; rw [fst_sub, ew, CubicPunctureProof.fstEval, hx]; ring
  have hout := hbad X_d T_d hx et
  rw [atOut, show T_d + aeval X_d u = W_d from sub_add_cancel _ _] at hout
  have hu_n : IsUnit (algebraMap ℚ CubicPunctureProof.Dual n) := (isUnit_iff_ne_zero.mpr hn).map _
  have hr := hu_n.mul_right_injective (hout.trans (mul_zero _).symm)
  have eq_zw : Z1 * W_d = -H_d := by
    dsimp only [W_d]
    rw [mul_left_comm, TrivSqZeroExt.mul_inv_cancel (hz.symm ▸ hrecNZ : Z1.fst ≠ 0), mul_one]
  have uw : IsUnit W_d := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (ew.symm ▸ hw))
  have uh : IsUnit H_d := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (he.symm ▸ hfree x))
  have heq := (CubicPunctureProof.relEq _ _ _ _ _ _ eq_zw uw uh).mpr hr
  have hin := (atIn X_d Y).trans heq
  rw [show X_d + algebraMap ℚ CubicPunctureProof.Dual c * Y = A from sub_add_cancel _ _] at hin
  have um : IsUnit (algebraMap ℚ CubicPunctureProof.Dual m) := (isUnit_iff_ne_zero.mpr hm).map _
  exact um.mul_right_injective (hin.trans (mul_zero _).symm)

set_option maxHeartbeats 2000000 in
theorem puncture_weierstrass_general {E : L} {ce a b : ℚ}
    (hce : 0 < ce) (hE_one : one E) (hE_deg : (poly E).totalDegree = 3)
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hrat_E : rat E = MvPolynomial.C ce *
      (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
        MvPolynomial.C b)))
    {B0 : List (ℚ × ℚ)} (hB0_nodup : B0.Nodup) (hB0_mem : ∀ v ∈ B0, v ∈ Z E)
    {t : ℕ} (ht : 2 ≤ t) :
    ∃ (w : L) (p q : M),
      one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = 3 + B0.length + t ∧
      iso E w p q ∧ (ModelPaddedExistenceCore.X E p).ncard = (ModelPaddedExistenceCore.X w q).ncard + B0.length := by
  -- Step 1: Pick a rational shear c ≠ 0 separating projections of B0 and transverse at every v ∈ B0.
  let Bfin : Finset (ℚ × ℚ) := B0.toFinset
  let bad_c : Finset ℚ :=
    insert 0
      ((Bfin.biUnion fun u => Bfin.biUnion fun v =>
          if u.2 = v.2 then ∅ else {(u.1 - v.1) / (u.2 - v.2)}) ∪
       (Bfin.biUnion fun v =>
          if 3 * v.1 ^ 2 + a = 0 then ∅ else {2 * v.2 / (3 * v.1 ^ 2 + a)}))
  have hex_c : ∃ c : ℚ, c ∉ bad_c := by
    by_contra h; push_neg at h
    exact Set.infinite_univ (bad_c.finite_toSet.subset fun x _ => h x)
  obtain ⟨c, hc_not⟩ := hex_c
  have hc_ne : c ≠ 0 := fun h => hc_not (h ▸ Finset.mem_insert_self 0 _)
  have hc_inj : Set.InjOn (CubicPunctureProof.coord c) Bfin := by
    intro u hu v hv heq
    by_cases hy : u.2 = v.2
    · have hx : u.1 = v.1 := by
        dsimp only [CubicPunctureProof.coord] at heq; rw [hy] at heq; linarith
      exact Prod.ext hx hy
    · exfalso
      apply hc_not
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩⟩))
      rw [if_neg hy, Finset.mem_singleton]
      have hsub : u.2 - v.2 ≠ 0 := sub_ne_zero.mpr hy
      dsimp only [CubicPunctureProof.coord] at heq
      field_simp [hsub]; linarith
  have hc_trans : ∀ v ∈ B0, c * (3 * v.1 ^ 2 + a) - 2 * v.2 ≠ 0 := by
    intro v hv h0
    have hvZ : v.2 ^ 2 = v.1 ^ 3 + a * v.1 + b := by
      have h1 : MvPolynomial.aeval ![v.1, v.2] (rat E) = 0 := (rat_eval E v.1 v.2).trans (hB0_mem v hv)
      rw [hrat_E, map_mul, MvPolynomial.aeval_C] at h1
      have h2 := (mul_eq_zero.mp h1).resolve_left hce.ne'
      simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply] at h2
      linarith
    by_cases hder : 3 * v.1 ^ 2 + a = 0
    · have hv2 : v.2 = 0 := by rw [hder, mul_zero, zero_sub] at h0; linarith
      have hcub : v.1 ^ 3 + a * v.1 + b = 0 := by rw [hv2] at hvZ; linarith
      apply hdisc
      have ha_eq : a = -3 * v.1 ^ 2 := by linarith
      have hb_eq : b = 2 * v.1 ^ 3 := by rw [ha_eq] at hcub; linarith
      rw [ha_eq, hb_eq]; ring
    · apply hc_not
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ?_⟩))
      rw [if_neg hder, Finset.mem_singleton]
      field_simp [hder]; linarith
  -- Step 2: Explicit monic sheared cubic C m * shear c (rat E) = bv (cub 1 A B_c C₀).
  let m : ℚ := -(ce * c ^ 3)⁻¹
  have hm : m ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hce.ne' (pow_ne_zero 3 hc_ne)))
  let A : ℚ[X] := C (3 / c) * X - C (1 / c ^ 3)
  let B_c : ℚ[X] := C (3 / c ^ 2) * X ^ 2 + C (a / c ^ 2)
  let C₀ : ℚ[X] := C (1 / c ^ 3) * (X ^ 3 + C a * X + C b)
  have hA_deg : A.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hB_deg : B_c.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hC0_deg : C₀.natDegree ≤ 3 :=
    (natDegree_C_mul_le _ _).trans (by rw [poly_X3_add_aX_add_b_natDegree])
  have hef : MvPolynomial.C m * CubicPunctureProof.shear c (CubicPunctureProof.rat E) =
      CubicPunctureProof.bv (CubicPunctureProof.cub 1 A B_c C₀) := by
    have hrat_eq : CubicPunctureProof.rat E = rat E := rfl
    rw [hrat_eq, hrat_E]
    have hshear : CubicPunctureProof.shear c (MvPolynomial.C ce *
        (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
          MvPolynomial.C b))) =
        MvPolynomial.C ce * (MvPolynomial.X 1 ^ 2 -
          ((MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1) ^ 3 +
            MvPolynomial.C a * (MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1) +
            MvPolynomial.C b)) := by
      simp [CubicPunctureProof.shear, map_mul, map_sub, map_add, map_pow]
    rw [hshear]
    have hbv_eq : CubicPunctureProof.bv (CubicPunctureProof.cub 1 A B_c C₀) =
        MvPolynomial.X 1 ^ 3 +
        CubicPunctureProof.inc A * MvPolynomial.X 1 ^ 2 +
        CubicPunctureProof.inc B_c * MvPolynomial.X 1 +
        CubicPunctureProof.inc C₀ := by
      simp [CubicPunctureProof.cub, CubicPunctureProof.bv, CubicPunctureProof.inc]
    rw [hbv_eq]
    have hincA : CubicPunctureProof.inc A =
        MvPolynomial.C (3 / c) * MvPolynomial.X 0 - MvPolynomial.C (1 / c ^ 3) := by
      simp [A, CubicPunctureProof.inc]
    have hincB : CubicPunctureProof.inc B_c =
        MvPolynomial.C (3 / c ^ 2) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (a / c ^ 2) := by
      simp [B_c, CubicPunctureProof.inc]
    have hincC0 : CubicPunctureProof.inc C₀ =
        MvPolynomial.C (1 / c ^ 3) * (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
          MvPolynomial.C b) := by
      simp [C₀, CubicPunctureProof.inc]
    rw [hincA, hincB, hincC0]
    -- Check equality as polynomials in MvPolynomial (Fin 2) ℚ by ring after clearing denominators!
    have hmul_c : (MvPolynomial.C (ce * c ^ 3) : QP) * (MvPolynomial.C m *
        (MvPolynomial.C ce * (MvPolynomial.X 1 ^ 2 -
          ((MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1) ^ 3 +
            MvPolynomial.C a * (MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1) +
            MvPolynomial.C b)))) =
        (MvPolynomial.C (ce * c ^ 3) : QP) * (MvPolynomial.X 1 ^ 3 +
          (MvPolynomial.C (3 / c) * MvPolynomial.X 0 - MvPolynomial.C (1 / c ^ 3)) * MvPolynomial.X 1 ^ 2 +
          (MvPolynomial.C (3 / c ^ 2) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (a / c ^ 2)) * MvPolynomial.X 1 +
          MvPolynomial.C (1 / c ^ 3) * (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
            MvPolynomial.C b)) := by
      have hm_mul : (ce * c ^ 3) * m = -1 := by dsimp only [m]; field_simp [hce.ne', hc_ne]
      have hc1 : (ce * c ^ 3) * (3 / c) = 3 * ce * c ^ 2 := by field_simp [hc_ne]
      have hc2 : (ce * c ^ 3) * (1 / c ^ 3) = ce := by field_simp [hc_ne]
      have hc3 : (ce * c ^ 3) * (3 / c ^ 2) = 3 * ce * c := by field_simp [hc_ne]
      have hc4 : (ce * c ^ 3) * (a / c ^ 2) = ce * a * c := by field_simp [hc_ne]
      simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul, hm_mul, hc1, hc2, hc3, hc4]
      simp only [map_neg, map_one, map_mul, map_pow, map_ofNat]
      ring
    have hCne : (MvPolynomial.C (ce * c ^ 3) : QP) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr (mul_ne_zero hce.ne' (pow_ne_zero 3 hc_ne))
    exact mul_left_cancel₀ hCne hmul_c
  -- Helper identity for evaluating g^3 + A g^2 + B_c g + C₀ in ℚ[X]:
  have hcub_id : ∀ g : ℚ[X],
      g ^ 3 + A * g ^ 2 + B_c * g + C₀ =
        C (1 / c ^ 3) * ((X + C c * g) ^ 3 + C a * (X + C c * g) + C b - g ^ 2) := by
    intro g
    dsimp only [A, B_c, C₀]
    have h1 : (3 / c : ℚ) = (1 / c ^ 3) * (3 * c ^ 2) := by field_simp [hc_ne]
    have h2 : (3 / c ^ 2 : ℚ) = (1 / c ^ 3) * (3 * c) := by field_simp [hc_ne]
    have h3 : (a / c ^ 2 : ℚ) = (1 / c ^ 3) * (a * c) := by field_simp [hc_ne]
    have hcc : C (1 / c ^ 3) * C c ^ 3 = (1 : ℚ[X]) := by
      rw [← map_pow, ← map_mul]; simp [hc_ne]
    rw [h1, h2, h3]
    simp only [map_mul, map_pow, map_ofNat]
    linear_combination -g ^ 3 * hcc
  have hder_id : ∀ g : ℚ[X],
      3 * g ^ 2 + 2 * A * g + B_c =
        C (1 / c ^ 3) * (C c * (3 * (X + C c * g) ^ 2 + C a) - 2 * g) := by
    intro g
    dsimp only [A, B_c]
    have h1 : (3 / c : ℚ) = (1 / c ^ 3) * (3 * c ^ 2) := by field_simp [hc_ne]
    have h2 : (3 / c ^ 2 : ℚ) = (1 / c ^ 3) * (3 * c) := by field_simp [hc_ne]
    have h3 : (a / c ^ 2 : ℚ) = (1 / c ^ 3) * (a * c) := by field_simp [hc_ne]
    have hcc : C (1 / c ^ 3) * C c ^ 3 = (1 : ℚ[X]) := by
      rw [← map_pow, ← map_mul]; simp [hc_ne]
    rw [h1, h2, h3]
    simp only [map_mul, map_pow, map_ofNat]
    linear_combination -3 * g ^ 2 * hcc
  -- Step 3: Decompose t = 2 * q2 + 3 * q3 (q3 ∈ {0, 1}), build pairwise-coprime irreducible factors
  -- fs = fs_rat ++ fs_quad ++ fs_cub and target remainders gs = gs_rat ++ gs_quad ++ gs_cub!
  let q3 : ℕ := t % 2
  let q2 : ℕ := (t - 3 * q3) / 2
  have ht_decomp : 2 * q2 + 3 * q3 = t := by omega
  -- Linear factors from B0:
  let fs_rat : List ℚ[X] := B0.map (fun v => X - C (CubicPunctureProof.coord c v))
  let gs_rat : List ℚ[X] := B0.map (fun v => C v.2)
  -- Quadratic factors from q2 distinct non-square vertical lines x = x_i:
  obtain ⟨xs, hxs_len, hxs_nd, hxs_irr⟩ := exists_distinct_nonsquare_xs a b q2
  let quadF (x0 : ℚ) : ℚ[X] := (X - C x0) ^ 2 - C (c ^ 2 * (x0 ^ 3 + a * x0 + b))
  let quadG (x0 : ℚ) : ℚ[X] := C (1 / c) * (C x0 - X)
  have hquadF_deg : ∀ x0 : ℚ, (quadF x0).natDegree = 2 := fun x0 => by
    dsimp only [quadF]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    · rw [natDegree_C, natDegree_pow, natDegree_X_sub_C]; decide
  have hquadF_mon : ∀ x0 : ℚ, (quadF x0).Monic := fun x0 => by
    dsimp only [quadF]
    have hmon2 : ((X - C x0 : ℚ[X]) ^ 2).Monic := (monic_X_sub_C x0).pow 2
    exact hmon2.sub_of_left (degree_C_le.trans_lt (by
      rw [degree_eq_natDegree hmon2.ne_zero, natDegree_pow, natDegree_X_sub_C]; decide))
  have hquadF_irr : ∀ x0 ∈ xs, Irreducible (quadF x0) := by
    intro x0 hx0
    have hirr := hxs_irr x0 hx0
    -- quadF x0 is obtained from Y^2 - D via the invertible affine substitution Y = (X - x0)/c!
    have hcomp : quadF x0 = C (c ^ 2) * (X ^ 2 - C (x0 ^ 3 + a * x0 + b)).comp
        (C (1 / c) * (X - C x0)) := by
      dsimp only [quadF]
      rw [sub_comp, pow_comp, X_comp, C_comp, mul_sub]
      have hc2 : c ^ 2 * (1 / c) ^ 2 = 1 := by field_simp [hc_ne]
      have hC2 : C (c ^ 2) * (C (1 / c) * (X - C x0)) ^ 2 = (X - C x0) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, hc2, map_one, one_mul]
      rw [hC2, ← map_mul]
    let e_aff : ℚ[X] ≃ₐ[ℚ] ℚ[X] := AlgEquiv.ofAlgHom
      (aeval (C (1 / c) * (X - C x0)))
      (aeval (C c * X + C x0))
      (by ext; simp [hc_ne])
      (by ext; simp [hc_ne])
    rw [hcomp]
    have h1 : (X ^ 2 - C (x0 ^ 3 + a * x0 + b)).comp (C (1 / c) * (X - C x0)) =
        e_aff (X ^ 2 - C (x0 ^ 3 + a * x0 + b)) := by
      simp [e_aff, aeval_eq_sum_range, comp_eq_aeval]
    rw [h1]
    exact (irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hc_ne)))).mpr
      ((MulEquiv.irreducible_iff e_aff.toMulEquiv).mpr hirr)
  let fs_quad : List ℚ[X] := xs.map quadF
  let gs_quad : List ℚ[X] := xs.map quadG
  -- Optional cubic factor from horizontal line y = v0 when q3 = 1:
  obtain ⟨v0, _, hv0_irr⟩ := exists_irred_horizontal_line a b ∅
  let cubF : ℚ[X] := (X + C (c * v0)) ^ 3 + C a * (X + C (c * v0)) + C (b - v0 ^ 2)
  let cubG : ℚ[X] := C v0
  have hcubF_irr : Irreducible cubF := by
    let e_sh : ℚ[X] ≃ₐ[ℚ] ℚ[X] := AlgEquiv.ofAlgHom
      (aeval (X + C (c * v0))) (aeval (X - C (c * v0))) (by ext; simp) (by ext; simp)
    have h1 : cubF = e_sh (X ^ 3 + C a * X + C (b - v0 ^ 2)) := by
      simp [cubF, e_sh]
    rw [h1]
    exact (MulEquiv.irreducible_iff e_sh.toMulEquiv).mpr hv0_irr
  have hcubF_deg : cubF.natDegree = 3 := by
    let e_sh : ℚ[X] ≃ₐ[ℚ] ℚ[X] := AlgEquiv.ofAlgHom
      (aeval (X + C (c * v0))) (aeval (X - C (c * v0))) (by ext; simp) (by ext; simp)
    have h1 : cubF = (X ^ 3 + C a * X + C (b - v0 ^ 2)).comp (X + C (c * v0)) := by
      simp [cubF]
    rw [h1, natDegree_comp, poly_X3_add_aX_add_b_natDegree, natDegree_X_add_C, mul_one]
  let fs_cub : List ℚ[X] := if q3 = 1 then [cubF] else []
  let gs_cub : List ℚ[X] := if q3 = 1 then [cubG] else []
  let fs : List ℚ[X] := fs_rat ++ fs_quad ++ fs_cub
  let gs : List ℚ[X] := gs_rat ++ gs_quad ++ gs_cub
  have hfs_len : fs.length = gs.length := by
    dsimp only [fs, gs, fs_rat, gs_rat, fs_quad, gs_quad, fs_cub, gs_cub]
    split_ifs <;> simp
  have hfs_irr : ∀ f ∈ fs, Irreducible f := by
    intro f hf
    simp only [fs, List.mem_append] at hf
    rcases hf with (h1 | h2) | h3
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
      exact irreducible_X_sub_C _
    · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp h2
      exact hquadF_irr x0 hx0
    · dsimp only [fs_cub] at h3
      split_ifs at h3 with hq3
      · rw [List.mem_singleton.mp h3]; exact hcubF_irr
      · exact nomatch h3
  -- Pairwise coprimality of fs (distinct degrees 1, 2, 3 are automatically coprime;
  -- distinct monic irreducible polynomials of same degree are coprime!).
  have hcop_of_deg_ne : ∀ {f1 f2 : ℚ[X]}, Irreducible f1 → Irreducible f2 →
      f1.natDegree ≠ f2.natDegree → IsCoprime f1 f2 := by
    intro f1 f2 h1 h2 hne
    rw [h1.coprime_iff_not_dvd]
    intro hdvd
    rcases h2.dvd_iff.mp hdvd with hu | hassoc
    · exact h1.not_isUnit hu
    · obtain ⟨u, rfl⟩ := hassoc
      have hu0 : (u : ℚ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
      exact hne (by rw [natDegree_mul h2.ne_zero u.ne_zero, hu0, add_zero])
  have hfs_pw : fs.Pairwise IsCoprime := by
    have hpw_rat : fs_rat.Pairwise IsCoprime := by
      rw [List.pairwise_map]
      refine hB0_nodup.imp_of_mem fun {u v} hu hv hne => ?_
      have hcoord_ne : CubicPunctureProof.coord c u ≠ CubicPunctureProof.coord c v :=
        fun h => hne (hc_inj (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hv) h)
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hcoord_ne))
    have hpw_quad : fs_quad.Pairwise IsCoprime := by
      rw [List.pairwise_map]
      refine hxs_nd.imp_of_mem fun {x1 x2} hx1 hx2 hne => ?_
      rw [(hquadF_irr x1 hx1).coprime_iff_not_dvd]
      intro hdvd
      rcases (hquadF_irr x2 hx2).dvd_iff.mp hdvd with hu | hassoc
      · exact (hquadF_irr x1 hx1).not_isUnit hu
      · have heq := Polynomial.eq_of_monic_of_associated (hquadF_mon x1) (hquadF_mon x2) hassoc.symm
        have hc1 := congrArg (fun u : ℚ[X] => u.coeff 1) heq
        have hcoeff1 : ∀ x0 : ℚ, (quadF x0).coeff 1 = -2 * x0 := fun x0 => by
          dsimp only [quadF]
          have hexp : (X - C x0) ^ 2 - C (c ^ 2 * (x0 ^ 3 + a * x0 + b)) =
              X ^ 2 + C (-2 * x0) * X + C (x0 ^ 2 - c ^ 2 * (x0 ^ 3 + a * x0 + b)) := by
            simp only [map_sub, map_mul, map_neg, map_ofNat, map_pow]; ring
          rw [hexp, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          simp
        rw [hcoeff1, hcoeff1] at hc1
        exact hne (by linarith)
    have hpw_cub : fs_cub.Pairwise IsCoprime := by
      dsimp only [fs_cub]; split_ifs <;> simp
    have hdeg_rat : ∀ f ∈ fs_rat, f.natDegree = 1 := by
      intro f hf; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf; exact natDegree_X_sub_C _
    have hdeg_quad : ∀ f ∈ fs_quad, f.natDegree = 2 := by
      intro f hf; obtain ⟨x0, _, rfl⟩ := List.mem_map.mp hf; exact hquadF_deg x0
    have hdeg_cub : ∀ f ∈ fs_cub, f.natDegree = 3 := by
      intro f hf; dsimp only [fs_cub] at hf; split_ifs at hf
      · rw [List.mem_singleton.mp hf]; exact hcubF_deg
      · exact nomatch hf
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hpw_rat, hpw_quad, fun f1 hf1 f2 hf2 =>
      hcop_of_deg_ne (hfs_irr f1 (by simp [fs, hf1])) (hfs_irr f2 (by simp [fs, hf2]))
        (by rw [hdeg_rat f1 hf1, hdeg_quad f2 hf2]; decide)⟩, hpw_cub, ?_⟩
    intro f1 hf1 f2 hf2
    rcases List.mem_append.mp hf1 with h1 | h2
    · exact hcop_of_deg_ne (hfs_irr f1 (by simp [fs, h1])) (hfs_irr f2 (by simp [fs, hf2]))
        (by rw [hdeg_rat f1 h1, hdeg_cub f2 hf2]; decide)
    · exact hcop_of_deg_ne (hfs_irr f1 (by simp [fs, h2])) (hfs_irr f2 (by simp [fs, hf2]))
        (by rw [hdeg_quad f1 h2, hdeg_cub f2 hf2]; decide)
  -- Step 4: CRT interpolation r = r0 % d!
  let d : ℚ[X] := fs.prod
  have hd_ne : d ≠ 0 := List.prod_ne_zero (fun h0 => (hfs_irr 0 h0).ne_zero rfl)
  have hd_deg : d.natDegree = B0.length + t := by
    have hsum : ∀ ls : List ℚ[X], (∀ f ∈ ls, f ≠ 0) →
        ls.prod.natDegree = (ls.map Polynomial.natDegree).sum := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons f ls ih =>
        intro hne
        have hf : f ≠ 0 := hne f List.mem_cons_self
        have hls : ls.prod ≠ 0 := List.prod_ne_zero fun h0 => hne 0 (List.mem_cons_of_mem f h0) rfl
        rw [List.prod_cons, natDegree_mul hf hls, ih (fun g hg => hne g (List.mem_cons_of_mem f hg)),
          List.map_cons, List.sum_cons]
    rw [hsum fs (fun f hf => (hfs_irr f hf).ne_zero)]
    dsimp only [fs]
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
    have s1 : (fs_rat.map natDegree).sum = B0.length := by
      dsimp only [fs_rat]; rw [List.map_map]
      have : List.map (natDegree ∘ fun v => X - C (CubicPunctureProof.coord c v)) B0 =
          List.replicate B0.length 1 := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp [natDegree_X_sub_C]
      rw [this, List.sum_replicate, smul_eq_mul, mul_one]
    have s2 : (fs_quad.map natDegree).sum = 2 * q2 := by
      dsimp only [fs_quad]; rw [List.map_map]
      have : List.map (natDegree ∘ quadF) xs = List.replicate xs.length 2 := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp [hquadF_deg]
      rw [this, List.sum_replicate, smul_eq_mul, hxs_len, mul_comm]
    have s3 : (fs_cub.map natDegree).sum = 3 * q3 := by
      dsimp only [fs_cub]
      have hq3_cases : q3 = 0 ∨ q3 = 1 := by dsimp only [q3]; omega
      rcases hq3_cases with h0 | h1
      · simp [h0]
      · simp [h1, hcubF_deg]
    rw [s1, s2, s3, add_assoc, ht_decomp]
  have hd_pos : 0 < d.natDegree := by omega
  obtain ⟨r0, hr0⟩ := crt_list fs gs hfs_len hfs_pw
  let r : ℚ[X] := r0 % d
  have hr_deg : r.natDegree ≤ d.natDegree := by
    by_cases hr0' : r = 0
    · simp [hr0']
    · exact (natDegree_lt_natDegree hr0' (degree_mod_lt r0 hd_ne)).le
  have hr_mod : ∀ i : Fin fs.length, fs.get i ∣ (r - gs.get ⟨i.1, by omega⟩) := by
    intro i
    have hfi : fs.get i ∣ d := List.dvd_prod (List.get_mem fs i)
    have hdiv : r0 - r = d * (r0 / d) := by
      dsimp only [r]
      have := EuclideanDomain.div_add_mod r0 d
      linear_combination -this
    have h1 : fs.get i ∣ (r0 - r) := by rw [hdiv]; exact dvd_mul_of_dvd_left hfi _
    have h2 : r - gs.get ⟨i.1, by omega⟩ = (r0 - gs.get ⟨i.1, by omega⟩) - (r0 - r) := by ring
    rw [h2]
    exact dvd_sub (hr0 i) h1
  -- Check each factor divides r^3 + A r^2 + B_c r + C₀ and is coprime to 3 r^2 + 2 A r + B_c!
  have hfac_props : ∀ i : Fin fs.length,
      fs.get i ∣ (r ^ 3 + A * r ^ 2 + B_c * r + C₀) ∧
      IsCoprime (fs.get i) (3 * r ^ 2 + 2 * A * r + B_c) := by
    intro i
    let fi := fs.get i
    let gi := gs.get ⟨i.1, by omega⟩
    have hdiff : fi ∣ (r - gi) := hr_mod i
    have hpoly_diff : fi ∣ ((r ^ 3 + A * r ^ 2 + B_c * r + C₀) -
        (gi ^ 3 + A * gi ^ 2 + B_c * gi + C₀)) := by
      have : (r ^ 3 + A * r ^ 2 + B_c * r + C₀) - (gi ^ 3 + A * gi ^ 2 + B_c * gi + C₀) =
          (r - gi) * (r ^ 2 + r * gi + gi ^ 2 + A * (r + gi) + B_c) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hdiff _
    have hder_diff : fi ∣ ((3 * r ^ 2 + 2 * A * r + B_c) - (3 * gi ^ 2 + 2 * A * gi + B_c)) := by
      have : (3 * r ^ 2 + 2 * A * r + B_c) - (3 * gi ^ 2 + 2 * A * gi + B_c) =
          (r - gi) * (3 * (r + gi) + 2 * A) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hdiff _
    -- Prove fi ∣ gi^3 + A gi^2 + B_c gi + C₀ and IsCoprime fi (3 gi^2 + 2 A gi + B_c) by block!
    have hgi_props : fi ∣ (gi ^ 3 + A * gi ^ 2 + B_c * gi + C₀) ∧
        IsCoprime fi (3 * gi ^ 2 + 2 * A * gi + B_c) := by
      -- Identify which of the 3 blocks (fs_rat, fs_quad, fs_cub) index i falls into.
      by_cases h1 : i.1 < B0.length
      · have hfi : fi = X - C (CubicPunctureProof.coord c (B0.get ⟨i.1, h1⟩)) := by
          dsimp only [fi, fs, fs_rat]
          rw [List.get_eq_getElem, List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_map]
          rfl
        have hgi : gi = C (B0.get ⟨i.1, h1⟩).2 := by
          dsimp only [gi, gs, gs_rat]
          rw [List.get_eq_getElem, List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_map]
          rfl
        set v := B0.get ⟨i.1, h1⟩
        have hv : v ∈ B0 := List.get_mem B0 ⟨i.1, h1⟩
        have hvZ : v.2 ^ 2 = v.1 ^ 3 + a * v.1 + b := by
          have hz := (rat_eval E v.1 v.2).trans (hB0_mem v hv)
          rw [hrat_E, map_mul, MvPolynomial.aeval_C] at hz
          have hz2 := (mul_eq_zero.mp hz).resolve_left hce.ne'
          simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
            MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
            Algebra.algebraMap_self, RingHom.id_apply] at hz2
          linarith
        rw [hfi, hgi]
        constructor
        · rw [dvd_iff_isRoot, IsRoot, hcub_id]
          simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X,
            CubicPunctureProof.coord]
          have hsub : v.1 - c * v.2 + c * v.2 = v.1 := sub_add_cancel _ _
          rw [hsub, show v.1 ^ 3 + a * v.1 + b - v.2 ^ 2 = 0 by linarith, mul_zero]
        · rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot, hder_id]
          simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_ofNat,
            CubicPunctureProof.coord]
          have hsub : v.1 - c * v.2 + c * v.2 = v.1 := sub_add_cancel _ _
          rw [hsub]
          exact mul_ne_zero (div_ne_zero one_ne_zero (pow_ne_zero 3 hc_ne)) (hc_trans v hv)
      · by_cases h2 : i.1 < B0.length + q2
        · let j : ℕ := i.1 - B0.length
          have hj : j < xs.length := by omega
          have hfi : fi = quadF (xs.get ⟨j, hj⟩) := by
            dsimp only [fi, fs, fs_rat, fs_quad]
            rw [List.get_eq_getElem, List.getElem_append_left (by simp [hxs_len]; omega),
              List.getElem_append_right (by simp; omega), List.getElem_map]
            simp [j]
          have hgi : gi = quadG (xs.get ⟨j, hj⟩) := by
            dsimp only [gi, gs, gs_rat, gs_quad]
            rw [List.get_eq_getElem, List.getElem_append_left (by simp [hxs_len]; omega),
              List.getElem_append_right (by simp; omega), List.getElem_map]
            simp [j]
          set x0 := xs.get ⟨j, hj⟩
          have hx0 : x0 ∈ xs := List.get_mem xs ⟨j, hj⟩
          rw [hfi, hgi]
          have hsum_x : X + C c * quadG x0 = C x0 := by
            dsimp only [quadG]
            have hc1 : c * (1 / c) = 1 := by field_simp [hc_ne]
            calc
              X + C c * (C (1 / c) * (C x0 - X))
                  = X + C (c * (1 / c)) * (C x0 - X) := by rw [map_mul]; ring
              _ = C x0 := by rw [hc1, map_one, one_mul]; ring
          constructor
          · rw [hcub_id, hsum_x]
            refine ⟨C (-1 / c ^ 5), ?_⟩
            dsimp only [quadF, quadG]
            apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 5 hc_ne))
            have h5a : c ^ 5 * (1 / c ^ 3) = c ^ 2 := by field_simp [hc_ne]
            have h5b : c ^ 5 * (-1 / c ^ 5) = -1 := by field_simp [hc_ne]
            have h5c : c ^ 2 * (1 / c) ^ 2 = 1 := by field_simp [hc_ne]
            have hL : C (c ^ 5) * (C (1 / c ^ 3) * (C x0 ^ 3 + C a * C x0 + C b -
                (C (1 / c) * (C x0 - X)) ^ 2)) =
                C (c ^ 2 * (x0 ^ 3 + a * x0 + b)) - (X - C x0) ^ 2 := by
              have hc2 : (C (c ^ 2) : ℚ[X]) * C (1 / c) ^ 2 = 1 := by
                rw [← map_pow, ← map_mul, h5c, map_one]
              rw [← mul_assoc, ← map_mul, h5a, mul_sub, mul_pow, ← mul_assoc, hc2, one_mul]
              simp only [map_add, map_mul, map_pow]
              ring
            have hR : C (c ^ 5) * (((X - C x0) ^ 2 - C (c ^ 2 * (x0 ^ 3 + a * x0 + b))) *
                C (-1 / c ^ 5)) = C (c ^ 2 * (x0 ^ 3 + a * x0 + b)) - (X - C x0) ^ 2 := by
              have hc5 : (C (c ^ 5) : ℚ[X]) * C (-1 / c ^ 5) = -1 := by
                rw [← map_mul, h5b, map_neg, map_one]
              linear_combination ((X - C x0) ^ 2 - C (c ^ 2 * (x0 ^ 3 + a * x0 + b))) * hc5
            exact hL.trans hR.symm
          · rw [(hquadF_irr x0 hx0).coprime_iff_not_dvd]
            intro hdvd
            have hder_eq : 3 * quadG x0 ^ 2 + 2 * A * quadG x0 + B_c =
                C (2 / c ^ 4) * X + C ((c * (3 * x0 ^ 2 + a) - 2 * x0 / c) / c ^ 3) := by
              rw [hder_id, hsum_x]
              dsimp only [quadG]
              apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 4 hc_ne))
              have h4a : c ^ 4 * (1 / c ^ 3) = c := by field_simp [hc_ne]
              have h4b : c ^ 4 * (2 / c ^ 4) = 2 := by field_simp [hc_ne]
              have h4c : c ^ 4 * ((c * (3 * x0 ^ 2 + a) - 2 * x0 / c) / c ^ 3) =
                  c ^ 2 * (3 * x0 ^ 2 + a) - 2 * x0 := by field_simp [hc_ne]
              have h4d : c * (1 / c) = 1 := by field_simp [hc_ne]
              have hL : C (c ^ 4) * (C (1 / c ^ 3) * (C c * (3 * C x0 ^ 2 + C a) -
                  2 * (C (1 / c) * (C x0 - X)))) =
                  C (c ^ 2 * (3 * x0 ^ 2 + a) - 2 * x0) + 2 * X := by
                rw [← mul_assoc, ← map_mul, h4a, mul_sub, ← mul_assoc, ← map_mul,
                  mul_left_comm (C c) 2, ← mul_assoc (C c), ← map_mul, h4d, map_one, one_mul]
                simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
                ring
              have hR : C (c ^ 4) * (C (2 / c ^ 4) * X +
                  C ((c * (3 * x0 ^ 2 + a) - 2 * x0 / c) / c ^ 3)) =
                  C (c ^ 2 * (3 * x0 ^ 2 + a) - 2 * x0) + 2 * X := by
                rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, h4b, h4c]
                simp only [map_ofNat]
                ring
              exact hL.trans hR.symm
            have hder_ne : 3 * quadG x0 ^ 2 + 2 * A * quadG x0 + B_c ≠ 0 := by
              rw [hder_eq]
              intro h0
              have hc1 := congrArg (fun u : ℚ[X] => u.coeff 1) h0
              simp [div_eq_zero_iff, hc_ne] at hc1
            have hder_deg : (3 * quadG x0 ^ 2 + 2 * A * quadG x0 + B_c).natDegree ≤ 1 := by
              rw [hder_eq]
              exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
            have hle := Polynomial.natDegree_le_of_dvd hdvd hder_ne
            rw [hquadF_deg] at hle
            omega
        · -- Block 3: cubic factor cubF (only when q3 = 1)!
          have hq3 : q3 = 1 := by
            have hlen_fs : fs.length = B0.length + q2 + (if q3 = 1 then 1 else 0) := by
              dsimp only [fs, fs_rat, fs_quad, fs_cub]
              split_ifs <;> simp [hxs_len, add_assoc]
            have hi_lt : i.1 < B0.length + q2 + (if q3 = 1 then 1 else 0) := hlen_fs ▸ i.2
            split_ifs at hi_lt with hq
            · exact hq
            · omega
          have hfi : fi = cubF := by
            dsimp only [fi, fs, fs_rat, fs_quad, fs_cub]
            have hi_eq : i.1 - (B0.length + q2) = 0 := by
              have hlen_fs : fs.length = B0.length + q2 + 1 := by
                dsimp only [fs, fs_rat, fs_quad, fs_cub]; simp [hq3, hxs_len, add_assoc]
              have hi_lt : i.1 < fs.length := i.2
              omega
            rw [List.get_eq_getElem, List.getElem_append_right (by simp [hxs_len]; omega)]
            simp [hq3, hxs_len, hi_eq]
          have hgi : gi = cubG := by
            dsimp only [gi, gs, gs_rat, gs_quad, gs_cub]
            have hi_eq : i.1 - (B0.length + q2) = 0 := by
              have hlen_fs : fs.length = B0.length + q2 + 1 := by
                dsimp only [fs, fs_rat, fs_quad, fs_cub]; simp [hq3, hxs_len, add_assoc]
              have hi_lt : i.1 < fs.length := i.2
              omega
            rw [List.get_eq_getElem, List.getElem_append_right (by simp [hxs_len]; omega)]
            simp [hq3, hxs_len, hi_eq]
          rw [hfi, hgi]
          constructor
          · rw [hcub_id]
            refine ⟨C (1 / c ^ 3), ?_⟩
            dsimp only [cubF, cubG]
            simp only [map_sub, map_mul, map_pow]
            ring
          · rw [hcubF_irr.coprime_iff_not_dvd]
            intro hdvd
            have hder_eq : 3 * cubG ^ 2 + 2 * A * cubG + B_c =
                C (3 / c ^ 2) * (X + C (c * v0)) ^ 2 + C ((c * a - 2 * v0) / c ^ 3) := by
              rw [hder_id]
              dsimp only [cubG]
              apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 3 hc_ne))
              have h3a : c ^ 3 * (1 / c ^ 3) = 1 := by field_simp [hc_ne]
              have h3b : c ^ 3 * (3 / c ^ 2) = 3 * c := by field_simp [hc_ne]
              have h3c : c ^ 3 * ((c * a - 2 * v0) / c ^ 3) = c * a - 2 * v0 := by field_simp [hc_ne]
              have hL : C (c ^ 3) * (C (1 / c ^ 3) * (C c * (3 * (X + C c * C v0) ^ 2 + C a) -
                  2 * C v0)) = C c * (3 * (X + C (c * v0)) ^ 2 + C a) - 2 * C v0 := by
                rw [← mul_assoc, ← map_mul, h3a, map_one, one_mul, map_mul]
              have hR : C (c ^ 3) * (C (3 / c ^ 2) * (X + C (c * v0)) ^ 2 +
                  C ((c * a - 2 * v0) / c ^ 3)) =
                  C c * (3 * (X + C (c * v0)) ^ 2 + C a) - 2 * C v0 := by
                rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, h3b, h3c]
                simp only [map_sub, map_mul, map_ofNat]
                ring
              exact hL.trans hR.symm
            have hder_ne : 3 * cubG ^ 2 + 2 * A * cubG + B_c ≠ 0 := by
              rw [hder_eq]
              intro h0
              have hc2 := congrArg (fun u : ℚ[X] => u.coeff 2) h0
              have hsq : (X + C (c * v0) : ℚ[X]) ^ 2 =
                  X ^ 2 + C (2 * (c * v0)) * X + C ((c * v0) ^ 2) := by
                simp only [map_mul, map_pow, map_ofNat]; ring
              rw [coeff_add, coeff_C_mul, hsq, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul,
                coeff_X, coeff_C, coeff_C, coeff_zero] at hc2
              have hc2' : (3 / c ^ 2 : ℚ) = 0 := by simpa using hc2
              exact div_ne_zero (by norm_num) (pow_ne_zero 2 hc_ne) hc2'
            have hder_deg : (3 * cubG ^ 2 + 2 * A * cubG + B_c).natDegree ≤ 2 := by
              rw [hder_eq]
              exact (natDegree_add_le _ _).trans (max_le
                ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow, natDegree_X_add_C]))
                (by simp))
            have hle := Polynomial.natDegree_le_of_dvd hdvd hder_ne
            rw [hcubF_deg] at hle
            omega
    refine ⟨?_, ?_⟩
    · have hadd : r ^ 3 + A * r ^ 2 + B_c * r + C₀ =
          ((r ^ 3 + A * r ^ 2 + B_c * r + C₀) - (gi ^ 3 + A * gi ^ 2 + B_c * gi + C₀)) +
          (gi ^ 3 + A * gi ^ 2 + B_c * gi + C₀) := by ring
      rw [hadd]
      exact dvd_add hpoly_diff hgi_props.1
    · rcases hgi_props.2 with ⟨u1, u2, hu⟩
      obtain ⟨q_d, hqd⟩ := hder_diff
      refine ⟨u1 - u2 * q_d, u2, ?_⟩
      linear_combination hu + u2 * hqd
  have hd_dvd : d ∣ (r ^ 3 + A * r ^ 2 + B_c * r + C₀) := by
    have hprod_dvd : ∀ (ls : List ℚ[X]), ls.Pairwise IsCoprime →
        (∀ f ∈ ls, f ∣ (r ^ 3 + A * r ^ 2 + B_c * r + C₀)) →
        ls.prod ∣ (r ^ 3 + A * r ^ 2 + B_c * r + C₀) := by
      intro ls
      induction ls with
      | nil => intro _ _; simp
      | cons f ls ih =>
        intro hpw hall
        rw [List.pairwise_cons] at hpw
        rw [List.prod_cons]
        have hcop : IsCoprime f ls.prod := isCoprime_list_prod_right fun g hg => hpw.1 g hg
        exact hcop.mul_dvd (hall f List.mem_cons_self)
          (ih hpw.2 fun g hg => hall g (List.mem_cons_of_mem f hg))
    refine hprod_dvd fs hfs_pw fun f hf => ?_
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
    exact (hfac_props i).1
  obtain ⟨h, eh⟩ := hd_dvd
  have hk_cop : IsCoprime d (3 * r ^ 2 + 2 * A * r + B_c) := by
    apply isCoprime_list_prod_left
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
    exact (hfac_props i).2
  -- Step 5: Perturb r to p so H has NO rational roots AND IsCoprime d H!
  obtain ⟨p, H, hp_deg, hp_eval, eH, hH_free, hcop_dH⟩ :=
    perturb_coprime hE_one.1 hm A B_c C₀ r d h fs rfl hfs_irr hd_pos eh hef hk_cop hr_deg
  -- Step 6: Build output curve w and birational charts (pmap, qmap)!
  let t_poly : ℚ[X] := p ^ 2 + A * p + B_c
  let u_poly : ℚ[X] := t_poly / d
  let S_rem : ℚ[X] := t_poly % d
  have hS_deg : S_rem.natDegree ≤ d.natDegree := by
    by_cases h0 : S_rem = 0
    · simp [h0]
    · exact (natDegree_lt_natDegree h0 (degree_mod_lt t_poly hd_ne)).le
  have ho_deg := CubicPunctureProof.outDegree A B_c C₀ p d H u_poly S_rem hd_pos hA_deg hB_deg
    hC0_deg hp_deg hS_deg eH (EuclideanDomain.div_add_mod t_poly d).symm
  let j_out := 3 * p + A
  let k_out := 3 * p ^ 2 + 2 * A * p + B_c
  obtain ⟨w, n_c, hn_c, hrat_w, hw_deg_out⟩ :=
    CubicPunctureProof.integralOut (CubicPunctureProof.outputForm j_out k_out d H u_poly)
      (by rw [ho_deg]; omega)
  have hw_deg : (poly w).totalDegree = 3 + B0.length + t := by
    change (HilbertSingularDecisionAux.poly w).totalDegree = 3 + B0.length + t
    rw [hw_deg_out, ho_deg, hd_deg, add_assoc]
  have hsrc_in : MvPolynomial.C m * CubicPunctureProof.shear c (CubicPunctureProof.rat E) =
      CubicPunctureProof.inputForm j_out k_out d H p :=
    hef.trans (CubicPunctureProof.translateForm A B_c C₀ p d H eH)
  -- Absolute irreducibility of w via CubicPunctureProof.recipIrred!
  have hw_absq : absq w := by
    have hs := CubicPunctureProof.absShear hE_one.1 c m hm
    rw [hsrc_in] at hs
    have hH_ne : H ≠ 0 := fun h0 => hH_free 0 (by rw [h0, eval_zero])
    have hir := CubicPunctureProof.recipIrred (CubicPunctureProof.absIn hs)
      (fun h0 => hd_ne (CubicPunctureProof.extInject (h0.trans (map_zero _).symm)))
      (fun h0 => hH_ne (CubicPunctureProof.extInject (h0.trans (map_zero _).symm)))
      (hcop_dH.map CubicPunctureProof.extQ)
    change CubicPunctureProof.Abs w
    rw [CubicPunctureProof.absRat, hrat_w, map_mul,
      irreducible_isUnit_mul (((isUnit_iff_ne_zero.mpr hn_c).map (MvPolynomial.C : ℚ →+* QP)).map
        CubicPunctureProof.liftQ),
      ← CubicPunctureProof.toOutput, CubicPunctureProof.changeBase, MulEquiv.irreducible_iff,
      CubicPunctureProof.changeTaylor, MulEquiv.irreducible_iff, CubicPunctureProof.cubMap,
      map_neg, map_mul, map_neg, map_pow]
    exact hir
  -- Regularity of w via dual_regular_of_chart!
  have hw_nbad : ∀ v, ¬ bad w v := by
    have hregE : CubicPunctureProof.Reg (CubicPunctureProof.rat E) :=
      (CubicPunctureProof.regRat E).mpr (not_bad_of_one_deg3 hE_one hE_deg)
    exact (CubicPunctureProof.regRat w).mp
      (dual_regular_of_chart hm hn_c hH_free hsrc_in hrat_w hregE)
  -- Rational roots of d are EXACTLY {coord c v | v ∈ B0}!
  have hd_root_iff : ∀ x : ℚ, d.eval x = 0 ↔ ∃ v ∈ B0, CubicPunctureProof.coord c v = x := by
    intro x
    change fs.prod.eval x = 0 ↔ _
    rw [Polynomial.eval_list_prod, List.prod_eq_zero_iff]
    constructor
    · intro hmem
      obtain ⟨f, hf_mem, hfx⟩ := List.mem_map.mp hmem
      simp only [fs, List.mem_append] at hf_mem
      rcases hf_mem with (h1 | h2) | h3
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
        exact ⟨v, hv, (sub_eq_zero.mp (by simpa using hfx)).symm⟩
      · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp h2
        exfalso
        exact (hquadF_irr x0 hx0).not_isRoot_of_natDegree_ne_one (by rw [hquadF_deg]; decide) hfx
      · dsimp only [fs_cub] at h3
        split_ifs at h3 with hq3
        · rw [List.mem_singleton.mp h3] at hfx
          exfalso
          exact hcubF_irr.not_isRoot_of_natDegree_ne_one (by rw [hcubF_deg]; decide) hfx
        · exact nomatch h3
    · rintro ⟨v, hv, rfl⟩
      refine List.mem_map.mpr ⟨X - C (CubicPunctureProof.coord c v), ?_, by simp⟩
      simp only [fs, List.mem_append, fs_rat]
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨v, hv, rfl⟩))
  -- Also p.eval (coord c v) = v.2 for all v ∈ B0!
  have hp_interp : ∀ v ∈ B0, p.eval (CubicPunctureProof.coord c v) = v.2 := by
    intro v hv
    have hdv : d.eval (CubicPunctureProof.coord c v) = 0 := (hd_root_iff _).mpr ⟨v, hv, rfl⟩
    rw [hp_eval _ hdv]
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hv
    have hi_lt : idx.1 < fs.length := by
      dsimp only [fs, fs_rat]; simp; omega
    have hmod := hr_mod ⟨idx.1, hi_lt⟩
    have hfi : fs.get ⟨idx.1, hi_lt⟩ = X - C (CubicPunctureProof.coord c (B0.get idx)) := by
      dsimp only [fs, fs_rat]
      rw [List.get_eq_getElem, List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp), List.getElem_map]; rfl
    have hgi : gs.get ⟨idx.1, by omega⟩ = C (B0.get idx).2 := by
      dsimp only [gs, gs_rat]
      rw [List.get_eq_getElem, List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp), List.getElem_map]; rfl
    rw [hfi, hgi, dvd_iff_isRoot, IsRoot, eval_sub, eval_C] at hmod
    exact sub_eq_zero.mp hmod
  -- Construct birational maps p_map, q_map between E and w (exact same formulas as puncture_cubic)!
  let evalAt (q_p : ℚ[X]) (arg : QP) : QP := Polynomial.aeval arg q_p
  have hevalAt : ∀ {S : Type} [CommRing S] [Algebra ℚ S] (q_p : ℚ[X]) (arg : QP) (x y : S),
      MvPolynomial.aeval ![x, y] (evalAt q_p arg) =
        Polynomial.aeval (MvPolynomial.aeval ![x, y] arg) q_p := fun q_p arg x y =>
    (Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y]) arg q_p).symm
  let xs_p : QP := MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1
  let zs_p : QP := MvPolynomial.X 1 - evalAt p xs_p
  let hs_p : QP := evalAt H xs_p
  let us_p : QP := evalAt u_poly xs_p
  obtain ⟨Np, p_map, hNp, hp0, hp1, hp2⟩ := mkMap_of_QP
    (zs_p * hs_p) (xs_p * zs_p * hs_p) (-(hs_p ^ 2) - us_p * zs_p * hs_p)
  let wx_p : QP := MvPolynomial.X 1 + evalAt u_poly (MvPolynomial.X 0)
  let hx_p : QP := evalAt H (MvPolynomial.X 0)
  let px_p : QP := evalAt p (MvPolynomial.X 0)
  let y_num : QP := -(hx_p ^ 2) + px_p * wx_p * hx_p
  obtain ⟨Nq, q_map, hNq, hq0, hq1, hq2⟩ := mkMap_of_QP
    (wx_p * hx_p) (MvPolynomial.X 0 * wx_p * hx_p + MvPolynomial.C c * y_num) y_num
  have hNpK : algebraMap ℚ K Np ≠ 0 := fun h0 => hNp.ne' ((map_eq_zero (algebraMap ℚ K)).mp h0)
  have hNqK : algebraMap ℚ K Nq ≠ 0 := fun h0 => hNq.ne' ((map_eq_zero (algebraMap ℚ K)).mp h0)
  have hmK : algebraMap ℚ K m ≠ 0 := fun h0 => hm ((map_eq_zero (algebraMap ℚ K)).mp h0)
  have hnK : algebraMap ℚ K n_c ≠ 0 := fun h0 => hn_c ((map_eq_zero (algebraMap ℚ K)).mp h0)
  have hev_E : ∀ x y : K, ev E (x, y) = 0 ↔
      CubicPunctureProof.leftEq
        (Polynomial.aeval (x - algebraMap ℚ K c * y) j_out)
        (Polynomial.aeval (x - algebraMap ℚ K c * y) k_out)
        (Polynomial.aeval (x - algebraMap ℚ K c * y) d)
        (Polynomial.aeval (x - algebraMap ℚ K c * y) H)
        (y - Polynomial.aeval (x - algebraMap ℚ K c * y) p) = 0 := by
    intro x y
    have h0 := congrArg (MvPolynomial.aeval ![x - algebraMap ℚ K c * y, y]) hsrc_in
    simp only [CubicPunctureProof.inputForm, map_mul, map_pow,
      map_add, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      CubicPunctureProof.atShear, CubicPunctureProof.atInc, Matrix.cons_val_one,
      Matrix.cons_val_zero, sub_add_cancel] at h0
    have hrat_eq : MvPolynomial.aeval ![x, y] (CubicPunctureProof.rat E) = ev E (x, y) := by
      have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
      rw [ev_eq_eval_extK, MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
      change MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap ℚ K) (rat E)) = _
      unfold extK rat; rw [MvPolynomial.map_map, hcomp]
    rw [hrat_eq] at h0
    dsimp only [CubicPunctureProof.leftEq]
    rw [← h0, mul_eq_zero, or_iff_right hmK]
  have hev_w : ∀ x t_k : K, ev w (x, t_k) = 0 ↔
      CubicPunctureProof.rightEq (Polynomial.aeval x j_out) (Polynomial.aeval x k_out)
        (Polynomial.aeval x d) (Polynomial.aeval x H) (t_k + Polynomial.aeval x u_poly) = 0 := by
    intro x t_k
    have h0 := congrArg (MvPolynomial.aeval ![x, t_k]) hrat_w
    simp only [CubicPunctureProof.outputForm, map_mul, map_pow,
      map_add, map_neg, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      CubicPunctureProof.atInc, Matrix.cons_val_one, Matrix.cons_val_zero] at h0
    have hrat_eq : MvPolynomial.aeval ![x, t_k] (CubicPunctureProof.rat w) = ev w (x, t_k) := by
      have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
      rw [ev_eq_eval_extK, MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
      change MvPolynomial.eval ![x, t_k] (MvPolynomial.map (algebraMap ℚ K) (rat w)) = _
      unfold extK rat; rw [MvPolynomial.map_map, hcomp]
    rw [hrat_eq] at h0
    dsimp only [CubicPunctureProof.rightEq]
    rw [h0, mul_eq_zero, or_iff_right hnK]
  have hp1_iff : ∀ u : K × K, ev p_map.1 u = 0 ↔
      let x := u.1 - algebraMap ℚ K c * u.2
      u.2 - Polynomial.aeval x p = 0 ∨ Polynomial.aeval x H = 0 := by
    intro u
    rw [ev_of_rat_mul hp0, mul_eq_zero, or_iff_right hNpK]
    simp only [zs_p, hs_p, xs_p, map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, hevalAt, mul_eq_zero]
  have hq1_iff : ∀ v : K × K, ev q_map.1 v = 0 ↔
      v.2 + Polynomial.aeval v.1 u_poly = 0 ∨ Polynomial.aeval v.1 H = 0 := by
    intro v
    rw [ev_of_rat_mul hq0, mul_eq_zero, or_iff_right hNqK]
    simp only [wx_p, hx_p, map_mul, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, hevalAt, mul_eq_zero]
  have hact_p : ∀ u : K × K,
      let x := u.1 - algebraMap ℚ K c * u.2
      let z := u.2 - Polynomial.aeval x p
      let hv := Polynomial.aeval x H
      z ≠ 0 → hv ≠ 0 → act p_map u = (x, -hv / z - Polynomial.aeval x u_poly) := by
    intro u x z hv hz hhv
    unfold act
    rw [ev_of_rat_mul hp0, ev_of_rat_mul hp1, ev_of_rat_mul hp2]
    simp only [zs_p, hs_p, us_p, xs_p, map_mul, map_sub, map_neg, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hevalAt]
    change (algebraMap ℚ K Np * (x * z * hv) / (algebraMap ℚ K Np * (z * hv)),
      algebraMap ℚ K Np * (-(hv ^ 2) - Polynomial.aeval x u_poly * z * hv) /
        (algebraMap ℚ K Np * (z * hv))) = _
    ext <;> dsimp only <;> field_simp [hNpK, hz, hhv] <;> ring
  have hact_q : ∀ v : K × K,
      let wt := v.2 + Polynomial.aeval v.1 u_poly
      let hv := Polynomial.aeval v.1 H
      wt ≠ 0 → hv ≠ 0 →
      let y := -hv / wt + Polynomial.aeval v.1 p
      act q_map v = (v.1 + algebraMap ℚ K c * y, y) := by
    intro v wt hv hwt hhv y
    unfold act
    rw [ev_of_rat_mul hq0, ev_of_rat_mul hq1, ev_of_rat_mul hq2]
    simp only [wx_p, hx_p, px_p, y_num, map_mul, map_add, map_neg, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hevalAt]
    change (algebraMap ℚ K Nq * (v.1 * wt * hv + algebraMap ℚ K c * (-(hv ^ 2) +
        Polynomial.aeval v.1 p * wt * hv)) / (algebraMap ℚ K Nq * (wt * hv)),
      algebraMap ℚ K Nq * (-(hv ^ 2) + Polynomial.aeval v.1 p * wt * hv) /
        (algebraMap ℚ K Nq * (wt * hv))) = _
    ext <;> dsimp only [y] <;> field_simp [hNqK, hwt, hhv] <;> ring
  have hlr : ∀ u ∈ U E p_map, act p_map u ∈ U w q_map ∧ act q_map (act p_map u) = u := by
    intro u ⟨hu0, hup1⟩
    rw [ne_eq, hp1_iff] at hup1; dsimp only at hup1; push_neg at hup1
    obtain ⟨hz, hhv⟩ := hup1
    let x := u.1 - algebraMap ℚ K c * u.2
    let z := u.2 - Polynomial.aeval x p
    let hv := Polynomial.aeval x H
    let t_k := -hv / z - Polynomial.aeval x u_poly
    have hwt : t_k + Polynomial.aeval x u_poly = -hv / z := by dsimp only [t_k]; ring
    have hwt_ne : t_k + Polynomial.aeval x u_poly ≠ 0 := by
      rw [hwt]; exact div_ne_zero (neg_ne_zero.mpr hhv) hz
    have hzw : z * (t_k + Polynomial.aeval x u_poly) = -hv := by
      rw [hwt, mul_div_cancel₀ _ hz]
    rw [hact_p u hz hhv]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hev_w]
      exact (CubicPunctureProof.relEq _ _ _ _ _ _ hzw (isUnit_iff_ne_zero.mpr hwt_ne)
        (isUnit_iff_ne_zero.mpr hhv)).mp ((hev_E u.1 u.2).mp hu0)
    · rw [ne_eq, hq1_iff]; push_neg; exact ⟨hwt_ne, hhv⟩
    · rw [hact_q (x, t_k) hwt_ne hhv]
      have hy_back : -hv / (t_k + Polynomial.aeval x u_poly) + Polynomial.aeval x p = u.2 := by
        rw [hwt]; dsimp only [z]
        rw [div_div_eq_mul_div, neg_mul, neg_div_neg_eq, mul_div_cancel_left₀ _ hhv, sub_add_cancel]
      ext
      · dsimp only [x]; rw [hy_back]; ring
      · exact hy_back
  have hrl : ∀ v ∈ U w q_map, act q_map v ∈ U E p_map ∧ act p_map (act q_map v) = v := by
    intro v ⟨hv0, hvq1⟩
    rw [ne_eq, hq1_iff] at hvq1; push_neg at hvq1
    obtain ⟨hwt, hhv⟩ := hvq1
    let wt := v.2 + Polynomial.aeval v.1 u_poly
    let hv := Polynomial.aeval v.1 H
    let y := -hv / wt + Polynomial.aeval v.1 p
    have hz : y - Polynomial.aeval v.1 p = -hv / wt := by dsimp only [y]; ring
    have hz_ne : y - Polynomial.aeval v.1 p ≠ 0 := by
      rw [hz]; exact div_ne_zero (neg_ne_zero.mpr hhv) hwt
    have hzw : (y - Polynomial.aeval v.1 p) * wt = -hv := by
      rw [hz, div_mul_cancel₀ _ hwt]
    rw [hact_q v hwt hhv]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hev_E]
      have hsub : v.1 + algebraMap ℚ K c * y - algebraMap ℚ K c * y = v.1 := (by ring)
      rw [hsub]
      exact (CubicPunctureProof.relEq _ _ _ _ _ _ hzw (isUnit_iff_ne_zero.mpr hwt)
        (isUnit_iff_ne_zero.mpr hhv)).mpr ((hev_w v.1 v.2).mp hv0)
    · rw [ne_eq, hp1_iff]; dsimp only
      have hsub : v.1 + algebraMap ℚ K c * y - algebraMap ℚ K c * y = v.1 := (by ring)
      rw [hsub]; push_neg; exact ⟨hz_ne, hhv⟩
    · have hsub : v.1 + algebraMap ℚ K c * y - algebraMap ℚ K c * y = v.1 := (by ring)
      rw [hact_p (v.1 + algebraMap ℚ K c * y, y) (by rw [hsub]; exact hz_ne) (by rw [hsub]; exact hhv)]
      ext <;> dsimp only
      · exact hsub
      · rw [hsub, hz]; dsimp only [wt, hv]
        rw [div_div_eq_mul_div, neg_mul, neg_div_neg_eq, mul_div_cancel_left₀ _ hhv, add_sub_cancel_right]
  -- Nonemptiness of U E p_map and U w q_map: pick any K-point on E avoiding p_map.1!
  have hU_E_ne : (U E p_map).Nonempty := by
    have hndvd : ¬ extK E ∣ extK p_map.1 := by
      intro hdvd
      -- Evaluate at a root of (x_k, y_k) where H(x') ≠ 0 and y ≠ p(x'): pick x' = 0!
      have hH0 : H.eval 0 ≠ 0 := hH_free 0
      -- Over K, the cubic leftEq(0, z) = z^3 + j(0) z^2 + k(0) z + d(0) H(0) has a root z0 ∈ K;
      -- if z0 ≠ 0 we get a point in U E p_map directly!
      -- Even simpler: pick x0 ∈ ℚ such that d.eval x0 ≠ 0 (exists since d ≠ 0); then at x = x0,
      -- any K-root y0 of leftEq(x0, y - p(x0)) = 0 satisfies y0 ≠ p(x0) since d(x0) H(x0) ≠ 0!
      have hex_x0 : ∃ x0 : ℚ, d.eval x0 ≠ 0 := by
        by_contra hall; push_neg at hall
        exact hd_ne (Polynomial.eq_zero_of_infinite_isRoot d
          (Set.infinite_univ.mono fun x _ => hall x))
      obtain ⟨x0, hx0⟩ := hex_x0
      let Qy : Polynomial K :=
        X ^ 3 + C (algebraMap ℚ K (j_out.eval x0)) * X ^ 2 +
        C (algebraMap ℚ K (k_out.eval x0)) * X +
        C (algebraMap ℚ K (d.eval x0 * H.eval x0))
      have hQy_deg : Qy.degree ≠ 0 := by
        have hnd : Qy.natDegree = 3 := by
          apply natDegree_eq_of_le_of_coeff_ne_zero
          · exact (natDegree_add_le _ _).trans (max_le
              ((natDegree_add_le _ _).trans (max_le
                ((natDegree_add_le _ _).trans (max_le (by simp)
                  ((natDegree_C_mul_le _ _).trans (by simp))))
                ((natDegree_C_mul_le _ _).trans (by simp))))
              (by rw [natDegree_C]; decide))
          · dsimp only [Qy]
            rw [coeff_add, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow,
              coeff_C_mul, coeff_X, coeff_C]
            simp
        rw [degree_eq_natDegree (by intro h; simp [h] at hnd), hnd]; decide
      obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_root Qy hQy_deg
      let y0 : K := z0 + algebraMap ℚ K (p.eval x0)
      let u0 : K × K := (algebraMap ℚ K x0 + algebraMap ℚ K c * y0, y0)
      have hu0_E : ev E u0 = 0 := by
        rw [hev_E]
        have hsub : u0.1 - algebraMap ℚ K c * u0.2 = algebraMap ℚ K x0 := by
          dsimp only [u0]; ring
        rw [hsub]
        have haev : ∀ q_p : ℚ[X], Polynomial.aeval (algebraMap ℚ K x0) q_p =
            algebraMap ℚ K (q_p.eval x0) := fun q_p => by
          rw [Polynomial.aeval_algebraMap_apply]; rfl
        rw [haev j_out, haev k_out, haev d, haev H, haev p]
        change CubicPunctureProof.leftEq _ _ _ _ (y0 - algebraMap ℚ K (p.eval x0)) = 0
        have hy0_sub : y0 - algebraMap ℚ K (p.eval x0) = z0 := (by ring)
        rw [hy0_sub]
        simpa [Qy, CubicPunctureProof.leftEq, IsRoot, map_mul] using hz0
      have hu0_p : ev p_map.1 u0 ≠ 0 := by
        rw [ne_eq, hp1_iff]; dsimp only
        have hsub : u0.1 - algebraMap ℚ K c * u0.2 = algebraMap ℚ K x0 := by dsimp only [u0]; ring
        rw [hsub]
        have haev : ∀ q_p : ℚ[X], Polynomial.aeval (algebraMap ℚ K x0) q_p =
            algebraMap ℚ K (q_p.eval x0) := fun q_p => by
          rw [Polynomial.aeval_algebraMap_apply]; rfl
        rw [haev p, haev H]
        push_neg
        refine ⟨?_, fun h0 => hH_free x0 ((map_eq_zero (algebraMap ℚ K)).mp h0)⟩
        intro hz_eq
        have hz0_eq : z0 = 0 := by
          have : y0 - algebraMap ℚ K (p.eval x0) = z0 := (by ring)
          exact this.symm.trans hz_eq
        rw [IsRoot, hz0_eq] at hz0
        simp [Qy] at hz0
        exact hz0.elim hx0 (hH_free x0)
      obtain ⟨r_q, hr_q⟩ := hdvd
      have h0 : ev p_map.1 u0 = 0 := by
        rw [ev_eq_eval_extK, hr_q, map_mul, ← ev_eq_eval_extK, hu0_E, zero_mul]
      exact hu0_p h0
    obtain ⟨a1, b1, hu0, hup⟩ := exists_K_point_avoiding hE_one.1 hndvd
    exact ⟨(a1, b1), (ev_eq_eval_extK E (a1, b1)).symm ▸ hu0,
      (ev_eq_eval_extK p_map.1 (a1, b1)).symm ▸ hup⟩
  obtain ⟨u_wit, hu_wit⟩ := hU_E_ne
  have hiso : iso E w p_map q_map := ⟨⟨u_wit, hu_wit⟩, ⟨act p_map u_wit, (hlr u_wit hu_wit).1⟩, hlr, hrl⟩
  have hw_one : one w := iso_preserves_one hE_one hw_absq hiso
  -- Step 7: Count X E p_map = B0.toFinset and X w q_map = ∅!
  have hXE_eq : ModelPaddedExistenceCore.X E p_map = ↑B0.toFinset := by
    ext v
    simp only [ModelPaddedExistenceCore.X, Set.mem_inter_iff, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hvE, hvp⟩
      have hvpK : ev p_map.1 (liftQ v) = 0 := by
        rw [← lift_ev]; exact (congrArg (algebraMap ℚ K) hvp).trans (map_zero _)
      rw [hp1_iff] at hvpK; dsimp only [liftQ] at hvpK
      have hsub : algebraMap ℚ K v.1 - algebraMap ℚ K c * algebraMap ℚ K v.2 =
          algebraMap ℚ K (CubicPunctureProof.coord c v) := by
        simp [CubicPunctureProof.coord]
      rw [hsub] at hvpK
      have haev : ∀ q_p : ℚ[X], Polynomial.aeval (algebraMap ℚ K (CubicPunctureProof.coord c v)) q_p =
          algebraMap ℚ K (q_p.eval (CubicPunctureProof.coord c v)) := fun q_p => by
        rw [Polynomial.aeval_algebraMap_apply]; rfl
      rw [haev p, haev H] at hvpK
      rcases hvpK with hy_eq | hH0
      · have hy_q : v.2 = p.eval (CubicPunctureProof.coord c v) := by
          apply (algebraMap ℚ K).injective
          rw [← sub_eq_zero]; exact hy_eq
        have hvEK : ev E (liftQ v) = 0 := by
          rw [← lift_ev]; exact (congrArg (algebraMap ℚ K) hvE).trans (map_zero _)
        rw [hev_E] at hvEK; dsimp only [liftQ] at hvEK
        rw [hsub, haev j_out, haev k_out, haev d, haev H, haev p, hy_eq] at hvEK
        simp only [CubicPunctureProof.leftEq, zero_pow (by decide : 3 ≠ 0),
          zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add, ← map_mul] at hvEK
        have hdH0 : d.eval (CubicPunctureProof.coord c v) * H.eval (CubicPunctureProof.coord c v) = 0 :=
          (map_eq_zero (algebraMap ℚ K)).mp hvEK
        have hd0 : d.eval (CubicPunctureProof.coord c v) = 0 :=
          (mul_eq_zero.mp hdH0).resolve_right (hH_free _)
        obtain ⟨v', hv', hcoord_eq⟩ := (hd_root_iff _).mp hd0
        have hv2_eq : v.2 = v'.2 := by rw [hy_q, ← hcoord_eq, hp_interp v' hv']
        have hv1_eq : v.1 = v'.1 := by
          dsimp only [CubicPunctureProof.coord] at hcoord_eq; rw [hv2_eq] at hcoord_eq; linarith
        have : v = v' := Prod.ext hv1_eq hv2_eq
        rwa [this]
      · exact absurd ((map_eq_zero (algebraMap ℚ K)).mp hH0) (hH_free _)
    · intro hvB
      refine ⟨hB0_mem v hvB, ?_⟩
      change evQ p_map.1 v = 0
      apply (map_eq_zero (algebraMap ℚ K)).mp
      rw [lift_ev, hp1_iff]; dsimp only [liftQ]
      left
      have hsub : algebraMap ℚ K v.1 - algebraMap ℚ K c * algebraMap ℚ K v.2 =
          algebraMap ℚ K (CubicPunctureProof.coord c v) := by simp [CubicPunctureProof.coord]
      rw [hsub, Polynomial.aeval_algebraMap_apply]
      change algebraMap ℚ K v.2 - algebraMap ℚ K (p.eval (CubicPunctureProof.coord c v)) = 0
      rw [hp_interp v hvB, sub_self]
  have hXw_eq : ModelPaddedExistenceCore.X w q_map = ∅ := by
    ext v
    simp only [ModelPaddedExistenceCore.X, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hvw, hvq⟩
    have hvqK : ev q_map.1 (liftQ v) = 0 := by
      rw [← lift_ev]; exact (congrArg (algebraMap ℚ K) hvq).trans (map_zero _)
    rw [hq1_iff] at hvqK; dsimp only [liftQ] at hvqK
    have haev : ∀ q_p : ℚ[X], Polynomial.aeval (algebraMap ℚ K v.1) q_p =
        algebraMap ℚ K (q_p.eval v.1) := fun q_p => by
      rw [Polynomial.aeval_algebraMap_apply]; rfl
    rw [haev u_poly, haev H] at hvqK
    rcases hvqK with hwt0 | hH0
    · have hvwK : ev w (liftQ v) = 0 := by
        rw [← lift_ev]; exact (congrArg (algebraMap ℚ K) hvw).trans (map_zero _)
      rw [hev_w] at hvwK; dsimp only [liftQ] at hvwK
      rw [haev j_out, haev k_out, haev d, haev H, haev u_poly, hwt0] at hvwK
      simp only [CubicPunctureProof.rightEq, zero_pow (by decide : 3 ≠ 0),
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add, neg_eq_zero,
        sq_eq_zero_iff] at hvwK
      exact hH_free v.1 ((map_eq_zero (algebraMap ℚ K)).mp hvwK)
    · exact hH_free v.1 ((map_eq_zero (algebraMap ℚ K)).mp hH0)
  have hcard : (ModelPaddedExistenceCore.X E p_map).ncard =
      (ModelPaddedExistenceCore.X w q_map).ncard + B0.length := by
    rw [hXE_eq, hXw_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hB0_nodup,
      Set.ncard_empty, zero_add]
  exact ⟨w, p_map, q_map, hw_one, hw_nbad, hw_deg, hiso, hcard⟩

end Conjectures.CenterManuscripts.ModelOpenExistencePuncture
