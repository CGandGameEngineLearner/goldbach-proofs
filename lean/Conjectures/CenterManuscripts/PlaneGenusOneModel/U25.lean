import Conjectures.CenterManuscripts.PlaneGenusOneModel.U26

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent_Birat.
-/
noncomputable section

namespace Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open scoped Polynomial.Bivariate nonZeroDivisors

section FiniteAndBirational

lemma q_eq_overQ (l : Code) : q l = PlaneG0.overQ l := rfl

lemma absq_eq_absolute (l : Code) : absq l = PlaneG0.absolute l := rfl

lemma irred_q_of_absq {l : Code} (h : absq l) : Irreducible (q l) :=
  PlaneG0.rational_irred h

lemma aeval_q_eq {M : Type*} [CommRing M] [Algebra ℚ M] [Algebra ℤ M]
    (w : Fin 2 → M) (l : Code) :
    MvPolynomial.aeval w (q l) = MvPolynomial.aeval w (poly l) := by
  unfold q
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom, MvPolynomial.aeval_eq_eval₂Hom,
    Subsingleton.elim ((algebraMap ℚ M).comp (Int.castRingHom ℚ)) (algebraMap ℤ M)]

lemma common_zeros_finite {l : Code} (hl : Irreducible (q l)) {p : MvPolynomial (Fin 2) ℚ}
    (hnd : ¬ q l ∣ p) :
    {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (q l) = 0 ∧
      MvPolynomial.aeval ![u.1, u.2] p = 0}.Finite := by
  have hfin := Conjectures.CenterManuscripts.EliminationQuotient (q l) p hl hnd
  obtain ⟨f₀, a₀, b₀, hf₀, he₀⟩ :=
    Conjectures.CenterManuscripts.EliminationIntegralWitness (q l) p hfin 0
  obtain ⟨f₁, a₁, b₁, hf₁, he₁⟩ :=
    Conjectures.CenterManuscripts.EliminationIntegralWitness (q l) p hfin 1
  have hsub : {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (q l) = 0 ∧
      MvPolynomial.aeval ![u.1, u.2] p = 0} ⊆
      f₀.rootSet ℚ ×ˢ f₁.rootSet ℚ := by
    rintro ⟨x, y⟩ ⟨hql, hp⟩
    have hcomm (i : Fin 2) (f : ℤ[X]) :
        MvPolynomial.aeval ![x, y]
          (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) f) =
          Polynomial.aeval (![x, y] i) f := by
      induction f using Polynomial.induction_on' with
      | add r₁ r₂ hr₁ hr₂ => simp only [map_add, hr₁, hr₂]
      | monomial n c =>
        simp only [aeval_monomial, map_mul, map_pow, MvPolynomial.aeval_X]
        congr 1
        exact RingHom.congr_fun
          (Subsingleton.elim ((MvPolynomial.aeval ![x, y]).toRingHom.comp (algebraMap ℤ _))
            (algebraMap ℤ ℚ)) c
    have hev (i : Fin 2) (f : ℤ[X]) (a b : MvPolynomial (Fin 2) ℚ)
        (he : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) f = a * q l + b * p) :
        Polynomial.aeval (![x, y] i) f = 0 := by
      have h1 := congrArg (MvPolynomial.aeval ![x, y]) he
      rw [map_add, map_mul, map_mul, hql, hp, mul_zero, mul_zero, add_zero] at h1
      exact (hcomm i f).symm.trans h1
    exact ⟨Polynomial.mem_rootSet.mpr ⟨hf₀, hev 0 f₀ a₀ b₀ he₀⟩,
      Polynomial.mem_rootSet.mpr ⟨hf₁, hev 1 f₁ a₁ b₁ he₁⟩⟩
  exact ((Polynomial.rootSet_finite f₀ ℚ).prod (Polynomial.rootSet_finite f₁ ℚ)).subset hsub

theorem finite_zeros_of_finite_elliptic {l : Code} (h1 : one l) (A B : ℚ)
    [(shortCurve A B).IsElliptic] (r₁ d₁ r₂ d₂ : Code)
    (hd₁ : ¬ q l ∣ q d₁) (hd₂ : ¬ q l ∣ q d₂)
    (hnc : ∀ x₀ : ℚ, ¬ q l ∣ q r₁ - MvPolynomial.C x₀ * q d₁)
    (hwe : q l ∣ q r₂ ^ 2 * q d₁ ^ 3 -
      (q r₁ ^ 3 + MvPolynomial.C A * q r₁ * q d₁ ^ 2 + MvPolynomial.C B * q d₁ ^ 3) * q d₂ ^ 2)
    (hfin : Finite (shortCurve A B).toAffine.Point) :
    (Z l).Finite := by
  have hl : Irreducible (q l) := irred_q_of_absq h1.1
  let S₁ := {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (q l) = 0 ∧
    MvPolynomial.aeval ![u.1, u.2] (q d₁) = 0}
  let S₂ := {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (q l) = 0 ∧
    MvPolynomial.aeval ![u.1, u.2] (q d₂) = 0}
  let xs : Set ℚ := Set.range (fun P : (shortCurve A B).toAffine.Point =>
    match P with | .zero => 0 | .some x _ _ => x)
  have hxs_fin : xs.Finite := Set.finite_range _
  let F (x₀ : ℚ) := {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (q l) = 0 ∧
    MvPolynomial.aeval ![u.1, u.2] (q r₁ - MvPolynomial.C x₀ * q d₁) = 0}
  have hS₁ : S₁.Finite := common_zeros_finite hl hd₁
  have hS₂ : S₂.Finite := common_zeros_finite hl hd₂
  have hU : (⋃ x₀ ∈ xs, F x₀).Finite :=
    hxs_fin.biUnion (fun x₀ _ => common_zeros_finite hl (hnc x₀))
  refine ((hS₁.union hS₂).union hU).subset ?_
  intro u hu
  have hql : MvPolynomial.aeval ![u.1, u.2] (q l) = 0 := (aeval_q_eq ![u.1, u.2] l).trans hu
  by_cases h10 : MvPolynomial.aeval ![u.1, u.2] (q d₁) = 0
  · exact Or.inl (Or.inl ⟨hql, h10⟩)
  by_cases h20 : MvPolynomial.aeval ![u.1, u.2] (q d₂) = 0
  · exact Or.inl (Or.inr ⟨hql, h20⟩)
  right
  let x₀ := MvPolynomial.aeval ![u.1, u.2] (q r₁) / MvPolynomial.aeval ![u.1, u.2] (q d₁)
  let y₀ := MvPolynomial.aeval ![u.1, u.2] (q r₂) / MvPolynomial.aeval ![u.1, u.2] (q d₂)
  obtain ⟨w, hw⟩ := hwe
  have hev := congrArg (MvPolynomial.aeval ![u.1, u.2]) hw
  simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, hql, zero_mul,
    Algebra.algebraMap_self, RingHom.id_apply] at hev
  have hy_eq : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B := by
    dsimp only [x₀, y₀]
    field_simp [h10, h20]
    linear_combination hev
  let P : (shortCurve A B).toAffine.Point :=
    .some x₀ y₀ ((shortCurve_nonsingular_iff x₀ y₀).mpr hy_eq)
  refine Set.mem_biUnion ⟨P, rfl⟩ ⟨hql, ?_⟩
  simp only [map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  change MvPolynomial.aeval ![u.1, u.2] (q r₁) -
    MvPolynomial.aeval ![u.1, u.2] (q r₁) / MvPolynomial.aeval ![u.1, u.2] (q d₁) *
      MvPolynomial.aeval ![u.1, u.2] (q d₁) = 0
  rw [div_mul_cancel₀ _ h10, sub_self]

lemma eval_poly_coordRing (E : Affine ℚ) (r : ℚ[X]) :
    algebraMap E.CoordinateRing E.FunctionField (algebraMap ℚ[X] E.CoordinateRing r) =
      aeval (U E) r := by
  induction r using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, aeval_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow,
      map_mul, map_pow]
    rfl

lemma list_mul_sum {R : Type*} [Semiring R] (a : R) (s : List R) :
    a * s.sum = (s.map (a * ·)).sum := by
  induction s with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

lemma infinite_zeros_of_elliptic_func_map {l : Code} (A B : ℚ) [(shortCurve A B).IsElliptic]
    (hinf : Infinite (shortCurve A B).toAffine.Point)
    (x y : (shortCurve A B).toAffine.FunctionField)
    (hzero : MvPolynomial.aeval ![x, y] (poly l) = 0)
    (htr : Transcendental ℚ x ∨ Transcendental ℚ y) :
    (Z l).Infinite := by
  let E := (shortCurve A B).toAffine
  obtain ⟨p₁, q₁, d₁, hd₁, hx⟩ := represent E x
  obtain ⟨p₂, q₂, d₂, hd₂, hy⟩ := represent E y
  have hdn₁ : aeval (U E) d₁ ≠ 0 := fun h => trU E ⟨d₁, hd₁, h⟩
  have hdn₂ : aeval (U E) d₂ ≠ 0 := fun h => trU E ⟨d₂, hd₂, h⟩
  let S_bad : Set E.Point :=
    {0} ∪ {P : E.Point | P.xRep 0 ∈ d₁.rootSet ℚ ∪ d₂.rootSet ℚ}
  have hbad_fin : S_bad.Finite := by
    refine (Set.finite_singleton 0).union ?_
    have hr : (d₁.rootSet ℚ ∪ d₂.rootSet ℚ).Finite :=
      (Polynomial.rootSet_finite d₁ ℚ).union (Polynomial.rootSet_finite d₂ ℚ)
    have hsub : {P : E.Point | P.xRep 0 ∈ d₁.rootSet ℚ ∪ d₂.rootSet ℚ} ⊆
        ⋃ r ∈ d₁.rootSet ℚ ∪ d₂.rootSet ℚ, {P : E.Point | P.xRep 0 = r} := by
      intro P hP
      exact Set.mem_biUnion hP rfl
    exact (hr.biUnion (fun r _ => WeierstrassCurve.Affine.finite_preimage_xRep0 r)).subset hsub
  let S_good : Set E.Point := S_badᶜ
  have hgood_inf : S_good.Infinite := hbad_fin.infinite_compl
  let evalPt : E.Point → ℚ × ℚ
    | .zero => (0, 0)
    | .some u v _ => ((p₁.eval u + q₁.eval u * v) / d₁.eval u,
        (p₂.eval u + q₂.eval u * v) / d₂.eval u)
  let num₁ : E.CoordinateRing := algebraMap ℚ[X] E.CoordinateRing p₁ +
    algebraMap ℚ[X] E.CoordinateRing q₁ * AdjoinRoot.root E.polynomial
  let den₁ : E.CoordinateRing := algebraMap ℚ[X] E.CoordinateRing d₁
  let num₂ : E.CoordinateRing := algebraMap ℚ[X] E.CoordinateRing p₂ +
    algebraMap ℚ[X] E.CoordinateRing q₂ * AdjoinRoot.root E.polynomial
  let den₂ : E.CoordinateRing := algebraMap ℚ[X] E.CoordinateRing d₂
  let M : ℕ := (l.map (fun t => max t.2.1 t.2.2)).sum
  let P_hom : E.CoordinateRing :=
    (l.map (fun t => (t.1 : E.CoordinateRing) * num₁ ^ t.2.1 * num₂ ^ t.2.2 *
      den₁ ^ (M - t.2.1) * den₂ ^ (M - t.2.2))).sum
  have hM_ge : ∀ t ∈ l, t.2.1 ≤ M ∧ t.2.2 ≤ M := by
    intro t ht
    have hle : max t.2.1 t.2.2 ≤ M :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) (max t.2.1 t.2.2) (List.mem_map_of_mem ht)
    exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
  have hP_hom_zero : P_hom = 0 := by
    apply IsFractionRing.injective E.CoordinateRing E.FunctionField
    rw [map_zero]
    have hx_eq : x = algebraMap E.CoordinateRing E.FunctionField num₁ /
        algebraMap E.CoordinateRing E.FunctionField den₁ := by
      rw [hx]
      simp only [num₁, den₁, map_add, map_mul]
      rw [eval_poly_coordRing E p₁, eval_poly_coordRing E q₁, eval_poly_coordRing E d₁]
      rfl
    have hy_eq : y = algebraMap E.CoordinateRing E.FunctionField num₂ /
        algebraMap E.CoordinateRing E.FunctionField den₂ := by
      rw [hy]
      simp only [num₂, den₂, map_add, map_mul]
      rw [eval_poly_coordRing E p₂, eval_poly_coordRing E q₂, eval_poly_coordRing E d₂]
      rfl
    have hd1_ne : algebraMap E.CoordinateRing E.FunctionField den₁ ≠ 0 := by
      rw [eval_poly_coordRing E d₁]; exact hdn₁
    have hd2_ne : algebraMap E.CoordinateRing E.FunctionField den₂ ≠ 0 := by
      rw [eval_poly_coordRing E d₂]; exact hdn₂
    have hmul_sum : algebraMap E.CoordinateRing E.FunctionField P_hom =
        algebraMap E.CoordinateRing E.FunctionField den₁ ^ M *
        algebraMap E.CoordinateRing E.FunctionField den₂ ^ M *
        MvPolynomial.aeval ![x, y] (poly l) := by
      unfold P_hom poly
      rw [map_list_sum, map_list_sum, list_mul_sum]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t ht
      obtain ⟨h1', h2'⟩ := hM_ge t ht
      simp only [Function.comp_apply, map_mul, map_pow, map_intCast, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hcast : algebraMap ℤ E.FunctionField t.1 = (t.1 : E.FunctionField) :=
        eq_intCast (algebraMap ℤ E.FunctionField) t.1
      rw [hcast, hx_eq, hy_eq, div_pow, div_pow]
      have hpow1 : algebraMap E.CoordinateRing E.FunctionField den₁ ^ M =
          algebraMap E.CoordinateRing E.FunctionField den₁ ^ t.2.1 *
          algebraMap E.CoordinateRing E.FunctionField den₁ ^ (M - t.2.1) := by
        rw [← pow_add, Nat.add_sub_cancel' h1']
      have hpow2 : algebraMap E.CoordinateRing E.FunctionField den₂ ^ M =
          algebraMap E.CoordinateRing E.FunctionField den₂ ^ t.2.2 *
          algebraMap E.CoordinateRing E.FunctionField den₂ ^ (M - t.2.2) := by
        rw [← pow_add, Nat.add_sub_cancel' h2']
      rw [hpow1, hpow2]
      field_simp [hd1_ne, hd2_ne]
    rw [hmul_sum, hzero, mul_zero]
  have hmemZ : ∀ P ∈ S_good, evalPt P ∈ Z l := by
    intro P hP
    cases P with
    | zero => exact (hP (Or.inl rfl)).elim
    | some u v hns =>
      have hd₁u : d₁.eval u ≠ 0 := by
        intro h0
        apply hP
        right
        left
        exact Polynomial.mem_rootSet.mpr ⟨hd₁, by simpa using h0⟩
      have hd₂u : d₂.eval u ≠ 0 := by
        intro h0
        apply hP
        right
        right
        exact Polynomial.mem_rootSet.mpr ⟨hd₂, by simpa using h0⟩
      have hpt_eq : v ^ 2 = u ^ 3 + A * u + B := (shortCurve_nonsingular_iff u v).mp hns
      let evCoord : E.CoordinateRing →ₐ[ℚ] ℚ :=
        AdjoinRoot.liftAlgHom E.polynomial (aeval u) v (shortCurve_eval₂_eq_zero A B hpt_eq)
      have hev_poly (r : ℚ[X]) : evCoord (algebraMap ℚ[X] E.CoordinateRing r) = r.eval u :=
        (AdjoinRoot.liftAlgHom_of E.polynomial (aeval u) v (shortCurve_eval₂_eq_zero A B hpt_eq) r).trans
          (by rw [aeval_def]; rfl)
      have hev_root : evCoord (AdjoinRoot.root E.polynomial) = v :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      have hev_num₁ : evCoord num₁ = p₁.eval u + q₁.eval u * v := by
        simp only [num₁, map_add, map_mul, hev_poly, hev_root]
      have hev_den₁ : evCoord den₁ = d₁.eval u := hev_poly d₁
      have hev_num₂ : evCoord num₂ = p₂.eval u + q₂.eval u * v := by
        simp only [num₂, map_add, map_mul, hev_poly, hev_root]
      have hev_den₂ : evCoord den₂ = d₂.eval u := hev_poly d₂
      have h0 : evCoord P_hom = 0 := by rw [hP_hom_zero, map_zero]
      have hmul : evCoord P_hom = d₁.eval u ^ M * d₂.eval u ^ M *
          MvPolynomial.aeval ![(evalPt (.some u v hns)).1, (evalPt (.some u v hns)).2] (poly l) := by
        unfold P_hom poly
        rw [map_list_sum, map_list_sum, list_mul_sum]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro t ht
        obtain ⟨h1', h2'⟩ := hM_ge t ht
        simp only [Function.comp_apply, map_mul, map_pow, map_intCast, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hev_num₁, hev_den₁, hev_num₂, hev_den₂, evalPt]
        have hcast : algebraMap ℤ ℚ t.1 = (t.1 : ℚ) := eq_intCast (algebraMap ℤ ℚ) t.1
        rw [hcast, div_pow, div_pow]
        have hpow1 : d₁.eval u ^ M = d₁.eval u ^ t.2.1 * d₁.eval u ^ (M - t.2.1) := by
          rw [← pow_add, Nat.add_sub_cancel' h1']
        have hpow2 : d₂.eval u ^ M = d₂.eval u ^ t.2.2 * d₂.eval u ^ (M - t.2.2) := by
          rw [← pow_add, Nat.add_sub_cancel' h2']
        rw [hpow1, hpow2]
        field_simp [hd₁u, hd₂u]
      rw [hmul] at h0
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (pow_ne_zero M hd₁u) (pow_ne_zero M hd₂u))
  have hfiber_fin : ∀ z : ℚ × ℚ, (S_good ∩ evalPt ⁻¹' {z}).Finite := by
    intro z
    have haux (p q d : ℚ[X]) (hd : d ≠ 0) (c : ℚ)
        (htr' : Transcendental ℚ ((aeval (U E) p + aeval (U E) q * V E) / aeval (U E) d)) :
        (p - C c * d) ^ 2 - q ^ 2 * (X ^ 3 + C A * X + C B) ≠ 0 := by
      intro hH0
      have hev := congrArg (aeval (U E)) hH0
      simp only [map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, map_zero] at hev
      rw [← shortCurve_V_sq A B] at hev
      have hfac : (aeval (U E) p - algebraMap ℚ E.FunctionField c * aeval (U E) d - aeval (U E) q * V E) *
          (aeval (U E) p - algebraMap ℚ E.FunctionField c * aeval (U E) d + aeval (U E) q * V E) = 0 := by
        linear_combination hev
      have hdn : aeval (U E) d ≠ 0 := fun h => trU E ⟨d, hd, h⟩
      rcases mul_eq_zero.mp hfac with hL | hR
      · have heq : (aeval (U E) p + aeval (U E) q * V E) / aeval (U E) d =
            algebraMap ℚ E.FunctionField c := by
          have hna (s : ℚ[X]) : negAut A B (aeval (U E) s) = aeval (U E) s := negAut_aeval A B s
          have hnv : negAut A B (V E) = -V E := negAut_V A B
          have hneg := congrArg (negAut A B) hL
          rw [map_sub, map_sub, map_mul, map_mul, hna p, hna d, hna q, hnv,
            (negAut A B).commutes c, map_zero] at hneg
          rw [div_eq_iff hdn]
          linear_combination hneg
        rw [heq] at htr'
        exact htr' (isAlgebraic_algebraMap c)
      · have heq : (aeval (U E) p + aeval (U E) q * V E) / aeval (U E) d =
            algebraMap ℚ E.FunctionField c := by
          rw [div_eq_iff hdn]
          linear_combination hR
        rw [heq] at htr'
        exact htr' (isAlgebraic_algebraMap c)
    rcases htr with htrx | htry
    · rw [hx] at htrx
      let H := (p₁ - C z.1 * d₁) ^ 2 - q₁ ^ 2 * (X ^ 3 + C A * X + C B)
      have hH : H ≠ 0 := haux p₁ q₁ d₁ hd₁ z.1 htrx
      have hsub : S_good ∩ evalPt ⁻¹' {z} ⊆ ⋃ r ∈ H.rootSet ℚ, {P : E.Point | P.xRep 0 = r} := by
        intro P ⟨hPg, hPz⟩
        cases P with
        | zero => exact (hPg (Or.inl rfl)).elim
        | some u v hns =>
          have hd₁u : d₁.eval u ≠ 0 := by
            intro h0; apply hPg; right; left
            exact Polynomial.mem_rootSet.mpr ⟨hd₁, by simpa using h0⟩
          have h1' : (p₁.eval u + q₁.eval u * v) / d₁.eval u = z.1 := congrArg Prod.fst hPz
          have h2' : p₁.eval u - z.1 * d₁.eval u = -(q₁.eval u * v) := by
            have := (div_eq_iff hd₁u).mp h1'
            linarith
          have h3' : H.eval u = 0 := by
            have hpt := (shortCurve_nonsingular_iff u v).mp hns
            simp only [H, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
            rw [h2']
            linear_combination q₁.eval u ^ 2 * hpt
          exact Set.mem_biUnion (Polynomial.mem_rootSet.mpr ⟨hH, by simpa using h3'⟩) rfl
      exact ((Polynomial.rootSet_finite H ℚ).biUnion
        (fun r _ => WeierstrassCurve.Affine.finite_preimage_xRep0 r)).subset hsub
    · rw [hy] at htry
      let H := (p₂ - C z.2 * d₂) ^ 2 - q₂ ^ 2 * (X ^ 3 + C A * X + C B)
      have hH : H ≠ 0 := haux p₂ q₂ d₂ hd₂ z.2 htry
      have hsub : S_good ∩ evalPt ⁻¹' {z} ⊆ ⋃ r ∈ H.rootSet ℚ, {P : E.Point | P.xRep 0 = r} := by
        intro P ⟨hPg, hPz⟩
        cases P with
        | zero => exact (hPg (Or.inl rfl)).elim
        | some u v hns =>
          have hd₂u : d₂.eval u ≠ 0 := by
            intro h0; apply hPg; right; right
            exact Polynomial.mem_rootSet.mpr ⟨hd₂, by simpa using h0⟩
          have h1' : (p₂.eval u + q₂.eval u * v) / d₂.eval u = z.2 := congrArg Prod.snd hPz
          have h2' : p₂.eval u - z.2 * d₂.eval u = -(q₂.eval u * v) := by
            have := (div_eq_iff hd₂u).mp h1'
            linarith
          have h3' : H.eval u = 0 := by
            have hpt := (shortCurve_nonsingular_iff u v).mp hns
            simp only [H, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
            rw [h2']
            linear_combination q₂.eval u ^ 2 * hpt
          exact Set.mem_biUnion (Polynomial.mem_rootSet.mpr ⟨hH, by simpa using h3'⟩) rfl
      exact ((Polynomial.rootSet_finite H ℚ).biUnion
        (fun r _ => WeierstrassCurve.Affine.finite_preimage_xRep0 r)).subset hsub
  intro hZfin
  have hgood_fin : S_good.Finite := by
    have hsub : S_good ⊆ ⋃ z ∈ Z l, (S_good ∩ evalPt ⁻¹' {z}) := by
      intro P hP
      exact Set.mem_biUnion (hmemZ P hP) ⟨hP, rfl⟩
    exact (hZfin.biUnion (fun z _ => hfiber_fin z)).subset hsub
  exact hgood_inf hgood_fin

lemma mvpoly_sub_eval_mem_linear {F : Type*} [Field F] (u : Fin 2 → F)
    (f : MvPolynomial (Fin 2) F) :
    ∃ a b : MvPolynomial (Fin 2) F,
      f - MvPolynomial.C (MvPolynomial.eval u f) =
        a * (MvPolynomial.X 0 - MvPolynomial.C (u 0)) +
        b * (MvPolynomial.X 1 - MvPolynomial.C (u 1)) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, 0, by simp⟩
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨a₁, b₁, e₁⟩ := h₁
    obtain ⟨a₂, b₂, e₂⟩ := h₂
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    rw [map_add, map_add]
    linear_combination e₁ + e₂
  | mul_X f k ih =>
    obtain ⟨a, b, e⟩ := ih
    fin_cases k
    · refine ⟨a * MvPolynomial.X 0 + MvPolynomial.C (MvPolynomial.eval u f),
        b * MvPolynomial.X 0, ?_⟩
      change f * MvPolynomial.X 0 - MvPolynomial.C (MvPolynomial.eval u (f * MvPolynomial.X 0)) = _
      simp only [map_mul, MvPolynomial.eval_X]
      linear_combination MvPolynomial.X 0 * e
    · refine ⟨a * MvPolynomial.X 1,
        b * MvPolynomial.X 1 + MvPolynomial.C (MvPolynomial.eval u f), ?_⟩
      change f * MvPolynomial.X 1 - MvPolynomial.C (MvPolynomial.eval u (f * MvPolynomial.X 1)) = _
      simp only [map_mul, MvPolynomial.eval_X]
      linear_combination MvPolynomial.X 1 * e

lemma smooth_point_valuation {l : Code} (h1 : one l) (data : JacobianData l)
    {u₀ : ℚ × ℚ} (hu₀ : u₀ ∈ Z l) (hnbad : ¬ bad l u₀) :
    let _ : Field data.M := data.instField
    let _ : Algebra K data.M := data.instAlgK
    let _ : Algebra ℚ data.M := data.instAlgQ
    ∃ V₀ : ValuationSubring data.M,
      (∀ c : K, algebraMap K data.M c ∈ V₀) ∧
      V₀ ≠ ⊤ ∧
      (∀ σ : GalGroup data.v, ∀ z : data.M, z ∈ V₀ ↔ σ z ∈ V₀) := by
  classical
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have hpd_some : ∃ i : Fin 2, MvPolynomial.aeval ![u₀.1, u₀.2] (MvPolynomial.pderiv i (poly l)) ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hnbad ⟨hu₀, h0⟩
  obtain ⟨i, hi⟩ := hpd_some
  obtain ⟨j₀, hji, hcov⟩ : ∃ j₀ : Fin 2, j₀ ≠ i ∧ ∀ k, k = i ∨ k = j₀ := by
    fin_cases i
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  have hql_ev : MvPolynomial.eval ![u₀.1, u₀.2] (q l) = 0 := by
    rw [← MvPolynomial.aeval_eq_eval, aeval_q_eq]
    exact hu₀
  have hpd_ev : MvPolynomial.eval ![u₀.1, u₀.2] (MvPolynomial.pderiv i (q l)) ≠ 0 := by
    unfold q
    rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map]
    exact hi
  obtain ⟨s, t, hs, ht, hloc⟩ := PlaneG0.local_data (q l) ![u₀.1, u₀.2] hql_ev i j₀ hji hcov hpd_ev
  let pK : PlaneRing K := MvPolynomial.map (Int.castRingHom K) (poly l)
  let R_K : Subalgebra K data.M := Algebra.adjoin K (Set.range data.v)
  let φ_R : PlaneRing K →ₐ[K] R_K :=
    (MvPolynomial.aeval (R := K) data.v).codRestrict R_K (fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C]; exact R_K.algebraMap_mem c
      | add f₁ f₂ h₁ h₂ => rw [map_add]; exact R_K.add_mem h₁ h₂
      | mul_X f k h =>
        rw [map_mul, MvPolynomial.aeval_X]
        exact R_K.mul_mem h (Algebra.subset_adjoin ⟨k, rfl⟩))
  have hφ_surj : Function.Surjective φ_R := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact ⟨MvPolynomial.X k, Subtype.ext (MvPolynomial.aeval_X data.v k)⟩
    | algebraMap c => exact ⟨MvPolynomial.C c, Subtype.ext (MvPolynomial.aeval_C data.v c)⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨f₁, hf₁⟩ := h₁
      obtain ⟨f₂, hf₂⟩ := h₂
      exact ⟨f₁ + f₂, Subtype.ext (by
        have h1' : MvPolynomial.aeval data.v f₁ = y₁ := congrArg Subtype.val hf₁
        have h2' : MvPolynomial.aeval data.v f₂ = y₂ := congrArg Subtype.val hf₂
        change MvPolynomial.aeval data.v (f₁ + f₂) = y₁ + y₂
        rw [map_add, h1', h2'])⟩
    | mul y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨f₁, hf₁⟩ := h₁
      obtain ⟨f₂, hf₂⟩ := h₂
      exact ⟨f₁ * f₂, Subtype.ext (by
        have h1' : MvPolynomial.aeval data.v f₁ = y₁ := congrArg Subtype.val hf₁
        have h2' : MvPolynomial.aeval data.v f₂ = y₂ := congrArg Subtype.val hf₂
        change MvPolynomial.aeval data.v (f₁ * f₂) = y₁ * y₂
        rw [map_mul, h1', h2'])⟩
  have hR_noeth : IsNoetherianRing R_K :=
    isNoetherianRing_of_surjective (PlaneRing K) R_K φ_R.toRingHom hφ_surj
  let uK : Fin 2 → K := ![algebraMap ℚ K u₀.1, algebraMap ℚ K u₀.2]
  let liftQ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] PlaneRing K := MvPolynomial.mapAlgHom (Algebra.ofId ℚ K)
  have hliftQ_ev (g : MvPolynomial (Fin 2) ℚ) :
      MvPolynomial.aeval uK (liftQ g) = algebraMap ℚ K (MvPolynomial.eval ![u₀.1, u₀.2] g) := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [liftQ]
    | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X g k ih =>
      rw [map_mul, map_mul, map_mul, map_mul, ih]
      congr 1
      fin_cases k <;> simp [liftQ, uK]
  have hliftQ_q : liftQ (q l) = pK := by
    unfold liftQ q pK
    rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_map]
    congr 1
  have hpK_ev : MvPolynomial.aeval uK pK = 0 := by
    rw [← hliftQ_q, hliftQ_ev, hql_ev, map_zero]
  have hpK_zero : MvPolynomial.aeval data.v pK = 0 := (aeval_map_int_eq data.v l).trans data.aeval_zero
  have hker_ev : ∀ f : PlaneRing K, φ_R f = 0 → MvPolynomial.aeval uK f = 0 := by
    intro f hf
    have hf0 : MvPolynomial.aeval data.v f = 0 := congrArg Subtype.val hf
    obtain ⟨w, hw⟩ := PlaneG0.plane_kernel pK data.v h1.1 hpK_zero data.exists_trans f hf0
    rw [hw, map_mul, hpK_ev, zero_mul]
  let ev : R_K →ₐ[K] K :=
    { toFun := fun x => MvPolynomial.aeval uK (hφ_surj x).choose
      map_one' := by
        have h1' : φ_R ((hφ_surj 1).choose - 1) = 0 := by
          rw [map_sub, map_one, (hφ_surj 1).choose_spec, sub_self]
        have h2' := hker_ev _ h1'
        rwa [map_sub, map_one, sub_eq_zero] at h2'
      map_mul' := fun x y => by
        have h1' : φ_R ((hφ_surj (x * y)).choose - (hφ_surj x).choose * (hφ_surj y).choose) = 0 := by
          rw [map_sub, map_mul, (hφ_surj _).choose_spec, (hφ_surj _).choose_spec,
            (hφ_surj _).choose_spec, sub_self]
        have h2' := hker_ev _ h1'
        rwa [map_sub, map_mul, sub_eq_zero] at h2'
      map_zero' := by
        have h1' : φ_R (hφ_surj 0).choose = 0 := (hφ_surj 0).choose_spec
        exact hker_ev _ h1'
      map_add' := fun x y => by
        have h1' : φ_R ((hφ_surj (x + y)).choose - ((hφ_surj x).choose + (hφ_surj y).choose)) = 0 := by
          rw [map_sub, map_add, (hφ_surj _).choose_spec, (hφ_surj _).choose_spec,
            (hφ_surj _).choose_spec, sub_self]
        have h2' := hker_ev _ h1'
        rwa [map_sub, map_add, sub_eq_zero] at h2'
      commutes' := fun c => by
        have h1' : φ_R ((hφ_surj (algebraMap K R_K c)).choose - MvPolynomial.C c) = 0 := by
          rw [map_sub, (hφ_surj _).choose_spec]
          have hC : φ_R (MvPolynomial.C c) = algebraMap K R_K c := Subtype.ext (MvPolynomial.aeval_C _ _)
          rw [hC, sub_self]
        have h2' := hker_ev _ h1'
        simpa only [map_sub, MvPolynomial.aeval_C, sub_eq_zero] using h2' }
  have hev_φ (f : PlaneRing K) : ev (φ_R f) = MvPolynomial.aeval uK f := by
    have h1' : φ_R ((hφ_surj (φ_R f)).choose - f) = 0 := by
      rw [map_sub, (hφ_surj _).choose_spec, sub_self]
    have h2' := hker_ev _ h1'
    change MvPolynomial.aeval uK (hφ_surj (φ_R f)).choose = MvPolynomial.aeval uK f
    exact sub_eq_zero.mp (by simpa only [map_sub] using h2')
  have hev_surj : Function.Surjective ev := fun c => ⟨algebraMap K R_K c, ev.commutes c⟩
  let m : Ideal R_K := RingHom.ker ev.toRingHom
  have hm_max : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev.toRingHom hev_surj
  have hm_prime : m.IsPrime := hm_max.isPrime
  let s_R : R_K := φ_R (liftQ s)
  let t_R : R_K := φ_R (liftQ t)
  have hs_ev : ev s_R ≠ 0 := by
    rw [hev_φ, hliftQ_ev]
    exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hs
  have ht_ev : ev t_R = 0 := by
    rw [hev_φ, hliftQ_ev, ht, map_zero]
  have hs_mem : s_R ∈ m.primeCompl := hs_ev
  have ht_mem : t_R ∈ m := ht_ev
  have hlin_div (k : Fin 2) : ∃ u_R : R_K,
      s_R * (φ_R (MvPolynomial.X k - MvPolynomial.C (uK k))) = t_R * u_R := by
    have h0 : MvPolynomial.eval ![u₀.1, u₀.2] (MvPolynomial.X k - MvPolynomial.C (![u₀.1, u₀.2] k)) = 0 := by
      simp
    obtain ⟨u, w, hw⟩ := hloc _ h0
    refine ⟨φ_R (liftQ u), ?_⟩
    have hmap := congrArg (fun g => φ_R (liftQ g)) hw
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hliftQ_q] at hmap
    have hp0 : φ_R pK = 0 := Subtype.ext hpK_zero
    rw [hp0, zero_mul, sub_eq_zero] at hmap
    have hXeq : liftQ (MvPolynomial.X k - MvPolynomial.C (![u₀.1, u₀.2] k)) =
        MvPolynomial.X k - MvPolynomial.C (uK k) := by
      simp only [liftQ, map_sub, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X,
        MvPolynomial.map_C]
      fin_cases k <;> rfl
    rw [← hXeq]
    exact hmap
  have ht_ne : t_R ≠ 0 := by
    intro ht0
    obtain ⟨u_R, hu⟩ := hlin_div i
    rw [ht0, zero_mul] at hu
    rcases mul_eq_zero.mp hu with hs0 | hlin0
    · exact hs_ev (by rw [hs0, map_zero])
    · have hlin_val : MvPolynomial.aeval data.v (MvPolynomial.X i - MvPolynomial.C (uK i)) = 0 :=
        congrArg Subtype.val hlin0
      have hvi : data.v i = algebraMap K data.M (uK i) := by
        simpa only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] using hlin_val
      have hgen : K⟮data.v j₀⟯ = ⊤ := by
        apply top_unique
        rw [← data.full_v]
        apply IntermediateField.adjoin_le_iff.mpr
        rintro _ ⟨k, rfl⟩
        rcases hcov k with hk | hk
        · rw [hk, hvi]; exact IntermediateField.algebraMap_mem _ _
        · rw [hk]; exact mem_adjoin_simple_self K (data.v j₀)
      have htrj : Transcendental K (data.v j₀) := by
        obtain ⟨k, hk⟩ := data.exists_trans
        rcases hcov k with hkeq | hkeq
        · exfalso; exact hk (hkeq ▸ hvi ▸ isAlgebraic_algebraMap _)
        · exact hkeq ▸ hk
      let e : RatFunc K ≃ₐ[K] data.M :=
        (RatFunc.algEquivOfTranscendental (data.v j₀) htrj).trans
          ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
      apply h1.2.2
      refine ⟨e.symm (data.v 0), e.symm (data.v 1), ?_, ?_⟩
      · apply e.injective
        rw [map_zero, ← aeval_map_int_eq]
        have hvec : (fun k : Fin 2 => e (![e.symm (data.v 0), e.symm (data.v 1)] k)) = data.v := by
          funext k; fin_cases k <;> simp
        have hcomp : MvPolynomial.aeval (R := K)
            (fun k : Fin 2 => e (![e.symm (data.v 0), e.symm (data.v 1)] k)) =
            e.toAlgHom.comp (MvPolynomial.aeval ![e.symm (data.v 0), e.symm (data.v 1)]) := by
          ext k; simp
        change e.toAlgHom (MvPolynomial.aeval ![e.symm (data.v 0), e.symm (data.v 1)] pK) = 0
        rw [← AlgHom.comp_apply, ← hcomp, hvec]
        exact hpK_zero
      · rintro ⟨h0', h1''⟩
        have htr : Transcendental K (e.symm (data.v j₀)) := fun ha =>
          htrj ((isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).mp ha)
        fin_cases j₀
        · exact htr h0'
        · exact htr h1''
  let R_loc := Localization.AtPrime m
  have hloc_noeth : IsNoetherianRing R_loc := IsLocalization.isNoetherianRing m.primeCompl R_loc hR_noeth
  have hloc_dom : IsDomain R_loc :=
    IsLocalization.isDomain_of_le_nonZeroDivisors R_loc m.primeCompl_le_nonZeroDivisors
  have hunit_compl : ∀ y : m.primeCompl, IsUnit (R_K.val y.1) := by
    rintro ⟨b, hb⟩
    apply isUnit_iff_ne_zero.mpr
    intro hb0
    exact hb (by change ev b = 0; rw [show b = 0 from Subtype.ext hb0, map_zero])
  let emb : R_loc →ₐ[K] data.M := IsLocalization.liftAlgHom (M := m.primeCompl) (f := R_K.val) hunit_compl
  have hmk_val (a : R_K) (b : m.primeCompl) :
      emb (IsLocalization.mk' R_loc a b) = (a : data.M) / (b.1 : data.M) := by
    have hb_ne : (b.1 : data.M) ≠ 0 := by
      intro hb0; exact b.2 (by change ev b.1 = 0; rw [show b.1 = 0 from Subtype.ext hb0, map_zero])
    have hspec := congrArg emb (IsLocalization.mk'_spec' R_loc a b)
    rw [map_mul, show emb (algebraMap R_K R_loc b.1) = (b.1 : data.M) from IsLocalization.lift_eq _ b.1,
      show emb (algebraMap R_K R_loc a) = (a : data.M) from IsLocalization.lift_eq _ a] at hspec
    rw [eq_div_iff hb_ne, mul_comm]
    exact hspec
  have hemb_inj : Function.Injective emb := by
    apply (injective_iff_map_eq_zero emb).mpr
    intro z hz
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
    change emb (IsLocalization.mk' R_loc a b) = 0 at hz
    rw [hmk_val, div_eq_zero_iff] at hz
    have hb_ne : (b.1 : data.M) ≠ 0 := by
      intro hb0; exact b.2 (by change ev b.1 = 0; rw [show b.1 = 0 from Subtype.ext hb0, map_zero])
    have ha0 : a = 0 := Subtype.ext (hz.resolve_right hb_ne)
    change IsLocalization.mk' R_loc a b = 0
    rw [ha0, IsLocalization.mk'_zero]
  let t_loc : R_loc := algebraMap R_K R_loc t_R
  have ht_loc_ne : t_loc ≠ 0 := by
    intro h0
    have h1' : emb t_loc = 0 := by rw [h0, map_zero]
    have h2' : emb t_loc = (t_R : data.M) := IsLocalization.lift_eq _ t_R
    exact ht_ne (Subtype.ext (h2'.symm.trans h1'))
  have hmax_eq : IsLocalRing.maximalIdeal R_loc = Ideal.span {t_loc} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨x, b⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
      change IsLocalization.mk' R_loc x b ∈ Ideal.span {t_loc}
      have hxm : x ∈ m := by
        by_contra hxn
        have hunit : IsUnit (IsLocalization.mk' R_loc x b) := by
          let xm : m.primeCompl := ⟨x, hxn⟩
          refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' R_loc b.1 xm, ?_⟩
          apply hemb_inj
          rw [map_mul, map_one, hmk_val, hmk_val]
          have hx_ne : (x : data.M) ≠ 0 := fun h0 =>
            hxn (by change ev x = 0; rw [show x = 0 from Subtype.ext h0, map_zero])
          have hb_ne : (b.1 : data.M) ≠ 0 := fun h0 =>
            b.2 (by change ev b.1 = 0; rw [show b.1 = 0 from Subtype.ext h0, map_zero])
          dsimp only [xm]
          field_simp [hx_ne, hb_ne]
        exact (IsLocalRing.mem_maximalIdeal _).mp hz hunit
      obtain ⟨f, hf⟩ := hφ_surj x
      have hfev : MvPolynomial.eval uK f = 0 := by
        rw [← MvPolynomial.aeval_eq_eval, ← hev_φ, hf]
        exact hxm
      obtain ⟨a₀, a₁, hlin⟩ := mvpoly_sub_eval_mem_linear uK f
      rw [hfev, map_zero, sub_zero] at hlin
      obtain ⟨u₀_R, hu₀_R⟩ := hlin_div 0
      obtain ⟨u₁_R, hu₁_R⟩ := hlin_div 1
      have hsx : s_R * x = t_R * (φ_R a₀ * u₀_R + φ_R a₁ * u₁_R) := by
        rw [← hf, hlin, map_add, map_mul, map_mul, mul_add]
        have h0' : s_R * (φ_R a₀ * φ_R (MvPolynomial.X 0 - MvPolynomial.C (uK 0))) =
            t_R * (φ_R a₀ * u₀_R) := by
          calc s_R * (φ_R a₀ * φ_R (MvPolynomial.X 0 - MvPolynomial.C (uK 0)))
              = φ_R a₀ * (s_R * φ_R (MvPolynomial.X 0 - MvPolynomial.C (uK 0))) := by ring
            _ = φ_R a₀ * (t_R * u₀_R) := by rw [hu₀_R]
            _ = t_R * (φ_R a₀ * u₀_R) := by ring
        have h1' : s_R * (φ_R a₁ * φ_R (MvPolynomial.X 1 - MvPolynomial.C (uK 1))) =
            t_R * (φ_R a₁ * u₁_R) := by
          calc s_R * (φ_R a₁ * φ_R (MvPolynomial.X 1 - MvPolynomial.C (uK 1)))
              = φ_R a₁ * (s_R * φ_R (MvPolynomial.X 1 - MvPolynomial.C (uK 1))) := by ring
            _ = φ_R a₁ * (t_R * u₁_R) := by rw [hu₁_R]
            _ = t_R * (φ_R a₁ * u₁_R) := by ring
        rw [h0', h1', mul_add]
      rw [Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' R_loc (φ_R a₀ * u₀_R + φ_R a₁ * u₁_R)
          ⟨s_R * b.1, m.primeCompl.mul_mem hs_mem b.2⟩, ?_⟩
      apply hemb_inj
      rw [map_mul, hmk_val, hmk_val, show emb t_loc = (t_R : data.M) from IsLocalization.lift_eq _ t_R]
      have hs_ne : (s_R : data.M) ≠ 0 := by
        intro h0; exact hs_ev (by rw [show s_R = 0 from Subtype.ext h0, map_zero])
      have hb_ne : (b.1 : data.M) ≠ 0 := by
        intro h0; exact b.2 (by change ev b.1 = 0; rw [show b.1 = 0 from Subtype.ext h0, map_zero])
      have hsx' : (s_R : data.M) * (x : data.M) =
          (t_R : data.M) * ((φ_R a₀ * u₀_R + φ_R a₁ * u₁_R : R_K) : data.M) :=
        congrArg Subtype.val hsx
      change (x : data.M) / (b.1 : data.M) =
        (t_R : data.M) * (((φ_R a₀ * u₀_R + φ_R a₁ * u₁_R : R_K) : data.M) /
          ((s_R : data.M) * (b.1 : data.M)))
      field_simp [hs_ne, hb_ne]
      linear_combination hsx'
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      obtain ⟨⟨a, b⟩, hwb⟩ := IsLocalization.mk'_surjective m.primeCompl w
      have h1' := congrArg emb hw
      rw [map_mul, map_one, ← hwb, hmk_val,
        show emb t_loc = (t_R : data.M) from IsLocalization.lift_eq _ t_R] at h1'
      have hb_ne : (b.1 : data.M) ≠ 0 := by
        intro h0; exact b.2 (by change ev b.1 = 0; rw [show b.1 = 0 from Subtype.ext h0, map_zero])
      have hmul : (t_R : data.M) * (a : data.M) = (b.1 : data.M) := by
        field_simp [hb_ne] at h1'
        exact h1'
      have hmulR : t_R * a = b.1 := Subtype.ext hmul
      exact b.2 (by change ev b.1 = 0; rw [← hmulR, map_mul, ht_ev, zero_mul])
  have hiInf : ⨅ n : ℕ, (Ideal.span ({t_loc} : Set R_loc)) ^ n = ⊥ := by
    rw [← hmax_eq]
    exact Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R_loc)
      (Ideal.IsMaximal.ne_top inferInstance)
  have hfactor : ∀ a : R_loc, a ≠ 0 → ∃ (n : ℕ) (u : R_loc), IsUnit u ∧ a = t_loc ^ n * u := by
    intro a ha
    have hex : ∃ n : ℕ, a ∉ (Ideal.span ({t_loc} : Set R_loc)) ^ (n + 1) := by
      by_contra hall
      push Not at hall
      have hmem : a ∈ ⨅ n : ℕ, (Ideal.span ({t_loc} : Set R_loc)) ^ n := by
        rw [Ideal.mem_iInf]
        intro n
        cases n with
        | zero => simp
        | succ k => exact hall k
      rw [hiInf] at hmem
      exact ha (Ideal.mem_bot.mp hmem)
    have hnot : a ∉ (Ideal.span ({t_loc} : Set R_loc)) ^ (Nat.find hex + 1) := Nat.find_spec hex
    have hmem : a ∈ (Ideal.span ({t_loc} : Set R_loc)) ^ (Nat.find hex) := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with hn0 | hnpos
      · rw [hn0]; simp
      · by_contra hkn
        have hlt := Nat.find_min hex (Nat.sub_lt hnpos Nat.one_pos)
        rw [Nat.sub_add_cancel hnpos] at hlt
        exact hlt hkn
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨u, hau⟩ := hmem
    refine ⟨Nat.find hex, u, ?_, hau⟩
    rw [← IsLocalRing.notMem_maximalIdeal, hmax_eq, Ideal.mem_span_singleton]
    rintro ⟨v, rfl⟩
    apply hnot
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨v, hau.trans (by ring)⟩
  have hfrac : ∀ z : data.M, ∃ a b : R_K, b ≠ 0 ∧ z = (a : data.M) / (b : data.M) := by
    intro z
    have hz : z ∈ IntermediateField.adjoin K (Set.range data.v) := by rw [data.full_v]; trivial
    obtain ⟨r, s', heq⟩ := (IntermediateField.mem_adjoin_range_iff K data.v z).mp hz
    by_cases hs0 : MvPolynomial.aeval data.v s' = 0
    · rw [hs0, div_zero] at heq
      exact ⟨0, 1, one_ne_zero, by simp [heq]⟩
    · exact ⟨φ_R r, φ_R s', fun h => hs0 (congrArg Subtype.val h), heq⟩
  have hmem_or_inv : ∀ z : data.M, z ∈ emb.toRingHom.range ∨ z⁻¹ ∈ emb.toRingHom.range := by
    intro z
    obtain ⟨a, b, hb0, rfl⟩ := hfrac z
    by_cases ha0 : a = 0
    · left
      rw [show (a : data.M) = 0 from congrArg Subtype.val ha0, zero_div]
      exact ⟨0, map_zero _⟩
    have ha_loc : algebraMap R_K R_loc a ≠ 0 := fun h =>
      ha0 (Subtype.ext (by
        have h1' : emb (algebraMap R_K R_loc a) = 0 := by rw [h, map_zero]
        have h2' : emb (algebraMap R_K R_loc a) = (a : data.M) := IsLocalization.lift_eq _ a
        exact h2'.symm.trans h1'))
    have hb_loc : algebraMap R_K R_loc b ≠ 0 := fun h =>
      hb0 (Subtype.ext (by
        have h1' : emb (algebraMap R_K R_loc b) = 0 := by rw [h, map_zero]
        have h2' : emb (algebraMap R_K R_loc b) = (b : data.M) := IsLocalization.lift_eq _ b
        exact h2'.symm.trans h1'))
    obtain ⟨n₁, u₁, hu₁, heq₁⟩ := hfactor _ ha_loc
    obtain ⟨n₂, u₂, hu₂, heq₂⟩ := hfactor _ hb_loc
    have hA : (a : data.M) = emb t_loc ^ n₁ * emb u₁ := by
      have h1' : emb (algebraMap R_K R_loc a) = (a : data.M) := IsLocalization.lift_eq _ a
      rw [← h1', heq₁, map_mul, map_pow]
    have hB : (b : data.M) = emb t_loc ^ n₂ * emb u₂ := by
      have h1' : emb (algebraMap R_K R_loc b) = (b : data.M) := IsLocalization.lift_eq _ b
      rw [← h1', heq₂, map_mul, map_pow]
    have htM : emb t_loc ≠ 0 := fun h => ht_loc_ne (hemb_inj (h.trans (map_zero _).symm))
    have hu₁M : emb u₁ ≠ 0 := fun h => hu₁.ne_zero (hemb_inj (h.trans (map_zero _).symm))
    have hu₂M : emb u₂ ≠ 0 := fun h => hu₂.ne_zero (hemb_inj (h.trans (map_zero _).symm))
    rcases le_total n₂ n₁ with hle | hle
    · left
      let u₂inv : R_loc := ((hu₂.unit⁻¹ : R_locˣ) : R_loc)
      refine ⟨t_loc ^ (n₁ - n₂) * u₁ * u₂inv, ?_⟩
      change emb (t_loc ^ (n₁ - n₂) * u₁ * u₂inv) = (a : data.M) / (b : data.M)
      rw [hA, hB, map_mul, map_mul, map_pow]
      have hinv : emb u₂inv = (emb u₂)⁻¹ := by
        apply mul_left_cancel₀ hu₂M
        rw [← map_mul, show u₂ * u₂inv = 1 from hu₂.unit.mul_inv, map_one,
          mul_inv_cancel₀ hu₂M]
      rw [hinv, show emb t_loc ^ n₁ = emb t_loc ^ (n₁ - n₂) * emb t_loc ^ n₂ by
        rw [← pow_add, Nat.sub_add_cancel hle]]
      field_simp [htM, hu₂M]
    · right
      let u₁inv : R_loc := ((hu₁.unit⁻¹ : R_locˣ) : R_loc)
      refine ⟨t_loc ^ (n₂ - n₁) * u₂ * u₁inv, ?_⟩
      change emb (t_loc ^ (n₂ - n₁) * u₂ * u₁inv) = ((a : data.M) / (b : data.M))⁻¹
      rw [inv_div, hA, hB, map_mul, map_mul, map_pow]
      have hinv : emb u₁inv = (emb u₁)⁻¹ := by
        apply mul_left_cancel₀ hu₁M
        rw [← map_mul, show u₁ * u₁inv = 1 from hu₁.unit.mul_inv, map_one,
          mul_inv_cancel₀ hu₁M]
      rw [hinv, show emb t_loc ^ n₂ = emb t_loc ^ (n₂ - n₁) * emb t_loc ^ n₁ by
        rw [← pow_add, Nat.sub_add_cancel hle]]
      field_simp [htM, hu₁M]
  let V₀ : ValuationSubring data.M :=
    { emb.toRingHom.range with
      mem_or_inv_mem' := hmem_or_inv }
  have hV₀_iff (z : data.M) : z ∈ V₀ ↔ ∃ a b : R_K, ev b ≠ 0 ∧ z = (a : data.M) / (b : data.M) := by
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl w
      exact ⟨a, b.1, b.2, hmk_val a b⟩
    · rintro ⟨a, b, hb, rfl⟩
      have hb' : b ∈ m.primeCompl := hb
      exact ⟨IsLocalization.mk' R_loc a ⟨b, hb'⟩, hmk_val a ⟨b, hb'⟩⟩
  refine ⟨V₀, ?_, ?_, ?_⟩
  · intro c
    exact ⟨algebraMap K R_loc c, emb.commutes c⟩
  · intro htop
    have hinv_mem : (t_R : data.M)⁻¹ ∈ V₀ := by rw [htop]; trivial
    obtain ⟨a, b, hb, heq⟩ := (hV₀_iff _).mp hinv_mem
    have htM : (t_R : data.M) ≠ 0 := fun h => ht_ne (Subtype.ext h)
    have hbM : (b : data.M) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h, map_zero])
    have hmul : (b : data.M) = (t_R : data.M) * (a : data.M) := by
      field_simp [htM, hbM] at heq
      exact heq
    have hmulR : b = t_R * a := Subtype.ext hmul
    exact hb (by rw [hmulR, map_mul, ht_ev, zero_mul])
  · have hgal_mem (σ : GalGroup data.v) (z : data.M) (hz : z ∈ V₀) : σ z ∈ V₀ := by
      obtain ⟨a, b, hb, rfl⟩ := (hV₀_iff z).mp hz
      obtain ⟨fa, hfa⟩ := hφ_surj a
      obtain ⟨fb, hfb⟩ := hφ_surj b
      let mapσ : PlaneRing K →+* PlaneRing K := MvPolynomial.map (galK σ).toRingEquiv.toRingHom
      have hσ_aeval (f : PlaneRing K) :
          σ (MvPolynomial.aeval data.v f) = MvPolynomial.aeval data.v (mapσ f) := by
        induction f using MvPolynomial.induction_on with
        | C c =>
          simp only [mapσ, MvPolynomial.aeval_C, MvPolynomial.map_C, galK_spec]
          rfl
        | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X f k h =>
          simp only [mapσ, map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, h]
          rw [(fixed_iff_general data.full_v (data.v k)).mp
            (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩) σ]
      have hσ_ev (f : PlaneRing K) :
          MvPolynomial.aeval uK (mapσ f) = galK σ (MvPolynomial.aeval uK f) := by
        induction f using MvPolynomial.induction_on with
        | C c =>
          simp only [mapσ, MvPolynomial.aeval_C, MvPolynomial.map_C]
          rfl
        | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X f k h =>
          simp only [mapσ, map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, h]
          congr 1
          fin_cases k <;> simp [uK]
      rw [hV₀_iff]
      refine ⟨φ_R (mapσ fa), φ_R (mapσ fb), ?_, ?_⟩
      · rw [hev_φ, hσ_ev, ← hev_φ, hfb]
        exact (map_ne_zero (galK σ)).mpr hb
      · rw [map_div₀]
        have ha' : (a : data.M) = MvPolynomial.aeval data.v fa := (congrArg Subtype.val hfa).symm
        have hb' : (b : data.M) = MvPolynomial.aeval data.v fb := (congrArg Subtype.val hfb).symm
        rw [ha', hb', hσ_aeval, hσ_aeval]
        rfl
    intro σ z
    exact ⟨hgal_mem σ z, fun h => by
      have h' := hgal_mem σ.symm (σ z) h
      rwa [σ.symm_apply_apply] at h'⟩

set_option maxHeartbeats 400000 in
theorem exists_birational_elliptic_of_smooth {l : Code} (h1 : one l) (data : JacobianData l)
    {u₀ : ℚ × ℚ} (hu₀ : u₀ ∈ Z l) (hnbad : ¬ bad l u₀) :
    let _ : Field data.M := data.instField
    let _ : Algebra K data.M := data.instAlgK
    let _ : Algebra ℚ data.M := data.instAlgQ
    have : (shortCurve data.A data.B).IsElliptic := data.isElliptic
    Nonempty ((shortCurve data.A data.B).toAffine.FunctionField ≃ₐ[ℚ] coords data.v) := by
  classical
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have hE_ell : (shortCurve data.A data.B).IsElliptic := data.isElliptic
  let AK := algebraMap ℚ K data.A
  let BK := algebraMap ℚ K data.B
  have hEK_ell : (shortCurve AK BK).IsElliptic := isElliptic_map_shortCurve (algebraMap ℚ K)
  let EK := (shortCurve AK BK).toAffine
  let MK := EK.FunctionField
  obtain ⟨V₀, hV₀_K, hV₀_nt, hV₀_gal⟩ := smooth_point_valuation h1 data hu₀ hnbad
  let W₀ : ValuationSubring MK := V₀.comap data.iso.symm.toRingEquiv.toRingHom
  have hW₀_K : ∀ c : K, algebraMap K MK c ∈ W₀ := fun c => by
    change data.iso.symm (algebraMap K MK c) ∈ V₀
    rw [AlgEquiv.commutes]
    exact hV₀_K c
  have hW₀_ex : ∃ z : MK, z ∉ W₀ := by
    by_contra hall
    push Not at hall
    apply hV₀_nt
    apply top_unique
    intro z _
    have h1' : data.iso z ∈ W₀ := hall (data.iso z)
    change data.iso.symm (data.iso z) ∈ V₀ at h1'
    rwa [data.iso.symm_apply_apply] at h1'
  obtain ⟨P₀, hP₀_inf, hP₀_uniq⟩ := val_center_point W₀ hW₀_K hW₀_ex
  let τ₀ : MK ≃ₐ[K] MK := translateAut AK BK (-P₀)
  let X' : data.M := data.iso.symm (τ₀ (U EK))
  let Y' : data.M := data.iso.symm (τ₀ (V EK))
  have hX'_fix : ∀ σ : GalGroup data.v, σ X' = X' ∧ σ Y' = Y' := by
    intro σ
    let σK : MK ≃+* MK := data.iso.symm.toRingEquiv.trans (σ.toRingEquiv.trans data.iso.toRingEquiv)
    let gK : K ≃ₐ[ℚ] K := galK σ
    have hσK_const (c : K) : σK (algebraMap K MK c) = algebraMap K MK (gK c) := by
      change data.iso (σ (data.iso.symm (algebraMap K MK c))) = algebraMap K MK (galK σ c)
      rw [AlgEquiv.commutes, galK_spec, AlgEquiv.commutes]
    have hfixA : σK.toRingHom (algebraMap K MK AK) = algebraMap K MK AK := by
      change σK (algebraMap K MK (algebraMap ℚ K data.A)) = algebraMap K MK (algebraMap ℚ K data.A)
      rw [hσK_const, AlgEquiv.commutes]
    have hfixB : σK.toRingHom (algebraMap K MK BK) = algebraMap K MK BK := by
      change σK (algebraMap K MK (algebraMap ℚ K data.B)) = algebraMap K MK (algebraMap ℚ K data.B)
      rw [hσK_const, AlgEquiv.commutes]
    let t₁ : EK.Point := data.cocycle σ + pointMapAlg gK.toAlgHom data.A data.B (-P₀)
    have hσK_τ₀ : σK (τ₀ (U EK)) = translateAut AK BK t₁ (U EK) ∧
        σK (τ₀ (V EK)) = translateAut AK BK t₁ (V EK) := by
      have : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
      have : (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
        isElliptic_map_shortCurve (algebraMap K MK)
      have h1' : pointMapFix σK.toRingHom hfixA hfixB
          (pointMapAlg τ₀.toAlgHom AK BK (genPoint AK BK)) =
          pointMapAlg (translateAut AK BK t₁).toAlgHom AK BK (genPoint AK BK) := by
        have hg_gen : pointMapFix σK.toRingHom hfixA hfixB (genPoint AK BK) =
            genPoint AK BK + constPoint AK BK (data.cocycle σ) := by
          rw [← translateAut_gen AK BK (data.cocycle σ)]
          unfold genPoint
          rw [pointMapFix_some, pointMapAlg_some]
          exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨data.gal_U σ, data.gal_V σ⟩
        have hg_const : pointMapFix σK.toRingHom hfixA hfixB (constPoint AK BK (-P₀)) =
            constPoint AK BK (pointMapAlg gK.toAlgHom data.A data.B (-P₀)) := by
          cases hP : -P₀ with
          | zero => rfl
          | some x y h =>
            dsimp only [constPoint]
            rw [pointMap_some, pointMapFix_some, pointMapAlg_some, pointMap_some]
            exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hσK_const x, hσK_const y⟩
        rw [translateAut_gen, map_add, hg_gen, hg_const, translateAut_gen, add_assoc, ← map_add]
      unfold genPoint at h1'
      rw [pointMapAlg_some, pointMapFix_some, pointMapAlg_some,
        WeierstrassCurve.Affine.Point.some.injEq] at h1'
      exact h1'
    have hW₀_gal (z : MK) : z ∈ W₀ ↔ σK z ∈ W₀ := by
      change data.iso.symm z ∈ V₀ ↔ data.iso.symm (data.iso (σ (data.iso.symm z))) ∈ V₀
      rw [data.iso.symm_apply_apply]
      exact hV₀_gal σ (data.iso.symm z)
    have ht₁_inf : (cubicModel EK).overInfinity
        (W₀.comap (translateAut AK BK (-(-t₁))).toRingEquiv.toRingHom) := by
      rw [neg_neg]
      refine ⟨fun c => ?_, ?_⟩
      · change translateAut AK BK t₁ (algebraMap K MK c) ∈ W₀
        rw [AlgEquiv.commutes]
        exact hW₀_K c
      · change translateAut AK BK t₁ (U EK) ∉ W₀
        rw [← hσK_τ₀.1, ← hW₀_gal]
        exact hP₀_inf.2
    have ht₁_eq : -t₁ = P₀ := hP₀_uniq (-t₁) ht₁_inf
    have ht₁_eq' : t₁ = -P₀ := neg_eq_iff_eq_neg.mp ht₁_eq
    rw [ht₁_eq'] at hσK_τ₀
    constructor
    · apply data.iso.injective
      simpa only [X', σK, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
        data.iso.apply_symm_apply] using hσK_τ₀.1
    · apply data.iso.injective
      simpa only [Y', σK, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
        data.iso.apply_symm_apply] using hσK_τ₀.2
  have hX'_mem : X' ∈ coords data.v :=
    (fixed_iff_general data.full_v X').mpr (fun σ => (hX'_fix σ).1)
  have hY'_mem : Y' ∈ coords data.v :=
    (fixed_iff_general data.full_v Y').mpr (fun σ => (hX'_fix σ).2)
  let J : IntermediateField ℚ data.M := IntermediateField.adjoin ℚ ({X', Y'} : Set data.M)
  have hJ_le : J ≤ coords data.v := IntermediateField.adjoin_le_iff.mpr (by
    rintro z (rfl | rfl)
    · exact hX'_mem
    · exact hY'_mem)
  have hJ_top : IntermediateField.adjoin J (Set.range (algebraMap K data.M)) = ⊤ := by
    apply top_unique
    intro z _
    have hzK : z ∈ IntermediateField.adjoin K ({X', Y'} : Set data.M) := by
      let w := τ₀.symm (data.iso z)
      obtain ⟨p, q0, d, _, hw⟩ := represent EK w
      have hmem_p (r : K[X]) : data.iso.symm (τ₀ (aeval (U EK) r)) ∈
          IntermediateField.adjoin K ({X', Y'} : Set data.M) := by
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp only [map_add]; exact add_mem h₁ h₂
        | monomial n c =>
          simp only [aeval_monomial, map_mul, map_pow]
          rw [τ₀.commutes c, data.iso.symm.commutes c]
          exact mul_mem (IntermediateField.algebraMap_mem _ c)
            (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) n)
      have hzw : z = (data.iso.symm (τ₀ (aeval (U EK) p)) +
          data.iso.symm (τ₀ (aeval (U EK) q0)) * Y') /
          data.iso.symm (τ₀ (aeval (U EK) d)) := by
        have h1' : τ₀ w = data.iso z := τ₀.apply_symm_apply (data.iso z)
        have h2' := congrArg (fun a => data.iso.symm (τ₀ a)) hw
        rw [h1', data.iso.symm_apply_apply] at h2'
        simpa only [map_div₀, map_add, map_mul] using h2'
      rw [hzw]
      exact div_mem (add_mem (hmem_p p) (mul_mem (hmem_p q0)
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)))) (hmem_p d)
    refine ((IntermediateField.adjoin_subset_adjoin_iff K).mpr ?_ :
      (IntermediateField.adjoin K ({X', Y'} : Set data.M) : Set data.M) ⊆
        IntermediateField.adjoin J (Set.range (algebraMap K data.M))) hzK
    refine ⟨IntermediateField.subset_adjoin _ _, ?_⟩
    rintro a (rfl | rfl)
    · exact IntermediateField.algebraMap_mem _
        (⟨X', IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩ : J)
    · exact IntermediateField.algebraMap_mem _
        (⟨Y', IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)⟩ : J)
  have hcoords_eq : coords data.v = J :=
    recover_general data.full_v data.constants J hJ_le hJ_top
  let EQ := (shortCurve data.A data.B).toAffine
  let XQ : coords data.v := ⟨X', hX'_mem⟩
  let YQ : coords data.v := ⟨Y', hY'_mem⟩
  have hXY_eqn : YQ ^ 2 = XQ ^ 3 + algebraMap ℚ (coords data.v) data.A * XQ +
      algebraMap ℚ (coords data.v) data.B := by
    apply Subtype.ext
    have hcoe (r : ℚ) : ((algebraMap ℚ (coords data.v) r : coords data.v) : data.M) =
        algebraMap K data.M (algebraMap ℚ K r) := by
      have h1' : ((algebraMap ℚ (coords data.v) r : coords data.v) : data.M) = algebraMap ℚ data.M r :=
        (IsScalarTower.algebraMap_apply ℚ (coords data.v) data.M r).symm
      rw [h1']
      exact RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ data.M)
        ((algebraMap K data.M).comp (algebraMap ℚ K))) r
    change Y' ^ 2 = X' ^ 3 + ((algebraMap ℚ (coords data.v) data.A : coords data.v) : data.M) * X' +
      ((algebraMap ℚ (coords data.v) data.B : coords data.v) : data.M)
    rw [hcoe data.A, hcoe data.B]
    apply data.iso.injective
    have hsq := congrArg τ₀ (shortCurve_V_sq AK BK)
    have hτc (c : K) : τ₀ (algebraMap K MK c) = algebraMap K MK c := AlgEquiv.commutes τ₀ c
    simp only [map_pow, map_add, map_mul] at hsq
    rw [hτc AK, hτc BK] at hsq
    simpa only [X', Y', map_pow, map_add, map_mul, AlgEquiv.commutes, data.iso.apply_symm_apply] using hsq
  have hXQ_tr : Transcendental ℚ XQ := by
    rintro ⟨p, hp0, hpe⟩
    have haM : IsAlgebraic ℚ X' := by
      refine ⟨p, hp0, ?_⟩
      have hval (r : ℚ[X]) : ((aeval XQ r : coords data.v) : data.M) = aeval X' r := by
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp only [map_add, IntermediateField.coe_add, h₁, h₂]
        | monomial n c =>
          simp only [aeval_monomial, IntermediateField.coe_mul, IntermediateField.coe_pow]
          congr 1
          exact (IsScalarTower.algebraMap_apply ℚ (coords data.v) data.M c).symm
      rw [← hval, hpe, IntermediateField.coe_zero]
    have haK : IsAlgebraic K X' := haM.tower_top K
    have haU : IsAlgebraic K (U EK) := by
      have h1' : IsAlgebraic K (data.iso X') :=
        (isAlgebraic_algHom_iff data.iso.toAlgHom data.iso.injective).mpr haK
      rw [show data.iso X' = τ₀ (U EK) from data.iso.apply_symm_apply _] at h1'
      exact (isAlgebraic_algHom_iff τ₀.toAlgHom τ₀.injective).mp h1'
    exact trU EK haU
  have he2 : EQ.polynomial.eval₂ (aeval (R := ℚ) XQ).toRingHom YQ = 0 :=
    shortCurve_eval₂_eq_zero data.A data.B hXY_eqn
  let f0 : EQ.CoordinateRing →ₐ[ℚ] coords data.v :=
    AdjoinRoot.liftAlgHom EQ.polynomial (aeval XQ) YQ he2
  have hfi : Function.Injective f0 := by
    apply (injective_iff_map_eq_zero f0).mpr
    intro b hb
    by_contra hbn
    obtain ⟨d, hdn, r, hr⟩ := clear_denom EQ b hbn
    exact hXQ_tr ⟨d, hdn, by
      rw [← AdjoinRoot.liftAlgHom_of EQ.polynomial (aeval XQ) YQ he2 d]
      change f0 (algebraMap ℚ[X] EQ.CoordinateRing d) = 0
      rw [hr, map_mul, hb, zero_mul]⟩
  let f : EQ.FunctionField →ₐ[ℚ] coords data.v := IsFractionRing.liftAlgHom hfi
  have hfa (a : EQ.CoordinateRing) : f (algebraMap EQ.CoordinateRing EQ.FunctionField a) = f0 a :=
    IsFractionRing.lift_algebraMap (g := f0.toRingHom) hfi a
  have hfU : f (U EQ) = XQ := (hfa _).trans ((AdjoinRoot.liftAlgHom_of _ _ _ _ X).trans (aeval_X _))
  have hfV : f (V EQ) = YQ := (hfa _).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)
  have hsurj : Function.Surjective f := by
    intro z
    have hzJ : (z : data.M) ∈ J := hcoords_eq ▸ z.property
    have hmem : ∀ w ∈ J, ∃ q0 : EQ.FunctionField, (f q0 : data.M) = w := by
      intro w hw
      induction hw using IntermediateField.adjoin_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · exact ⟨U EQ, congrArg Subtype.val hfU⟩
        · exact ⟨V EQ, congrArg Subtype.val hfV⟩
      | algebraMap r =>
        refine ⟨algebraMap ℚ EQ.FunctionField r, ?_⟩
        rw [AlgHom.commutes]
        exact (IsScalarTower.algebraMap_apply ℚ (coords data.v) data.M r).symm
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨q₁, hq₁⟩ := h₁
        obtain ⟨q₂, hq₂⟩ := h₂
        exact ⟨q₁ + q₂, by rw [map_add]; exact congrArg₂ (· + ·) hq₁ hq₂⟩
      | mul y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨q₁, hq₁⟩ := h₁
        obtain ⟨q₂, hq₂⟩ := h₂
        exact ⟨q₁ * q₂, by rw [map_mul]; exact congrArg₂ (· * ·) hq₁ hq₂⟩
      | inv y _ h =>
        obtain ⟨q0, hq0⟩ := h
        exact ⟨q0⁻¹, by rw [map_inv₀]; exact congrArg Inv.inv hq0⟩
    obtain ⟨q0, hq0⟩ := hmem z hzJ
    exact ⟨q0, Subtype.ext hq0⟩
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩⟩

end FiniteAndBirational

end Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent
