import Mathlib
import Conjectures.CenterManuscripts.ModelUnmarkedSingular
import Conjectures.CenterManuscripts.PlaneOneDegree
import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedBuild
import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedGeneric
import Conjectures.CenterManuscripts.ModelMarkedDegrees.ShortAux
import Conjectures.CenterManuscripts.PointedBirationalGenus
import Conjectures.CenterManuscripts.FieldPolePrincipalParts
import Conjectures.CenterManuscripts.FieldPoleAlternatives
import Conjectures.CenterManuscripts.FieldPoleCubicGenerators
import Conjectures.CenterManuscripts.PointedBirationalSimple
import Conjectures.CenterManuscripts.PointedBirationalCubic
import Conjectures.CenterManuscripts.PointedBirationalTransport
import Conjectures.CenterManuscripts.PointedChartEncode

/- SPDX-License-Identifier: Apache-2.0
   Adapted from goldbach-proofs, ModelMarkedDegrees/MarkedShort.lean
   and ModelMarkedDegrees.lean at 43cda7ca70, with PointedModel imports.
   Use the original chart and pole modules to share declarations with
   ModelUnmarkedSingular, instead of bringing in duplicate plane auxiliaries.
   The local bridge only converts a pointed model to a short equation. -/


noncomputable section
namespace SameDegreeBridge

open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
open Conjectures.CenterManuscripts.ModelPaddedExistenceToWeierstrass
open MvPolynomial

private lemma mkMap_of_Chart (C : PT25.Chart ℚ) :
    ∃ (N : ℚ) (p : M), 0 < N ∧
      rat p.1 = MvPolynomial.C N * C.den ∧
      rat p.2.1 = MvPolynomial.C N * C.num 0 ∧
      rat p.2.2 = MvPolynomial.C N * C.num 1 :=
  mkMap_of_QP C.den (C.num 0) (C.num 1)

set_option maxHeartbeats 2000000 in
private theorem pointed_to_short_weierstrass {l : L} (hl_one : one l)
    (u : ℚ × ℚ) (huZ : u ∈ Z l) (hnb : ¬ bad l u) :
    ∃ (E : L) (ce a b : ℚ) (p q : M),
      0 < ce ∧
      rat E = MvPolynomial.C ce *
        (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
          MvPolynomial.C b)) ∧
      one E ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧ iso l E p q := by
  classical
  -- Step 1: Encode l over ℚ (a_K = 0, minpoly = [0, 1]) and invoke the PointedBirational pipeline.
  let p_enc : List (List ℚ × ℕ × ℕ) := l.map (fun t => ([((t.1 : ℚ))], t.2.1, t.2.2))
  have hval0 : minpoly ℚ (0 : ℚ) =
      (([0, 1] : List ℚ).zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2)).sum ∧
      Algebra.adjoin ℚ ({(0 : ℚ)} : Set ℚ) = ⊤ := by
    constructor
    · rw [minpoly.eq_X_sub_C' (0 : ℚ)]
      simp [List.zipIdx]
    · apply top_unique; intro q _; exact Subalgebra.algebraMap_mem _ q
  have hH_eq : ((p_enc.map (fun t =>
      MvPolynomial.C (Polynomial.aeval (0 : ℚ)
        ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum)) *
      MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum : QP) = rat l := by
    unfold rat poly p_enc
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp [List.zipIdx, map_mul, map_pow]
  have hAbs : Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))
      ((p_enc.map (fun t =>
        MvPolynomial.C (Polynomial.aeval (0 : ℚ)
          ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum)) *
        MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum : QP)) := by
    rw [hH_eq]
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    have : MvPolynomial.map (algebraMap ℚ K) (rat l) = extK l := by
      unfold rat extK; rw [MvPolynomial.map_map, hcomp]
    rw [this]; exact hl_one.1
  have hZ_eq : ∀ u : ℚ × ℚ,
      ((p_enc.map (fun t => Polynomial.aeval (0 : ℚ)
        ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum) *
        u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum = 0) ↔ u ∈ Z l := by
    intro u
    have hsum : ((p_enc.map (fun t => Polynomial.aeval (0 : ℚ)
        ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum) *
        u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum) = MvPolynomial.aeval ![u.1, u.2] (rat l) := by
      rw [← hH_eq, map_list_sum, List.map_map]
      congr 1
      dsimp only [p_enc]
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      simp [map_mul, map_pow, aeval_C, aeval_X]
    rw [hsum, rat_eval]
    rfl
  have hSm : ∃ i : Fin 2, MvPolynomial.aeval ![u.1, u.2]
        (MvPolynomial.pderiv i ((p_enc.map (fun t =>
          MvPolynomial.C (Polynomial.aeval (0 : ℚ)
            ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum)) *
          MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum : QP)) ≠ 0 := by
    rw [hH_eq]
    unfold bad at hnb
    push_neg at hnb
    obtain ⟨i, hi⟩ := hnb huZ
    refine ⟨i, ?_⟩
    have hpderiv : MvPolynomial.pderiv i (rat l) =
        MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.pderiv i (poly l)) := by
      unfold rat; exact MvPolynomial.pderiv_map (φ := Int.castRingHom ℚ) (f := poly l)
    rw [hpderiv]
    change MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.pderiv i (poly l))) ≠ 0
    rw [aeval_map_algebraMap]
    exact hi
  have hNotHi : ¬ (∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [E.IsElliptic],
        ∀ x y : E.toAffine.FunctionField,
          MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))
            ((p_enc.map (fun t =>
              MvPolynomial.C (Polynomial.aeval (0 : ℚ)
                ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum)) *
              MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum : QP)) = 0 →
          IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y) := by
    rw [hH_eq]
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    have hmap : MvPolynomial.map (algebraMap ℚ K) (rat l) = extK l := by
      unfold rat extK; rw [MvPolynomial.map_map, hcomp]
    rw [hmap]
    intro hall
    apply hl_one.2.1
    refine ⟨hl_one.1, fun E hE x y hxy => hall E x y ?_⟩
    have haev : MvPolynomial.aeval ![x, y] (extK l) = MvPolynomial.aeval ![x, y] (poly l) := by
      simp only [extK, aeval_def, eval₂_map]
      congr 1
    rwa [haev]
  have hNotPar : ¬ (∃ x y : RatFunc (AlgebraicClosure ℚ),
      MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))
        ((p_enc.map (fun t =>
          MvPolynomial.C (Polynomial.aeval (0 : ℚ)
            ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum)) *
          MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum : QP)) = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y)) := by
    rw [hH_eq]
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    have hmap : MvPolynomial.map (algebraMap ℚ K) (rat l) = extK l := by
      unfold rat extK; rw [MvPolynomial.map_map, hcomp]
    rw [hmap]
    rintro ⟨x, y, hxy, htr⟩
    apply hl_one.2.2
    refine ⟨x, y, ?_, htr⟩
    have haev : MvPolynomial.aeval ![x, y] (extK l) = MvPolynomial.aeval ![x, y] (poly l) := by
      simp only [extK, aeval_def, eval₂_map]
      congr 1
    rwa [← haev]
  obtain ⟨F, hF, hK, hR, hT, hD, hGen, v0, hv0⟩ :=
    markedGeneric ℚ (0 : ℚ) [0, 1] hval0 p_enc
      hAbs ⟨u, (hZ_eq u).mpr huZ,hSm⟩
  letI : Field F := hF
  letI : Algebra ℚ F := hK
  letI : Algebra (RatFunc ℚ) F := hR
  letI : IsScalarTower ℚ (RatFunc ℚ) F := hT
  letI : FiniteDimensional (RatFunc ℚ) F := hD
  have hgen1 :=
    Conjectures.CenterManuscripts.PointedBirationalGenus ℚ (0 : ℚ) [0, 1] hval0 p_enc
      hAbs hNotHi F hGen ⟨v0, hv0⟩
  obtain ⟨t_loc, hloc, halt⟩ :=
    Conjectures.CenterManuscripts.FieldPoleAlternatives
      Conjectures.CenterManuscripts.FieldPolePrincipalParts ℚ F v0 hv0 hgen1
  have hbir_or_par :=
    Conjectures.CenterManuscripts.PointedBirationalTransport ℚ (0 : ℚ) [0, 1] hval0 p_enc
      hAbs F hGen (by
        by_cases h1 : ∃ x0 : F,
            (∀ w : {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ z : F, z ∈ v ∨ z⁻¹ ∈ v}, w ≠ v0 → x0 ∈ w.1) ∧
            x0 / t_loc ^ 1 ∈ v0.1 ∧ (x0 = t_loc ^ 1 ∨ (x0 / t_loc ^ 1 - 1)⁻¹ ∉ v0.1)
        · exact Or.inl (Conjectures.CenterManuscripts.PointedBirationalSimple ℚ F v0 hv0 t_loc hloc h1)
        · rcases halt with h1' | ⟨x0, y0, hx0, hy0⟩
          · exact absurd h1' h1
          · exact Conjectures.CenterManuscripts.PointedBirationalCubic ℚ F x0 y0
              (Conjectures.CenterManuscripts.FieldPoleCubicGenerators ℚ F v0 hv0 t_loc hloc h1
                x0 y0 hx0 hy0))
  rcases hbir_or_par with hpar | ⟨Eg, hEll, hBir⟩
  · exact absurd hpar hNotPar
  -- Step 2: Obtain short Weierstrass generators (x_s, y_s) in FE = Eg.toAffine.FunctionField.
  let FE := Eg.toAffine.FunctionField
  obtain ⟨xl, yl, hfl_raw, htr_l, hgen_l⟩ := hBir
  have hfl : aeval ![xl, yl] (rat l) = 0 := by
    dsimp only at hfl_raw
    rw [hH_eq] at hfl_raw
    exact hfl_raw
  let REg := Eg.toAffine.CoordinateRing
  let pEg := Eg.toAffine.polynomial
  let g_Eg : QP := X 1 ^ 2 + (C Eg.a₁ * X 0 + C Eg.a₃) * X 1 -
    (X 0 ^ 3 + C Eg.a₂ * X 0 ^ 2 + C Eg.a₄ * X 0 + C Eg.a₆)
  let plQ : QP ≃ₐ[ℚ] Polynomial (Polynomial ℚ) := (Polynomial.Bivariate.equivMvPolynomial (R := ℚ)).symm
  have hplX0 : plQ (X 0) = Polynomial.C Polynomial.X := by
    apply plQ.symm.injective; simp [plQ, Polynomial.Bivariate.equivMvPolynomial_C_X]
  have hplX1 : plQ (X 1) = Polynomial.X := by
    apply plQ.symm.injective; simp [plQ, Polynomial.Bivariate.equivMvPolynomial_X]
  have hplC : ∀ c : ℚ, plQ (C c) = Polynomial.C (Polynomial.C c) := fun c => by
    apply plQ.symm.injective; simp [plQ, Polynomial.Bivariate.equivMvPolynomial_C_C]
  have hg_Eg_plane : plQ g_Eg = pEg := by
    dsimp only [g_Eg, pEg, WeierstrassCurve.Affine.polynomial]
    simp only [map_sub, map_add, map_mul, map_pow, hplX0, hplX1, hplC]
  let φEg : QP →ₐ[ℚ] REg := ((AdjoinRoot.mkₐ pEg).restrictScalars ℚ).comp plQ.toAlgHom
  let ψEg : QP →ₐ[ℚ] FE := (IsScalarTower.toAlgHom ℚ REg FE).comp φEg
  let y_Eg : Fin 2 → FE := fun i => ψEg (X i)
  have hy_Eg_aeval : aeval y_Eg = ψEg := by ext i; exact aeval_X y_Eg i
  have hgen_Eg : IntermediateField.adjoin ℚ (Set.range y_Eg) = ⊤ := by
    have hm (a : REg) : algebraMap REg FE a ∈ IntermediateField.adjoin ℚ (Set.range y_Eg) := by
      obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (g := pEg) a
      obtain ⟨r, rfl⟩ := plQ.surjective q
      have hev : aeval y_Eg r = algebraMap REg FE (AdjoinRoot.mk pEg (plQ r)) := by
        rw [hy_Eg_aeval]; rfl
      rw [← hq, ← hev]
      clear hq hev
      induction r using MvPolynomial.induction_on with
      | C c => simpa using (IntermediateField.adjoin ℚ (Set.range y_Eg)).algebraMap_mem c
      | add p1 p2 h1 h2 => rw [map_add]; exact IntermediateField.add_mem _ h1 h2
      | mul_X p1 i h1 =>
        rw [map_mul, aeval_X]
        exact IntermediateField.mul_mem _ h1 (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    apply top_unique
    intro z _
    obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective REg z
    rw [← h]
    exact IntermediateField.div_mem _ (hm a) (hm b)
  have hg_Eg : aeval y_Eg g_Eg = 0 := by
    have hev : aeval y_Eg g_Eg = algebraMap REg FE (AdjoinRoot.mk pEg (plQ g_Eg)) := by
      rw [hy_Eg_aeval]; rfl
    rw [hev, hg_Eg_plane, AdjoinRoot.mk_self, map_zero]
  -- Short Weierstrass coordinates inside FE:
  let a : ℚ := -Eg.c₄ / 48
  let b : ℚ := -Eg.c₆ / 864
  have hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hrel := Eg.c_relation
    have hΔ : Eg.Δ ≠ 0 := hEll.isUnit.ne_zero
    have heq4 : 4 * a ^ 3 + 27 * b ^ 2 = -Eg.Δ / 16 := by
      dsimp only [a, b]
      linear_combination hrel / 27648
    rw [heq4]
    exact div_ne_zero (neg_ne_zero.mpr hΔ) (by norm_num)
  let x_s : FE := y_Eg 0 + algebraMap ℚ FE (Eg.b₂ / 12)
  let y_s : FE := y_Eg 1 + algebraMap ℚ FE (Eg.a₁ / 2) * y_Eg 0 + algebraMap ℚ FE (Eg.a₃ / 2)
  have hys_eq : y_s ^ 2 = x_s ^ 3 + algebraMap ℚ FE a * x_s + algebraMap ℚ FE b := by
    have hEg0 : y_Eg 1 ^ 2 + (algebraMap ℚ FE Eg.a₁ * y_Eg 0 + algebraMap ℚ FE Eg.a₃) * y_Eg 1 -
        (y_Eg 0 ^ 3 + algebraMap ℚ FE Eg.a₂ * y_Eg 0 ^ 2 +
          algebraMap ℚ FE Eg.a₄ * y_Eg 0 + algebraMap ℚ FE Eg.a₆) = 0 := by
      simpa only [g_Eg, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C] using hg_Eg
    have h2y : (2 : FE) * y_s =
        2 * y_Eg 1 + algebraMap ℚ FE Eg.a₁ * y_Eg 0 + algebraMap ℚ FE Eg.a₃ := by
      have h1 : (2 : FE) * algebraMap ℚ FE (Eg.a₁ / 2) = algebraMap ℚ FE Eg.a₁ := by
        rw [← map_ofNat (algebraMap ℚ FE) 2, ← map_mul]; congr 1; ring
      have h2 : (2 : FE) * algebraMap ℚ FE (Eg.a₃ / 2) = algebraMap ℚ FE Eg.a₃ := by
        rw [← map_ofNat (algebraMap ℚ FE) 2, ← map_mul]; congr 1; ring
      dsimp only [y_s]; linear_combination y_Eg 0 * h1 + h2
    have h12x : (12 : FE) * x_s = 12 * y_Eg 0 + algebraMap ℚ FE Eg.b₂ := by
      have h1 : (12 : FE) * algebraMap ℚ FE (Eg.b₂ / 12) = algebraMap ℚ FE Eg.b₂ := by
        rw [← map_ofNat (algebraMap ℚ FE) 12, ← map_mul]; congr 1; ring
      dsimp only [x_s]; linear_combination h1
    have h144a : (144 : FE) * algebraMap ℚ FE a = -3 * algebraMap ℚ FE Eg.c₄ := by
      rw [← map_ofNat (algebraMap ℚ FE) 144, ← map_mul, ← map_ofNat (algebraMap ℚ FE) 3,
        ← map_neg, ← map_mul]
      congr 1; dsimp only [a]; ring
    have h1728b : (1728 : FE) * algebraMap ℚ FE b = -2 * algebraMap ℚ FE Eg.c₆ := by
      rw [← map_ofNat (algebraMap ℚ FE) 1728, ← map_mul, ← map_ofNat (algebraMap ℚ FE) 2,
        ← map_neg, ← map_mul]
      congr 1; dsimp only [b]; ring
    have h1728_ne : (1728 : FE) ≠ 0 := by
      rw [← map_ofNat (algebraMap ℚ FE) 1728]; exact (map_ne_zero _).mpr (by norm_num)
    apply mul_left_cancel₀ h1728_ne
    have hAB : 432 * (2 * y_Eg 1 + algebraMap ℚ FE Eg.a₁ * y_Eg 0 + algebraMap ℚ FE Eg.a₃) ^ 2 =
        (12 * y_Eg 0 + algebraMap ℚ FE Eg.b₂) ^ 3 -
          3 * algebraMap ℚ FE Eg.c₄ * (12 * y_Eg 0 + algebraMap ℚ FE Eg.b₂) -
          2 * algebraMap ℚ FE Eg.c₆ := by
      have hc4 : algebraMap ℚ FE Eg.c₄ =
          algebraMap ℚ FE Eg.b₂ ^ 2 - 24 * algebraMap ℚ FE Eg.b₄ := by
        rw [WeierstrassCurve.c₄]; simp only [map_sub, map_pow, map_mul, map_ofNat]
      have hc6 : algebraMap ℚ FE Eg.c₆ = -algebraMap ℚ FE Eg.b₂ ^ 3 +
          36 * algebraMap ℚ FE Eg.b₂ * algebraMap ℚ FE Eg.b₄ - 216 * algebraMap ℚ FE Eg.b₆ := by
        rw [WeierstrassCurve.c₆]; simp only [map_sub, map_add, map_neg, map_pow, map_mul, map_ofNat]
      have hb2 : algebraMap ℚ FE Eg.b₂ =
          algebraMap ℚ FE Eg.a₁ ^ 2 + 4 * algebraMap ℚ FE Eg.a₂ := by
        rw [WeierstrassCurve.b₂]; simp only [map_add, map_pow, map_mul, map_ofNat]
      have hb4 : algebraMap ℚ FE Eg.b₄ =
          2 * algebraMap ℚ FE Eg.a₄ + algebraMap ℚ FE Eg.a₁ * algebraMap ℚ FE Eg.a₃ := by
        rw [WeierstrassCurve.b₄]; simp only [map_add, map_mul, map_ofNat]
      have hb6 : algebraMap ℚ FE Eg.b₆ =
          algebraMap ℚ FE Eg.a₃ ^ 2 + 4 * algebraMap ℚ FE Eg.a₆ := by
        rw [WeierstrassCurve.b₆]; simp only [map_add, map_pow, map_mul, map_ofNat]
      rw [hc4, hc6, hb2, hb4, hb6]
      linear_combination 1728 * hEg0
    rw [show (1728 : FE) * y_s ^ 2 = 432 * (2 * y_s) ^ 2 by ring, h2y,
      show (1728 : FE) * (x_s ^ 3 + algebraMap ℚ FE a * x_s + algebraMap ℚ FE b) =
        (12 * x_s) ^ 3 + (144 * algebraMap ℚ FE a) * (12 * x_s) + 1728 * algebraMap ℚ FE b by ring,
      h12x, h144a, h1728b]
    linear_combination hAB
  have hgen_s : IntermediateField.adjoin ℚ ({x_s, y_s} : Set FE) = ⊤ := by
    apply top_unique
    have hsub : IntermediateField.adjoin ℚ (Set.range y_Eg) ≤
        IntermediateField.adjoin ℚ ({x_s, y_s} : Set FE) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z ⟨i, rfl⟩
      fin_cases i
      · have h0 : y_Eg 0 = x_s - algebraMap ℚ FE (Eg.b₂ / 12) := by dsimp only [x_s]; ring
        rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, h0]
        exact IntermediateField.sub_mem _ (IntermediateField.subset_adjoin _ _ (by simp))
          (IntermediateField.algebraMap_mem _ _)
      · have h1 : y_Eg 1 = y_s - algebraMap ℚ FE (Eg.a₁ / 2) * (x_s - algebraMap ℚ FE (Eg.b₂ / 12)) -
            algebraMap ℚ FE (Eg.a₃ / 2) := by dsimp only [y_s, x_s]; ring
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, h1]
        exact IntermediateField.sub_mem _ (IntermediateField.sub_mem _
          (IntermediateField.subset_adjoin _ _ (by simp))
          (IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
            (IntermediateField.sub_mem _ (IntermediateField.subset_adjoin _ _ (by simp))
              (IntermediateField.algebraMap_mem _ _))))
          (IntermediateField.algebraMap_mem _ _)
    rw [hgen_Eg] at hsub
    exact hsub
  have htr_s : ¬ (IsAlgebraic ℚ x_s ∧ IsAlgebraic ℚ y_s) := by
    rintro ⟨hx_alg, hy_alg⟩
    let AlgSub : IntermediateField ℚ FE :=
      IntermediateField.mk
        ⟨⟨⟨⟨{z : FE | IsAlgebraic ℚ z}, fun ha hb => ha.mul hb⟩, isAlgebraic_one⟩,
          fun ha hb => ha.add hb, isAlgebraic_zero⟩,
         fun q => isAlgebraic_algebraMap q⟩
        (fun _ ha => ha.inv)
    have hle : IntermediateField.adjoin ℚ ({x_s, y_s} : Set FE) ≤ AlgSub := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact hx_alg
      · exact hy_alg
    have hall : ∀ z : FE, IsAlgebraic ℚ z := fun z => hle (by rw [hgen_s]; trivial)
    exact htr_l ⟨hall xl, hall yl⟩
  -- Build integral model E : L for y^2 - (x^3 + a x + b).
  let g_s : QP := MvPolynomial.X 1 ^ 2 -
    (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b)
  obtain ⟨E, ce, hce, hrat_E, hdeg_E_rat⟩ := integral_rep g_s
  have hg_s_abs : Irreducible (MvPolynomial.map (algebraMap ℚ K) g_s) := by
    let fK : Polynomial K := Polynomial.C 1 * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
      Polynomial.C (algebraMap ℚ K a) * Polynomial.X + Polynomial.C (algebraMap ℚ K b)
    have hfK_deg : fK.natDegree = 3 := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_add_le _ _).trans (max_le
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
          (by simp))
      · simp [fK]
    have hmap_eq : MvPolynomial.map (algebraMap ℚ K) g_s = bvK (Polynomial.X ^ 2 - Polynomial.C fK) := by
      rw [bvK_C_cubic_eq]
      simp [g_s]
    rw [hmap_eq]
    exact irreducible_Y_sq_sub (not_isSquare_of_natDegree_eq_three hfK_deg)
  have hE_absq : absq E := by
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    have hmap : extK E = MvPolynomial.C (algebraMap ℚ K ce) * MvPolynomial.map (algebraMap ℚ K) g_s := by
      have : extK E = MvPolynomial.map (algebraMap ℚ K) (rat E) := by
        unfold extK rat; rw [MvPolynomial.map_map, hcomp]
      rw [this, hrat_E, map_mul, MvPolynomial.map_C]
    rw [absq]
    change Irreducible (extK E)
    rw [hmap]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hce.ne')).map MvPolynomial.C)).mpr hg_s_abs
  -- Step 3: Build explicit birational charts (C, D) between ![xl, yl] and ![x_s, y_s] in FE!
  have hg_s_xs : aeval ![x_s, y_s] g_s = 0 := by
    simp only [g_s, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact sub_eq_zero.mpr hys_eq
  have hid_l := PT25.identify xl yl (rat l) (by rwa [hH_eq] at hAbs) hfl htr_l hgen_l
  have hid_s := PT25.identify x_s y_s g_s hg_s_abs hg_s_xs htr_s hgen_s
  obtain ⟨c0, hc0_good, hc0_act⟩ := PT25.Chart.realize ![xl, yl] ![x_s, y_s] hid_l.1
  obtain ⟨d0, hd0_good, hd0_act⟩ := PT25.Chart.realize ![x_s, y_s] ![xl, yl] hid_s.1
  obtain ⟨Cch, hCch⟩ := c0.shrink d0
  obtain ⟨Dch, hDch⟩ := d0.shrink c0
  have hboth_l : c0.both d0 ![xl, yl] := ⟨hc0_good, by rw [hc0_act]; exact hd0_good⟩
  have hboth_s : d0.both c0 ![x_s, y_s] := ⟨hd0_good, by rw [hd0_act]; exact hc0_good⟩
  have hCch_good_l : Cch.good ![xl, yl] := (hCch ![xl, yl]).1.mpr hboth_l
  have hCch_act_l : Cch.act ![xl, yl] = ![x_s, y_s] := ((hCch ![xl, yl]).2 hCch_good_l).trans hc0_act
  have hDch_good_s : Dch.good ![x_s, y_s] := (hDch ![x_s, y_s]).1.mpr hboth_s
  have hDch_act_s : Dch.act ![x_s, y_s] = ![xl, yl] := ((hDch ![x_s, y_s]).2 hDch_good_s).trans hd0_act
  obtain ⟨Np, p, hNp, hp0, hp1, hp2⟩ := mkMap_of_Chart Cch
  obtain ⟨Nq, q, hNq, hq0, hq1, hq2⟩ := mkMap_of_Chart Dch
  -- Verify iso l E p q from Cch and Dch (same 10-line logic as PT25.inverse)!
  have hev_l_iff : ∀ u : K × K, ev l u = 0 ↔ aeval ![u.1, u.2] (rat l) = 0 := fun u => by
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    rw [ev_eq_eval_extK, MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    change MvPolynomial.eval ![u.1, u.2] (extK l) = 0 ↔
      MvPolynomial.eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) (rat l)) = 0
    unfold extK rat; rw [MvPolynomial.map_map, hcomp]
  have hev_E_iff : ∀ u : K × K, ev E u = 0 ↔ aeval ![u.1, u.2] g_s = 0 := fun u => by
    have hceK : algebraMap ℚ K ce ≠ 0 := (map_ne_zero _).mpr hce.ne'
    rw [ev_of_rat_mul hrat_E, mul_eq_zero, or_iff_right hceK]
  have hp_good : ∀ u : K × K, ev p.1 u ≠ 0 ↔ Cch.good ![u.1, u.2] := fun u => by
    have hNpK : algebraMap ℚ K Np ≠ 0 := (map_ne_zero _).mpr hNp.ne'
    rw [ev_of_rat_mul hp0, mul_ne_zero_iff, and_iff_right hNpK]; rfl
  have hq_good : ∀ u : K × K, ev q.1 u ≠ 0 ↔ Dch.good ![u.1, u.2] := fun u => by
    have hNqK : algebraMap ℚ K Nq ≠ 0 := (map_ne_zero _).mpr hNq.ne'
    rw [ev_of_rat_mul hq0, mul_ne_zero_iff, and_iff_right hNqK]; rfl
  have hp_act : ∀ u : K × K, act p u = (Cch.act ![u.1, u.2] 0, Cch.act ![u.1, u.2] 1) := fun u => by
    have hNpK : algebraMap ℚ K Np ≠ 0 := (map_ne_zero _).mpr hNp.ne'
    unfold act PT25.Chart.act
    rw [ev_of_rat_mul hp0, ev_of_rat_mul hp1, ev_of_rat_mul hp2]
    ext <;> dsimp only <;> exact mul_div_mul_left _ _ hNpK
  have hq_act : ∀ u : K × K, act q u = (Dch.act ![u.1, u.2] 0, Dch.act ![u.1, u.2] 1) := fun u => by
    have hNqK : algebraMap ℚ K Nq ≠ 0 := (map_ne_zero _).mpr hNq.ne'
    unfold act PT25.Chart.act
    rw [ev_of_rat_mul hq0, ev_of_rat_mul hq1, ev_of_rat_mul hq2]
    ext <;> dsimp only <;> exact mul_div_mul_left _ _ hNqK
  have hisoE : iso l E p q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨z, hz, hzg⟩ := PT25.point (T := K) ![xl, yl] (rat l) Cch hfl hCch_good_l
      have hrec : ![(z 0, z 1).1, (z 0, z 1).2] = z := by funext i; fin_cases i <;> rfl
      exact ⟨(z 0, z 1), (hev_l_iff _).mpr (by rw [hrec]; exact hz),
        (hp_good _).mpr (by rw [hrec]; exact hzg)⟩
    · obtain ⟨z, hz, hzg⟩ := PT25.point (T := K) ![x_s, y_s] g_s Dch hg_s_xs hDch_good_s
      have hrec : ![(z 0, z 1).1, (z 0, z 1).2] = z := by funext i; fin_cases i <;> rfl
      exact ⟨(z 0, z 1), (hev_E_iff _).mpr (by rw [hrec]; exact hz),
        (hq_good _).mpr (by rw [hrec]; exact hzg)⟩
    · intro u ⟨hu0, hup⟩
      have hu0' : aeval ![u.1, u.2] (rat l) = 0 := (hev_l_iff u).mp hu0
      have hup' : Cch.good ![u.1, u.2] := (hp_good u).mp hup
      have k := (hCch ![u.1, u.2]).1.mp hup'
      have hact_eq : Cch.act ![u.1, u.2] = c0.act ![u.1, u.2] := (hCch ![u.1, u.2]).2 hup'
      obtain ⟨ha, hb⟩ := c0.transport d0 (rat l) g_s ![xl, yl] hid_l.2 hboth_l
        (by rwa [hc0_act]) (by rw [hc0_act, hd0_act]) ![u.1, u.2] hu0' k
      have hv : Dch.good (c0.act ![u.1, u.2]) := (hDch _).1.mpr ⟨k.2, by rw [hb]; exact k.1⟩
      have hrec : ![(act p u).1, (act p u).2] = Cch.act ![u.1, u.2] := by
        rw [hp_act]; exact PT25.recover _
      refine ⟨⟨(hev_E_iff _).mpr (by rw [hrec, hact_eq]; exact ha),
        (hq_good _).mpr (by rw [hrec, hact_eq]; exact hv)⟩, ?_⟩
      rw [hq_act, hrec, hact_eq, (hDch _).2 hv, hb]
      rfl
    · intro u ⟨hu0, huq⟩
      have hu0' : aeval ![u.1, u.2] g_s = 0 := (hev_E_iff u).mp hu0
      have huq' : Dch.good ![u.1, u.2] := (hq_good u).mp huq
      have k := (hDch ![u.1, u.2]).1.mp huq'
      have hact_eq : Dch.act ![u.1, u.2] = d0.act ![u.1, u.2] := (hDch ![u.1, u.2]).2 huq'
      obtain ⟨ha, hb⟩ := d0.transport c0 g_s (rat l) ![x_s, y_s] hid_s.2 hboth_s
        (by rwa [hd0_act]) (by rw [hd0_act, hc0_act]) ![u.1, u.2] hu0' k
      have hv : Cch.good (d0.act ![u.1, u.2]) := (hCch _).1.mpr ⟨k.2, by rw [hb]; exact k.1⟩
      have hrec : ![(act q u).1, (act q u).2] = Dch.act ![u.1, u.2] := by
        rw [hq_act]; exact PT25.recover _
      refine ⟨⟨(hev_l_iff _).mpr (by rw [hrec, hact_eq]; exact ha),
        (hp_good _).mpr (by rw [hrec, hact_eq]; exact hv)⟩, ?_⟩
      rw [hp_act, hrec, hact_eq, (hCch _).2 hv, hb]
      rfl
  have hE_one : one E := iso_preserves_one hl_one hE_absq hisoE
  exact ⟨E,ce,a,b,p,q,hce,hrat_E,hE_one,hdisc,hisoE⟩

end SameDegreeBridge

end

open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
set_option maxHeartbeats 5500000 in
theorem Conjectures.CenterManuscripts.ModelSameDegreeExistence : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let X := fun l (p : M) => Z l ∩ Z p.1; let balanced := fun l w p q (B : List (ℚ × ℚ)) => (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard; let ok := fun l (B : List (ℚ × ℚ)) (n : ℕ) (e : Bool) w p q => one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = n ∧ iso l w p q ∧ (e = true → balanced l w p q B); ∀ l, one l → ∃ w p q, ok l [] (poly l).totalDegree false w p q) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso X balanced ok l hl
  have h : ∃ w p q, one w ∧ (∀ u, ¬ bad w u) ∧
      (poly w).totalDegree = (poly l).totalDegree ∧ iso l w p q := by
    by_cases hm : marked l
    · have build : ∀ v, Conjectures.CenterManuscripts.ModelPaddedExistenceCore.one v →
          ∀ u ∈ Z v, ¬ bad v u → ∀ n : ℕ, 3 ≤ n →
          ∃ w p q, absq w ∧ (∀ z, ¬ bad w z) ∧ (poly w).totalDegree = n ∧ iso v w p q := by
        intro v hv u hu hs n hn
        obtain ⟨E,c,a,b,p,q,hc,he,ho,hd,i⟩ :=
          SameDegreeBridge.pointed_to_short_weierstrass hv u hu hs
        obtain ⟨w,r,s,hw,hreg,hdeg,j⟩ := MarkedBuild.fromShort ho ⟨c,a,b,hc,he,hd⟩ n hn
        exact ⟨w,_,_,hw.1,hreg,hdeg,iso_comp hv.1 ho.1 hw.1 i j⟩
      exact reduceMarked build l hl hm _ (Conjectures.CenterManuscripts.PlaneOneDegree l hl)
    by_cases hb : ∃ u, bad l u
    · exact Conjectures.CenterManuscripts.ModelUnmarkedSingular l hl hb hm
    exact ⟨l, idMap, idMap, hl, fun u hu => hb ⟨u,hu⟩, rfl, iso_refl (l := l) hl.1⟩
  obtain ⟨w, p, q, hw, hc, hd, hi⟩ := h
  exact ⟨w, p, q, hw, hc, hd, hi, by simp⟩
