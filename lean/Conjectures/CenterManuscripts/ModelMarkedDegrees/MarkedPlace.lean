import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedCore
import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedGeneric

open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
open MvPolynomial

-- Adapted from PointedModel, upstream 59069df5ee, lines 401–469, 509–511.
set_option maxHeartbeats 2000000 in
theorem markedPlace {l : L} (hl_one : one l) (u : ℚ × ℚ) (huZ : u ∈ Z l)
    (hnb : ¬ bad l u) :
    ∃ (F : Type) (_hF : Field F) (_hK : Algebra ℚ F) (_hR : Algebra (RatFunc ℚ) F)
      (_hT : IsScalarTower ℚ (RatFunc ℚ) F) (_hD : FiniteDimensional (RatFunc ℚ) F),
      (∃ x y : F, aeval ![x,y] (rat l) = 0 ∧ ¬ (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y) ∧
        IntermediateField.adjoin ℚ ({x,y} : Set F) = ⊤) ∧
      ∃ v : Subalgebra ℚ F, v ≠ ⊤ ∧ (∀ z : F, z ∈ v ∨ z⁻¹ ∈ v) ∧ Nonempty (↥v →ₐ[ℚ] ℚ) := by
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
  obtain ⟨F,hF,hK,hR,hT,hD,⟨x,y,hxy,htr,hgen⟩,⟨v,hne,hinv⟩,hv⟩ :=
    markedGeneric ℚ 0 [0,1] hval0 p_enc hAbs ⟨u,(hZ_eq u).mpr huZ,hSm⟩
  refine ⟨F,hF,hK,hR,hT,hD,⟨x,y,?_,htr,hgen⟩,v,hne,hinv,hv⟩
  rw [← hH_eq]
  exact hxy

