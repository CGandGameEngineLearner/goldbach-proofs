import Conjectures.CenterManuscripts.PlaneHighDecision.Bidegree
import Conjectures.CenterManuscripts.PlaneHighDecision.Reduction
import Mathlib.FieldTheory.Minpoly.Finite

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial IntermediateField
open scoped Polynomial.Bivariate nonZeroDivisors

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def weight (l : Input) : ℕ := (l.map (fun t => t.2.1 + t.2.2)).sum

noncomputable def bi (K : Type*) [Field K] (l : Input) : K[X][Y] :=
  (l.map (fun t => (t.1 : K[X][Y]) * C X ^ t.2.1 * Y ^ t.2.2)).sum

theorem bi_at (v : Fin 2 → F) (l : Input) :
    aevalAeval (v 0) (v 1) (bi K l) =
      MvPolynomial.aeval v (MvPolynomial.map (Int.castRingHom K) (sparse l)) := by
  induction l with
  | nil => simp [bi, sparse]
  | cons t l ih =>
    simp only [bi, sparse, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
      aevalAeval_X, aevalAeval_Y, map_intCast, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.aeval_X, Int.coe_castRingHom] at ih ⊢
    rw [ih]

theorem bi_deg (K : Type*) [Field K] (l : Input) :
    (bi K l).natDegree ≤ weight l ∧ (Bivariate.swap (bi K l)).natDegree ≤ weight l := by
  induction l with
  | nil => simp [bi, weight]
  | cons t l ih =>
    rw [show bi K (t :: l) = (t.1 : K[X][Y]) * C X ^ t.2.1 * Y ^ t.2.2 + bi K l by simp [bi],
      show weight (t :: l) = t.2.1 + t.2.2 + weight l by simp [weight], map_add]
    simp only [map_mul, map_pow, map_intCast, Bivariate.swap_X, Bivariate.swap_Y]
    constructor
    · apply natDegree_add_le_of_degree_le _ (ih.1.trans (Nat.le_add_left _ _))
      refine natDegree_mul_le.trans ?_
      simp only [natDegree_X_pow, ← map_pow, ← map_intCast (C : K[X] →+* K[X][Y]),
        ← map_mul, natDegree_C]
      omega
    · apply natDegree_add_le_of_degree_le _ (ih.2.trans (Nat.le_add_left _ _))
      refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
      simp only [natDegree_X_pow, natDegree_intCast, ← map_pow, natDegree_C]
      omega

theorem bound_simple {x y : F} (hx : Transcendental K x)
    (hg : ∀ L : IntermediateField K F, x ∈ L → y ∈ L → L = ⊤)
    (p : K[X][Y]) (hp : p ≠ 0) (he : aevalAeval x y p = 0) :
    Module.finrank K⟮x⟯ F ≤ p.natDegree := by
  let q := p.map (atGen K x).toRingHom
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff (atGen_inj hx)).mpr hp
  have hz : aeval y q = 0 := (atGen_eval x y p).trans he
  have hi : IsIntegral K⟮x⟯ y := isAlgebraic_iff_isIntegral.mp ⟨q, hq, hz⟩
  have ht : K⟮x⟯⟮y⟯ = (⊤ : IntermediateField K⟮x⟯ F) := by
    have h := hg (K⟮x⟯⟮y⟯.restrictScalars K)
      (K⟮x⟯⟮y⟯.algebraMap_mem (AdjoinSimple.gen K x)) (mem_adjoin_simple_self _ _)
    exact top_unique fun a _ => show a ∈ K⟮x⟯⟮y⟯.restrictScalars K by rw [h]; trivial
  have h := adjoin.finrank hi
  rw [ht, IntermediateField.finrank_top'] at h
  rw [h]
  exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq hz)).trans natDegree_map_le

theorem relation_of_rank {x : F} (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] (u : F) :
    ∃ p : K[X][Y], p ≠ 0 ∧ aevalAeval x u p = 0 ∧
      p.natDegree ≤ Module.finrank K⟮x⟯ F := by
  let := (atGen K x).toRingHom.toAlgebra
  have := gen_fractions hx
  let q := minpoly K⟮x⟯ u
  let p := IsLocalization.integerNormalization K[X]⁰ q
  refine ⟨p, mt IsFractionRing.integerNormalization_eq_zero_iff.mp
    (minpoly.ne_zero (.of_finite _ _)), ?_, ?_⟩
  · obtain ⟨b, _, hb⟩ := IsLocalization.integerNormalization_spec K[X]⁰ q
    rw [← atGen_eval]
    change aeval u (p.map (algebraMap K[X] K⟮x⟯)) = 0
    rw [hb, Algebra.smul_def, map_mul, show aeval u q = 0 from minpoly.aeval _ _, mul_zero]
  · refine le_trans ?_ (minpoly.natDegree_le (A := K⟮x⟯) u)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    exact (IsFractionRing.coeff_integerNormalization_eq_zero_iff q i).mpr
      (coeff_eq_zero_of_natDegree_lt hi)

end Conjectures.CenterManuscripts.PlaneHighAux
