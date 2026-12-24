import Conjectures.CenterManuscripts.PlaneHighDecision.PlaneField
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial IntermediateField
open scoped Polynomial.Bivariate nonZeroDivisors

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

noncomputable def atGen (K : Type*) [Field K] [Algebra K F] (x : F) :
    K[X] →ₐ[K] K⟮x⟯ := aeval (AdjoinSimple.gen K x)

theorem atGen_val (x : F) (p : K[X]) : (atGen K x p : F) = aeval x p :=
  (aeval_algebraMap_apply F (AdjoinSimple.gen K x) p).symm

theorem atGen_inj {x : F} (hx : Transcendental K x) : Function.Injective (atGen K x) := by
  intro a b he
  apply transcendental_iff_injective.mp hx
  rw [← atGen_val, ← atGen_val, he]

theorem gen_fractions {x : F} (hx : Transcendental K x) :
    let _ := (atGen K x).toRingHom.toAlgebra
    IsFractionRing K[X] K⟮x⟯ := by
  let := (atGen K x).toRingHom.toAlgebra
  have : FaithfulSMul K[X] K⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective K[X] K⟮x⟯).mpr (atGen_inj hx)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨r, hr, s, hs, he⟩ := mem_adjoin_iff_div.mp z.prop
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval K x hr
  obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval K x hs
  refine ⟨p, q, Subtype.ext ?_⟩
  change (z : F) = (atGen K x p : F) / (atGen K x q : F)
  rw [atGen_val, atGen_val, hp, hq]
  exact he

theorem atGen_eval (x y : F) (p : K[X][Y]) :
    aeval y (p.map (atGen K x).toRingHom) = aevalAeval x y p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.map_add, map_add, ha, hb, map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
      map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    exact congrArg (fun a => a * y ^ n) (atGen_val x c)

theorem minimal_dvd {x y : F} (hx : Transcendental K x)
    {p q : K[X][Y]} (hi : Irreducible p)
    (hp : aevalAeval x y p = 0) (hq : aevalAeval x y q = 0) : p ∣ q := by
  have hn : p.natDegree ≠ 0 := by
    intro he
    rw [eq_C_of_natDegree_eq_zero he, aevalAeval_C] at hp
    exact hi.ne_zero ((eq_C_of_natDegree_eq_zero he).trans (by rw
      [show p.coeff 0 = 0 from (transcendental_iff_injective.mp hx)
        (hp.trans (map_zero _).symm), map_zero]))
  let := (atGen K x).toRingHom.toAlgebra
  have := gen_fractions hx
  have hh := ((hi.isPrimitive hn).irreducible_iff_irreducible_map_fraction_map
    (K := K⟮x⟯)).mp hi
  apply ((hi.isPrimitive hn).dvd_iff_fraction_map_dvd_fraction_map K⟮x⟯).mpr
  exact (hh.dvd_iff_aeval_eq_zero ((atGen_eval x y p).trans hp)).mp
    ((atGen_eval x y q).trans hq)

theorem irreducible_relation (x y : F) (p : K[X][Y]) (hp : p ≠ 0) (he : aevalAeval x y p = 0) :
    ∃ q : K[X][Y], Irreducible q ∧ q ∣ p ∧ aevalAeval x y q = 0 := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit u hu => exact ((hu.map (aevalAeval x y)).ne_zero he).elim
  | mul a i ha hi ih =>
    rw [map_mul, mul_eq_zero] at he
    rcases he with h | h
    · exact ⟨i, hi, dvd_mul_right _ _, h⟩
    · obtain ⟨q, hq, hd, hv⟩ := ih ha h
      exact ⟨q, hq, hd.trans (dvd_mul_left _ _), hv⟩

theorem swap_coeff (p : K[X][Y]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h : m = i <;> by_cases g : n = j <;>
        simp [coeff_monomial, h, g]

theorem coeff_bound (p : K[X][Y]) (i : ℕ) :
    (p.coeff i).natDegree ≤ (Bivariate.swap p).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← swap_coeff, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]

end Conjectures.CenterManuscripts.PlaneHighAux
