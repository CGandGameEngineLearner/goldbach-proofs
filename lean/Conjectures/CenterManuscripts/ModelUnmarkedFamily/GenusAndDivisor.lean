import Mathlib
import Conjectures.CenterManuscripts.PlaneOneDegree
import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedCore
import Conjectures.CenterManuscripts.PlaneHighDecision.Cover
import Conjectures.CenterManuscripts.PlaneHighDecision.ModelMap
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H05LinearSys
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H06RiemannRoch
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H09Fibre
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H10Basic
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H12Degree
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H16Monic

/- SPDX-License-Identifier: Apache-2.0
   Adapted from haor, ModelSectionProducts.GenusAndDivisor,
   goldbach-proofs d9a4ac908a49aa8f1637312de126c1ab962ec09a.
   This version shares MarkedCore with ModelProjectionEquation to avoid
   duplicate ModelPaddedExistenceCore declarations. The namespace is local
   to the unmarked family and the mathematics is unchanged. -/

noncomputable section

namespace Conjectures.CenterManuscripts.ModelUnmarkedFamily.Sections

open Curve IntermediateField Module MvPolynomial WithZero
open Conjectures.CenterManuscripts.PlaneHighAux
open Conjectures.CenterManuscripts.PlaneHighAux.SimplePole
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore

abbrev KField := AlgebraicClosure ℚ

lemma aeval_map_int_eq' {M : Type*} [CommRing M] [Algebra ℤ M] [Algebra KField M]
    (w : Fin 2 → M) (l : L) :
    MvPolynomial.aeval w (extK l) = MvPolynomial.aeval w (poly l) := by
  unfold extK
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom, MvPolynomial.aeval_eq_eval₂Hom,
    Subsingleton.elim ((algebraMap KField M).comp (Int.castRingHom KField)) (algebraMap ℤ M)]

lemma isIntegrallyClosedIn_K {M : Type} [Field M] [Algebra KField M] :
    IsIntegrallyClosedIn KField M :=
  IsIntegralClosure.mk (algebraMap KField M).injective fun {_} =>
    ⟨fun hx => isAlgebraic_K_eq_algebraMap hx.isAlgebraic,
      fun ⟨_, ha⟩ => ha ▸ isIntegral_algebraMap⟩

private lemma shortCurve_V_sq' (a₀ b₀ : KField) :
    V (shortCurve a₀ b₀).toAffine ^ 2 =
      U (shortCurve a₀ b₀).toAffine ^ 3 +
        algebraMap KField (shortCurve a₀ b₀).toAffine.FunctionField a₀ * U (shortCurve a₀ b₀).toAffine +
        algebraMap KField (shortCurve a₀ b₀).toAffine.FunctionField b₀ := by
  let E := (shortCurve a₀ b₀).toAffine
  have h := pair_rel E
  have ha1 : E.a₁ = 0 := rfl
  have ha2 : E.a₂ = 0 := rfl
  have ha3 : E.a₃ = 0 := rfl
  have ha4 : E.a₄ = a₀ := rfl
  have ha6 : E.a₆ = b₀ := rfl
  rw [ha1, ha2, ha3, ha4, ha6] at h
  simp only [map_add, map_mul, map_pow, map_zero, Polynomial.aeval_X, Polynomial.aeval_C,
    zero_mul, add_zero, sub_zero] at h
  exact h

private lemma finrank_elliptic_le_two (a₀ b₀ : KField) :
    let E := (shortCurve a₀ b₀).toAffine
    let u : E.FunctionField := U E
    let w : E.FunctionField := V E
    FiniteDimensional KField⟮u⟯ E.FunctionField ∧
      finrank KField⟮u⟯ E.FunctionField ≤ 2 ∧
      KField⟮u, w⟯ = ⊤ := by
  intro E u w
  have hpoly_mem : ∀ p : Polynomial KField, Polynomial.aeval u p ∈ KField⟮u⟯ := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [Polynomial.aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ c)
        (pow_mem (mem_adjoin_simple_self KField u) n)
  have hspan : Submodule.span KField⟮u⟯ ({(1 : E.FunctionField), w} : Set E.FunctionField) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a, b, d, _, hz⟩ := represent E z
    let c1 : KField⟮u⟯ := ⟨Polynomial.aeval u a / Polynomial.aeval u d,
      div_mem (hpoly_mem a) (hpoly_mem d)⟩
    let c2 : KField⟮u⟯ := ⟨Polynomial.aeval u b / Polynomial.aeval u d,
      div_mem (hpoly_mem b) (hpoly_mem d)⟩
    have hz_eq : z = c1 • (1 : E.FunctionField) + c2 • w := by
      rw [hz]
      change (Polynomial.aeval u a + Polynomial.aeval u b * w) / Polynomial.aeval u d =
        (Polynomial.aeval u a / Polynomial.aeval u d) * 1 +
          (Polynomial.aeval u b / Polynomial.aeval u d) * w
      ring
    rw [hz_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c1 (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ c2 (Submodule.subset_span (by simp)))
  have hfin : FiniteDimensional KField⟮u⟯ E.FunctionField :=
    Module.Finite.of_fg_top (by
      rw [← hspan]
      exact Submodule.fg_span (Set.toFinite _))
  have hle : finrank KField⟮u⟯ E.FunctionField ≤ 2 := by
    have h1 := finrank_span_le_card (R := KField⟮u⟯) ({(1 : E.FunctionField), w} : Set E.FunctionField)
    rw [hspan, finrank_top] at h1
    exact h1.trans (by simpa using Finset.card_le_two)
  have htop : KField⟮u, w⟯ = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a, b, d, _, hz⟩ := represent E z
    have hmem_u : ∀ p : Polynomial KField, Polynomial.aeval u p ∈ KField⟮u, w⟯ := fun p =>
      IntermediateField.adjoin.mono KField {u} {u, w} (by simp) (hpoly_mem p)
    have hw : w ∈ KField⟮u, w⟯ := IntermediateField.subset_adjoin _ _ (by simp)
    rw [hz]
    exact div_mem (add_mem (hmem_u a) (mul_mem (hmem_u b) hw)) (hmem_u d)
  exact ⟨hfin, hle, htop⟩

private lemma elliptic_irred_eq (a₀ b₀ : KField)
    (hfin2 : finrank KField⟮U (shortCurve a₀ b₀).toAffine⟯ (shortCurve a₀ b₀).toAffine.FunctionField = 2) :
    let E := (shortCurve a₀ b₀).toAffine
    let GE : MvPolynomial (Fin 2) KField :=
      X 1 ^ 2 - (X 0 ^ 3 + C a₀ * X 0 + C b₀)
    IsIrreducibleEquation GE (U E) (V E) := by
  intro E GE
  have hu : Transcendental KField (U E) := trU E
  obtain ⟨hfin, _, htop⟩ := finrank_elliptic_le_two a₀ b₀
  have : IsFunctionField KField E.FunctionField := .of_finiteDimensional hu
  obtain ⟨G, hG⟩ := exists_isIrreducibleEquation hu (V E)
  have hGE_zero : aeval ![U E, V E] GE = 0 := by
    simp only [GE, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq := shortCurve_V_sq' a₀ b₀
    linear_combination hsq
  have hdvd : G ∣ GE := (hG.aeval_eq_zero_iff_dvd GE).mp hGE_zero
  have hGdeg : G.degreeOf 1 = 2 := by
    have h1 := hG.degreeOf_mul_finrank
    rw [htop, IntermediateField.finrank_top, mul_one, hfin2] at h1
    exact h1
  let e := Polynomial.Bivariate.equivMvPolynomial KField
  have heGE : e.symm GE =
      Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀) := by
    apply e.injective
    rw [e.apply_symm_apply]
    simp [GE, e, map_sub, map_add, map_mul, map_pow,
      Polynomial.Bivariate.equivMvPolynomial_X,
      Polynomial.Bivariate.equivMvPolynomial_C_X,
      Polynomial.Bivariate.equivMvPolynomial_C_C]
  have hlt_deg : (Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀) :
      Polynomial (Polynomial KField)).degree < (Polynomial.X ^ 2 : Polynomial (Polynomial KField)).degree := by
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_C_le.trans_lt (by decide)
  have hmonic : (e.symm GE).Monic := by
    rw [heGE]
    exact (Polynomial.monic_X_pow 2).sub_of_left hlt_deg
  have hnat_GE : (e.symm GE).natDegree = 2 := by
    rw [heGE, sub_eq_add_neg,
      Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg]),
      Polynomial.natDegree_X_pow]
  have hnat_G : (e.symm G).natDegree = 2 := by
    rw [← Polynomial.Bivariate.degreeOf_one_equivMvPolynomial, e.apply_symm_apply, hGdeg]
  obtain ⟨H, hH⟩ := hdvd
  have hmul : e.symm GE = e.symm G * e.symm H := by
    rw [hH, map_mul]
  have hGne : e.symm G ≠ 0 := fun h => by
    have := congrArg Polynomial.natDegree h
    simp [hnat_G] at this
  have hHne : e.symm H ≠ 0 := fun h => by
    rw [h, mul_zero] at hmul
    exact hmonic.ne_zero hmul
  have hnat_H : (e.symm H).natDegree = 0 := by
    have h1 := Polynomial.natDegree_mul hGne hHne
    rw [← hmul, hnat_GE, hnat_G] at h1
    omega
  have hlc : (e.symm G).leadingCoeff * (e.symm H).leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hmul]
    exact hmonic.leadingCoeff
  have hHu : IsUnit (e.symm H) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hnat_H]
    simp only [Polynomial.leadingCoeff, hnat_H] at hlc
    exact (isUnit_iff_exists_inv.mpr ⟨_, mul_comm _ _ |>.trans hlc⟩).map Polynomial.C
  have hHu' : IsUnit H := by
    have := hHu.map e.toRingEquiv.toRingHom
    simpa using this
  have hirr_GE : Irreducible GE := by
    rw [hH]
    exact (irreducible_mul_isUnit hHu').mpr hG.irreducible
  exact ⟨hirr_GE, hu, hGE_zero⟩

private lemma genus_le_one_of_weierstrass {M : Type} [Field M] [Algebra KField M]
    [IsFunctionField KField M] {a₀ b₀ : KField} {u w : M}
    (hu : Transcendental KField u)
    (h2 : finrank KField⟮u⟯ M = 2)
    (hGE : IsIrreducibleEquation
      (X 1 ^ 2 - (X 0 ^ 3 + C a₀ * X 0 + C b₀) : MvPolynomial (Fin 2) KField) u w)
    (hsq : w ^ 2 = u ^ 3 + algebraMap KField M a₀ * u + algebraMap KField M b₀) :
    genus KField M ≤ 1 := by
  classical
  have : IsIntegrallyClosedIn KField M := isIntegrallyClosedIn_K
  have hpoles_pos : 1 ≤ (poles KField u).support.card := by
    obtain ⟨P, hP⟩ := exists_one_lt_valuation_of_transcendental hu
    refine Finset.card_pos.mpr ⟨P, ?_⟩
    rw [Finsupp.mem_support_iff, poles_apply]
    have hord : P.ord u < 0 := P.one_lt_valuation_iff.mp hP
    omega
  let f : Polynomial KField :=
    Polynomial.X ^ 3 + Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀
  have hf_ne : f ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial KField => p.coeff 3) h0
    simp [f] at hc
  have hdeg_f : f.natDegree = 3 := by
    have hlt : (Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀ : Polynomial KField).degree <
        (Polynomial.X ^ 3 : Polynomial KField).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_mul_le _ _).trans_lt
          (by
            calc (Polynomial.C a₀).degree + (Polynomial.X : Polynomial KField).degree
                ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
              _ < 3 := by decide)
      · exact Polynomial.degree_C_le.trans_lt (by decide)
    rw [show f = Polynomial.X ^ 3 + (Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀) by
      simp [f, add_assoc], Polynomial.natDegree_add_eq_left_of_degree_lt hlt,
      Polynomial.natDegree_X_pow]
  have hsupp_props : ∀ P ∈ (divForm (diff KField u))⁺.support,
      P.1 u ≤ 1 ∧
      (divForm (diff KField u))⁺ P = 1 ∧
      P.value u ∈ f.roots.toFinset ∧
      ∀ Q : Place KField M, Q ∈ fibre KField u (P.value u) → Q = P := by
    intro P hP
    rw [Finsupp.mem_support_iff, posPart_def, Finsupp.sup_apply, Finsupp.zero_apply, divForm_apply] at hP
    have hord_pos : 0 < P.ordForm (diff KField u) := by omega
    have hu_reg : P.1 u ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hord_u : P.ord u < 0 := P.one_lt_valuation_iff.mp hgt
      have hord_d : P.ordForm (diff KField u) = P.ord u - 1 :=
        P.ordForm_diff_of_ord_ne_zero hord_u.ne
      omega
    let α : KField := P.value u
    have hP_fib : P ∈ fibre KField u α := P.mem_fibre_iff.mpr ⟨hu_reg, rfl⟩
    have hord_diff : P.ordForm (diff KField u) = P.ord (u - algebraMap KField M α) - 1 :=
      P.ordForm_diff_eq_ord_sub_value hu
    have hord_ge2 : 2 ≤ P.ord (u - algebraMap KField M α) := by omega
    let Dα : Divisor KField M := (Curve.div KField (u - algebraMap KField M α))⁺
    have hdeg_pos : Dα.deg = 2 := by
      dsimp only [Dα]
      rw [deg_posPart_div_sub_algebraMap, h2]
      norm_num
    have hsum_eq : ∑ Q ∈ Dα.support, Dα Q = 2 := by
      have h1' : Dα.deg = ∑ Q ∈ Dα.support, Dα Q * (Q.deg : ℤ) := by
        simp [Divisor.deg, Finsupp.weight_apply, Finsupp.sum, mul_comm]
      rw [hdeg_pos] at h1'
      simpa [Place.deg_eq_one] using h1'.symm
    have hP_supp : P ∈ Dα.support := by
      have hfe := fibre_eq hu α
      rw [← Finset.mem_coe, ← hfe]
      exact hP_fib
    have hP_val : Dα P = P.ord (u - algebraMap KField M α) := by
      dsimp only [Dα]
      rw [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply, Curve.div_apply]
      omega
    have hnonneg : ∀ Q : Place KField M, 0 ≤ Dα Q := fun Q => by
      dsimp only [Dα]
      rw [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply]
      exact le_max_right _ _
    have hP_le2 : P.ord (u - algebraMap KField M α) ≤ 2 := by
      rw [← hP_val, ← hsum_eq]
      exact Finset.single_le_sum (fun Q _ => hnonneg Q) hP_supp
    have hord_eq2 : P.ord (u - algebraMap KField M α) = 2 := by omega
    have hdiv_eq1 : (divForm (diff KField u))⁺ P = 1 := by
      rw [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply, divForm_apply]
      omega
    have huniq : ∀ Q : Place KField M, Q ∈ fibre KField u α → Q = P := by
      intro Q hQ
      have hQ_supp : Q ∈ Dα.support := by
        have hfe := fibre_eq hu α
        rw [← Finset.mem_coe, ← hfe]
        exact hQ
      by_contra hQP
      have hQ_pos : 0 < Dα Q := by
        have hne := Finsupp.mem_support_iff.mp hQ_supp
        have hge := hnonneg Q
        omega
      have h2sum : Dα P + Dα Q ≤ ∑ R ∈ Dα.support, Dα R := by
        have hsub : ({P, Q} : Finset _) ⊆ Dα.support := by
          intro R hR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl <;> assumption
        have hle_s := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun R _ _ => hnonneg R)
        rw [Finset.sum_pair (Ne.symm hQP)] at hle_s
        exact hle_s
      omega
    have hw_reg : P.1 w ≤ 1 := by
      have hsq_le : P.1 (w ^ 2) ≤ 1 := by
        rw [hsq]
        have h1' : P.1 (u ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hu_reg
        have h2' : P.1 (algebraMap KField M a₀ * u) ≤ 1 := by
          rw [map_mul]
          exact mul_le_one' (P.algebraMap_mem_ring a₀) hu_reg
        exact P.1.map_add_le (P.1.map_add_le h1' h2') (P.algebraMap_mem_ring b₀)
      rw [map_pow] at hsq_le
      by_contra hgt
      push Not at hgt
      have : (1 : ℤᵐ⁰) < P.1 w ^ 2 := one_lt_pow₀ hgt (by decide)
      exact not_lt_of_ge hsq_le this
    let β : KField := P.value w
    have hP_w : P ∈ fibre KField w β := P.mem_fibre_iff.mpr ⟨hw_reg, rfl⟩
    have hrel : β ^ 2 = α ^ 3 + a₀ * α + b₀ := by
      have hboth : P ∈ fibre KField (aeval ![u, w] (X 1 ^ 2 - (X 0 ^ 3 + C a₀ * X 0 + C b₀)))
          (eval ![α, β] (X 1 ^ 2 - (X 0 ^ 3 + C a₀ * X 0 + C b₀))) :=
        P.aeval_mem_fibre (Fin.forall_fin_two.2 ⟨hP_fib, hP_w⟩) _
      rw [hGE.aeval_eq_zero] at hboth
      have h0 : (0 : KField) = eval ![α, β] (X 1 ^ 2 - (X 0 ^ 3 + C a₀ * X 0 + C b₀)) :=
        fibre.unique (P.mem_fibre_iff.mpr ⟨by simp, by simp⟩) hboth
      simp only [map_sub, map_add, map_mul, map_pow, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
      linear_combination -h0
    have hβ0 : β = 0 := by
      have hev_neg : eval ![α, -β] (X 1 ^ 2 - (X 0 ^ 3 + C a₀ * X 0 + C b₀)) = 0 := by
        simp only [map_sub, map_add, map_mul, map_pow, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination hrel
      obtain ⟨Q, hQ⟩ := hGE.exists_mem_fibre hev_neg
      have hQP : Q = P := huniq Q (hQ 0)
      have hQw : P ∈ fibre KField w (-β) := hQP ▸ hQ 1
      have heqβ : β = -β := fibre.unique hP_w hQw
      have h2β : (2 : KField) * β = 0 := by linear_combination heqβ
      exact (mul_eq_zero.mp h2β).resolve_left two_ne_zero
    have hroot : α ∈ f.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot]
      simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [hβ0] at hrel
      linear_combination -hrel
    exact ⟨hu_reg, hdiv_eq1, hroot, huniq⟩
  have hcard_le : (divForm (diff KField u))⁺.support.card ≤ f.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun P => P.value u)
      (fun P hP => (hsupp_props P hP).2.2.1) ?_
    intro P hP Q hQ heq
    have hQ_reg := (hsupp_props Q hQ).1
    have hQ_fib : Q ∈ fibre KField u (P.value u) :=
      Q.mem_fibre_iff.mpr ⟨hQ_reg, heq.symm⟩
    exact ((hsupp_props P hP).2.2.2 Q hQ_fib).symm
  have hdeg_le : (divForm (diff KField u))⁺.deg ≤ 3 := by
    have h1' : (divForm (diff KField u))⁺.deg =
        ∑ P ∈ (divForm (diff KField u))⁺.support,
          (divForm (diff KField u))⁺ P * (P.deg : ℤ) := by
      simp [Divisor.deg, Finsupp.weight_apply, Finsupp.sum, mul_comm]
    rw [h1']
    have hsum1 : ∑ P ∈ (divForm (diff KField u))⁺.support,
        (divForm (diff KField u))⁺ P * (P.deg : ℤ) =
        ((divForm (diff KField u))⁺.support.card : ℤ) := by
      trans ∑ _P ∈ (divForm (diff KField u))⁺.support, (1 : ℤ)
      · refine Finset.sum_congr rfl fun P hP => ?_
        rw [(hsupp_props P hP).2.1, Place.deg_eq_one]
        norm_num
      · simp
    rw [hsum1]
    have hf_card : f.roots.toFinset.card ≤ 3 := by
      calc f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
        _ = 3 := hdeg_f
    exact_mod_cast hcard_le.trans hf_card
  have hrh := riemann_hurwitz hu
  rw [h2] at hrh
  omega

theorem elliptic_genus_le_one (a₀ b₀ : KField) :
    haveI : FiniteDimensional KField⟮U (shortCurve a₀ b₀).toAffine⟯
        (shortCurve a₀ b₀).toAffine.FunctionField :=
      (finrank_elliptic_le_two a₀ b₀).1
    haveI : IsFunctionField KField (shortCurve a₀ b₀).toAffine.FunctionField :=
      .of_finiteDimensional (trU (shortCurve a₀ b₀).toAffine)
    genus KField (shortCurve a₀ b₀).toAffine.FunctionField ≤ 1 := by
  classical
  let E := (shortCurve a₀ b₀).toAffine
  obtain ⟨hfin, hle, _⟩ := finrank_elliptic_le_two a₀ b₀
  have : IsFunctionField KField E.FunctionField := .of_finiteDimensional (trU E)
  have hpos : 0 < finrank KField⟮U E⟯ E.FunctionField := finrank_pos
  by_cases h1 : finrank KField⟮U E⟯ E.FunctionField = 1
  · have htop : KField⟮U E⟯ = ⊤ := finrank_eq_one_iff_eq_top.mp h1
    rw [genus_eq_zero_of_adjoin_eq_top (trU E) htop]
    omega
  · have h2 : finrank KField⟮U E⟯ E.FunctionField = 2 := by
      change finrank KField⟮U E⟯ E.FunctionField ≤ 2 at hle
      omega
    exact genus_le_one_of_weierstrass (trU E) h2 (elliptic_irred_eq a₀ b₀ h2) (shortCurve_V_sq' a₀ b₀)

private theorem exists_elliptic_chart_over_K' {l : L} (h1 : one l) :
    ∃ (a₀ b₀ : KField), (shortCurve a₀ b₀).IsElliptic ∧
      ∃ v : Fin 2 → (shortCurve a₀ b₀).toAffine.FunctionField,
        MvPolynomial.aeval v (poly l) = 0 ∧
        IntermediateField.adjoin KField (Set.range v) = ⊤ ∧
        ∃ i, Transcendental KField (v i) := by
  let p : PlaneRing KField := extK l
  have hp : Irreducible p := h1.1
  let I : Ideal (PlaneRing KField) := Ideal.span {p}
  have hIp : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have hI0 : I ≠ ⊥ := fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  let A := PlaneRing KField ⧸ I
  let F_K := FractionRing A
  have hn : ¬ obstructionCert KField F_K := by
    intro hc
    apply h1.2.1
    refine ⟨hp, ?_⟩
    have hpos : PlaneHighAux.positive l := ⟨I, hIp, hI0, rfl, hc⟩
    exact positive_sound hpos
  let g : PlaneRing KField →ₐ[KField] F_K :=
    (IsScalarTower.toAlgHom KField A F_K).comp (Ideal.Quotient.mkₐ KField I)
  let v0 : Fin 2 → F_K := fun i => g (MvPolynomial.X i)
  have hv0 : MvPolynomial.aeval v0 = g := by ext i; simp [v0]
  have hker : RingHom.ker (MvPolynomial.aeval (R := KField) v0) = Ideal.span {p} := by
    rw [hv0]
    ext a
    rw [RingHom.mem_ker]
    change algebraMap A F_K (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
    rw [map_eq_zero_iff _ (IsFractionRing.injective A F_K), Ideal.Quotient.eq_zero_iff_mem]
  have hgen : ∀ S : IntermediateField KField F_K, (∀ i, v0 i ∈ S) → S = ⊤ := by
    intro S hl
    have ha (a : A) : algebraMap A F_K a ∈ S := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      change g r ∈ S
      induction r using MvPolynomial.induction_on with
      | C c =>
        rw [← hv0, MvPolynomial.aeval_C]
        exact S.algebraMap_mem c
      | add r₁ r₂ h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
      | mul_X r i h => rw [map_mul]; exact S.mul_mem h (hl i)
    apply top_unique
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
    exact S.div_mem (ha a) (ha b)
  obtain ⟨i, hi⟩ := variable_transcendental p hp v0 hker
  have hpv : MvPolynomial.aeval v0 p = 0 := by
    change p ∈ RingHom.ker (MvPolynomial.aeval (R := KField) v0)
    rw [hker]
    exact Ideal.subset_span rfl
  have hdep : ¬ AlgebraicIndependent KField v0 := fun h =>
    hp.ne_zero ((algebraicIndependent_iff_injective_aeval.mp h) (hpv.trans (map_zero _).symm))
  have hfin : FiniteDimensional KField⟮v0 i⟯ F_K := finite_of_generators v0 hdep hgen i hi
  have hd : dimensionOne KField F_K := dim_of_finite hi
  obtain ⟨P⟩ := pole_exists hd hi
  have hg : ¬ ∃ x : F_K, P.leading 0 x := by
    rintro ⟨x, hx⟩
    have ht := P.generates_one hd hx KField⟮x⟯ (mem_adjoin_simple_self KField x)
    let e : RatFunc KField ≃ₐ[KField] F_K :=
      (RatFunc.algEquivOfTranscendental x (P.leading_transcendental hx)).trans
        ((IntermediateField.equivOfEq ht).trans IntermediateField.topEquiv)
    apply h1.2.2
    refine ⟨e.symm (v0 0), e.symm (v0 1), ?_, ?_⟩
    · apply e.injective
      rw [map_zero, ← aeval_map_int_eq']
      have hvec : (fun j : Fin 2 => e (![e.symm (v0 0), e.symm (v0 1)] j)) = v0 := by
        funext j; fin_cases j <;> simp
      have hcomp : MvPolynomial.aeval (R := KField)
          (fun j : Fin 2 => e (![e.symm (v0 0), e.symm (v0 1)] j)) =
          e.toAlgHom.comp (MvPolynomial.aeval ![e.symm (v0 0), e.symm (v0 1)]) := by
        ext j; simp
      change e.toAlgHom (MvPolynomial.aeval ![e.symm (v0 0), e.symm (v0 1)] p) = 0
      rw [← AlgHom.comp_apply, ← hcomp, hvec]
      exact hpv
    · rintro ⟨h0, h1'⟩
      have htr : Transcendental KField (e.symm (v0 i)) := fun ha =>
        hi ((isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).mp ha)
      fin_cases i
      · exact htr h0
      · exact htr h1'
  obtain ⟨x, y, hx, hy⟩ := (P.pole_cases hn).resolve_left hg
  obtain ⟨u, w, a₀, b₀, hu, hw, he⟩ := P.short_model hg hx hy
  have hell : (shortCurve a₀ b₀).IsElliptic := P.smooth hg hu hw he
  have hgen2 := P.generates_two hd hg hu hw
  let E₀ := (shortCurve a₀ b₀).toAffine
  have he2 : E₀.polynomial.eval₂ (Polynomial.aeval (R := KField) u).toRingHom w = 0 := by
    simp only [E₀, WeierstrassCurve.Affine.polynomial, shortCurve, Polynomial.eval₂_sub,
      Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, zero_mul, add_zero,
      sub_eq_zero]
    exact he
  let f0 : E₀.CoordinateRing →ₐ[KField] F_K :=
    AdjoinRoot.liftAlgHom E₀.polynomial (Polynomial.aeval u) w he2
  have hpoly0 (r : Polynomial KField) : f0 (algebraMap (Polynomial KField) E₀.CoordinateRing r) =
      Polynomial.aeval u r :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hfi : Function.Injective f0 := by
    apply (injective_iff_map_eq_zero f0).mpr
    intro b hb
    by_contra hbn
    obtain ⟨d, hdn, r, hr⟩ := clear_denom E₀ b hbn
    exact P.leading_transcendental hu ⟨d, hdn, by rw [← hpoly0, hr, map_mul, hb, zero_mul]⟩
  let f : E₀.FunctionField →ₐ[KField] F_K := IsFractionRing.liftAlgHom hfi
  have hfa (a : E₀.CoordinateRing) : f (algebraMap E₀.CoordinateRing E₀.FunctionField a) = f0 a :=
    IsFractionRing.lift_algebraMap (g := f0.toRingHom) hfi a
  have htop : f.fieldRange = ⊤ := by
    apply hgen2
    · exact ⟨_, (hfa (algebraMap (Polynomial KField) E₀.CoordinateRing Polynomial.X)).trans
        ((hpoly0 Polynomial.X).trans (Polynomial.aeval_X _))⟩
    · exact ⟨_, (hfa (AdjoinRoot.root E₀.polynomial)).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)⟩
  let ι : F_K ≃ₐ[KField] E₀.FunctionField :=
    (AlgEquiv.ofBijective f ⟨f.injective, AlgHom.fieldRange_eq_top.mp htop⟩).symm
  let v : Fin 2 → E₀.FunctionField := fun j => ι (v0 j)
  refine ⟨a₀, b₀, hell, v, ?_, ?_, i, ?_⟩
  · rw [← aeval_map_int_eq']
    have hcomp : MvPolynomial.aeval (R := KField) v = ι.toAlgHom.comp (MvPolynomial.aeval v0) := by
      ext j; simp [v]
    rw [hcomp, AlgHom.comp_apply, hv0]
    have hp0 : g p = 0 := by
      change algebraMap A F_K (Ideal.Quotient.mk I p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    rw [hp0, map_zero]
  · apply top_unique
    intro z _
    have hmem : ∀ a : A, ι (algebraMap A F_K a) ∈ IntermediateField.adjoin KField (Set.range v) := by
      intro a
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      change ι (g r) ∈ _
      induction r using MvPolynomial.induction_on with
      | C c =>
        rw [← hv0, MvPolynomial.aeval_C, AlgEquiv.commutes]
        exact IntermediateField.algebraMap_mem _ c
      | add r₁ r₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
      | mul_X r j h =>
        rw [map_mul, map_mul]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective A (ι.symm z)
    have hz : z = ι (algebraMap A F_K a) / ι (algebraMap A F_K b) := by
      rw [← map_div₀, hab, ι.apply_symm_apply]
    rw [hz]
    exact div_mem (hmem a) (hmem b)
  · intro ha
    exact hi ((isAlgebraic_algHom_iff ι.toAlgHom ι.injective).mp ha)

theorem planeModel_of_one {l : L} (h1 : one l) :
    ∃ (a₀ b₀ : KField) (_ : (shortCurve a₀ b₀).IsElliptic)
      (v : Fin 2 → (shortCurve a₀ b₀).toAffine.FunctionField),
      MvPolynomial.aeval v (poly l) = 0 ∧
      IntermediateField.adjoin KField (Set.range v) = ⊤ ∧
      IsPlaneModel (extK l) (v 0) (v 1) ∧
      (haveI : FiniteDimensional KField⟮U (shortCurve a₀ b₀).toAffine⟯
          (shortCurve a₀ b₀).toAffine.FunctionField := (finrank_elliptic_le_two a₀ b₀).1
       haveI : IsFunctionField KField (shortCurve a₀ b₀).toAffine.FunctionField :=
          .of_finiteDimensional (trU (shortCurve a₀ b₀).toAffine)
       genus KField (shortCurve a₀ b₀).toAffine.FunctionField = 1) ∧
      3 ≤ (poly l).totalDegree := by
  have hn3 : 3 ≤ (poly l).totalDegree := Conjectures.CenterManuscripts.PlaneOneDegree l h1
  obtain ⟨a₀, b₀, hEll, v, hzero, hfull, htr⟩ := exists_elliptic_chart_over_K' h1
  let E := (shortCurve a₀ b₀).toAffine
  let M := E.FunctionField
  have : FiniteDimensional KField⟮U E⟯ M := (finrank_elliptic_le_two a₀ b₀).1
  have : IsFunctionField KField M := .of_finiteDimensional (trU E)
  have hv_vec : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  have hzeroK : aeval ![v 0, v 1] (extK l) = 0 := by
    rw [hv_vec, aeval_map_int_eq']
    exact hzero
  have htr0 : Transcendental KField (v 0) := by
    intro ha
    obtain ⟨c, hc⟩ := isAlgebraic_K_eq_algebraMap ha
    have htr1 : Transcendental KField (v 1) := by
      obtain ⟨j, hj⟩ := htr
      fin_cases j
      · exact (hj ha).elim
      · exact hj
    let sw : MvPolynomial (Fin 2) KField := rename (Equiv.swap 0 1) (extK l)
    have hsw_eq : IsIrreducibleEquation sw (v 1) (v 0) :=
      ⟨h1.1.map (renameEquiv KField (Equiv.swap 0 1)), htr1, by
        rw [aeval_rename]
        have hcomp : ![v 1, v 0] ∘ (Equiv.swap (0 : Fin 2) 1) = ![v 0, v 1] := by
          funext i; fin_cases i <;> rfl
        rw [hcomp]
        exact hzeroK⟩
    have hvan : aeval ![v 1, v 0] (X 1 - C c : MvPolynomial (Fin 2) KField) = 0 := by
      simp [hc]
    have hdvd : sw ∣ (X 1 - C c : MvPolynomial (Fin 2) KField) :=
      (hsw_eq.aeval_eq_zero_iff_dvd _).mp hvan
    have hne : (X 1 - C c : MvPolynomial (Fin 2) KField) ≠ 0 := by
      intro h0
      have hc1 := congrArg (fun p : MvPolynomial (Fin 2) KField => p.coeff (Finsupp.single 1 1)) h0
      have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
        simpa using congrArg (fun d => d 1) h
      simp [coeff_X, coeff_C, h01] at hc1
    obtain ⟨q, hq⟩ := hdvd
    have hqne : q ≠ 0 := by
      rintro rfl; simp at hq; exact hne hq
    have hdeg_le : sw.totalDegree ≤ (X 1 - C c : MvPolynomial (Fin 2) KField).totalDegree := by
      rw [hq, totalDegree_mul_of_isDomain hsw_eq.irreducible.ne_zero hqne]
      omega
    have hdeg_sw : sw.totalDegree = (extK l).totalDegree := by
      refine le_antisymm (totalDegree_rename_le _ _) ?_
      have hback : rename (Equiv.swap (0 : Fin 2) 1) sw = extK l := by
        dsimp only [sw]
        rw [rename_rename]
        have hid : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id := by
          funext i; fin_cases i <;> rfl
        rw [hid, rename_id]
        rfl
      rw [← hback]
      exact totalDegree_rename_le _ _
    have hdeg1 : (X 1 - C c : MvPolynomial (Fin 2) KField).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    rw [hdeg_sw, totalDegree_extK] at hdeg_le
    omega
  have hadj : KField⟮v 0, v 1⟯ = ⊤ := by
    have hrg : Set.range v = {v 0, v 1} := by
      ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hrg]
    exact hfull
  have model : IsPlaneModel (extK l) (v 0) (v 1) :=
    ⟨⟨h1.1, htr0, hzeroK⟩, hadj⟩
  have hg_le : genus KField M ≤ 1 := elliptic_genus_le_one a₀ b₀
  have hg_ne0 : genus KField M ≠ 0 := by
    intro hg0
    obtain ⟨P⟩ : Nonempty (Place KField M) := inferInstance
    obtain ⟨t, _, ht_pole, htop⟩ :=
      Curve.Place.Curve.exists_adjoin_eq_top_of_genus_eq_zero (x := P) hg0 P.deg_eq_one
    have ht_tr : Transcendental KField t := by
      apply P.transcendental_of_ord_ne_zero
      have h1lt : (1 : ℤᵐ⁰) < P.1 t := by
        rw [ht_pole, ← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.mpr (by omega)
      exact (P.one_lt_valuation_iff.mp h1lt).ne
    let e : RatFunc KField ≃ₐ[KField] M :=
      (RatFunc.algEquivOfTranscendental t ht_tr).trans
        ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
    apply h1.2.2
    refine ⟨e.symm (v 0), e.symm (v 1), ?_, ?_⟩
    · apply e.injective
      rw [map_zero]
      have hmap : e.toAlgHom (aeval ![e.symm (v 0), e.symm (v 1)] (poly l)) =
          aeval ![v 0, v 1] (extK l) := by
        have h1' : aeval ![e.symm (v 0), e.symm (v 1)] (poly l) =
            aeval ![e.symm (v 0), e.symm (v 1)] (extK l) := (aeval_map_int_eq' _ l).symm
        rw [h1', comp_aeval_apply]
        have hvec : (fun i : Fin 2 => e.toAlgHom (![e.symm (v 0), e.symm (v 1)] i)) = ![v 0, v 1] := by
          funext i
          fin_cases i <;> simp
        exact congrArg (fun f => aeval f (extK l)) hvec
      exact hmap.trans hzeroK
    · intro hboth
      exact htr0 ((isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).mp hboth.1)
  have hg1 : genus KField M = 1 := by omega
  exact ⟨a₀, b₀, hEll, v, hzero, hfull, model, hg1, hn3⟩

def hyperplaneDivisor {M : Type} [Field M] [Algebra KField M] [IsFunctionField KField M]
    (v : Fin 2 → M) : Divisor KField M :=
  poles KField (v 0) ⊔ poles KField (v 1)

lemma hyperplaneDivisor_nonneg {M : Type} [Field M] [Algebra KField M] [IsFunctionField KField M]
    (v : Fin 2 → M) : 0 ≤ hyperplaneDivisor v :=
  le_sup_of_le_left (poles_nonneg (v 0))

lemma one_mem_hyperplaneDivisor {M : Type} [Field M] [Algebra KField M] [IsFunctionField KField M]
    (v : Fin 2 → M) : (1 : M) ∈ (hyperplaneDivisor v).sections := fun P => by
  rw [map_one, ← WithZero.exp_zero]
  exact WithZero.exp_le_exp.mpr (hyperplaneDivisor_nonneg v P)

lemma coord0_mem_hyperplaneDivisor {M : Type} [Field M] [Algebra KField M] [IsFunctionField KField M]
    (v : Fin 2 → M) : v 0 ∈ (hyperplaneDivisor v).sections :=
  Divisor.sections_mono le_sup_left (mem_sections_poles (v 0))

lemma coord1_mem_hyperplaneDivisor {M : Type} [Field M] [Algebra KField M] [IsFunctionField KField M]
    (v : Fin 2 → M) : v 1 ∈ (hyperplaneDivisor v).sections :=
  Divisor.sections_mono le_sup_right (mem_sections_poles (v 1))

private lemma totalDegree_shear_le (P : MvPolynomial (Fin 2) KField) (a : KField) :
    (aeval ![X 0 - C a * X 1, X 1] P : MvPolynomial (Fin 2) KField).totalDegree ≤ P.totalDegree := by
  have h1 : (X 0 - C a * X 1 : MvPolynomial (Fin 2) KField).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  have hsum : (aeval ![X 0 - C a * X 1, X 1] P : MvPolynomial (Fin 2) KField) =
      ∑ d ∈ P.support, C (P.coeff d) * (X 0 - C a * X 1) ^ (d 0) * X 1 ^ (d 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      MvPolynomial.algebraMap_eq, mul_assoc]
  rw [hsum]
  have htd_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) KField) (N : ℕ),
      (∀ d ∈ s, (f d).totalDegree ≤ N) → (∑ d ∈ s, f d).totalDegree ≤ N := by
    intro s f N
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert d s hd ih =>
      intro hall
      rw [Finset.sum_insert hd]
      exact (totalDegree_add _ _).trans (max_le
        (hall d (Finset.mem_insert_self d s))
        (ih fun d' hd' => hall d' (Finset.mem_insert_of_mem hd')))
  refine htd_sum _ _ _ fun d hd => ?_
  have hterm : (C (P.coeff d) * (X 0 - C a * X 1) ^ (d 0) * X 1 ^ (d 1) :
      MvPolynomial (Fin 2) KField).totalDegree ≤ d 0 + d 1 := by
    calc ((C (P.coeff d) : MvPolynomial (Fin 2) KField) * (X 0 - C a * X 1) ^ (d 0) * X 1 ^ (d 1)).totalDegree
        ≤ ((C (P.coeff d) : MvPolynomial (Fin 2) KField) * (X 0 - C a * X 1) ^ (d 0)).totalDegree +
            (X 1 ^ (d 1) : MvPolynomial (Fin 2) KField).totalDegree :=
          totalDegree_mul _ _
      _ ≤ (C (P.coeff d) : MvPolynomial (Fin 2) KField).totalDegree +
            ((X 0 - C a * X 1 : MvPolynomial (Fin 2) KField) ^ (d 0)).totalDegree + d 1 := by
          gcongr
          · exact totalDegree_mul _ _
          · simp
      _ ≤ 0 + d 0 * (X 0 - C a * X 1 : MvPolynomial (Fin 2) KField).totalDegree + d 1 := by
          gcongr
          · simp
          · exact totalDegree_pow _ _
      _ ≤ d 0 + d 1 := by nlinarith
  have hdle : d 0 + d 1 ≤ P.totalDegree := by
    have := le_totalDegree hd
    rwa [fin2_finsupp_sum] at this
  exact hterm.trans hdle

private lemma shear_irred (P : MvPolynomial (Fin 2) KField) (hP : Irreducible P) (a : KField) :
    Irreducible (aeval ![X 0 - C a * X 1, X 1] P : MvPolynomial (Fin 2) KField) := by
  let f : MvPolynomial (Fin 2) KField →ₐ[KField] MvPolynomial (Fin 2) KField :=
    aeval ![X 0 - C a * X 1, X 1]
  let g : MvPolynomial (Fin 2) KField →ₐ[KField] MvPolynomial (Fin 2) KField :=
    aeval ![X 0 + C a * X 1, X 1]
  have hfg : g.comp f = AlgHom.id KField _ := by
    ext i
    fin_cases i <;> simp [f, g]
  have hgf : f.comp g = AlgHom.id KField _ := by
    ext i
    fin_cases i <;> simp [f, g]
  let e : MvPolynomial (Fin 2) KField ≃ₐ[KField] MvPolynomial (Fin 2) KField :=
    AlgEquiv.ofAlgHom f g hgf hfg
  exact hP.map e.toRingEquiv

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial KField) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  change Polynomial.lcoeff KField n (∑ i ∈ s, f i) = _
  rw [map_sum]
  rfl

private lemma shear_coeff_top (P : MvPolynomial (Fin 2) KField) (a : KField) :
    let n := P.totalDegree
    let Ga : MvPolynomial (Fin 2) KField := aeval ![X 0 - C a * X 1, X 1] P
    let φ : Polynomial KField :=
      ∑ d ∈ P.support.filter (fun d => d 0 + d 1 = n),
        Polynomial.C (P.coeff d) * (-Polynomial.X) ^ (d 0)
    Ga.coeff (Finsupp.single 1 n) = φ.eval a := by
  intro n Ga φ
  have hev_Ga : (aeval ![(0 : Polynomial KField), Polynomial.X] Ga).coeff n =
      Ga.coeff (Finsupp.single 1 n) := by
    conv_lhs => rw [Ga.as_sum]
    rw [map_sum, poly_sum_coeff]
    have hterm : ∀ d ∈ Ga.support,
        (aeval ![(0 : Polynomial KField), Polynomial.X] (monomial d (Ga.coeff d))).coeff n =
          if d = Finsupp.single 1 n then Ga.coeff d else 0 := by
      intro d hd
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.algebraMap_eq]
      by_cases hd0 : d 0 = 0
      · rw [hd0, pow_zero, one_mul, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2
          rw [fin2_finsupp_eq d, hd0, h1]; simp
        · exfalso; apply h1
          have := congrArg (fun g : Fin 2 →₀ ℕ => g 1) h2
          simpa using this.symm
        · rfl
      · rw [zero_pow hd0, zero_mul, mul_zero, Polynomial.coeff_zero]
        split_ifs with h2
        · exfalso; apply hd0
          have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h2
          simpa using this
        · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  rw [← hev_Ga]
  have hcomp : aeval ![(0 : Polynomial KField), Polynomial.X] Ga =
      aeval ![-Polynomial.C a * Polynomial.X, Polynomial.X] P := by
    dsimp only [Ga]
    rw [← AlgHom.comp_apply]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hcomp]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, poly_sum_coeff]
  have htermP : ∀ d ∈ P.support,
      (aeval ![-Polynomial.C a * Polynomial.X, Polynomial.X] (monomial d (P.coeff d))).coeff n =
        if d 0 + d 1 = n then P.coeff d * (-a) ^ (d 0) else 0 := by
    intro d _
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.algebraMap_eq]
    have heq : Polynomial.C (P.coeff d) * ((-Polynomial.C a * Polynomial.X) ^ (d 0) *
        Polynomial.X ^ (d 1)) =
        Polynomial.C (P.coeff d * (-a) ^ (d 0)) * Polynomial.X ^ (d 0 + d 1) := by
      rw [mul_pow, pow_add, ← Polynomial.C_neg, ← Polynomial.C_pow, map_mul]
      ring
    rw [heq, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl
  rw [Finset.sum_congr rfl htermP, ← Finset.sum_filter]
  have heval_sum : φ.eval a = ∑ d ∈ P.support.filter (fun d => d 0 + d 1 = n),
      (Polynomial.C (P.coeff d) * (-Polynomial.X) ^ (d 0)).eval a := by
    change Polynomial.evalRingHom a φ = _
    dsimp only [φ]
    rw [map_sum]
    rfl
  rw [heval_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_X, Polynomial.eval_C]

private lemma top_poly_ne_zero {P : MvPolynomial (Fin 2) KField} (hP : P ≠ 0) :
    let n := P.totalDegree
    (∑ d ∈ P.support.filter (fun d => d 0 + d 1 = n),
      Polynomial.C (P.coeff d) * (-Polynomial.X) ^ (d 0) : Polynomial KField) ≠ 0 := by
  intro n h0
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_mem_eq_sup P.support hne (fun d => d.sum fun _ e => e)
  have hd₀_deg : d₀ 0 + d₀ 1 = n := by
    have : P.totalDegree = d₀.sum (fun _ e => e) := hmax
    rw [fin2_finsupp_sum] at this
    exact this.symm
  have hd₀_filt : d₀ ∈ P.support.filter (fun d => d 0 + d 1 = n) :=
    Finset.mem_filter.mpr ⟨hd₀, hd₀_deg⟩
  have hcoeff := congrArg (fun p : Polynomial KField => p.coeff (d₀ 0)) h0
  rw [Polynomial.coeff_zero, poly_sum_coeff] at hcoeff
  have hterm : ∀ d ∈ P.support.filter (fun d => d 0 + d 1 = n),
      (Polynomial.C (P.coeff d) * (-Polynomial.X) ^ (d 0)).coeff (d₀ 0) =
        if d = d₀ then P.coeff d * (-1 : KField) ^ (d 0) else 0 := by
    intro d hd
    have hd_deg : d 0 + d 1 = n := (Finset.mem_filter.mp hd).2
    have heq : Polynomial.C (P.coeff d) * (-Polynomial.X : Polynomial KField) ^ (d 0) =
        Polynomial.C (P.coeff d * (-1 : KField) ^ (d 0)) * Polynomial.X ^ (d 0) := by
      rw [show (-Polynomial.X : Polynomial KField) = Polynomial.C (-1 : KField) * Polynomial.X by simp,
        mul_pow, ← Polynomial.C_pow, map_mul]
      ring
    rw [heq, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      rw [fin2_finsupp_eq d, fin2_finsupp_eq d₀, h1, show d 1 = d₀ 1 by omega]
    · exfalso; apply h1
      rw [h2]
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ d₀] at hcoeff
  simp only [hd₀_filt, ↓reduceIte] at hcoeff
  have hcd₀ : P.coeff d₀ ≠ 0 := mem_support_iff.mp hd₀
  have hpow : (-1 : KField) ^ (d₀ 0) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hcd₀ hpow hcoeff

theorem deg_hyperplaneDivisor {M : Type} [Field M] [Algebra KField M]
    {l : L} {v : Fin 2 → M} (model : IsPlaneModel (extK l) (v 0) (v 1)) :
    letI : IsFunctionField KField M := model.isFunctionField
    (hyperplaneDivisor v).deg = ((poly l).totalDegree : ℤ) := by
  classical
  have : IsFunctionField KField M := model.isFunctionField
  let P_K := extK l
  let n := P_K.totalDegree
  have hn_eq : n = (poly l).totalDegree := totalDegree_extK l
  let φ : Polynomial KField :=
    ∑ d ∈ P_K.support.filter (fun d => d 0 + d 1 = n),
      Polynomial.C (P_K.coeff d) * (-Polynomial.X) ^ (d 0)
  have hφ_ne : φ ≠ 0 := top_poly_ne_zero model.irreducible.ne_zero
  let S : Finset (Place KField M) := (poles KField (v 0)).support ∪ (poles KField (v 1)).support
  let badSet : Finset KField :=
    insert 0 (φ.roots.toFinset ∪ S.image (fun P => -P.value (v 0 / v 1)))
  obtain ⟨a, ha_not⟩ := Infinite.exists_notMem_finset badSet
  have ha0 : a ≠ 0 := fun h => ha_not (by simp [badSet, h])
  have ha_root : φ.eval a ≠ 0 := by
    intro h0
    apply ha_not
    refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hφ_ne).mpr h0)
  have ha_S : ∀ P ∈ S, a ≠ -P.value (v 0 / v 1) := by
    intro P hP hEq
    apply ha_not
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨P, hP, hEq.symm⟩
  let ua : M := v 0 + algebraMap KField M a * v 1
  have hpoles_eq : poles KField ua = hyperplaneDivisor v := by
    ext P
    simp only [hyperplaneDivisor, Finsupp.sup_apply]
    by_cases hPS : P ∈ S
    · have hval_a : P.1 (algebraMap KField M a) = 1 := P.2.2 a ha0
      have hval_av1 : P.1 (algebraMap KField M a * v 1) = P.1 (v 1) := by
        rw [map_mul, hval_a, one_mul]
      have hval_ua : P.1 ua = max (P.1 (v 0)) (P.1 (v 1)) := by
        by_cases hcmp : P.1 (v 0) = P.1 (v 1)
        · have hv0_gt : 1 < P.1 (v 0) := by
            rcases Finset.mem_union.mp hPS with h0 | h1'
            · rw [Finsupp.mem_support_iff, poles_apply] at h0
              exact P.one_lt_valuation_iff.mpr (by omega)
            · rw [Finsupp.mem_support_iff, poles_apply] at h1'
              rw [hcmp]
              exact P.one_lt_valuation_iff.mpr (by omega)
          have hv1_gt : 1 < P.1 (v 1) := hcmp ▸ hv0_gt
          have hv1_ne : v 1 ≠ 0 := by
            intro h0; rw [h0, map_zero] at hv1_gt; exact not_lt_of_ge zero_le hv1_gt
          have hq_val : P.1 (v 0 / v 1) = 1 := by
            rw [map_div₀, hcmp, div_self (ne_of_gt (lt_trans zero_lt_one hv1_gt))]
          let c0 : KField := P.value (v 0 / v 1)
          have hsub_lt : P.1 (v 0 / v 1 - algebraMap KField M c0) < 1 :=
            P.mem_fibre_iff.mpr ⟨hq_val.le, rfl⟩
          have hc_ne : c0 + a ≠ 0 := by
            intro h0
            exact ha_S P hPS (by linear_combination h0)
          have hca_val : P.1 (algebraMap KField M (c0 + a)) = 1 := P.2.2 _ hc_ne
          have hsum_val : P.1 (v 0 / v 1 + algebraMap KField M a) = 1 := by
            have heq : v 0 / v 1 + algebraMap KField M a =
                algebraMap KField M (c0 + a) + (v 0 / v 1 - algebraMap KField M c0) := by
              rw [map_add]; ring
            have hlt : P.1 (v 0 / v 1 - algebraMap KField M c0) < P.1 (algebraMap KField M (c0 + a)) := by
              rw [hca_val]; exact hsub_lt
            rw [heq, P.1.map_add_eq_of_lt_left hlt, hca_val]
          have hua_eq : ua = (v 0 / v 1 + algebraMap KField M a) * v 1 := by
            dsimp only [ua]
            rw [add_mul, div_mul_cancel₀ _ hv1_ne, mul_comm (algebraMap KField M a)]
          rw [hua_eq, map_mul, hsum_val, one_mul, hcmp, max_self]
        · have hne : P.1 (v 0) ≠ P.1 (algebraMap KField M a * v 1) := by
            rwa [hval_av1]
          rw [show ua = v 0 + algebraMap KField M a * v 1 from rfl,
            P.1.map_add_of_distinct_val hne, hval_av1]
      have hord_eq : max (-P.ord ua) 0 = max (max (-P.ord (v 0)) 0) (max (-P.ord (v 1)) 0) := by
        have hgt : 1 < max (P.1 (v 0)) (P.1 (v 1)) := by
          rcases Finset.mem_union.mp hPS with h0 | h1'
          · rw [Finsupp.mem_support_iff, poles_apply] at h0
            exact lt_max_of_lt_left (P.one_lt_valuation_iff.mpr (by omega))
          · rw [Finsupp.mem_support_iff, poles_apply] at h1'
            exact lt_max_of_lt_right (P.one_lt_valuation_iff.mpr (by omega))
        have hua_gt : 1 < P.1 ua := hval_ua.symm ▸ hgt
        have hua_ord : P.ord ua < 0 := P.one_lt_valuation_iff.mp hua_gt
        have hcases : P.1 (v 0) ≤ P.1 (v 1) ∨ P.1 (v 1) ≤ P.1 (v 0) := le_total _ _
        rcases hcases with hle | hle
        · have hmax : P.1 ua = P.1 (v 1) := by rw [hval_ua, max_eq_right hle]
          have hv1_gt : 1 < P.1 (v 1) := hmax ▸ hua_gt
          have hv1_ord : P.ord (v 1) < 0 := P.one_lt_valuation_iff.mp hv1_gt
          have hord_ua_v1 : P.ord ua = P.ord (v 1) := P.1.ord_congr hmax
          have hv0_le : P.1 (v 0) ≤ exp (-P.ord (v 1)) := by
            have hv1_ne : v 1 ≠ 0 := by
              intro h0; rw [h0, map_zero] at hv1_gt; exact not_lt_of_ge zero_le hv1_gt
            exact (P.valuation_eq_exp_neg_ord hv1_ne) ▸ hle
          have hord0 : -P.ord (v 0) ≤ -P.ord (v 1) := by
            by_cases hv0_0 : v 0 = 0
            · simp [hv0_0]; omega
            · rw [P.valuation_eq_exp_neg_ord hv0_0, WithZero.exp_le_exp] at hv0_le
              exact hv0_le
          omega
        · have hmax : P.1 ua = P.1 (v 0) := by rw [hval_ua, max_eq_left hle]
          have hv0_gt : 1 < P.1 (v 0) := hmax ▸ hua_gt
          have hv0_ord : P.ord (v 0) < 0 := P.one_lt_valuation_iff.mp hv0_gt
          have hord_ua_v0 : P.ord ua = P.ord (v 0) := P.1.ord_congr hmax
          have hv1_le : P.1 (v 1) ≤ exp (-P.ord (v 0)) := by
            have hv0_ne : v 0 ≠ 0 := by
              intro h0; rw [h0, map_zero] at hv0_gt; exact not_lt_of_ge zero_le hv0_gt
            exact (P.valuation_eq_exp_neg_ord hv0_ne) ▸ hle
          have hord1 : -P.ord (v 1) ≤ -P.ord (v 0) := by
            by_cases hv1_0 : v 1 = 0
            · simp [hv1_0]; omega
            · rw [P.valuation_eq_exp_neg_ord hv1_0, WithZero.exp_le_exp] at hv1_le
              exact hv1_le
          omega
      simpa [poles_apply] using hord_eq
    · have h0 : P ∉ (poles KField (v 0)).support := fun h => hPS (Finset.mem_union_left _ h)
      have h1' : P ∉ (poles KField (v 1)).support := fun h => hPS (Finset.mem_union_right _ h)
      rw [Finsupp.notMem_support_iff] at h0 h1'
      have hle0 : P.1 (v 0) ≤ 1 := by
        rw [poles_apply] at h0
        exact P.valuation_le_one_iff.mpr (by omega)
      have hle1 : P.1 (v 1) ≤ 1 := by
        rw [poles_apply] at h1'
        exact P.valuation_le_one_iff.mpr (by omega)
      have hle_ua : P.1 ua ≤ 1 :=
        P.1.map_add_le hle0 (by rw [map_mul]; exact mul_le_one' (P.algebraMap_mem_ring a) hle1)
      have hua0 : poles KField ua P = 0 := by
        rw [poles_apply]
        have := P.valuation_le_one_iff.mp hle_ua
        omega
      rw [hua0, h0, h1', max_self]
  let Ga : MvPolynomial (Fin 2) KField := aeval ![X 0 - C a * X 1, X 1] P_K
  have hGa_irred : Irreducible Ga := shear_irred P_K model.irreducible a
  have hGa_zero : aeval ![ua, v 1] Ga = 0 := by
    dsimp only [Ga]
    rw [← AlgHom.comp_apply]
    have hcomp : (aeval ![ua, v 1]).comp (aeval ![X 0 - C a * X 1, X 1]) = aeval ![v 0, v 1] := by
      ext i
      fin_cases i
      · simp [ua]
      · simp
    rw [hcomp]
    exact model.aeval_eq_zero
  have hua_tr : Transcendental KField ua := by
    obtain ⟨P, hP⟩ := exists_one_lt_valuation_of_transcendental model.transcendental
    have hord0 : P.ord (v 0) < 0 := P.one_lt_valuation_iff.mp hP
    have hp_pos : 0 < poles KField ua P := by
      rw [hpoles_eq, hyperplaneDivisor, Finsupp.sup_apply, poles_apply]
      omega
    rw [poles_apply] at hp_pos
    exact P.transcendental_of_ord_ne_zero (by omega)
  have hadj_a : KField⟮ua, v 1⟯ = ⊤ := by
    apply top_unique
    rw [← model.adjoin_eq_top]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z (rfl | rfl)
    · have hv0_eq : v 0 = ua - algebraMap KField M a * v 1 := by dsimp only [ua]; ring
      rw [hv0_eq]
      exact sub_mem (IntermediateField.subset_adjoin _ _ (by simp))
        (mul_mem (IntermediateField.algebraMap_mem _ a) (IntermediateField.subset_adjoin _ _ (by simp)))
    · exact IntermediateField.subset_adjoin _ _ (by simp)
  have model_a : IsPlaneModel Ga ua (v 1) := ⟨⟨hGa_irred, hua_tr, hGa_zero⟩, hadj_a⟩
  have hdeg_Ga : Ga.degreeOf 1 = n := by
    have hle : Ga.degreeOf 1 ≤ n :=
      (degreeOf_le_totalDegree Ga 1).trans (totalDegree_shear_le P_K a)
    have hcoeff : Ga.coeff (Finsupp.single 1 n) ≠ 0 := by
      rw [shear_coeff_top P_K a]
      exact ha_root
    have hge : n ≤ Ga.degreeOf 1 := by
      have hmem : Finsupp.single 1 n ∈ Ga.support := mem_support_iff.mpr hcoeff
      simpa using monomial_le_degreeOf 1 hmem
    omega
  rw [← hpoles_eq, deg_poles_eq_finrank, model_a.finrank_eq_degreeOf, hdeg_Ga, hn_eq]

theorem sections_pow_eq_nsmul {M : Type} [Field M] [Algebra KField M] [IsFunctionField KField M]
    {D : Divisor KField M} (hg : genus KField M = 1) {n : ℕ}
    (hdeg : D.deg = n) (hn : 3 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → D.sections ^ k = (k • D).sections := by
  classical
  have : IsIntegrallyClosedIn KField M := isIntegrallyClosedIn_K
  have hD_bpf : D.IsBasePointFree D.sections :=
    Divisor.isBasePointFree_sections (by omega)
  have hsq : D.sections * D.sections = (2 • D).sections := by
    have hle : D.sections * D.sections ≤ (2 • D).sections :=
      Submodule.mul_le.2 fun f hf g hg' => by
        simpa [two_smul] using Divisor.mul_mem_sections hf hg'
    obtain ⟨P⟩ : Nonempty (Place KField M) := inferInstance
    let D' : Divisor KField M := D - Finsupp.single P 1
    have hD'_deg : D'.deg = (n : ℤ) - 1 := by
      simp [D', hdeg, Place.deg_eq_one]
    have hD'_bpf : D'.IsBasePointFree D'.sections :=
      Divisor.isBasePointFree_sections (by omega)
    have hmul' : D'.sections * D.sections = (D' + D).sections :=
      hD'_bpf.mul_sections (by omega)
    have hD'_le : D' ≤ D := by
      intro Q
      simp only [D', Finsupp.sub_apply]
      have hnonneg : (0 : ℤ) ≤ (Finsupp.single P (1 : ℤ)) Q := by
        rw [Finsupp.single_apply]
        split_ifs <;> omega
      omega
    have hsub1 : (D' + D).sections ≤ D.sections * D.sections := by
      rw [← hmul']
      exact Submodule.mul_le.mpr fun f hf g hg' =>
        Submodule.mul_mem_mul (Divisor.sections_mono hD'_le hf) hg'
    obtain ⟨f0, hf0_mem, hf0_val⟩ :=
      Divisor.exists_mem_sections_valuation_eq (D := D) (by omega) P.deg_eq_one
    have hf0_sq_mem : f0 * f0 ∈ D.sections * D.sections :=
      Submodule.mul_mem_mul hf0_mem hf0_mem
    have hf0_sq_not : f0 * f0 ∉ (D' + D).sections := by
      intro hmem
      have hleP := hmem P
      rw [map_mul, hf0_val, ← WithZero.exp_add] at hleP
      have hDDP : (D' + D) P = D P + D P - 1 := by
        simp only [D', Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same]
        omega
      rw [hDDP, WithZero.exp_le_exp] at hleP
      omega
    have hlt : (D' + D).sections < D.sections * D.sections :=
      lt_of_le_of_ne hsub1 (fun heq => hf0_sq_not (heq ▸ hf0_sq_mem))
    have : FiniteDimensional KField (2 • D).sections := inferInstance
    have : FiniteDimensional KField (D.sections * D.sections) :=
      Submodule.finiteDimensional_of_le hle
    have hfin_lt : finrank KField (D' + D).sections < finrank KField (D.sections * D.sections) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hell1 : ((D' + D).ell : ℤ) = 2 * (n : ℤ) - 1 := by
      have hd1 : (D' + D).deg = 2 * (n : ℤ) - 1 := by
        simp [hD'_deg, hdeg]; omega
      rw [Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (by omega), hd1, hg]
      omega
    have hell2 : ((2 • D).ell : ℤ) = 2 * (n : ℤ) := by
      have hd2 : (2 • D).deg = 2 * (n : ℤ) := by simp [hdeg]
      rw [Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (by omega), hd2, hg]
      omega
    have hfin_eq : finrank KField (2 • D).sections ≤ finrank KField (D.sections * D.sections) := by
      change (D' + D).ell < finrank KField (D.sections * D.sections) at hfin_lt
      change (2 • D).ell ≤ finrank KField (D.sections * D.sections)
      omega
    exact Submodule.eq_of_le_of_finrank_le hle hfin_eq
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      cases m' with
      | zero =>
        rw [pow_two]
        exact hsq
      | succ m'' =>
        have hm : 1 ≤ m'' + 2 := by omega
        have ihm := ih hm
        rw [pow_succ', ihm]
        have hdeg_diff : 2 * (genus KField M : ℤ) - 1 ≤ ((m'' + 2) • D).deg - D.deg := by
          simp only [map_nsmul, hdeg, nsmul_eq_mul, hg]
          push_cast
          nlinarith
        have hmul := hD_bpf.mul_sections hdeg_diff
        have hdiv_eq : D + (m'' + 2) • D = (m'' + 3) • D := by
          rw [add_comm, ← succ_nsmul]
        rw [hmul, hdiv_eq]

private lemma span_range_prod_eq_pow {M : Type} [Field M] [Algebra KField M]
    {n : ℕ} (b : Fin n → M) :
    ∀ k : ℕ, 1 ≤ k →
      Submodule.span KField (Set.range (fun j : Fin k → Fin n => ∏ i : Fin k, b (j i))) =
        (Submodule.span KField (Set.range b)) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [pow_one]
      congr 1
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j 0, by simp⟩
      · rintro ⟨i, rfl⟩
        exact ⟨fun _ => i, by simp⟩
    | succ m' =>
      have hm : 1 ≤ m' + 1 := by omega
      rw [pow_succ', ← ih hm, Submodule.span_mul_span]
      congr 1
      ext x
      simp only [Set.mem_range, Set.mem_mul]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨b (j 0), ⟨j 0, rfl⟩, ∏ i : Fin (m' + 1), b (j i.succ),
          ⟨fun i => j i.succ, rfl⟩, ?_⟩
        exact (Fin.prod_univ_succ (fun i => b (j i))).symm
      · rintro ⟨_, ⟨i0, rfl⟩, _, ⟨j', rfl⟩, rfl⟩
        refine ⟨Fin.cons i0 j', ?_⟩
        rw [Fin.prod_univ_succ]
        simp

theorem finrank_span_products {M : Type} [Field M] [Algebra KField M] [IsFunctionField KField M]
    {D : Divisor KField M} (hg : genus KField M = 1) {n : ℕ}
    (hdeg : D.deg = n) (hn : 3 ≤ n) (b : Fin n → M)
    (hspan : Submodule.span KField (Set.range b) = D.sections) :
    ∀ k : ℕ, 1 ≤ k →
      finrank KField (Submodule.span KField (Set.range (fun j : Fin k → Fin n => ∏ i : Fin k, b (j i)))) =
        k * n := by
  have : IsIntegrallyClosedIn KField M := isIntegrallyClosedIn_K
  intro k hk
  rw [span_range_prod_eq_pow b k hk, hspan, sections_pow_eq_nsmul hg hdeg hn k hk]
  have hdegk : (k • D).deg = (k : ℤ) * (n : ℤ) := by
    simp [hdeg]
  have hell : ((k • D).ell : ℤ) = (k : ℤ) * (n : ℤ) := by
    rw [Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (by nlinarith), hdegk, hg]
    omega
  change (k • D).ell = k * n
  exact_mod_cast hell

end Conjectures.CenterManuscripts.ModelUnmarkedFamily.Sections
