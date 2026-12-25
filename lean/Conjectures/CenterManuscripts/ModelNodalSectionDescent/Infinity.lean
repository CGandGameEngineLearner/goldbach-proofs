import Conjectures.CenterManuscripts.ModelNodalSectionDescent.InfinityDivisor
import Conjectures.CenterManuscripts.ModelGenericSingularLifts.LinearSysK
import Conjectures.CenterManuscripts.ModelGenericSingularLifts.Transcendence

/- The completeness argument is adapted from sariabell, commit eb74bfe74,
ModelGenericSingularLifts.LinearSysK, linearSysK_separates.
The formulas for the two rows are from ModelGenericSingularLifts.
We use the complete system at the poles, retaining their multiplicities. -/

open MvPolynomial IntermediateField Curve WithZero
open Conjectures.CenterManuscripts.ModelProjectionEquation
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
open Conjectures.CenterManuscripts.ModelGenericSingularLifts
noncomputable section
namespace Conjectures.CenterManuscripts.ModelNodalSectionDescent

private lemma algHom_map_aeval {R A B σ : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (e : A →ₐ[R] B) (v : σ → A) (p : MvPolynomial σ R) :
    e (aeval v p) = aeval (e ∘ v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p1 p2 ih1 ih2 => simp [ih1, ih2]
  | mul_X p1 i ih => simp [ih]


set_option maxHeartbeats 1800000 in
private lemma complete_system (cd : CurveData) (hl_one : one cd.l) :
    letI := planeCoord_isPrime cd.hl_absq
    letI : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
    ∃ E : Divisor KQ (PlaneFunc KQ (fE KQ cd.l)), 0 ≤ E ∧ E.deg = cd.n ∧
      genus KQ (PlaneFunc KQ (fE KQ cd.l)) = 1 ∧
      Submodule.span KQ (Set.range (cd.sig KQ cd.hl_absq)) = E.sections := by
  classical
  let _ := planeCoord_isPrime cd.hl_absq
  let _ : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
  let MK := PlaneFunc KQ (fE KQ cd.l)
  let sigM : Fin cd.n → MK := cd.sig KQ cd.hl_absq
  have hn3 : 3 ≤ cd.n := Conjectures.CenterManuscripts.PlaneOneDegree cd.l hl_one
  have hgenus_ne0 : genus KQ MK ≠ 0 := by
    intro hg0
    obtain ⟨P⟩ : Nonempty (Place KQ MK) := inferInstance
    obtain ⟨t, _, ht_pole, htop⟩ :=
      Curve.Place.Curve.exists_adjoin_eq_top_of_genus_eq_zero (x := P) hg0 P.deg_eq_one
    have ht_tr : Transcendental KQ t := by
      apply P.transcendental_of_ord_ne_zero
      have h1lt : (1 : ℤᵐ⁰) < P.1 t := by
        rw [ht_pole, ← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.mpr (by omega)
      exact (P.one_lt_valuation_iff.mp h1lt).ne
    let e : RatFunc KQ ≃ₐ[KQ] MK :=
      (RatFunc.algEquivOfTranscendental t ht_tr).trans
        ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
    apply hl_one.2.2
    refine ⟨e.symm (cd.coordX KQ cd.hl_absq), e.symm (cd.coordY KQ cd.hl_absq), ?_, ?_⟩
    · apply e.injective
      rw [map_zero]
      have hzero : aeval ![cd.coordX KQ cd.hl_absq, cd.coordY KQ cd.hl_absq] (fE KQ cd.l) = 0 :=
        (cd.evalPoly_eq_zero_iff KQ cd.hl_absq _).mpr dvd_rfl
      have h1 : aeval ![e.symm (cd.coordX KQ cd.hl_absq), e.symm (cd.coordY KQ cd.hl_absq)] (mpoly cd.l) =
          aeval ![e.symm (cd.coordX KQ cd.hl_absq), e.symm (cd.coordY KQ cd.hl_absq)] (fE KQ cd.l) := by
        simp only [fE, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
        rfl
      rw [h1]
      change e.toAlgHom (aeval ![e.symm (cd.coordX KQ cd.hl_absq), e.symm (cd.coordY KQ cd.hl_absq)] (fE KQ cd.l)) = 0
      rw [algHom_map_aeval e.toAlgHom]
      have hcomp : e.toAlgHom ∘ ![e.symm (cd.coordX KQ cd.hl_absq), e.symm (cd.coordY KQ cd.hl_absq)] =
          ![cd.coordX KQ cd.hl_absq, cd.coordY KQ cd.hl_absq] := by
        ext i; fin_cases i <;> simp
      rw [hcomp]
      exact hzero
    · intro hboth
      have hx : IsAlgebraic KQ (cd.coordX KQ cd.hl_absq) := by
        have := (isAlgebraic_algHom_iff e.toAlgHom e.injective).mpr hboth.1
        simpa using this
      have hy : IsAlgebraic KQ (cd.coordY KQ cd.hl_absq) := by
        have := (isAlgebraic_algHom_iff e.toAlgHom e.injective).mpr hboth.2
        simpa using this
      exact cd.coordXY_not_both_alg ⟨hx, hy⟩
  let S1 : Submodule KQ MK := cd.W KQ cd.hl_absq 1
  have hS1_eq_span : S1 = Submodule.span KQ (Set.range sigM) := by
    unfold S1 CurveData.W
    congr 1; ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ => ⟨j 0, by simpa using hj⟩, fun ⟨i, hi⟩ => ⟨fun _ => i, by simpa using hi⟩⟩
  have hS1_dim : Module.finrank KQ S1 = cd.n := by
    rw [cd.finrank_W_K 1 le_rfl, one_mul]
  have hS1_pos : 0 < Module.finrank KQ S1 := by rw [hS1_dim]; exact cd.n_pos
  obtain ⟨E0, hE0_bpf⟩ := Curve.Divisor.exists_isBasePointFree hS1_pos
  have h1_S1 : (1 : MK) ∈ S1 := cd.one_mem_W KQ cd.hl_absq 1
  have hE0_nonneg : 0 ≤ E0 := by
    intro P
    have h1 := hE0_bpf.le_sections h1_S1 P
    simp only [map_one] at h1
    exact WithZero.exp_le_exp.mp (by simpa using h1)
  obtain ⟨y0, hy0_S1, hy0_ne, hy0_val⟩ :=
    hE0_bpf.exists_forall_valuation_eq (Finset.finite_toSet E0.support)
  have hpoles_y0 : Curve.poles KQ y0 = E0 := by
    have hdiv_nonneg : 0 ≤ Curve.div KQ y0 + E0 :=
      (Curve.Divisor.mem_sections_iff_div_add_nonneg hy0_ne).mp (hE0_bpf.le_sections hy0_S1)
    ext P
    have hle_P : (Curve.poles KQ y0) P ≤ E0 P := by
      have h1 := hdiv_nonneg P
      simp only [Finsupp.add_apply, Finsupp.zero_apply, Curve.div_apply] at h1
      rw [poles_apply]
      have h0 := hE0_nonneg P
      simp only [Finsupp.zero_apply] at h0
      exact max_le (by omega) h0
    by_cases hP : P ∈ E0.support
    · have heq := hy0_val P hP
      have hpos : 0 < E0 P := lt_of_le_of_ne (hE0_nonneg P) (Ne.symm (Finsupp.mem_support_iff.mp hP))
      refine le_antisymm hle_P ?_
      by_contra hlt
      push Not at hlt
      have hord_ge : -(E0 P - 1) ≤ P.ord y0 := by
        rw [poles_apply] at hlt
        omega
      have hy0_sub : y0 ∈ (E0 - Finsupp.single P 1).sections := by
        rw [Curve.Divisor.mem_sections_iff_div_add_nonneg hy0_ne]
        intro Q
        by_cases hQP : Q = P
        · subst hQP; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
            Finsupp.zero_apply, Curve.div_apply]; omega
        · have := hdiv_nonneg Q
          simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP,
            sub_zero, Finsupp.zero_apply, Curve.div_apply] at this ⊢
          exact this
      have hval_le := hy0_sub P
      rw [heq, Finsupp.sub_apply, Finsupp.single_eq_same] at hval_le
      have hle_int := WithZero.exp_le_exp.mp hval_le
      omega
    · have h0 : E0 P = 0 := Finsupp.notMem_support_iff.mp hP
      rw [h0] at hle_P ⊢
      exact le_antisymm hle_P (poles_nonneg y0 P)
  have hE0_ne : E0 ≠ 0 := by
    intro h0
    have hle_dim : Module.finrank KQ S1 ≤ E0.ell := Submodule.finrank_mono hE0_bpf.le_sections
    rw [h0, Curve.Divisor.ell_zero, hS1_dim] at hle_dim
    omega
  have hy0_tr : Transcendental KQ y0 := by
    intro halg
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral halg.isIntegral
    have h0 : Curve.poles KQ y0 = 0 := by
      ext P
      rw [poles_apply, Finsupp.zero_apply]
      have hle1 : P.1 y0 ≤ 1 := by rw [← hc]; exact P.algebraMap_mem_ring c
      have hord : 0 ≤ P.ord y0 := P.valuation_le_one_iff.mp hle1
      omega
    rw [hpoles_y0] at h0
    exact hE0_ne h0
  have hE0_deg_le : E0.deg ≤ cd.n := by
    have hfin := (cd.finrank_le_n KQ cd.hl_absq hy0_S1 hy0_tr).2
    have hdeg_eq : E0.deg = Module.finrank KQ⟮y0⟯ MK := by
      rw [← hpoles_y0, Curve.deg_poles_eq_finrank]
    rw [hdeg_eq]
    exact_mod_cast hfin
  have hS1_le_ell : cd.n ≤ E0.ell := by
    rw [← hS1_dim]; exact Submodule.finrank_mono hE0_bpf.le_sections
  have hspec0 : E0.speciality = 0 := by
    by_contra hpos
    have hspec_pos : 0 < E0.speciality := Nat.pos_of_ne_zero hpos
    obtain ⟨ω, hω⟩ : ∃ ω : Ω[MK⁄KQ], ω ≠ 0 := ⟨diff KQ y0, hy0_tr.diff_ne_zero⟩
    have hcl := Curve.Divisor.clifford hω (D := E0) (by omega)
      (by rwa [← Curve.Divisor.speciality_eq_ell hω E0])
    omega
  have hrr := Curve.Divisor.ell_sub_speciality E0
  rw [hspec0] at hrr
  have hgenus1 : genus KQ MK = 1 := by omega
  have hE0_deg_eq : E0.deg = cd.n := by omega
  have hS1_eq_sec : S1 = E0.sections :=
    Submodule.eq_of_le_of_finrank_eq hE0_bpf.le_sections (by
      change Module.finrank KQ S1 = E0.ell; rw [hS1_dim]; omega)
  have hspan_eq : Submodule.span KQ (Set.range sigM) = E0.sections :=
    hS1_eq_span.symm.trans hS1_eq_sec

  exact ⟨E0,hE0_nonneg,hE0_deg_eq,hgenus1,hspan_eq⟩

private lemma genYL_sum_eq (cd : CurveData) :
    letI := planeCoord_isPrime cd.fL_irred
    cd.genYL = ∑ i : Fin cd.n,
      algebraMap cd.L (PlaneFunc cd.L (fE cd.L cd.l)) (genC cd (Fin.castAdd cd.n i)) *
        cd.sig cd.L cd.fL_irred i := by
  let _ := planeCoord_isPrime cd.fF_irred
  let _ := planeCoord_isPrime cd.fL_irred
  dsimp only [CurveData.genYL, CurveData.genY]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, cd.planeFuncMapEq_sig cd.fF_irred cd.fL_irred i]
  congr 1
  exact (planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)).commutes _

private lemma genZL_sum_eq (cd : CurveData) :
    letI := planeCoord_isPrime cd.fL_irred
    cd.genZL = ∑ i : Fin cd.n,
      algebraMap cd.L (PlaneFunc cd.L (fE cd.L cd.l)) (genC cd (Fin.natAdd cd.n i)) *
        cd.sig cd.L cd.fL_irred i := by
  let _ := planeCoord_isPrime cd.fF_irred
  let _ := planeCoord_isPrime cd.fL_irred
  dsimp only [CurveData.genZL, CurveData.genZ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, cd.planeFuncMapEq_sig cd.fF_irred cd.fL_irred i]
  congr 1
  exact (planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)).commutes _


set_option maxHeartbeats 1800000 in
theorem infinity (cd : CurveData) (hl : one cd.l) :
    letI := planeCoord_isPrime cd.fL_irred
    ∀ (p : MvPolynomial (Fin 2) cd.L) (k : ℕ), p.degreeOf 1 < cd.n →
      aeval ![cd.genYL,cd.genZL] p ∈ cd.W cd.L cd.fL_irred k → cd.n ≤ k → p.totalDegree ≤ k := by
  classical
  let _ := planeCoord_isPrime cd.hl_absq
  let _ := planeCoord_isPrime cd.fL_irred
  let _ : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
  let _ : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  intro p k hp hmem _
  obtain ⟨D,hn,hd,hg,hs⟩ := complete_system cd hl
  have hn3 : 3 ≤ cd.n := Conjectures.CenterManuscripts.PlaneOneDegree cd.l hl
  let φ := planeFuncMapEq cd.hl_absq cd.fL_irred (fE_map cd.l)
  have hdj : Boundary.Disjoint KQ cd.L φ.toRingHom := by
    intro ι _ a c h π
    exact linearDisjoint_frac_eq cd.hl_absq cd.fL_irred (fE_map cd.l) Finset.univ a c h π
  rw [genYL_sum_eq,genZL_sum_eq] at hmem
  refine Boundary.degree D hn (cd.sig KQ cd.hl_absq) hs ?_ ?_ (genC cd)
    (algebraicIndependent_genC_over_K cd) hd φ.toRingHom hdj ?_
    (x := cd.sig cd.L cd.fL_irred) (cd.planeFuncMapEq_sig cd.hl_absq cd.fL_irred)
    p k hp hmem
  · intro P
    apply Divisor.exists_mem_sections_valuation_eq _ P.deg_eq_one
    rw [hd,hg];omega
  · intro P Q
    apply Divisor.exists_mem_sections_valuation_eq _ Q.deg_eq_one
    simp only [map_sub,Divisor.deg_single,P.deg_eq_one,hd,hg]
    omega
  · intro a
    exact φ.commutes a

end Conjectures.CenterManuscripts.ModelNodalSectionDescent
