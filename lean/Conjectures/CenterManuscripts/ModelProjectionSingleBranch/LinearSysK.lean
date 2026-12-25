import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation
import Conjectures.CenterManuscripts.PlaneOneDegree
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H05LinearSys
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H06RiemannRoch
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H09Fibre
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H10Basic
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H16Monic

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionSingleBranch

open MvPolynomial IntermediateField Curve WithZero
open Conjectures.CenterManuscripts.ModelProjectionEquation
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore

private lemma bv_C_monomial {E : Type*} [Field E] (k : ℕ) (a : E) :
    Polynomial.Bivariate.equivMvPolynomial E (Polynomial.C (Polynomial.monomial k a)) =
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ k := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
  simp [Polynomial.Bivariate.equivMvPolynomial]

private lemma bv_symm_natDegree_eq_zero_of_degreeOf_eq_zero {E : Type*} [Field E]
    (p : MvPolynomial (Fin 2) E) (h0 : p.degreeOf 1 = 0) :
    ((Polynomial.Bivariate.equivMvPolynomial E).symm p).natDegree = 0 := by
  classical
  let bv := Polynomial.Bivariate.equivMvPolynomial E
  let q : Polynomial (Polynomial E) := bv.symm p
  have hp_eq : p = bv q := (bv.apply_symm_apply p).symm
  let r : Polynomial E := ∑ m ∈ p.support, Polynomial.monomial (m 0) (p.coeff m)
  have hr_eq : bv (Polynomial.C r) = p := by
    rw [p.as_sum]
    simp only [r, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [bv_C_monomial]
    have hm1_le : m 1 ≤ p.degreeOf 1 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm
    have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hm1_le)
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, hm1, pow_zero, mul_one]
  have hq_eq : q = Polynomial.C r := bv.injective (by rw [hr_eq]; exact hp_eq.symm)
  rw [show ((Polynomial.Bivariate.equivMvPolynomial E).symm p) = q from rfl, hq_eq,
    Polynomial.natDegree_C]

private lemma isFunctionField_of_plane_rel {E M : Type} [Field E] [PerfectField E] [Field M]
    [Algebra E M] {G : MvPolynomial (Fin 2) E} {x y : M}
    (hG : Irreducible G) (hdeg1 : G.degreeOf 1 ≠ 0)
    (hrel : ∀ p : MvPolynomial (Fin 2) E, aeval ![x, y] p = 0 ↔ G ∣ p)
    (htop : E⟮x, y⟯ = ⊤) :
    IsFunctionField E M := by
  have htrX : Transcendental E x := by
    intro halg
    rcases halg with ⟨P, hP_ne, hP_eval⟩
    have h0 : aeval ![x, y] (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) E) P) = 0 := by
      rw [← Polynomial.aeval_algHom_apply, aeval_X]; exact hP_eval
    obtain ⟨Q, hQ⟩ := (hrel _).mp h0
    have hdeg0 : (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) E) P).degreeOf 1 = 0 :=
      univariate_degreeOf_eq_zero 0 1 (by decide) P
    have hP_mv_ne : Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) E) P ≠ 0 := by
      intro hz
      apply hP_ne
      have h2 := congrArg (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial E)]) hz
      rw [map_zero, ← Polynomial.aeval_algHom_apply, aeval_X] at h2
      simpa using h2
    have hQ_ne : Q ≠ 0 := fun h => hP_mv_ne (by rw [hQ, h, mul_zero])
    let bv := Polynomial.Bivariate.equivMvPolynomial E
    have h1 : (bv.symm G).natDegree ≤ (bv.symm (G * Q)).natDegree := by
      rw [map_mul, Polynomial.natDegree_mul
        (fun h => hG.ne_zero (bv.symm.injective (by rwa [map_zero])))
        (fun h => hQ_ne (bv.symm.injective (by rwa [map_zero])))]
      omega
    have h2 : (bv.symm (G * Q)).natDegree = 0 := by
      rw [← hQ]; exact bv_symm_natDegree_eq_zero_of_degreeOf_eq_zero _ hdeg0
    have h3 : G.degreeOf 1 ≤ (bv.symm G).natDegree := by
      have := bv_degreeOf_1_le (bv.symm G)
      rwa [bv.apply_symm_apply] at this
    omega
  have hmodel : IsPlaneModel G x y := ⟨⟨hG, htrX, (hrel G).mpr dvd_rfl⟩, htop⟩
  exact hmodel.isFunctionField

lemma planeFunc_adjoin_eq_top {E : Type} [Field E] (cd : CurveData)
    (hf : Irreducible (fE E cd.l)) :
    letI := planeCoord_isPrime hf
    E⟮cd.coordX E hf, cd.coordY E hf⟯ = ⊤ := by
  let _ := planeCoord_isPrime hf
  let M := PlaneFunc E (fE E cd.l)
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (PlaneCoord E (fE E cd.l))) z
  have hmem_coord : ∀ c : PlaneCoord E (fE E cd.l),
      algebraMap (PlaneCoord E (fE E cd.l)) M c ∈ E⟮cd.coordX E hf, cd.coordY E hf⟯ := by
    intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← cd.evalPoly_eq_mk E hf p]
    unfold CurveData.evalPoly
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact IntermediateField.algebraMap_mem _ a
    | add p1 p2 ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
    | mul_X p1 i ih =>
      rw [map_mul, aeval_X]
      refine mul_mem ih ?_
      fin_cases i
      · exact IntermediateField.subset_adjoin E _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin E _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hb_ne : algebraMap (PlaneCoord E (fE E cd.l)) M b.1 ≠ 0 :=
    (IsLocalization.map_units M b).ne_zero
  have hz_eq : z = algebraMap (PlaneCoord E (fE E cd.l)) M a /
      algebraMap (PlaneCoord E (fE E cd.l)) M b.1 :=
    (eq_div_iff hb_ne).mpr hab
  rw [hz_eq]
  exact div_mem (hmem_coord a) (hmem_coord b.1)

lemma planeFunc_isFunctionField {E : Type} [Field E] [PerfectField E] [Algebra ℚ E]
    (cd : CurveData) (hf : Irreducible (fE E cd.l)) :
    letI := planeCoord_isPrime hf
    IsFunctionField E (PlaneFunc E (fE E cd.l)) := by
  let _ := planeCoord_isPrime hf
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have hdeg_pos : 1 ≤ (fE E cd.l).totalDegree := by
    rw [CurveData.totalDegree_fE (E := E) cd.l]; exact cd.n_pos
  have hdeg_or : (fE E cd.l).degreeOf 1 ≠ 0 ∨ (fE E cd.l).degreeOf 0 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0 : (fE E cd.l).totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro m hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hle0 : m 0 ≤ (fE E cd.l).degreeOf 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hm
      have hle1 : m 1 ≤ (fE E cd.l).degreeOf 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm
      omega
    omega
  have htop := planeFunc_adjoin_eq_top cd hf
  rcases hdeg_or with hd1 | hd0
  · exact isFunctionField_of_plane_rel hf hd1 (cd.evalPoly_eq_zero_iff E hf) htop
  · let sw : MvPolynomial (Fin 2) E := MvPolynomial.rename (Equiv.swap 0 1) (fE E cd.l)
    have hsw_irr : Irreducible sw := hf.map (MvPolynomial.renameEquiv E (Equiv.swap 0 1)).toMulEquiv
    have hsw_deg1 : sw.degreeOf 1 ≠ 0 := by
      intro h0
      apply hd0
      have hle : (fE E cd.l).degreeOf 0 ≤ 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun m hm => ?_
        have hm' : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m ∈ sw.support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap 0 1).injective]
          exact MvPolynomial.mem_support_iff.mp hm
        have h1 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m) 1 ≤ sw.degreeOf 1 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm'
        have hmd : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m) 1 = m 0 := by
          simpa using Finsupp.mapDomain_apply (f := Equiv.swap (0 : Fin 2) 1)
            (Equiv.swap (0 : Fin 2) 1).injective m 0
        rw [h0, hmd] at h1
        exact h1
      exact Nat.eq_zero_of_le_zero hle
    have hsw_rel : ∀ p : MvPolynomial (Fin 2) E,
        aeval ![cd.coordY E hf, cd.coordX E hf] p = 0 ↔ sw ∣ p := by
      intro p
      let p' := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p
      have hp_eq : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p' = p := by
        simp only [p', MvPolynomial.rename_rename]
        have hid : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by
          ext i; simp
        rw [hid, MvPolynomial.rename_id]
        rfl
      have haeval : aeval ![cd.coordY E hf, cd.coordX E hf] p =
          aeval ![cd.coordX E hf, cd.coordY E hf] p' := by
        simp only [p', MvPolynomial.aeval_rename]
        have hcomp : ![cd.coordX E hf, cd.coordY E hf] ∘ (Equiv.swap (0 : Fin 2) 1) =
            ![cd.coordY E hf, cd.coordX E hf] := by
          ext i; fin_cases i <;> rfl
        rw [hcomp]
      rw [haeval]
      change cd.evalPoly E hf p' = 0 ↔ sw ∣ p
      rw [cd.evalPoly_eq_zero_iff E hf p']
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨MvPolynomial.rename (Equiv.swap 0 1) q, ?_⟩
        rw [← hp_eq, hq, map_mul]
      · rintro ⟨q, hq⟩
        refine ⟨MvPolynomial.rename (Equiv.swap 0 1) q, ?_⟩
        simp only [p', hq, map_mul, sw, MvPolynomial.rename_rename]
        have hid : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by
          ext i; simp
        rw [hid, MvPolynomial.rename_id]
        rfl
    exact isFunctionField_of_plane_rel hsw_irr hsw_deg1 hsw_rel (by rwa [Set.pair_comm])

private lemma algHom_map_aeval {R A B σ : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (e : A →ₐ[R] B) (v : σ → A) (p : MvPolynomial σ R) :
    e (aeval v p) = aeval (e ∘ v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p1 p2 ih1 ih2 => simp [ih1, ih2]
  | mul_X p1 i ih => simp [ih]

private lemma add_mem_fibre' {K M : Type*} [Field K] [Field M] [Algebra K M]
    {P : Place K M} {x y : M} {a b : K}
    (hx : P ∈ fibre K x a) (hy : P ∈ fibre K y b) :
    P ∈ fibre K (x + y) (a + b) := by
  rw [mem_fibre] at hx hy ⊢
  rw [map_add, show x + y - (algebraMap K M a + algebraMap K M b) =
    (x - algebraMap K M a) + (y - algebraMap K M b) by ring]
  exact lt_of_le_of_lt (P.1.map_add _ _) (max_lt hx hy)

private lemma point_separation_of_elliptic {K M : Type*} [Field K] [IsAlgClosed K] [Field M]
    [Algebra K M] [IsFunctionField K M]
    {n : ℕ} (hn3 : 3 ≤ n) (hgenus1 : genus K M = 1)
    {E0 : Curve.Divisor K M} (hE0_deg : E0.deg = n)
    {sigM : Fin n → M}
    (hspan_eq : Submodule.span K (Set.range sigM) = E0.sections)
    {P1 P2 : Place K M} (hne : P1 ≠ P2)
    (hE1 : E0 P1 = 0) (hE2 : E0 P2 = 0)
    (hreg1 : ∀ i : Fin n, P1.1 (sigM i) ≤ 1)
    (hreg2 : ∀ i : Fin n, P2.1 (sigM i) ≤ 1) :
    ∃ i : Fin n, P1.value (sigM i) ≠ P2.value (sigM i) := by
  classical
  have hreg_S1 : ∀ (P : Place K M), (∀ i : Fin n, P.1 (sigM i) ≤ 1) →
      ∀ f ∈ E0.sections, P.1 f ≤ 1 := by
    intro P hreg f hf
    rw [← hspan_eq] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, rfl⟩; exact hreg i
    · simp
    · intro a b _ _ ha hb; exact le_trans (P.1.map_add a b) (max_le ha hb)
    · intro c a _ ha
      rw [Algebra.smul_def, map_mul]
      exact mul_le_one' (P.algebraMap_mem_ring c) ha
  let D1 : Curve.Divisor K M := E0 - Finsupp.single P1 1
  let D2 : Curve.Divisor K M := D1 - Finsupp.single P2 1
  have hD1_deg : D1.deg = (n : ℤ) - 1 := by
    simp [D1, hE0_deg, Place.deg_eq_one]
  have hD2_deg : D2.deg = (n : ℤ) - 2 := by
    simp [D2, hD1_deg, Place.deg_eq_one]; omega
  have hD1_ell : (D1.ell : ℤ) = (n : ℤ) - 1 := by
    have := Curve.Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := D1)
      (by rw [hgenus1, hD1_deg]; omega)
    rw [hgenus1, hD1_deg] at this; omega
  have hD2_ell : (D2.ell : ℤ) = (n : ℤ) - 2 := by
    have := Curve.Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := D2)
      (by rw [hgenus1, hD2_deg]; omega)
    rw [hgenus1, hD2_deg] at this; omega
  have hle_sec : D2.sections ≤ D1.sections :=
    Curve.Divisor.sections_mono (by intro P; by_cases h : P = P2 <;> simp [D2, h])
  have hlt_sec : D2.sections < D1.sections := by
    refine lt_of_le_of_ne hle_sec fun heq => ?_
    have : D2.ell = D1.ell := by
      change Module.finrank K D2.sections = Module.finrank K D1.sections
      rw [heq]
    omega
  obtain ⟨h, hh1, hh2⟩ := SetLike.exists_of_lt hlt_sec
  have hh_sec : h ∈ E0.sections :=
    Curve.Divisor.sections_mono (by intro P; by_cases h : P = P1 <;> simp [D1, h]) hh1
  have hh_P1_lt : P1.1 h < 1 := by
    have h1 := hh1 P1
    simp only [D1, Finsupp.sub_apply, hE1, Finsupp.single_eq_same, zero_sub] at h1
    exact lt_of_le_of_lt h1 (by simp)
  have hh_P2_eq : P2.1 h = 1 := by
    have h1 : P2.1 h ≤ 1 := by
      have := hh1 P2
      simp only [D1, Finsupp.sub_apply, hE2, Finsupp.single_eq_of_ne hne.symm, sub_zero] at this
      simpa using this
    by_contra hne1
    have hlt1 : P2.1 h < 1 := lt_of_le_of_ne h1 hne1
    apply hh2
    exact Curve.Divisor.mem_sections_sub_single hh1 (by
      simp only [D1, Finsupp.sub_apply, hE2, Finsupp.single_eq_of_ne hne.symm, sub_zero,
        WithZero.exp_zero]
      exact ne_of_lt hlt1)
  have hval1 : P1.value h = 0 := by
    have hm : P1 ∈ fibre K h 0 := by rw [mem_fibre]; simpa using hh_P1_lt
    exact ((Place.mem_fibre_iff P1).mp hm).2
  have hval2 : P2.value h ≠ 0 := by
    intro h0
    have hm : P2 ∈ fibre K h 0 := (Place.mem_fibre_iff P2).mpr ⟨le_of_eq hh_P2_eq, h0⟩
    have hlt : P2.1 h < 1 := by simpa [mem_fibre] using hm
    exact ne_of_lt hlt hh_P2_eq
  by_contra hall
  push Not at hall
  have heq_val : ∀ f ∈ E0.sections, P1.value f = P2.value f := by
    intro f hf
    rw [← hspan_eq] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, rfl⟩; exact hall i
    · have h01 : P1 ∈ fibre K (0 : M) 0 := by rw [mem_fibre]; simp
      have h02 : P2 ∈ fibre K (0 : M) 0 := by rw [mem_fibre]; simp
      rw [((Place.mem_fibre_iff P1).mp h01).2, ((Place.mem_fibre_iff P2).mp h02).2]
    · intro a b haS hbS ha hb
      have haS' : a ∈ E0.sections := hspan_eq ▸ haS
      have hbS' : b ∈ E0.sections := hspan_eq ▸ hbS
      have h1a : P1 ∈ fibre K a (P1.value a) := (Place.mem_fibre_iff P1).mpr ⟨hreg_S1 P1 hreg1 a haS', rfl⟩
      have h1b : P1 ∈ fibre K b (P1.value b) := (Place.mem_fibre_iff P1).mpr ⟨hreg_S1 P1 hreg1 b hbS', rfl⟩
      have h2a : P2 ∈ fibre K a (P2.value a) := (Place.mem_fibre_iff P2).mpr ⟨hreg_S1 P2 hreg2 a haS', rfl⟩
      have h2b : P2 ∈ fibre K b (P2.value b) := (Place.mem_fibre_iff P2).mpr ⟨hreg_S1 P2 hreg2 b hbS', rfl⟩
      have h1ab : P1 ∈ fibre K (a + b) (P1.value a + P1.value b) := add_mem_fibre' h1a h1b
      have h2ab : P2 ∈ fibre K (a + b) (P2.value a + P2.value b) := add_mem_fibre' h2a h2b
      rw [((Place.mem_fibre_iff P1).mp h1ab).2, ((Place.mem_fibre_iff P2).mp h2ab).2, ha, hb]
    · intro c a haS ha
      have haS' : a ∈ E0.sections := hspan_eq ▸ haS
      have h1a : P1 ∈ fibre K a (P1.value a) := (Place.mem_fibre_iff P1).mpr ⟨hreg_S1 P1 hreg1 a haS', rfl⟩
      have h2a : P2 ∈ fibre K a (P2.value a) := (Place.mem_fibre_iff P2).mpr ⟨hreg_S1 P2 hreg2 a haS', rfl⟩
      have h1c : P1 ∈ fibre K (algebraMap K M c) c := by rw [mem_fibre]; simp
      have h2c : P2 ∈ fibre K (algebraMap K M c) c := by rw [mem_fibre]; simp
      have h1ca : P1 ∈ fibre K (c • a) (c * P1.value a) := by
        rw [Algebra.smul_def]; exact mul_mem_fibre h1c h1a
      have h2ca : P2 ∈ fibre K (c • a) (c * P2.value a) := by
        rw [Algebra.smul_def]; exact mul_mem_fibre h2c h2a
      rw [((Place.mem_fibre_iff P1).mp h1ca).2, ((Place.mem_fibre_iff P2).mp h2ca).2, ha]
  exact hval2 (hval1 ▸ (heq_val h hh_sec).symm)

private lemma tangent_separation_of_elliptic {K M : Type*} [Field K] [IsAlgClosed K] [Field M]
    [Algebra K M] [IsFunctionField K M]
    {n : ℕ} (hn3 : 3 ≤ n) (hgenus1 : genus K M = 1)
    {E0 : Curve.Divisor K M} (hE0_deg : E0.deg = n)
    {sigM : Fin n → M}
    (hspan_eq : Submodule.span K (Set.range sigM) = E0.sections)
    {P : Place K M} (hEP : E0 P = 0)
    (hreg : ∀ i : Fin n, P.1 (sigM i) ≤ 1) :
    ∃ i : Fin n, P.ord (sigM i - algebraMap K M (P.value (sigM i))) = 1 := by
  classical
  let D1 : Curve.Divisor K M := E0 - Finsupp.single P 1
  let D2 : Curve.Divisor K M := E0 - Finsupp.single P 2
  have hD1_deg : D1.deg = (n : ℤ) - 1 := by simp [D1, hE0_deg, Place.deg_eq_one]
  have hD2_deg : D2.deg = (n : ℤ) - 2 := by simp [D2, hE0_deg, Place.deg_eq_one]
  have hD1_ell : (D1.ell : ℤ) = (n : ℤ) - 1 := by
    have := Curve.Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := D1)
      (by rw [hgenus1, hD1_deg]; omega)
    rw [hgenus1, hD1_deg] at this; omega
  have hD2_ell : (D2.ell : ℤ) = (n : ℤ) - 2 := by
    have := Curve.Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := D2)
      (by rw [hgenus1, hD2_deg]; omega)
    rw [hgenus1, hD2_deg] at this; omega
  have hle_sec : D2.sections ≤ D1.sections :=
    Curve.Divisor.sections_mono (by intro Q; by_cases hQP : Q = P <;> simp [D1, D2, hQP])
  have hlt_sec : D2.sections < D1.sections := by
    refine lt_of_le_of_ne hle_sec fun heq => ?_
    have : D2.ell = D1.ell := by
      change Module.finrank K D2.sections = Module.finrank K D1.sections
      rw [heq]
    omega
  obtain ⟨h, hh1, hh2⟩ := SetLike.exists_of_lt hlt_sec
  have hh_sec : h ∈ E0.sections :=
    Curve.Divisor.sections_mono (by intro Q; by_cases h : Q = P <;> simp [D1, h]) hh1
  have hh_P_le : P.1 h ≤ exp (-1 : ℤ) := by
    have := hh1 P; simpa [D1, hEP] using this
  have hh_P_gt : exp (-2 : ℤ) < P.1 h := by
    by_contra hle; push Not at hle; apply hh2
    intro Q
    by_cases hQP : Q = P
    · subst hQP; simpa [D2, hEP] using hle
    · have := hh1 Q; simpa [D1, D2, hQP] using this
  have hh_val0 : P.value h = 0 := by
    have hm : P ∈ fibre K h 0 := by
      rw [mem_fibre]; simpa using lt_of_le_of_lt hh_P_le (by simp)
    exact ((Place.mem_fibre_iff P).mp hm).2
  rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hh_sec
  rcases hh_sec with ⟨coeff, hcoeff⟩
  have hsum_val : ∑ i : Fin n, coeff i * P.value (sigM i) = 0 := by
    have hstep : ∀ s : Finset (Fin n),
        P ∈ fibre K (∑ i ∈ s, coeff i • sigM i) (∑ i ∈ s, coeff i * P.value (sigM i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, mem_fibre]; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine add_mem_fibre' ?_ ih
        rw [Algebra.smul_def]
        exact mul_mem_fibre (by rw [mem_fibre]; simp)
          ((Place.mem_fibre_iff P).mpr ⟨hreg a, rfl⟩)
    have hmem_sum := hstep Finset.univ
    rw [hcoeff] at hmem_sum
    exact (((Place.mem_fibre_iff P).mp hmem_sum).2).symm.trans hh_val0
  have hh_sub : h = ∑ i : Fin n, coeff i • (sigM i - algebraMap K M (P.value (sigM i))) := by
    rw [← hcoeff]
    have h1 : ∑ i : Fin n, coeff i • (sigM i - algebraMap K M (P.value (sigM i))) =
        (∑ i : Fin n, coeff i • sigM i) -
          algebraMap K M (∑ i : Fin n, coeff i * P.value (sigM i)) := by
      rw [Finset.sum_congr rfl fun i _ => smul_sub (coeff i) (sigM i) (algebraMap K M (P.value (sigM i))),
        Finset.sum_sub_distrib]
      congr 1
      simp only [Algebra.smul_def, map_sum, map_mul]
    rw [h1, hsum_val, map_zero, sub_zero]
  by_contra hall
  push Not at hall
  have hall_le : ∀ i : Fin n, P.1 (sigM i - algebraMap K M (P.value (sigM i))) ≤ exp (-2 : ℤ) := by
    intro i
    set d := sigM i - algebraMap K M (P.value (sigM i))
    by_cases hd0 : d = 0
    · rw [hd0, map_zero]; exact bot_le
    · have hd_lt1 : P.1 d < 1 := by
        have hm : P ∈ fibre K (sigM i) (P.value (sigM i)) :=
          (Place.mem_fibre_iff P).mpr ⟨hreg i, rfl⟩
        exact mem_fibre.mp hm
      have hord_pos : 0 < P.ord d := (P.valuation_lt_one_iff hd0).mp hd_lt1
      have hord_ne1 : P.ord d ≠ 1 := hall i
      have hord_ge2 : 2 ≤ P.ord d := by omega
      have hdiv_ord : 0 ≤ P.ord (d / P.uniformizer ^ 2) := by
        have hu_ne : P.uniformizer ≠ 0 := P.ne_zero_of_valuation_eq P.valuation_uniformizer
        change 0 ≤ P.1.ord (d / P.uniformizer ^ 2)
        rw [P.1.ord_div hd0 (pow_ne_zero 2 hu_ne), P.1.ord_pow P.uniformizer 2]
        have hu_ord : P.1.ord P.uniformizer = 1 := P.ord_uniformizer
        have hord_ge2' : 2 ≤ P.1.ord d := hord_ge2
        omega
      have hdiv_le : P.1 (d / P.uniformizer ^ 2) ≤ 1 := P.valuation_le_one_iff.mpr hdiv_ord
      rw [map_div₀, map_pow, P.valuation_uniformizer] at hdiv_le
      have hpow : (exp (-1 : ℤ)) ^ 2 = exp (-2 : ℤ) := by
        rw [← WithZero.exp_nsmul]; rfl
      rw [hpow] at hdiv_le
      have hne0 : (exp (-2 : ℤ) : ℤᵐ⁰) ≠ 0 := WithZero.exp_ne_zero
      have hmul : P.1 d / exp (-2 : ℤ) * exp (-2 : ℤ) ≤ 1 * exp (-2 : ℤ) :=
        mul_le_mul_of_nonneg_right hdiv_le (bot_le : (0 : ℤᵐ⁰) ≤ _)
      rwa [div_mul_cancel₀ _ hne0, one_mul] at hmul
  have hh_le2 : P.1 h ≤ exp (-2 : ℤ) := by
    rw [hh_sub]
    have hstep : ∀ s : Finset (Fin n),
        P.1 (∑ i ∈ s, coeff i • (sigM i - algebraMap K M (P.value (sigM i)))) ≤ exp (-2 : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine le_trans (P.1.map_add _ _) (max_le ?_ ih)
        rw [Algebra.smul_def, map_mul]
        calc P.1 (algebraMap K M (coeff a)) * P.1 (sigM a - algebraMap K M (P.value (sigM a)))
            ≤ 1 * exp (-2 : ℤ) := mul_le_mul' (P.algebraMap_mem_ring _) (hall_le a)
          _ = exp (-2 : ℤ) := one_mul _
    exact hstep Finset.univ
  exact not_lt_of_ge hh_le2 hh_P_gt

lemma linearSysK_separates (cd : CurveData) (hl_one : one cd.l) :
    letI := planeCoord_isPrime cd.hl_absq
    letI : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
    (∀ (P1 P2 : Place KQ (PlaneFunc KQ (fE KQ cd.l))), P1 ≠ P2 →
      (∀ i : Fin cd.n, P1.1 (cd.sig KQ cd.hl_absq i) ≤ 1) →
      (∀ i : Fin cd.n, P2.1 (cd.sig KQ cd.hl_absq i) ≤ 1) →
      ∃ i : Fin cd.n, P1.value (cd.sig KQ cd.hl_absq i) ≠ P2.value (cd.sig KQ cd.hl_absq i)) ∧
    (∀ (P : Place KQ (PlaneFunc KQ (fE KQ cd.l))),
      (∀ i : Fin cd.n, P.1 (cd.sig KQ cd.hl_absq i) ≤ 1) →
      ∃ i : Fin cd.n, P.ord (cd.sig KQ cd.hl_absq i -
        algebraMap KQ (PlaneFunc KQ (fE KQ cd.l)) (P.value (cd.sig KQ cd.hl_absq i))) = 1) := by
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
  have hreg_S1 : ∀ (P : Place KQ MK), (∀ i : Fin cd.n, P.1 (sigM i) ≤ 1) →
      ∀ f ∈ S1, P.1 f ≤ 1 := by
    intro P hreg f hf
    rw [hS1_eq_span] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, rfl⟩; exact hreg i
    · simp
    · intro a b _ _ ha hb; exact le_trans (P.1.map_add a b) (max_le ha hb)
    · intro c a _ ha
      rw [Algebra.smul_def, map_mul]
      exact mul_le_one' (P.algebraMap_mem_ring c) ha
  have hE0_zero_of_reg : ∀ P : Place KQ MK, (∀ i : Fin cd.n, P.1 (sigM i) ≤ 1) → E0 P = 0 := by
    intro P hreg
    obtain ⟨f, hfS1, _, hfval⟩ := hE0_bpf.exists_forall_valuation_eq (Set.finite_singleton P)
    have h1 := hreg_S1 P hreg f hfS1
    rw [hfval P rfl] at h1
    have hle0 : E0 P ≤ 0 := WithZero.exp_le_exp.mp (by simpa using h1)
    exact le_antisymm hle0 (hE0_nonneg P)
  refine ⟨fun P1 P2 hne hreg1 hreg2 =>
      point_separation_of_elliptic hn3 hgenus1 hE0_deg_eq hspan_eq hne
        (hE0_zero_of_reg P1 hreg1) (hE0_zero_of_reg P2 hreg2) hreg1 hreg2,
    fun P hreg =>
      tangent_separation_of_elliptic hn3 hgenus1 hE0_deg_eq hspan_eq
        (hE0_zero_of_reg P hreg) hreg⟩

end Conjectures.CenterManuscripts.ModelProjectionSingleBranch
