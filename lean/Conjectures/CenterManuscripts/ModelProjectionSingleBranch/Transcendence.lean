import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionSingleBranch

open MvPolynomial IntermediateField
open Conjectures.CenterManuscripts.ModelProjectionEquation

def embedKL (cd : CurveData) : KQ →ₐ[ℚ] cd.L :=
  IsAlgClosed.lift (M := cd.L)

lemma embedKL_injective (cd : CurveData) : Function.Injective (embedKL cd) :=
  (embedKL cd).toRingHom.injective

def genC (cd : CurveData) (j : Fin cd.m) : cd.L :=
  algebraMap cd.F cd.L (algebraMap cd.R cd.F (MvPolynomial.X j))

lemma algebraicIndependent_genC_over_Q (cd : CurveData) :
    AlgebraicIndependent ℚ (genC cd) := by
  rw [algebraicIndependent_iff]
  intro p hp
  have hinj1 : Function.Injective (algebraMap cd.R cd.F) := IsFractionRing.injective cd.R cd.F
  have hinj2 : Function.Injective (algebraMap cd.F cd.L) := (algebraMap cd.F cd.L).injective
  have heq : ∀ p : MvPolynomial (Fin cd.m) ℚ, MvPolynomial.aeval (genC cd) p =
      algebraMap cd.F cd.L (algebraMap cd.R cd.F p) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp only [aeval_C]
      change algebraMap ℚ cd.L a = algebraMap cd.F cd.L (algebraMap cd.R cd.F (algebraMap ℚ cd.R a))
      rw [← IsScalarTower.algebraMap_apply ℚ cd.R cd.F, ← IsScalarTower.algebraMap_apply ℚ cd.F cd.L]
    | add p1 p2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
    | mul_X p1 i ih => rw [map_mul, map_mul, map_mul, ih, aeval_X]; rfl
  rw [heq p] at hp
  exact hinj1 (hinj2 (hp.trans (map_zero _).symm) |>.trans (map_zero _).symm)

lemma algebraicIndependent_genC_over_K (cd : CurveData) :
    letI : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
    AlgebraicIndependent KQ (genC cd) := by
  classical
  letI : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ KQ cd.L := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ cd.L q = embedKL cd (algebraMap ℚ KQ q)
    exact ((embedKL cd).commutes q).symm
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  -- p is integral over R = MvPolynomial (Fin m) Q
  let ιR : cd.R →+* MvPolynomial (Fin cd.m) KQ := MvPolynomial.map (algebraMap ℚ KQ)
  letI : Algebra cd.R (MvPolynomial (Fin cd.m) KQ) := ιR.toAlgebra
  have hp_int : IsIntegral cd.R p := by
    rw [p.as_sum]
    refine IsIntegral.sum _ fun α _ => ?_
    rw [MvPolynomial.monomial_eq]
    refine IsIntegral.mul ?_ ?_
    · have hc_int : IsIntegral ℚ (p.coeff α) :=
        ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic (p.coeff α)).isIntegral
      rcases hc_int with ⟨q, hq_monic, hq_eval⟩
      refine ⟨q.map (MvPolynomial.C : ℚ →+* cd.R), hq_monic.map _, ?_⟩
      have h1 := congrArg (MvPolynomial.C : KQ →+* MvPolynomial (Fin cd.m) KQ) hq_eval
      rw [map_zero] at h1
      rw [Polynomial.eval₂_map, ← h1]
      rw [Polynomial.hom_eval₂]
      refine Polynomial.eval₂_congr ?_ rfl rfl
      exact RingHom.ext fun a => by
        change MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.C a) =
          MvPolynomial.C (algebraMap ℚ KQ a)
        exact MvPolynomial.map_C _ _
    · have hmem : (α.prod fun n e => (MvPolynomial.X n : MvPolynomial (Fin cd.m) KQ) ^ e) =
          algebraMap cd.R (MvPolynomial (Fin cd.m) KQ)
            (α.prod fun n e => (MvPolynomial.X n : cd.R) ^ e) := by
        change _ = MvPolynomial.map (algebraMap ℚ KQ) _
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp
      rw [hmem]
      exact isIntegral_algebraMap
  -- Pick a nonzero polynomial P over R of minimal degree vanishing at p, so P.coeff 0 != 0
  have hex : ∃ n : ℕ, ∃ P : Polynomial cd.R, P ≠ 0 ∧ P.natDegree = n ∧ Polynomial.aeval p P = 0 := by
    rcases hp_int with ⟨P, hP_monic, hP_eval⟩
    exact ⟨P.natDegree, P, hP_monic.ne_zero, rfl, hP_eval⟩
  let n0 := Nat.find hex
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hex
  have hP0_ne : P.coeff 0 ≠ 0 := by
    intro h0
    have hdiv : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr h0
    rcases hdiv with ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := fun h => hP_ne (by rw [hQ, h, mul_zero])
    have hQ_deg : Q.natDegree < n0 := by
      have hdeg := Polynomial.natDegree_X_mul hQ_ne
      rw [← hQ, hP_deg] at hdeg
      omega
    have hQ_eval : Polynomial.aeval p Q = 0 := by
      rw [hQ, map_mul, Polynomial.aeval_X] at hP_eval
      exact (mul_eq_zero.mp hP_eval).resolve_left hp0
    exact Nat.find_min hex hQ_deg ⟨Q, hQ_ne, rfl, hQ_eval⟩
  -- Apply aeval (genC cd) to Polynomial.aeval p P = 0
  have hconst : MvPolynomial.aeval (genC cd) (P.coeff 0) = 0 := by
    have h1 := congrArg (MvPolynomial.aeval (genC cd) : MvPolynomial (Fin cd.m) KQ →ₐ[KQ] cd.L) hP_eval
    rw [map_zero] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h1
    rw [map_sum] at h1
    have hsum : ∑ i ∈ Finset.range (P.natDegree + 1),
        (MvPolynomial.aeval (genC cd)) (algebraMap cd.R (MvPolynomial (Fin cd.m) KQ) (P.coeff i) * p ^ i) =
        (MvPolynomial.aeval (genC cd)) (algebraMap cd.R (MvPolynomial (Fin cd.m) KQ) (P.coeff 0)) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        rw [map_mul, map_pow, hp, zero_pow hi0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
    rw [hsum] at h1
    change MvPolynomial.aeval (genC cd) (MvPolynomial.map (algebraMap ℚ KQ) (P.coeff 0)) = 0 at h1
    rwa [MvPolynomial.aeval_map_algebraMap] at h1
  exact hP0_ne ((algebraicIndependent_iff.mp (algebraicIndependent_genC_over_Q cd)) (P.coeff 0) hconst)

lemma linearIndependent_genC_left (cd : CurveData) :
    letI : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
    LinearIndependent KQ (fun i : Fin cd.n => genC cd (Fin.castAdd cd.n i)) := by
  letI : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let P : MvPolynomial (Fin cd.m) KQ := ∑ k : Fin cd.n, MvPolynomial.C (g k) * MvPolynomial.X (Fin.castAdd cd.n k)
  have hP0 : MvPolynomial.aeval (genC cd) P = 0 := by
    simp only [P, map_sum, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]
    exact hg
  have hPzero : P = 0 := (algebraicIndependent_iff.mp (algebraicIndependent_genC_over_K cd)) P hP0
  have hc := congrArg (fun q : MvPolynomial (Fin cd.m) KQ => q.coeff (Finsupp.single (Fin.castAdd cd.n i) 1)) hPzero
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X',
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro k _ hki
    have hne : Finsupp.single (Fin.castAdd cd.n k) 1 ≠ Finsupp.single (Fin.castAdd cd.n i) 1 := by
      intro h; apply hki
      have h1 := congrArg (fun f : Fin cd.m →₀ ℕ => f (Fin.castAdd cd.n k)) h
      simp only [Finsupp.single_eq_same] at h1
      by_contra hne_k
      have hne_c : Fin.castAdd cd.n k ≠ Fin.castAdd cd.n i := fun he => hne_k (Fin.castAdd_injective cd.n cd.n he)
      rw [Finsupp.single_eq_of_ne hne_c] at h1
      exact one_ne_zero h1
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma transcendental_of_algebraicIndependent_compl {k Ω ι : Type*}
    [Field k] [Field Ω] [Algebra k Ω] {v : ι → Ω}
    (hind : AlgebraicIndependent k v) (i0 : ι) :
    let E := IntermediateField.adjoin k (v '' {j | j ≠ i0})
    Transcendental E (v i0) := by
  classical
  intro E halg
  rcases halg with ⟨P, hP_ne, hP_eval⟩
  -- Express each coefficient of P as N_d / Q_d where N_d, Q_d are polynomials in v '' {j | j != i0}
  have hmem_E : ∀ e : E, ∃ N Q : MvPolynomial ι k,
      (∀ j ∈ N.vars, j ≠ i0) ∧ (∀ j ∈ Q.vars, j ≠ i0) ∧
      MvPolynomial.aeval v Q ≠ 0 ∧ (e : Ω) = MvPolynomial.aeval v N / MvPolynomial.aeval v Q := by
    intro ⟨e, he⟩
    let S : Set Ω := {x | ∃ N Q : MvPolynomial ι k,
      (∀ j ∈ N.vars, j ≠ i0) ∧ (∀ j ∈ Q.vars, j ≠ i0) ∧
      MvPolynomial.aeval v Q ≠ 0 ∧ x = MvPolynomial.aeval v N / MvPolynomial.aeval v Q}
    let Fsub : IntermediateField k Ω :=
      { toAddSubmonoid :=
          ⟨⟨S, by
              rintro _ _ ⟨N1, Q1, hN1, hQ1, h1, rfl⟩ ⟨N2, Q2, hN2, hQ2, h2, rfl⟩
              refine ⟨N1 * Q2 + N2 * Q1, Q1 * Q2, ?_, ?_, by rw [map_mul]; exact mul_ne_zero h1 h2, ?_⟩
              · intro j hj
                rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hj) with hj1 | hj2
                · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj1) with ha | hb
                  · exact hN1 j ha
                  · exact hQ2 j hb
                · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj2) with ha | hb
                  · exact hN2 j ha
                  · exact hQ1 j hb
              · intro j hj
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj) with ha | hb
                · exact hQ1 j ha
                · exact hQ2 j hb
              · rw [map_add, map_mul, map_mul, map_mul]; field_simp [h1, h2]⟩,
            ⟨0, 1, by simp, by simp, by simp, by simp⟩⟩
        mul_mem' := by
          rintro _ _ ⟨N1, Q1, hN1, hQ1, h1, rfl⟩ ⟨N2, Q2, hN2, hQ2, h2, rfl⟩
          refine ⟨N1 * N2, Q1 * Q2, ?_, ?_, by rw [map_mul]; exact mul_ne_zero h1 h2, ?_⟩
          · intro j hj
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj) with ha | hb
            · exact hN1 j ha
            · exact hN2 j hb
          · intro j hj
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj) with ha | hb
            · exact hQ1 j ha
            · exact hQ2 j hb
          · rw [map_mul, map_mul, mul_div_mul_comm]
        one_mem' := ⟨1, 1, by simp, by simp, by simp, by simp⟩
        algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp, by simp, by simp⟩
        inv_mem' := by
          rintro _ ⟨N, Q, hN, hQ, h0, rfl⟩
          by_cases hN0 : MvPolynomial.aeval v N = 0
          · refine ⟨0, 1, by simp, by simp, by simp, ?_⟩
            rw [hN0, zero_div, inv_zero, map_zero, map_one, zero_div]
          · exact ⟨Q, N, hQ, hN, hN0, by rw [inv_div]⟩ }
    have hle : E ≤ Fsub := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨MvPolynomial.X j, 1, fun j' hj' => by
        rw [MvPolynomial.vars_X, Finset.mem_singleton] at hj'; exact hj' ▸ hj,
        by simp, by simp, by simp⟩)
    exact hle he
  choose Nf Qf hNf hQf hQne hrep using fun d => hmem_E (P.coeff d)
  let D_all : MvPolynomial ι k := ∏ d ∈ Finset.range (P.natDegree + 1), Qf d
  let G : MvPolynomial ι k :=
    ∑ d ∈ Finset.range (P.natDegree + 1),
      (∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d * MvPolynomial.X i0 ^ d
  have hG_eval : MvPolynomial.aeval v G = 0 := by
    have h1 : MvPolynomial.aeval v G =
        MvPolynomial.aeval v D_all * Polynomial.aeval (v i0) P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      simp only [G, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hD : MvPolynomial.aeval v D_all =
          MvPolynomial.aeval v (Qf d) *
            MvPolynomial.aeval v (∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) := by
        simp only [D_all, map_prod]
        rw [← Finset.mul_prod_erase _ _ hd]
      rw [hD, map_mul, map_mul, map_pow, aeval_X]
      change _ = MvPolynomial.aeval v (Qf d) * _ * ((P.coeff d : Ω) * v i0 ^ d)
      rw [hrep d]
      have hqd : MvPolynomial.aeval v (Qf d) ≠ 0 := hQne d
      field_simp [hqd]
    rw [h1, hP_eval, mul_zero]
  have hG_zero : G = 0 := (algebraicIndependent_iff.mp hind) G hG_eval
  -- Pick d0 <= P.natDegree with P.coeff d0 != 0
  have hd0_ne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let d0 := P.natDegree
  have hNd0_ne : Nf d0 ≠ 0 := by
    intro h0
    apply hd0_ne
    apply Subtype.ext
    change (P.coeff d0 : Ω) = 0
    rw [hrep d0, h0, map_zero, zero_div]
  have hprod_ne : (∏ e ∈ (Finset.range (P.natDegree + 1)).erase d0, Qf e) * Nf d0 ≠ 0 := by
    refine mul_ne_zero ?_ hNd0_ne
    rw [Finset.prod_ne_zero_iff]
    intro e _
    intro h0; exact hQne e (by rw [h0, map_zero])
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  -- Look at coefficient of α + Finsupp.single i0 d0 in G!
  -- First note α i0 = 0 because neither Nf d0 nor Qf e involves variable i0
  have hprod_no_i0 : ∀ (d : ℕ) (γ : ι →₀ ℕ),
      γ ∈ ((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).support → γ i0 = 0 := by
    intro d γ hγ
    by_contra hne
    have hmem_vars : i0 ∈ ((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).vars := by
      rw [MvPolynomial.vars, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
      exact ⟨γ, MvPolynomial.mem_support_iff.mp hγ, Finsupp.mem_support_iff.mpr hne⟩
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem_vars) with h1 | h2
    · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod (f := Qf) h1)
      exact hQf e i0 he rfl
    · exact hNf d i0 h2 rfl
  have hα_i0 : α i0 = 0 := hprod_no_i0 d0 α hα
  let β : ι →₀ ℕ := α + Finsupp.single i0 d0
  have hcoeff_G := congrArg (fun q : MvPolynomial ι k => q.coeff β) hG_zero
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_G
  rw [Finset.sum_eq_single d0] at hcoeff_G
  · have hmul_X : (((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d0, Qf e) * Nf d0) *
        MvPolynomial.X i0 ^ d0).coeff β =
        ((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d0, Qf e) * Nf d0).coeff α := by
      rw [show (MvPolynomial.X i0 : MvPolynomial ι k) ^ d0 = MvPolynomial.monomial (Finsupp.single i0 d0) 1 by
        rw [MvPolynomial.X_pow_eq_monomial]]
      rw [MvPolynomial.coeff_mul_monomial, mul_one]
    rw [hmul_X] at hcoeff_G
    exact MvPolynomial.mem_support_iff.mp hα hcoeff_G
  · intro d hd hdd0
    rw [show (MvPolynomial.X i0 : MvPolynomial ι k) ^ d = MvPolynomial.monomial (Finsupp.single i0 d) 1 by
      rw [MvPolynomial.X_pow_eq_monomial]]
    by_cases hle : Finsupp.single i0 d ≤ β
    · have hsub : β = (β - Finsupp.single i0 d) + Finsupp.single i0 d := (tsub_add_cancel_of_le hle).symm
      rw [hsub, MvPolynomial.coeff_mul_monomial, mul_one]
      by_contra hne_c
      have hmem_s : β - Finsupp.single i0 d ∈
          ((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).support :=
        MvPolynomial.mem_support_iff.mpr hne_c
      have h0 := hprod_no_i0 d (β - Finsupp.single i0 d) hmem_s
      simp only [Finsupp.tsub_apply, β, Finsupp.add_apply, hα_i0, zero_add, Finsupp.single_eq_same] at h0
      have hd_le : d ≤ d0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      omega
    · rw [MvPolynomial.coeff_mul_monomial']
      exact ite_eq_right_iff.mpr fun h => absurd h hle
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d0)) hnot

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma isAlgebraic_of_transcendental_isAlgebraic {E Ω : Type*}
    [Field E] [Field Ω] [Algebra E Ω] {a b : Ω}
    (hb_tr : Transcendental E b) (hb_alg : IsAlgebraic E⟮a⟯ b) :
    IsAlgebraic E⟮b⟯ a := by
  classical
  rcases hb_alg with ⟨P, hP_ne, hP_eval⟩
  -- Clear denominators of coefficients of P in E(a) to get a bivariate polynomial over E
  have hmem_a : ∀ e : E⟮a⟯, ∃ N Q : Polynomial E,
      Polynomial.aeval a Q ≠ 0 ∧ (e : Ω) = Polynomial.aeval a N / Polynomial.aeval a Q := by
    intro ⟨e, he⟩
    let S : Set Ω := {x | ∃ N Q : Polynomial E,
      Polynomial.aeval a Q ≠ 0 ∧ x = Polynomial.aeval a N / Polynomial.aeval a Q}
    let Fsub : IntermediateField E Ω :=
      { toAddSubmonoid :=
          ⟨⟨S, by
              rintro _ _ ⟨N1, Q1, h1, rfl⟩ ⟨N2, Q2, h2, rfl⟩
              exact ⟨N1 * Q2 + N2 * Q1, Q1 * Q2, by rw [map_mul]; exact mul_ne_zero h1 h2, by
                rw [map_add, map_mul, map_mul, map_mul]; field_simp [h1, h2]⟩⟩,
            ⟨0, 1, by simp, by simp⟩⟩
        mul_mem' := by
          rintro _ _ ⟨N1, Q1, h1, rfl⟩ ⟨N2, Q2, h2, rfl⟩
          exact ⟨N1 * N2, Q1 * Q2, by rw [map_mul]; exact mul_ne_zero h1 h2, by
            rw [map_mul, map_mul, mul_div_mul_comm]⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, by simp, by simp⟩
        inv_mem' := by
          rintro _ ⟨N, Q, h0, rfl⟩
          by_cases hN0 : Polynomial.aeval a N = 0
          · exact ⟨0, 1, by simp, by rw [hN0, zero_div, inv_zero, map_zero, map_one, zero_div]⟩
          · exact ⟨Q, N, hN0, by rw [inv_div]⟩ }
    have hle : E⟮a⟯ ≤ Fsub := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ rfl; exact ⟨Polynomial.X, 1, by simp, by simp⟩)
    exact hle he
  choose Nf Qf hQne hrep using fun d => hmem_a (P.coeff d)
  let G : Polynomial (Polynomial E) :=
    ∑ d ∈ Finset.range (P.natDegree + 1),
      Polynomial.C ((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d) * Polynomial.X ^ d
  -- Swap variables to get a polynomial in a with coefficients in E[b] ⊆ E⟮b⟯
  let degA : ℕ := (Finset.range (P.natDegree + 1)).sup (fun d =>
    ((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).natDegree)
  let H : Polynomial E⟮b⟯ :=
    ∑ j ∈ Finset.range (degA + 1),
      Polynomial.monomial j (∑ d ∈ Finset.range (P.natDegree + 1),
        algebraMap E E⟮b⟯ (((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).coeff j) *
          (IntermediateField.AdjoinSimple.gen E b) ^ d)
  have hH_eval : Polynomial.aeval a H = 0 := by
    have hD_eval : Polynomial.aeval a (∏ d ∈ Finset.range (P.natDegree + 1), Qf d) *
        Polynomial.aeval b P = 0 := by
      rw [hP_eval, mul_zero]
    rw [show Polynomial.aeval b P = ∑ d ∈ Finset.range (P.natDegree + 1), algebraMap E⟮a⟯ Ω (P.coeff d) * b ^ d by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range], Finset.mul_sum] at hD_eval
    have hsum_eq : Polynomial.aeval a H =
        ∑ d ∈ Finset.range (P.natDegree + 1),
          Polynomial.aeval a (∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) *
            Polynomial.aeval a (Nf d) * b ^ d := by
      dsimp only [H]
      rw [map_sum]
      simp_rw [Polynomial.aeval_monomial]
      have hswap : ∑ j ∈ Finset.range (degA + 1),
          (algebraMap E⟮b⟯ Ω) (∑ d ∈ Finset.range (P.natDegree + 1),
            algebraMap E E⟮b⟯ (((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).coeff j) *
              (IntermediateField.AdjoinSimple.gen E b) ^ d) * a ^ j =
          ∑ d ∈ Finset.range (P.natDegree + 1),
            (∑ j ∈ Finset.range (degA + 1),
              algebraMap E Ω (((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).coeff j) *
                a ^ j) * b ^ d := by
        trans ∑ j ∈ Finset.range (degA + 1), ∑ d ∈ Finset.range (P.natDegree + 1),
            algebraMap E Ω (((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).coeff j) *
              a ^ j * b ^ d
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [map_mul, map_pow]
          have hgen : (algebraMap E⟮b⟯ Ω) (IntermediateField.AdjoinSimple.gen E b) = b := rfl
          have halg : (algebraMap E⟮b⟯ Ω) (algebraMap E E⟮b⟯ (((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).coeff j)) =
              algebraMap E Ω (((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).coeff j) := rfl
          rw [hgen, halg]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]
      rw [hswap]
      refine Finset.sum_congr rfl fun d hd => ?_
      congr 1
      rw [← map_mul, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (n := degA + 1)]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun d => ((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).natDegree) hd)
    rw [hsum_eq, ← hD_eval]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hD : Polynomial.aeval a (∏ e ∈ Finset.range (P.natDegree + 1), Qf e) =
        Polynomial.aeval a (Qf d) * Polynomial.aeval a (∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) := by
      simp only [map_prod]
      rw [← Finset.mul_prod_erase _ _ hd]
    rw [hD]
    change _ = Polynomial.aeval a (Qf d) * _ * ((P.coeff d : Ω) * b ^ d)
    rw [hrep d]
    have hqd : Polynomial.aeval a (Qf d) ≠ 0 := hQne d
    field_simp [hqd]
  have hH_ne : H ≠ 0 := by
    intro hH0
    let d0 := P.natDegree
    have hd0_ne : P.coeff d0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hNd0_ne : Nf d0 ≠ 0 := by
      intro h0; apply hd0_ne; apply Subtype.ext
      change (P.coeff d0 : Ω) = 0; rw [hrep d0, h0, map_zero, zero_div]
    have hprod_ne : (∏ e ∈ (Finset.range (P.natDegree + 1)).erase d0, Qf e) * Nf d0 ≠ 0 := by
      refine mul_ne_zero ?_ hNd0_ne
      rw [Finset.prod_ne_zero_iff]
      intro e _ h0; exact hQne e (by rw [h0, map_zero])
    let j0 := ((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d0, Qf e) * Nf d0).natDegree
    have hj0_le : j0 ≤ degA :=
      Finset.le_sup (f := fun d => ((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).natDegree)
        (Finset.mem_range.mpr (Nat.lt_succ_self d0))
    have hc_j0 : H.coeff j0 = 0 := by rw [hH0, Polynomial.coeff_zero]
    have hH_coeff : H.coeff j0 = ∑ d ∈ Finset.range (P.natDegree + 1),
        algebraMap E E⟮b⟯ (((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).coeff j0) *
          (IntermediateField.AdjoinSimple.gen E b) ^ d := by
      dsimp only [H]
      rw [coeff_finset_sum]
      rw [Finset.sum_eq_single j0]
      · simp [Polynomial.coeff_monomial]
      · intro j _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj0_le)) hnot
    rw [hH_coeff] at hc_j0
    -- hc_j0 is a polynomial in b over E evaluating to 0!
    let Q_b : Polynomial E := ∑ d ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial d (((∏ e ∈ (Finset.range (P.natDegree + 1)).erase d, Qf e) * Nf d).coeff j0)
    have hQb_eval : Polynomial.aeval b Q_b = 0 := by
      have h1 := congrArg (algebraMap E⟮b⟯ Ω) hc_j0
      rw [map_zero, map_sum] at h1
      rw [← h1]
      dsimp only [Q_b]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Polynomial.aeval_monomial, map_mul, map_pow]
      rfl
    have hQb_ne : Q_b ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : Polynomial E => q.coeff d0) h0
      rw [Polynomial.coeff_zero] at hc
      dsimp only [Q_b] at hc
      rw [coeff_finset_sum, Finset.sum_eq_single d0] at hc
      · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, j0] at hc
        exact Polynomial.leadingCoeff_ne_zero.mpr hprod_ne hc
      · intro d _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d0)) hnot
    exact hb_tr ⟨Q_b, hQb_ne, hQb_eval⟩
  exact ⟨H, hH_ne, hH_eval⟩

private lemma isAlgebraic_of_irred_aeval_zero {Ω : Type*} [Field Ω] [Algebra KQ Ω]
    (E1 : IntermediateField KQ Ω) (G : MvPolynomial (Fin 2) KQ) (u v : Ω)
    (hG_irr : Irreducible G) (hG_deg1 : G.degreeOf 1 ≠ 0)
    (hG_eval : MvPolynomial.aeval ![u, v] G = 0) :
    IsAlgebraic E1⟮u⟯ v := by
  classical
  let bv := Polynomial.Bivariate.equivMvPolynomial KQ
  let p : Polynomial (Polynomial KQ) := bv.symm G
  have hp_ne : p ≠ 0 := fun h0 => by
    apply hG_irr.ne_zero
    rw [← bv.apply_symm_apply G]
    change bv p = 0
    rw [h0, map_zero]
  let φ : Polynomial KQ →+* E1⟮u⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen E1 u)).toRingHom.comp
      (Polynomial.mapRingHom (algebraMap KQ E1))
  have hφ_comp : (algebraMap E1⟮u⟯ Ω).comp φ = (Polynomial.aeval u : Polynomial KQ →ₐ[KQ] Ω).toRingHom := by
    ext a
    · simp [φ]
    · simp [φ]
  let Pu : Polynomial E1⟮u⟯ := p.map φ
  have hPu_eval : Polynomial.aeval v Pu = 0 := by
    have h1 := hG_eval
    rw [← bv.apply_symm_apply G, bv_aeval] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ_comp]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map] at h1
    simpa using h1
  have hPu_ne : Pu ≠ 0 := by
    intro h0
    have hall : ∀ k : ℕ, Polynomial.aeval u (p.coeff k) = 0 := by
      intro k
      have hk := congrArg (fun q : Polynomial E1⟮u⟯ => algebraMap E1⟮u⟯ Ω (q.coeff k)) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, map_zero] at hk
      have := congrArg (fun f : Polynomial KQ →+* Ω => f (p.coeff k)) hφ_comp
      exact this.symm.trans hk
    by_cases hu_alg : IsAlgebraic KQ u
    · have hu_int : IsIntegral KQ u := hu_alg.isIntegral
      have hmp_irr : Irreducible (minpoly KQ u) := minpoly.irreducible hu_int
      have hmp_deg : (minpoly KQ u).degree ≠ 0 :=
        ne_of_gt (Polynomial.degree_pos_of_irreducible hmp_irr)
      obtain ⟨c0, hc0_root⟩ := IsAlgClosed.exists_root (minpoly KQ u) hmp_deg
      have hdvd_mp : Polynomial.X - Polynomial.C c0 ∣ minpoly KQ u :=
        Polynomial.dvd_iff_isRoot.mpr hc0_root
      rcases hdvd_mp with ⟨qmp, hqmp⟩
      have hnu_lin : ¬ IsUnit (Polynomial.X - Polynomial.C c0) := by
        intro hu_l
        have hdeg0 := Polynomial.degree_eq_zero_of_isUnit hu_l
        rw [Polynomial.degree_X_sub_C] at hdeg0
        exact one_ne_zero hdeg0
      have hqmp_u : IsUnit qmp := (hmp_irr.isUnit_or_isUnit hqmp).resolve_left hnu_lin
      have hqmp_ne : qmp ≠ 0 := hqmp_u.ne_zero
      have hqmp_deg : qmp.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hqmp_u
      have hqmp_C := Polynomial.eq_C_of_natDegree_eq_zero hqmp_deg
      have hqmp_c0 : qmp.coeff 0 ≠ 0 := fun h => hqmp_ne (by rw [hqmp_C, h, map_zero])
      have hmp_aeval : Polynomial.aeval u (minpoly KQ u) = 0 := minpoly.aeval KQ u
      rw [hqmp, hqmp_C, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_C] at hmp_aeval
      have hc0 : u = algebraMap KQ Ω c0 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmp_aeval).resolve_right
          ((map_ne_zero_iff (algebraMap KQ Ω) (algebraMap KQ Ω).injective).mpr hqmp_c0))
      have hdvd_k : ∀ k : ℕ, Polynomial.X - Polynomial.C c0 ∣ p.coeff k := by
        intro k
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have h1 := hall k
        rw [hc0, Polynomial.aeval_algebraMap_apply] at h1
        exact (algebraMap KQ Ω).injective (by simpa using h1)
      choose qk hqk using hdvd_k
      let Qp : Polynomial (Polynomial KQ) := ∑ k ∈ p.support, Polynomial.monomial k (qk k)
      have hfac : p = Polynomial.C (Polynomial.X - Polynomial.C c0) * Qp := by
        apply Polynomial.ext
        intro k
        rw [Polynomial.coeff_C_mul]
        dsimp only [Qp]
        rw [coeff_finset_sum]
        by_cases hk : k ∈ p.support
        · rw [Finset.sum_eq_single k]
          · simp [Polynomial.coeff_monomial, hqk k]
          · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
          · intro hnot; exact absurd hk hnot
        · rw [Polynomial.notMem_support_iff.mp hk, Finset.sum_eq_zero, mul_zero]
          intro j hj
          have hjk : j ≠ k := fun h => hk (h ▸ hj)
          simp [Polynomial.coeff_monomial, hjk]
      have hG_fac : G = (MvPolynomial.X 0 - MvPolynomial.C c0) * bv Qp := by
        have := congrArg bv hfac
        rw [bv.apply_symm_apply, map_mul] at this
        rw [this]; congr 1
        simp [bv, Polynomial.Bivariate.equivMvPolynomial]
      have hnu : ¬ IsUnit (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c0) := by
        rintro ⟨w, hw⟩
        have h1 := congrArg (MvPolynomial.eval ![c0, (0 : KQ)]) (w.mul_inv)
        rw [map_mul, map_one, hw] at h1
        simp at h1
      rcases hG_irr.isUnit_or_isUnit hG_fac with hu1 | hu2
      · exact hnu hu1
      · have hQp_u : IsUnit Qp := by
          have := hu2.map bv.symm.toRingHom
          simpa using this
        have hdeg_unit : (bv Qp).degreeOf 1 = 0 := by
          have hle : (bv Qp).degreeOf 1 ≤ Qp.natDegree := bv_degreeOf_1_le Qp
          have h0 : Qp.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQp_u
          omega
        have hG0 : G.degreeOf 1 = 0 := by
          rw [hG_fac]
          have hle := MvPolynomial.degreeOf_mul_le 1 (MvPolynomial.X 0 - MvPolynomial.C c0) (bv Qp)
          have hx0 : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c0).degreeOf 1 = 0 := by
            rw [sub_eq_add_neg]
            have h1 := MvPolynomial.degreeOf_add_le 1 (MvPolynomial.X (0 : Fin 2)) (-MvPolynomial.C c0)
            have h2 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) KQ).degreeOf 1 = 0 := by
              rw [MvPolynomial.degreeOf_X]; simp
            have h3 : (-MvPolynomial.C c0 : MvPolynomial (Fin 2) KQ).degreeOf 1 = 0 := by
              rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_C]
            omega
          omega
        exact hG_deg1 hG0
    · apply hp_ne
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      by_contra hne
      exact hu_alg ⟨p.coeff k, hne, hall k⟩
  exact ⟨Pu, hPu_ne, hPu_eval⟩

private lemma isAlgebraic_of_mem_adjoin_pair {F0 Ω : Type*} [Field F0] [Field Ω] [Algebra F0 Ω]
    {u v x : Ω} (hu : IsAlgebraic F0 u) (hv : IsAlgebraic F0⟮u⟯ v)
    (hx : x ∈ IntermediateField.adjoin F0 ({u, v} : Set Ω)) :
    IsAlgebraic F0 x := by
  let F1 := F0⟮u⟯
  let F2 := IntermediateField.adjoin F1 ({v} : Set Ω)
  haveI : FiniteDimensional F0 F1 :=
    IntermediateField.adjoin.finiteDimensional hu.isIntegral
  haveI : FiniteDimensional F1 F2 :=
    IntermediateField.adjoin.finiteDimensional hv.isIntegral
  haveI : FiniteDimensional F0 F2 := FiniteDimensional.trans F0 F1 F2
  haveI : Algebra.IsAlgebraic F0 F2 := Algebra.IsAlgebraic.of_finite F0 F2
  have hx2 : x ∈ F2 := by
    have hsub : IntermediateField.adjoin F0 ({u, v} : Set Ω) ≤ F2.restrictScalars F0 :=
      IntermediateField.adjoin_le_iff.mpr (by
        intro y hy
        rcases hy with rfl | rfl
        · exact F2.algebraMap_mem (IntermediateField.AdjoinSimple.gen F0 y)
        · exact IntermediateField.subset_adjoin F1 _ rfl)
    exact hsub hx
  have ha := Algebra.IsAlgebraic.isAlgebraic (R := F0) (⟨x, hx2⟩ : F2)
  exact (isAlgebraic_algHom_iff (F2.val.restrictScalars F0) Subtype.val_injective).mpr ha

private lemma not_mem_adjoin_pair_of_transcendental {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {E1 E2 : IntermediateField k Ω} (hE12 : E1 ≤ E2) {c0 c1 u v : Ω}
    (hc0_mem : c0 ∈ E2) (htr0 : Transcendental E1 c0) (htr1 : Transcendental E2 c1)
    (hv_alg : IsAlgebraic E1⟮u⟯ v)
    (hc0_uv : c0 ∈ IntermediateField.adjoin E1 ({u, v} : Set Ω))
    (hc1_uv : c1 ∈ IntermediateField.adjoin E1 ({u, v} : Set Ω)) : False := by
  have hc0_alg_u : IsAlgebraic E1⟮u⟯ c0 := by
    haveI : FiniteDimensional E1⟮u⟯ (IntermediateField.adjoin E1⟮u⟯ ({v} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional hv_alg.isIntegral
    haveI : Algebra.IsAlgebraic E1⟮u⟯ (IntermediateField.adjoin E1⟮u⟯ ({v} : Set Ω)) :=
      Algebra.IsAlgebraic.of_finite E1⟮u⟯ _
    have hm : c0 ∈ IntermediateField.adjoin E1⟮u⟯ ({v} : Set Ω) :=
      (IntermediateField.adjoin_le_iff.mpr (by
        intro y hy
        rcases hy with rfl | rfl
        · exact (IntermediateField.adjoin E1⟮y⟯ ({v} : Set Ω)).algebraMap_mem
            (IntermediateField.AdjoinSimple.gen E1 y)
        · exact IntermediateField.subset_adjoin E1⟮u⟯ _ rfl) :
        IntermediateField.adjoin E1 ({u, v} : Set Ω) ≤
          (IntermediateField.adjoin E1⟮u⟯ ({v} : Set Ω)).restrictScalars E1) hc0_uv
    have ha := Algebra.IsAlgebraic.isAlgebraic (R := E1⟮u⟯)
      (⟨c0, hm⟩ : IntermediateField.adjoin E1⟮u⟯ ({v} : Set Ω))
    exact (isAlgebraic_algHom_iff (IntermediateField.val _) Subtype.val_injective).mpr ha
  have hu_alg_c0 : IsAlgebraic E1⟮c0⟯ u :=
    isAlgebraic_of_transcendental_isAlgebraic htr0 hc0_alg_u
  have hv_alg_c0u : IsAlgebraic E1⟮c0⟯⟮u⟯ v := by
    rcases hv_alg with ⟨P, hP_ne, hP_eval⟩
    have hle : (E1⟮u⟯ : Set Ω) ⊆ (E1⟮c0⟯⟮u⟯ : Set Ω) := fun x hx =>
      (IntermediateField.adjoin_le_iff.mpr (by
        rintro _ rfl; exact IntermediateField.subset_adjoin _ _ rfl) :
        E1⟮u⟯ ≤ (E1⟮c0⟯⟮u⟯).restrictScalars E1) hx
    let ι : E1⟮u⟯ →+* E1⟮c0⟯⟮u⟯ :=
      { toFun := fun x => ⟨x.1, hle x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hinj : Function.Injective ι := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : E1⟮c0⟯⟮u⟯ → Ω) h)
    refine ⟨P.map ι, (Polynomial.map_ne_zero_iff hinj).mpr hP_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hP_eval
  have hc1_mem_c0uv : c1 ∈ IntermediateField.adjoin E1⟮c0⟯ ({u, v} : Set Ω) :=
    (IntermediateField.adjoin_le_iff.mpr (by
      intro y hy
      rcases hy with rfl | rfl
      · exact IntermediateField.subset_adjoin E1⟮c0⟯ _ (Set.mem_insert y _)
      · exact IntermediateField.subset_adjoin E1⟮c0⟯ _ (Set.mem_insert_of_mem u (Set.mem_singleton y))) :
      IntermediateField.adjoin E1 ({u, v} : Set Ω) ≤
        (IntermediateField.adjoin E1⟮c0⟯ ({u, v} : Set Ω)).restrictScalars E1) hc1_uv
  have hc1_alg_c0 : IsAlgebraic E1⟮c0⟯ c1 :=
    isAlgebraic_of_mem_adjoin_pair hu_alg_c0 hv_alg_c0u hc1_mem_c0uv
  let E2' : IntermediateField E1 Ω :=
    { toSubsemiring := E2.toSubsemiring
      inv_mem' := E2.inv_mem'
      algebraMap_mem' := fun a => hE12 a.2 }
  have hle2 : (E1⟮c0⟯ : Set Ω) ⊆ (E2 : Set Ω) :=
    (IntermediateField.adjoin_le_iff.mpr (by
      intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hc0_mem) : E1⟮c0⟯ ≤ E2')
  rcases hc1_alg_c0 with ⟨P, hP_ne, hP_eval⟩
  let ι : E1⟮c0⟯ →+* E2 :=
    { toFun := fun x => ⟨x.1, hle2 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hinj : Function.Injective ι := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : E2 → Ω) h)
  exact htr1 ⟨P.map ι, (Polynomial.map_ne_zero_iff hinj).mpr hP_ne, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hP_eval⟩

private lemma no_double_linear_relation_deg1 {Ω : Type*} [Field Ω] [Algebra KQ Ω]
    {n : ℕ} {G : MvPolynomial (Fin 2) KQ} (hG_irr : Irreducible G) (hG_deg1 : G.degreeOf 1 ≠ 0)
    {c : Fin (n + n) → Ω} (hc_ind : AlgebraicIndependent KQ c)
    {a0 a1 : Ω} (ha_curve : MvPolynomial.aeval ![a0, a1] G = 0)
    {α : Fin n → Ω}
    (hα_mem : ∀ i : Fin n, α i ∈ IntermediateField.adjoin KQ ({a0, a1} : Set Ω))
    (hα_ne : ∃ i0 : Fin n, α i0 ≠ 0)
    (h1 : ∑ i : Fin n, c (Fin.castAdd n i) * α i = 0)
    (h2 : ∑ i : Fin n, c (Fin.natAdd n i) * α i = 0) : False := by
  classical
  rcases hα_ne with ⟨i0, hi0⟩
  let j0 : Fin (n + n) := Fin.castAdd n i0
  let j1 : Fin (n + n) := Fin.natAdd n i0
  have hj01 : j0 ≠ j1 := by
    intro h
    have hval := congrArg Fin.val h
    simp only [j0, j1, Fin.val_castAdd, Fin.val_natAdd] at hval
    have := i0.2; omega
  let E1 : IntermediateField KQ Ω :=
    IntermediateField.adjoin KQ (c '' {j : Fin (n + n) | j ≠ j0 ∧ j ≠ j1})
  let E2 : IntermediateField KQ Ω :=
    IntermediateField.adjoin KQ (c '' {j : Fin (n + n) | j ≠ j1})
  have hE1_le_E2 : E1 ≤ E2 := IntermediateField.adjoin.mono KQ _ _ (Set.image_mono fun j hj => hj.2)
  have htr_j1_E2 : Transcendental E2 (c j1) :=
    transcendental_of_algebraicIndependent_compl hc_ind j1
  have htr_j0_E1 : Transcendental E1 (c j0) := by
    intro halg
    have hle : E1 ≤ IntermediateField.adjoin KQ (c '' {j : Fin (n + n) | j ≠ j0}) :=
      IntermediateField.adjoin.mono KQ _ _ (Set.image_mono fun j hj => hj.1)
    rcases halg with ⟨P, hP_ne, hP_eval⟩
    let ι : E1 →+* IntermediateField.adjoin KQ (c '' {j : Fin (n + n) | j ≠ j0}) :=
      (IntermediateField.inclusion hle).toRingHom
    have hinj : Function.Injective ι := (IntermediateField.inclusion hle).injective
    exact transcendental_of_algebraicIndependent_compl hc_ind j0
      ⟨P.map ι, (Polynomial.map_ne_zero_iff hinj).mpr hP_ne, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hP_eval⟩
  let M_a : IntermediateField E1 Ω := IntermediateField.adjoin E1 ({a0, a1} : Set Ω)
  have hα_Ma : ∀ i : Fin n, α i ∈ M_a := fun i =>
    (IntermediateField.adjoin_le_iff.mpr (by
      intro x hx
      rcases hx with rfl | rfl
      · exact IntermediateField.subset_adjoin E1 _ (Set.mem_insert x _)
      · exact IntermediateField.subset_adjoin E1 _ (Set.mem_insert_of_mem a0 (Set.mem_singleton x))) :
      IntermediateField.adjoin KQ ({a0, a1} : Set Ω) ≤ M_a.restrictScalars KQ) (hα_mem i)
  have hj0_Ma : c j0 ∈ M_a := by
    have heq : c j0 =
        -(∑ i ∈ Finset.univ.erase i0, c (Fin.castAdd n i) * α i) / α i0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => c (Fin.castAdd n i) * α i) (Finset.mem_univ i0)
      rw [h1] at hsplit
      have hmul : c j0 * α i0 = -(∑ i ∈ Finset.univ.erase i0, c (Fin.castAdd n i) * α i) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [← hmul, mul_div_cancel_right₀ _ hi0]
    rw [heq]
    refine div_mem (neg_mem (sum_mem fun i hi => mul_mem ?_ (hα_Ma i))) (hα_Ma i0)
    have hne0 : Fin.castAdd n i ≠ j0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.castAdd_injective n n h)
    have hne1 : Fin.castAdd n i ≠ j1 := by
      intro h; have hv := congrArg Fin.val h; simp only [j1, Fin.val_castAdd, Fin.val_natAdd] at hv
      have := i.2; omega
    exact M_a.algebraMap_mem ⟨c (Fin.castAdd n i),
      IntermediateField.subset_adjoin KQ _ ⟨Fin.castAdd n i, ⟨hne0, hne1⟩, rfl⟩⟩
  have hj1_Ma : c j1 ∈ M_a := by
    have heq : c j1 =
        -(∑ i ∈ Finset.univ.erase i0, c (Fin.natAdd n i) * α i) / α i0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => c (Fin.natAdd n i) * α i) (Finset.mem_univ i0)
      rw [h2] at hsplit
      have hmul : c j1 * α i0 = -(∑ i ∈ Finset.univ.erase i0, c (Fin.natAdd n i) * α i) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [← hmul, mul_div_cancel_right₀ _ hi0]
    rw [heq]
    refine div_mem (neg_mem (sum_mem fun i hi => mul_mem ?_ (hα_Ma i))) (hα_Ma i0)
    have hne1 : Fin.natAdd n i ≠ j1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.natAdd_injective n n h)
    have hne0 : Fin.natAdd n i ≠ j0 := by
      intro h; have hv := congrArg Fin.val h; simp only [j0, Fin.val_castAdd, Fin.val_natAdd] at hv
      have := i0.2; omega
    exact M_a.algebraMap_mem ⟨c (Fin.natAdd n i),
      IntermediateField.subset_adjoin KQ _ ⟨Fin.natAdd n i, ⟨hne0, hne1⟩, rfl⟩⟩
  have hj0_E2 : c j0 ∈ E2 := IntermediateField.subset_adjoin KQ _ ⟨j0, hj01, rfl⟩
  exact not_mem_adjoin_pair_of_transcendental hE1_le_E2 hj0_E2 htr_j0_E1 htr_j1_E2
    (isAlgebraic_of_irred_aeval_zero E1 G a0 a1 hG_irr hG_deg1 ha_curve) hj0_Ma hj1_Ma

lemma no_double_linear_relation_on_curve (cd : CurveData)
    {a0 a1 : cd.L} (ha_curve : MvPolynomial.aeval ![a0, a1] (fE cd.L cd.l) = 0)
    {α : Fin cd.n → cd.L}
    (hα_mem : letI : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
      ∀ i : Fin cd.n, α i ∈ IntermediateField.adjoin KQ ({a0, a1} : Set cd.L))
    (hα_ne : ∃ i0 : Fin cd.n, α i0 ≠ 0)
    (h1 : ∑ i : Fin cd.n, genC cd (Fin.castAdd cd.n i) * α i = 0)
    (h2 : ∑ i : Fin cd.n, genC cd (Fin.natAdd cd.n i) * α i = 0) : False := by
  let _ : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ KQ cd.L := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ cd.L q = embedKL cd (algebraMap ℚ KQ q)
    exact ((embedKL cd).commutes q).symm
  have hcurve_K : MvPolynomial.aeval ![a0, a1] (fE KQ cd.l) = 0 := by
    have hmap : MvPolynomial.map (algebraMap KQ cd.L) (fE KQ cd.l) = fE cd.L cd.l := by
      simp only [fE, MvPolynomial.map_map]
      rw [show (algebraMap KQ cd.L).comp (Int.castRingHom KQ) = Int.castRingHom cd.L from
        Subsingleton.elim _ _]
    rw [← hmap, MvPolynomial.aeval_map_algebraMap] at ha_curve
    exact ha_curve
  have hdeg : 1 ≤ (fE KQ cd.l).totalDegree := by
    rw [CurveData.totalDegree_fE (E := KQ) cd.l]; exact cd.n_pos
  have hdeg_or : (fE KQ cd.l).degreeOf 1 ≠ 0 ∨ (fE KQ cd.l).degreeOf 0 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0 : (fE KQ cd.l).totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro m hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hle0 : m 0 ≤ (fE KQ cd.l).degreeOf 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hm
      have hle1 : m 1 ≤ (fE KQ cd.l).degreeOf 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm
      omega
    omega
  rcases hdeg_or with hd1 | hd0
  · exact no_double_linear_relation_deg1 cd.hl_absq hd1
      (algebraicIndependent_genC_over_K cd) hcurve_K hα_mem hα_ne h1 h2
  · let sw : MvPolynomial (Fin 2) KQ := MvPolynomial.rename (Equiv.swap 0 1) (fE KQ cd.l)
    have hsw_irr : Irreducible sw := cd.hl_absq.map (MvPolynomial.renameEquiv KQ (Equiv.swap 0 1)).toMulEquiv
    have hsw_deg1 : sw.degreeOf 1 ≠ 0 := by
      intro h0
      apply hd0
      have hle : (fE KQ cd.l).degreeOf 0 ≤ 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun m hm => ?_
        have hm' : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m ∈ sw.support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap 0 1).injective]
          exact MvPolynomial.mem_support_iff.mp hm
        have h1' : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m) 1 ≤ sw.degreeOf 1 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm'
        have hmd : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m) 1 = m 0 := by
          simpa using Finsupp.mapDomain_apply (f := Equiv.swap (0 : Fin 2) 1)
            (Equiv.swap (0 : Fin 2) 1).injective m 0
        rw [h0, hmd] at h1'
        exact h1'
      exact Nat.eq_zero_of_le_zero hle
    have hsw_eval : MvPolynomial.aeval ![a1, a0] sw = 0 := by
      simp only [sw, MvPolynomial.aeval_rename]
      have hcomp : ![a1, a0] ∘ (Equiv.swap (0 : Fin 2) 1) = ![a0, a1] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp]
      exact hcurve_K
    have hα_mem' : ∀ i : Fin cd.n, α i ∈ IntermediateField.adjoin KQ ({a1, a0} : Set cd.L) := fun i =>
      (IntermediateField.adjoin_le_iff.mpr (by
        intro x hx
        rcases hx with rfl | rfl
        · exact IntermediateField.subset_adjoin KQ _ (Set.mem_insert_of_mem a1 (Set.mem_singleton x))
        · exact IntermediateField.subset_adjoin KQ _ (Set.mem_insert x _)) :
        IntermediateField.adjoin KQ ({a0, a1} : Set cd.L) ≤
          IntermediateField.adjoin KQ ({a1, a0} : Set cd.L)) (hα_mem i)
    exact no_double_linear_relation_deg1 hsw_irr hsw_deg1
      (algebraicIndependent_genC_over_K cd) hsw_eval hα_mem' hα_ne h1 h2

end Conjectures.CenterManuscripts.ModelProjectionSingleBranch
