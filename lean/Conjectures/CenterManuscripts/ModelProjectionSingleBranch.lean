import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation
import Conjectures.CenterManuscripts.ModelProjectionSingleBranch.IdentifyEq
import Conjectures.CenterManuscripts.ModelProjectionSingleBranch.Transcendence
import Conjectures.CenterManuscripts.ModelProjectionSingleBranch.LinearSysK
import Conjectures.CenterManuscripts.ModelProjectionSingleBranch.SingularPlaces
import Conjectures.CenterManuscripts.ModelProjectionSingleBranch.RestrictK

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionSingleBranch

open MvPolynomial IntermediateField Curve WithZero FunctionField
open Conjectures.CenterManuscripts.ModelProjectionEquation
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore

-- Helper 1: Clear denominators for a coprime pair of bivariate polynomials over a field K

private lemma exists_elim_x_of_irred_not_dvd {K : Type*} [Field K]
    {p q : MvPolynomial (Fin 2) K} (hp_irr : Irreducible p) (hndvd : ¬ p ∣ q) :
    ∃ (A B : MvPolynomial (Fin 2) K) (r : Polynomial K), r ≠ 0 ∧
      A * p + B * q = Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) r := by
  classical
  let bv := Polynomial.Bivariate.equivMvPolynomial K
  let P0 : Polynomial (Polynomial K) := bv.symm p
  let Q0 : Polynomial (Polynomial K) := bv.symm q
  have hP0_irr : Irreducible P0 := hp_irr.map bv.symm.toMulEquiv
  have hP0_ne : P0 ≠ 0 := hP0_irr.ne_zero
  by_cases hdeg0 : P0.natDegree = 0
  · let r : Polynomial K := P0.coeff 0
    have hP0_C : P0 = Polynomial.C r := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hr_ne : r ≠ 0 := fun h0 => hP0_ne (by rw [hP0_C, h0, map_zero])
    refine ⟨1, 0, r, hr_ne, ?_⟩
    rw [one_mul, zero_mul, add_zero, ← bv.apply_symm_apply p]
    change bv P0 = _
    rw [hP0_C]
    induction r using Polynomial.induction_on' with
    | add r1 r2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
      simp [bv, Polynomial.Bivariate.equivMvPolynomial]
  · have hP0_prim : P0.IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro c hc
      rcases hc with ⟨R0, hR0⟩
      rcases hP0_irr.isUnit_or_isUnit hR0 with hu | hu
      · exact Polynomial.isUnit_C.mp hu
      · exfalso
        have hdeg_eq : P0.natDegree = 0 := by
          rw [hR0, Polynomial.natDegree_mul
            (fun h => hP0_ne (by rw [hR0, h, zero_mul]))
            hu.ne_zero, Polynomial.natDegree_C, Polynomial.natDegree_eq_zero_of_isUnit hu]
        exact hdeg0 hdeg_eq
    let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
    let P1 : Polynomial (RatFunc K) := P0.map ι
    let Q1 : Polynomial (RatFunc K) := Q0.map ι
    have hP1_irr : Irreducible P1 :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP0_prim).mp hP0_irr
    have hndvd1 : ¬ P1 ∣ Q1 := by
      intro hdvd
      apply hndvd
      have hdvd0 : P0 ∣ Q0 :=
        (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := RatFunc K) hP0_prim).mpr hdvd
      rcases hdvd0 with ⟨S0, hS0⟩
      refine ⟨bv S0, ?_⟩
      have h1 := congrArg bv hS0
      rwa [map_mul, bv.apply_symm_apply, bv.apply_symm_apply] at h1
    have hcop : IsCoprime P1 Q1 := hP1_irr.coprime_iff_not_dvd.mpr hndvd1
    rcases hcop with ⟨A1, B1, hAB1⟩
    -- Clear denominators of coefficients of A1 and B1 in Polynomial K
    have hclear : ∀ S : Polynomial (RatFunc K),
        ∃ d : Polynomial K, d ≠ 0 ∧ ∃ S0 : Polynomial (Polynomial K),
          Polynomial.C (ι d) * S = S0.map ι := by
      intro S
      have hcoeff : ∀ k : ℕ, ∃ a b : Polynomial K, b ≠ 0 ∧ ι b * S.coeff k = ι a := by
        intro k
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial K)) (S.coeff k)
        refine ⟨a, b.1, mem_nonZeroDivisors_iff_ne_zero.mp b.2, ?_⟩
        rw [mul_comm]; exact hab
      choose a b hb_ne hab using hcoeff
      let d : Polynomial K := ∏ k ∈ S.support, b k
      have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hb_ne k
      let S0 : Polynomial (Polynomial K) :=
        ∑ k ∈ S.support, Polynomial.monomial k ((∏ j ∈ S.support.erase k, b j) * a k)
      refine ⟨d, hd_ne, S0, ?_⟩
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      dsimp only [S0]
      have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (Polynomial K)),
          (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := fun s f => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]
      rw [hcoeff_sum]
      by_cases hk : k ∈ S.support
      · rw [Finset.sum_eq_single k]
        · rw [Polynomial.coeff_monomial_same, map_mul, map_prod]
          rw [← hab k, ← mul_assoc, ← map_mul, Finset.prod_erase_mul S.support b hk, map_prod]
        · intro j _ hne; simp [Polynomial.coeff_monomial, hne]
        · intro hnot; exact absurd hk hnot
      · rw [Polynomial.notMem_support_iff.mp hk, mul_zero, Finset.sum_eq_zero, map_zero]
        intro j hj
        have hne : j ≠ k := fun h => hk (h ▸ hj)
        simp [Polynomial.coeff_monomial, hne]
    obtain ⟨dA, hdA_ne, A0, hA0⟩ := hclear A1
    obtain ⟨dB, hdB_ne, B0, hB0⟩ := hclear B1
    let r : Polynomial K := dA * dB
    have hr_ne : r ≠ 0 := mul_ne_zero hdA_ne hdB_ne
    have hEq_map : ((Polynomial.C dB * A0) * P0 + (Polynomial.C dA * B0) * Q0).map ι =
        (Polynomial.C r).map ι := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      rw [← hA0, ← hB0]
      have h1 := congrArg (Polynomial.C (ι dA) * Polynomial.C (ι dB) * ·) hAB1
      simp only [mul_one, mul_add] at h1 ⊢
      have hr_map : Polynomial.C (ι r) = Polynomial.C (ι dA) * Polynomial.C (ι dB) := by
        simp only [r, map_mul]
      rw [hr_map]
      linear_combination h1
    have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial K) (RatFunc K)
    have hEq0 : (Polynomial.C dB * A0) * P0 + (Polynomial.C dA * B0) * Q0 = Polynomial.C r :=
      Polynomial.map_injective ι hι_inj hEq_map
    refine ⟨bv (Polynomial.C dB) * bv A0, bv (Polynomial.C dA) * bv B0, r, hr_ne, ?_⟩
    have h1 := congrArg bv hEq0
    simp only [map_add, map_mul, P0, Q0, bv.apply_symm_apply] at h1
    rw [h1]
    induction r using Polynomial.induction_on' with
    | add r1 r2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
      simp [bv, Polynomial.Bivariate.equivMvPolynomial]

private lemma common_zero_fst_in_embedKL (cd : CurveData)
    {p q : MvPolynomial (Fin 2) KQ} (hp_irr : Irreducible p) (hndvd : ¬ p ∣ q)
    {a0 a1 : cd.L}
    (hp0 : MvPolynomial.aeval ![a0, a1] (MvPolynomial.map (embedKL cd).toRingHom p) = 0)
    (hq0 : MvPolynomial.aeval ![a0, a1] (MvPolynomial.map (embedKL cd).toRingHom q) = 0) :
    a0 ∈ Set.range (embedKL cd) := by
  let _ : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  obtain ⟨A, B, r, hr_ne, hAB⟩ := exists_elim_x_of_irred_not_dvd hp_irr hndvd
  have hr_eval : Polynomial.aeval a0 r = 0 := by
    have h1 := congrArg (fun f => MvPolynomial.aeval ![a0, a1] (MvPolynomial.map (embedKL cd).toRingHom f)) hAB
    rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul, hp0, hq0, mul_zero, mul_zero, add_zero] at h1
    have h2 : ∀ r' : Polynomial KQ, MvPolynomial.aeval ![a0, a1] (MvPolynomial.map (embedKL cd).toRingHom
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) KQ) r')) =
        Polynomial.aeval a0 r' := fun r' => by
      induction r' using Polynomial.induction_on' with
      | add r1 r2 ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [Algebra.algebraMap_eq_smul_one]
        rfl
    rw [h2 r] at h1
    exact h1.symm
  have halg : IsAlgebraic KQ a0 := ⟨r, hr_ne, hr_eval⟩
  have hmp_irr : Irreducible (minpoly KQ a0) := minpoly.irreducible halg.isIntegral
  have hmp_deg : (minpoly KQ a0).degree ≠ 0 := ne_of_gt (Polynomial.degree_pos_of_irreducible hmp_irr)
  obtain ⟨c0, hc0_root⟩ := IsAlgClosed.exists_root (minpoly KQ a0) hmp_deg
  obtain ⟨qmp, hqmp⟩ := Polynomial.dvd_iff_isRoot.mpr hc0_root
  have hnu : ¬ IsUnit (Polynomial.X - Polynomial.C c0) := by
    intro hu; have := Polynomial.degree_eq_zero_of_isUnit hu
    rw [Polynomial.degree_X_sub_C] at this; exact one_ne_zero this
  have hqmp_u : IsUnit qmp := (hmp_irr.isUnit_or_isUnit hqmp).resolve_left hnu
  have hqmp_C := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hqmp_u)
  have hqmp_c0 : qmp.coeff 0 ≠ 0 := fun h => hqmp_u.ne_zero (by rw [hqmp_C, h, map_zero])
  have hmp_eval := minpoly.aeval KQ a0
  rw [hqmp, hqmp_C, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C] at hmp_eval
  have hc0 : a0 = embedKL cd c0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmp_eval).resolve_right
      ((map_ne_zero_iff (embedKL cd) (embedKL cd).injective).mpr hqmp_c0))
  exact ⟨c0, hc0.symm⟩

private lemma common_zero_in_embedKL (cd : CurveData)
    {p q : MvPolynomial (Fin 2) KQ} (hp_irr : Irreducible p) (hndvd : ¬ p ∣ q)
    {a0 a1 : cd.L}
    (hp0 : MvPolynomial.aeval ![a0, a1] (MvPolynomial.map (embedKL cd).toRingHom p) = 0)
    (hq0 : MvPolynomial.aeval ![a0, a1] (MvPolynomial.map (embedKL cd).toRingHom q) = 0) :
    a0 ∈ Set.range (embedKL cd) ∧ a1 ∈ Set.range (embedKL cd) := by
  refine ⟨common_zero_fst_in_embedKL cd hp_irr hndvd hp0 hq0, ?_⟩
  let swp := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p
  let swq := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q
  have hswp_irr : Irreducible swp := hp_irr.map (MvPolynomial.renameEquiv KQ (Equiv.swap 0 1)).toMulEquiv
  have hsw_ndvd : ¬ swp ∣ swq := by
    rintro ⟨r, hr⟩
    apply hndvd
    refine ⟨MvPolynomial.rename (Equiv.swap 0 1) r, ?_⟩
    have h1 := congrArg (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)) hr
    simp only [swp, swq, map_mul, MvPolynomial.rename_rename] at h1
    have hid : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by ext i; simp
    rw [hid, MvPolynomial.rename_id] at h1
    exact h1
  have hsw_eval : ∀ f : MvPolynomial (Fin 2) KQ,
      MvPolynomial.aeval ![a1, a0] (MvPolynomial.map (embedKL cd).toRingHom (MvPolynomial.rename (Equiv.swap 0 1) f)) =
        MvPolynomial.aeval ![a0, a1] (MvPolynomial.map (embedKL cd).toRingHom f) := by
    intro f
    rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename]
    have hcomp : ![a1, a0] ∘ Equiv.swap (0 : Fin 2) 1 = ![a0, a1] := by ext i; fin_cases i <;> rfl
    rw [hcomp]
  exact common_zero_fst_in_embedKL cd hswp_irr hsw_ndvd (by rw [hsw_eval]; exact hp0) (by rw [hsw_eval]; exact hq0)

-- Helper 2: Kernel of aeval ![y, z] for irreducible G with y transcendental

private lemma aeval_eq_zero_iff_dvd_of_irred_transcendental {L M : Type*} [Field L] [Field M] [Algebra L M]
    {G : MvPolynomial (Fin 2) L} {y z : M}
    (hG_irr : Irreducible G) (hG_eval : MvPolynomial.aeval ![y, z] G = 0)
    (hy_tr : Transcendental L y) (p : MvPolynomial (Fin 2) L) :
    MvPolynomial.aeval ![y, z] p = 0 ↔ G ∣ p := by
  constructor
  · intro hp0
    by_contra hndvd
    obtain ⟨A, B, r, hr_ne, hAB⟩ := exists_elim_x_of_irred_not_dvd hG_irr hndvd
    have hr_eval : Polynomial.aeval y r = 0 := by
      have h1 := congrArg (MvPolynomial.aeval ![y, z]) hAB
      rw [map_add, map_mul, map_mul, hG_eval, hp0, mul_zero, mul_zero, add_zero] at h1
      rw [← Polynomial.aeval_algHom_apply, aeval_X, Matrix.cons_val_zero] at h1
      exact h1.symm
    exact hy_tr ⟨r, hr_ne, hr_eval⟩
  · rintro ⟨q, rfl⟩
    rw [map_mul, hG_eval, zero_mul]

-- Helper 3: Any place P with P.1 genYL <= 1 is regular on all sigL i

private lemma place_regular_on_sig_aux {K L MK ML : Type*}
    [Field K] [Field L] [Field MK] [Field ML]
    [Algebra K MK] [Algebra L ML] [IsAlgClosed K] [IsAlgClosed L]
    [IsFunctionField K MK] [IsFunctionField L ML]
    {n : ℕ} (ιKL : K →+* L) (φ : MK →+* ML)
    (hφ_alg : ∀ c : K, φ (algebraMap K MK c) = algebraMap L ML (ιKL c))
    (sigK : Fin n → MK) (sigL : Fin n → ML)
    (hφ_sig : ∀ i, φ (sigK i) = sigL i)
    (genC_L : Fin n → L)
    (hlin : ∀ α : Fin n → K, (∑ i : Fin n, genC_L i * ιKL (α i) = 0) → ∀ i, α i = 0)
    (genYL : ML)
    (hgenYL_eq : genYL = ∑ i : Fin n, algebraMap L ML (genC_L i) * sigL i)
    (P : Place L ML) (hgenY : P.1 genYL ≤ 1) :
    ∀ i : Fin n, P.1 (sigL i) ≤ 1 := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨i1, hi1⟩
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨i1, Finset.mem_univ i1⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => P.1 (sigL i)) hne_univ
  have hi0_gt1 : 1 < P.1 (sigL i0) := lt_of_lt_of_le hi1 (hi0_max i1 (Finset.mem_univ i1))
  have hsig_i0_ne : sigL i0 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hi0_gt1; exact not_lt_of_ge bot_le hi0_gt1
  let V : ValuationSubring MK := P.ring.comap φ
  have hV_over : V.IsOver K := fun c => by
    change φ (algebraMap K MK c) ∈ P.ring
    rw [hφ_alg]
    exact P.algebraMap_mem_ring (ιKL c)
  have hV_ne_top : V ≠ ⊤ := by
    intro htopV
    have hmem : sigK i0 ∈ V := by rw [htopV]; trivial
    have hle1 : P.1 (sigL i0) ≤ 1 := by
      change P.1 (φ (sigK i0)) ≤ 1 at hmem
      rwa [hφ_sig] at hmem
    exact not_lt_of_ge hle1 hi0_gt1
  obtain ⟨P0, hP0⟩ := (eq_top_or_exists_ring_eq V hV_over).resolve_left hV_ne_top
  have hdiv_P : ∀ i : Fin n, P.1 (sigL i / sigL i0) ≤ 1 := fun i => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hi0_max i (Finset.mem_univ i)) bot_le
  have hdiv_P0 : ∀ i : Fin n, P0.1 (sigK i / sigK i0) ≤ 1 := fun i => by
    change sigK i / sigK i0 ∈ P0.ring
    rw [hP0]
    change P.1 (φ (sigK i / sigK i0)) ≤ 1
    rw [map_div₀, hφ_sig, hφ_sig]
    exact hdiv_P i
  have hval_agree : ∀ f : MK, P0.1 f ≤ 1 → P.value (φ f) = ιKL (P0.value f) := by
    intro f hf
    have hmem : P.1 (φ f) ≤ 1 := by
      have hfV : f ∈ V := hP0 ▸ (show f ∈ P0.ring from hf)
      exact hfV
    have hf_sub : P0.1 (f - algebraMap K MK (P0.value f)) < 1 :=
      mem_fibre.mp ((Place.mem_fibre_iff P0).mpr ⟨hf, rfl⟩)
    have hP_sub : P.1 (φ f - algebraMap L ML (ιKL (P0.value f))) < 1 := by
      by_cases h0 : f - algebraMap K MK (P0.value f) = 0
      · have h0' : φ f - algebraMap L ML (ιKL (P0.value f)) = 0 := by
          have := congrArg φ h0
          rw [map_sub, hφ_alg, map_zero] at this
          exact this
        rw [h0', map_zero]; exact zero_lt_one
      · have hinv_not : (f - algebraMap K MK (P0.value f))⁻¹ ∉ P0.ring := by
          intro hmem_inv
          have hinv_le : P0.1 (f - algebraMap K MK (P0.value f))⁻¹ ≤ 1 := hmem_inv
          rw [map_inv₀] at hinv_le
          have hmul := mul_le_mul_of_nonneg_left hinv_le
            (bot_le : (0 : ℤᵐ⁰) ≤ P0.1 (f - algebraMap K MK (P0.value f)))
          rw [mul_inv_cancel₀ (P0.1.ne_zero_iff.mpr h0), mul_one] at hmul
          exact not_lt_of_ge hmul hf_sub
        rw [hP0] at hinv_not
        have hlt_le : P.1 (φ f - algebraMap L ML (ιKL (P0.value f))) ≤ 1 := by
          rw [sub_eq_add_neg]
          exact le_trans (P.1.map_add _ _) (max_le hmem (by rw [P.1.map_neg]; exact P.algebraMap_mem_ring _))
        refine lt_of_le_of_ne hlt_le fun heq1 => hinv_not ?_
        change P.1 (φ (f - algebraMap K MK (P0.value f))⁻¹) ≤ 1
        rw [map_inv₀, map_sub, hφ_alg, map_inv₀, heq1, inv_one]
    exact ((Place.mem_fibre_iff P).mp (mem_fibre.mpr hP_sub)).2
  let α : Fin n → K := fun i => P0.value (sigK i / sigK i0)
  have hdiv_genY : genYL / sigL i0 =
      ∑ i : Fin n, algebraMap L ML (genC_L i) * (sigL i / sigL i0) := by
    rw [hgenYL_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc]
  have hfib_sum : ∀ s : Finset (Fin n),
      P ∈ fibre L
        (∑ i ∈ s, algebraMap L ML (genC_L i) * (sigL i / sigL i0))
        (∑ i ∈ s, genC_L i * ιKL (α i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mem_fibre]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : P ∈ fibre L (algebraMap L ML (genC_L a) * (sigL a / sigL i0))
          (genC_L a * ιKL (α a)) := by
        refine mul_mem_fibre (by rw [mem_fibre]; simp) ?_
        refine (Place.mem_fibre_iff P).mpr ⟨hdiv_P a, ?_⟩
        have h := hval_agree (sigK a / sigK i0) (hdiv_P0 a)
        rwa [map_div₀, hφ_sig, hφ_sig] at h
      rw [mem_fibre] at h1 ih ⊢
      have hsub_eq :
          (algebraMap L ML (genC_L a) * (sigL a / sigL i0) +
            ∑ i ∈ s, algebraMap L ML (genC_L i) * (sigL i / sigL i0)) -
            algebraMap L ML (genC_L a * ιKL (α a) + ∑ i ∈ s, genC_L i * ιKL (α i)) =
          (algebraMap L ML (genC_L a) * (sigL a / sigL i0) -
            algebraMap L ML (genC_L a * ιKL (α a))) +
          ((∑ i ∈ s, algebraMap L ML (genC_L i) * (sigL i / sigL i0)) -
            algebraMap L ML (∑ i ∈ s, genC_L i * ιKL (α i))) := by
        rw [map_add]; ring
      rw [hsub_eq]
      exact lt_of_le_of_lt (P.1.map_add _ _) (max_lt h1 ih)
  have hlt1 : P.1 (genYL / sigL i0) < 1 := by
    rw [map_div₀, div_eq_mul_inv]
    have hinv_lt : (P.1 (sigL i0))⁻¹ < 1 := by
      by_contra hge; push Not at hge
      have hmul := mul_le_mul_of_nonneg_left hge (bot_le : (0 : ℤᵐ⁰) ≤ P.1 (sigL i0))
      rw [mul_inv_cancel₀ (P.1.ne_zero_iff.mpr hsig_i0_ne), mul_one] at hmul
      exact not_lt_of_ge hmul hi0_gt1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgenY (bot_le : (0 : ℤᵐ⁰) ≤ (P.1 (sigL i0))⁻¹))
      (by rwa [one_mul])
  have hsum0 : ∑ i : Fin n, genC_L i * ιKL (α i) = 0 := by
    have h1 := hfib_sum Finset.univ
    rw [← hdiv_genY] at h1
    exact fibre.unique h1 (by rw [mem_fibre]; simpa using hlt1)
  have hα_i0 : α i0 = 1 := by
    have hsigK_ne : sigK i0 ≠ 0 := fun h0 => hsig_i0_ne (by
      rw [← hφ_sig i0, h0, map_zero])
    dsimp only [α]
    rw [div_self hsigK_ne]
    exact ((Place.mem_fibre_iff P0).mp (by rw [mem_fibre]; simp)).2
  have h0_i0 : α i0 = 0 := hlin α hsum0 i0
  exact one_ne_zero (hα_i0.symm.trans h0_i0)

private lemma place_regular_on_sig (cd : CurveData) :
    letI := planeCoord_isPrime cd.fL_irred
    letI : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) :=
      planeFunc_isFunctionField cd cd.fL_irred
    ∀ (P : Place cd.L (PlaneFunc cd.L (fE cd.L cd.l))),
      P.1 cd.genYL ≤ 1 →
      ∀ i : Fin cd.n, P.1 (cd.sig cd.L cd.fL_irred i) ≤ 1 := by
  let _ := planeCoord_isPrime cd.hl_absq
  let _ : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
  let _ := planeCoord_isPrime cd.fL_irred
  let _ : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) :=
    planeFunc_isFunctionField cd cd.fL_irred
  intro P hgenY
  refine place_regular_on_sig_aux (embedKL cd).toRingHom (embedFuncKL cd)
    (embedFuncKL_algebraMap cd) (cd.sig KQ cd.hl_absq) (cd.sig cd.L cd.fL_irred)
    (embedFuncKL_sig cd) (fun i => genC cd (Fin.castAdd cd.n i)) ?_ cd.genYL ?_ P hgenY
  · intro α hsum
    have hlin := linearIndependent_genC_left cd
    let _ : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
    have hsum' : ∑ i : Fin cd.n, α i • genC cd (Fin.castAdd cd.n i) = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change embedKL cd (α i) * genC cd (Fin.castAdd cd.n i) = genC cd (Fin.castAdd cd.n i) * embedKL cd (α i)
      ring
    exact (Fintype.linearIndependent_iff.mp hlin) α hsum'
  · dsimp only [CurveData.genYL, CurveData.genY]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, cd.planeFuncMapEq_sig cd.fF_irred cd.fL_irred i]
    congr 1
    exact (planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)).commutes _

-- Helper 4: Any non-KQ-rational point on fE L l = 0 has D(a) != 0 and is smooth

private lemma notK_good (cd : CurveData) (a0 a1 : cd.L)
    (ha_curve : MvPolynomial.aeval ![a0, a1] (fE cd.L cd.l) = 0)
    (hnotK : ¬ (a0 ∈ Set.range (embedKL cd) ∧ a1 ∈ Set.range (embedKL cd))) :
    MvPolynomial.aeval ![a0, a1] (fE cd.L cd.D) ≠ 0 ∧
    (MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 0 (fE cd.L cd.l)) ≠ 0 ∨
     MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 (fE cd.L cd.l)) ≠ 0) := by
  have hmap_fE : ∀ a : AList, MvPolynomial.map (embedKL cd).toRingHom (fE KQ a) = fE cd.L a := fun a => by
    simp only [fE, MvPolynomial.map_map]
    rw [show (embedKL cd).toRingHom.comp (Int.castRingHom KQ) = Int.castRingHom cd.L from
      Subsingleton.elim _ _]
  have ha_curve' : MvPolynomial.aeval ![a0, a1] (MvPolynomial.map (embedKL cd).toRingHom (fE KQ cd.l)) = 0 := by
    rwa [hmap_fE]
  constructor
  · intro hD0
    apply hnotK
    exact common_zero_in_embedKL cd cd.hl_absq cd.fK_not_dvd_D ha_curve' (by rwa [hmap_fE])
  · by_contra hsing
    push Not at hsing
    have hdeg_pos : 1 ≤ (fE KQ cd.l).totalDegree := by
      rw [CurveData.totalDegree_fE (E := KQ) cd.l]; exact cd.n_pos
    have hpd_ne : MvPolynomial.pderiv 0 (fE KQ cd.l) ≠ 0 ∨ MvPolynomial.pderiv 1 (fE KQ cd.l) ≠ 0 := by
      by_contra hboth; push Not at hboth
      have h0 : (fE KQ cd.l).totalDegree ≤ 0 := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hm0 : m 0 = 0 := by
          by_contra hne
          let m' : Fin 2 →₀ ℕ := m - Finsupp.single (0 : Fin 2) 1
          have hc := congrArg (fun p : MvPolynomial (Fin 2) KQ => p.coeff m') hboth.1
          rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          have hadd : m' + Finsupp.single (0 : Fin 2) 1 = m := by
            ext i; rw [Finsupp.add_apply]; dsimp only [m']; rw [Finsupp.tsub_apply]
            by_cases hi : i = 0
            · subst hi; rw [Finsupp.single_eq_same]; omega
            · rw [Finsupp.single_eq_of_ne hi]; omega
          rw [hadd] at hc
          have hm_coeff : (fE KQ cd.l).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
          have hnat : ((m' 0 + 1 : ℕ) : KQ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          exact mul_ne_zero hm_coeff hnat (by simpa [mul_comm] using hc)
        have hm1 : m 1 = 0 := by
          by_contra hne
          let m' : Fin 2 →₀ ℕ := m - Finsupp.single (1 : Fin 2) 1
          have hc := congrArg (fun p : MvPolynomial (Fin 2) KQ => p.coeff m') hboth.2
          rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          have hadd : m' + Finsupp.single (1 : Fin 2) 1 = m := by
            ext i; rw [Finsupp.add_apply]; dsimp only [m']; rw [Finsupp.tsub_apply]
            by_cases hi : i = 1
            · subst hi; rw [Finsupp.single_eq_same]; omega
            · rw [Finsupp.single_eq_of_ne hi]; omega
          rw [hadd] at hc
          have hm_coeff : (fE KQ cd.l).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
          have hnat : ((m' 1 + 1 : ℕ) : KQ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          exact mul_ne_zero hm_coeff hnat (by simpa [mul_comm] using hc)
        omega
      omega
    have hndvd_pd : ∀ i : Fin 2, MvPolynomial.pderiv i (fE KQ cd.l) ≠ 0 →
        ¬ (fE KQ cd.l) ∣ MvPolynomial.pderiv i (fE KQ cd.l) := by
      intro i hne hdvd
      rcases hdvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 => hne (by rw [hq, h0, mul_zero])
      have hdeg_le : (fE KQ cd.l).totalDegree ≤ (MvPolynomial.pderiv i (fE KQ cd.l)).totalDegree := by
        rw [hq, MvPolynomial.totalDegree_mul_of_isDomain cd.hl_absq.ne_zero hq_ne]; omega
      have hdeg_lt : (MvPolynomial.pderiv i (fE KQ cd.l)).totalDegree < (fE KQ cd.l).totalDegree := by
        rw [MvPolynomial.totalDegree]
        refine (Finset.sup_lt_iff (Nat.pos_of_ne_zero (by omega))).mpr fun m hm => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        have hm' : m + Finsupp.single i 1 ∈ (fE KQ cd.l).support :=
          MvPolynomial.mem_support_iff.mpr fun h0 => hm (by rw [h0, zero_mul])
        have hle := MvPolynomial.le_totalDegree hm'
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at hle
        omega
      omega
    rcases hpd_ne with h0 | h1
    · apply hnotK
      exact common_zero_in_embedKL cd cd.hl_absq (hndvd_pd 0 h0) ha_curve'
        (by rw [← MvPolynomial.pderiv_map, hmap_fE]; exact hsing.1)
    · apply hnotK
      exact common_zero_in_embedKL cd cd.hl_absq (hndvd_pd 1 h1) ha_curve'
        (by rw [← MvPolynomial.pderiv_map, hmap_fE]; exact hsing.2)

-- Helper 5: Sum of fibres and valuation of linear combinations at a place

private lemma sum_mem_fibre_aux {L ML : Type*} [Field L] [Field ML] [Algebra L ML]
    [IsAlgClosed L] [IsFunctionField L ML] {n : ℕ}
    (P : Place L ML) (s : Finset (Fin n)) (f : Fin n → ML) (v : Fin n → L)
    (hf : ∀ i ∈ s, P ∈ fibre L (f i) (v i)) :
    P ∈ fibre L (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mem_fibre]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [mem_fibre] at h1 h2 ⊢
    have hsub_eq :
        (f a + ∑ i ∈ s, f i) - algebraMap L ML (v a + ∑ i ∈ s, v i) =
        (f a - algebraMap L ML (v a)) + ((∑ i ∈ s, f i) - algebraMap L ML (∑ i ∈ s, v i)) := by
      rw [map_add]; ring
    rw [hsub_eq]
    exact lt_of_le_of_lt (P.1.map_add _ _) (max_lt h1 h2)

private lemma sum_val_place_aux {L ML : Type*} [Field L] [Field ML] [Algebra L ML]
    [IsAlgClosed L] [IsFunctionField L ML] {n : ℕ}
    (P : Place L ML) (sigL : Fin n → ML) (c' : Fin n → L) (w0 : L)
    (hregP : ∀ i : Fin n, P.1 (sigL i) ≤ 1)
    (hfib : P ∈ fibre L (∑ i : Fin n, algebraMap L ML (c' i) * sigL i) w0) :
    ∑ i : Fin n, c' i * P.value (sigL i) = w0 := by
  have h1 := sum_mem_fibre_aux P Finset.univ
    (fun i => algebraMap L ML (c' i) * sigL i) (fun i => c' i * P.value (sigL i))
    fun i _ => mul_mem_fibre (by rw [mem_fibre]; simp) ((Place.mem_fibre_iff P).mpr ⟨hregP i, rfl⟩)
  exact fibre.unique h1 hfib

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

-- Helper 6: Eliminate ramification at a K-rational point (abstracted over generic fields)

private lemma elim_ramified_K_aux {K L MK ML : Type*}
    [Field K] [Field L] [Field MK] [Field ML]
    [Algebra K MK] [Algebra L ML] [IsAlgClosed K] [IsAlgClosed L]
    [IsFunctionField K MK] [IsFunctionField L ML]
    {n : ℕ} (ιKL : K →+* L) (φ : MK →+* ML) (hφ_inj : Function.Injective φ)
    (hφ_alg : ∀ c : K, φ (algebraMap K MK c) = algebraMap L ML (ιKL c))
    (sigK : Fin n → MK) (sigL : Fin n → ML)
    (hφ_sig : ∀ i, φ (sigK i) = sigL i)
    (genC_L : Fin n → L)
    (hlin : ∀ α : Fin n → K, (∑ i : Fin n, genC_L i * ιKL (α i) = 0) → ∀ i, α i = 0)
    (P : Place L ML) (P0 : Place K MK)
    (hreg0 : ∀ i : Fin n, P0.1 (sigK i) ≤ 1)
    (hval_ag : ∀ f : MK, P0.1 f ≤ 1 → P.1 (φ f) ≤ 1 ∧ P.value (φ f) = ιKL (P0.value f))
    (hord_u0 : P.ord (φ P0.uniformizer) = 1)
    {i0 : Fin n} (hi0_ord1 : P0.ord (sigK i0 - algebraMap K MK (P0.value (sigK i0))) = 1)
    {y0 : L}
    (hyP : P ∈ fibre L (∑ i : Fin n, algebraMap L ML (genC_L i) * sigL i) y0)
    (hord_y : 2 ≤ P.ord ((∑ i : Fin n, algebraMap L ML (genC_L i) * sigL i) - algebraMap L ML y0)) :
    False := by
  let u0 : MK := P0.uniformizer
  have hu0_ne : u0 ≠ 0 := P0.ne_zero_of_valuation_eq P0.valuation_uniformizer
  let wK : Fin n → MK := fun i => (sigK i - algebraMap K MK (P0.value (sigK i))) / u0
  have hwK_ring : ∀ i : Fin n, P0.1 (wK i) ≤ 1 := fun i => by
    by_cases h0 : sigK i - algebraMap K MK (P0.value (sigK i)) = 0
    · simp [wK, h0]
    · have hlt : P0.1 (sigK i - algebraMap K MK (P0.value (sigK i))) < 1 :=
        mem_fibre.mp ((Place.mem_fibre_iff P0).mpr ⟨hreg0 i, rfl⟩)
      have hord_pos : 0 < P0.ord (sigK i - algebraMap K MK (P0.value (sigK i))) :=
        (P0.valuation_lt_one_iff h0).mp hlt
      have hord_div : 0 ≤ P0.ord (wK i) := by
        change 0 ≤ P0.1.ord ((sigK i - algebraMap K MK (P0.value (sigK i))) / u0)
        rw [P0.1.ord_div h0 hu0_ne]
        have h1 : 0 < P0.1.ord (sigK i - algebraMap K MK (P0.value (sigK i))) := hord_pos
        have h2 : P0.1.ord u0 = 1 := P0.ord_uniformizer
        omega
      exact P0.valuation_le_one_iff.mpr hord_div
  have hwK_i0_ne : P0.value (wK i0) ≠ 0 := by
    have hne0 : sigK i0 - algebraMap K MK (P0.value (sigK i0)) ≠ 0 := by
      intro h0; rw [h0] at hi0_ord1
      have : P0.ord (0 : MK) = 0 := by simp
      omega
    have hord0 : P0.ord (wK i0) = 0 := by
      change P0.1.ord ((sigK i0 - algebraMap K MK (P0.value (sigK i0))) / u0) = 0
      rw [P0.1.ord_div hne0 hu0_ne]
      have h1 : P0.1.ord (sigK i0 - algebraMap K MK (P0.value (sigK i0))) = 1 := hi0_ord1
      have h2 : P0.1.ord u0 = 1 := P0.ord_uniformizer
      omega
    have hv1 : P0.1 (wK i0) = 1 := (P0.1.ord_eq_zero_iff (div_ne_zero hne0 hu0_ne)).mp hord0
    intro hval0
    have hm : P0 ∈ fibre K (wK i0) 0 := (Place.mem_fibre_iff P0).mpr ⟨le_of_eq hv1, hval0⟩
    exact ne_of_lt (by simpa [mem_fibre] using hm) hv1
  have hφu0_ne : φ u0 ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr hu0_ne
  let genYL : ML := ∑ i : Fin n, algebraMap L ML (genC_L i) * sigL i
  have hy0_eq : y0 = ∑ i : Fin n, genC_L i * ιKL (P0.value (sigK i)) := by
    have h1 := sum_mem_fibre_aux P Finset.univ
      (fun i => algebraMap L ML (genC_L i) * sigL i)
      (fun i => genC_L i * ιKL (P0.value (sigK i)))
      (fun i _ => mul_mem_fibre (by rw [mem_fibre]; simp)
        ((Place.mem_fibre_iff P).mpr (by
          have := hval_ag (sigK i) (hreg0 i)
          rwa [hφ_sig] at this)))
    exact fibre.unique hyP h1
  have hQ_eq : (genYL - algebraMap L ML y0) / φ u0 =
      ∑ i : Fin n, algebraMap L ML (genC_L i) * φ (wK i) := by
    dsimp only [genYL]
    rw [hy0_eq, map_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← mul_sub, mul_div_assoc]
    congr 1
    simp only [wK, map_div₀, map_sub, hφ_sig, hφ_alg]
  have hQ_fib : P ∈ fibre L ((genYL - algebraMap L ML y0) / φ u0)
      (∑ i : Fin n, genC_L i * ιKL (P0.value (wK i))) := by
    rw [hQ_eq]
    exact sum_mem_fibre_aux P Finset.univ _ _ fun i _ =>
      mul_mem_fibre (by rw [mem_fibre]; simp)
        ((Place.mem_fibre_iff P).mpr (hval_ag (wK i) (hwK_ring i)))
  have hQ_lt1 : P.1 ((genYL - algebraMap L ML y0) / φ u0) < 1 := by
    by_cases h0 : genYL - algebraMap L ML y0 = 0
    · rw [h0, zero_div, map_zero]; exact zero_lt_one
    · refine (P.valuation_lt_one_iff (div_ne_zero h0 hφu0_ne)).mpr ?_
      have hord_div : P.ord ((genYL - algebraMap L ML y0) / φ u0) =
          P.ord (genYL - algebraMap L ML y0) - P.ord (φ u0) :=
        P.1.ord_div h0 hφu0_ne
      change 2 ≤ P.ord (genYL - algebraMap L ML y0) at hord_y
      change P.ord (φ u0) = 1 at hord_u0
      omega
  have hsum0 : ∑ i : Fin n, genC_L i * ιKL (P0.value (wK i)) = 0 :=
    fibre.unique hQ_fib (by rw [mem_fibre]; simpa using hQ_lt1)
  exact hwK_i0_ne (hlin (fun i => P0.value (wK i)) hsum0 i0)

private lemma elim_ramified_case (cd : CurveData) :
    letI := planeCoord_isPrime cd.hl_absq
    letI : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
    letI := planeCoord_isPrime cd.fL_irred
    letI : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) :=
      planeFunc_isFunctionField cd cd.fL_irred
    (∀ (P : Place KQ (PlaneFunc KQ (fE KQ cd.l))),
      (∀ i : Fin cd.n, P.1 (cd.sig KQ cd.hl_absq i) ≤ 1) →
      ∃ i : Fin cd.n, P.ord (cd.sig KQ cd.hl_absq i -
        algebraMap KQ (PlaneFunc KQ (fE KQ cd.l)) (P.value (cd.sig KQ cd.hl_absq i))) = 1) →
    ∀ {y0 z0 : cd.L} (P : Place cd.L (PlaneFunc cd.L (fE cd.L cd.l))),
      P ∈ fibre cd.L cd.genYL y0 →
      P ∈ fibre cd.L cd.genZL z0 →
      2 ≤ P.ord (cd.genYL - algebraMap cd.L (PlaneFunc cd.L (fE cd.L cd.l)) y0) →
      2 ≤ P.ord (cd.genZL - algebraMap cd.L (PlaneFunc cd.L (fE cd.L cd.l)) z0) →
      False := by
  let _ := planeCoord_isPrime cd.hl_absq
  let _ : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
  let _ := planeCoord_isPrime cd.fL_irred
  let _ : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) :=
    planeFunc_isFunctionField cd cd.fL_irred
  intro hsep_tan y0 z0 P hyP hzP hord_y hord_z
  have hreg : ∀ i : Fin cd.n, P.1 (cd.sig cd.L cd.fL_irred i) ≤ 1 :=
    place_regular_on_sig cd P (fibre.valuation_le_one hyP)
  have hx_le : P.1 (cd.coordX cd.L cd.fL_irred) ≤ 1 := by
    rw [← cd.sig_ix cd.L cd.fL_irred]; exact hreg cd.ix
  have hy_le : P.1 (cd.coordY cd.L cd.fL_irred) ≤ 1 := by
    rw [← cd.sig_iy cd.L cd.fL_irred]; exact hreg cd.iy
  set a0 : cd.L := P.value (cd.coordX cd.L cd.fL_irred)
  set a1 : cd.L := P.value (cd.coordY cd.L cd.fL_irred)
  have hx_fib : P ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) a0 := (Place.mem_fibre_iff P).mpr ⟨hx_le, rfl⟩
  have hy_fib : P ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) a1 := (Place.mem_fibre_iff P).mpr ⟨hy_le, rfl⟩
  have ha_curve : MvPolynomial.aeval ![a0, a1] (fE cd.L cd.l) = 0 := by
    have hm := aeval_mem_fibre_two hx_fib hy_fib (fE cd.L cd.l)
    have hzero : MvPolynomial.aeval ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred] (fE cd.L cd.l) = 0 :=
      (cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _).mpr dvd_rfl
    rw [hzero] at hm
    exact (fibre.unique (by rw [mem_fibre]; simp) hm).symm
  have hgenYL_sum := genYL_sum_eq cd
  have hgenZL_sum := genZL_sum_eq cd
  by_cases hK : a0 ∈ Set.range (embedKL cd) ∧ a1 ∈ Set.range (embedKL cd)
  · rcases hK with ⟨⟨c0, hc0⟩, ⟨c1, hc1⟩⟩
    obtain ⟨P0, hP0, hval_ag, hord_u0, _⟩ :=
      place_restrict_K cd (a0 := c0) (a1 := c1) P (by rw [hc0]; exact hx_fib) (by rw [hc1]; exact hy_fib)
    have hreg0 : ∀ i : Fin cd.n, P0.1 (cd.sig KQ cd.hl_absq i) ≤ 1 := fun i => by
      change cd.sig KQ cd.hl_absq i ∈ P0.ring; rw [hP0]
      change P.1 (embedFuncKL cd (cd.sig KQ cd.hl_absq i)) ≤ 1
      rw [embedFuncKL_sig]; exact hreg i
    obtain ⟨i0, hi0_ord1⟩ := hsep_tan P0 hreg0
    have hlin : ∀ α : Fin cd.n → KQ, (∑ i : Fin cd.n, genC cd (Fin.castAdd cd.n i) * embedKL cd (α i) = 0) →
        ∀ i, α i = 0 := fun α hsum => by
      let _ : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
      have hsum' : ∑ i : Fin cd.n, α i • genC cd (Fin.castAdd cd.n i) = 0 := by
        rw [← hsum]
        refine Finset.sum_congr rfl fun i _ => by
          change embedKL cd (α i) * genC cd (Fin.castAdd cd.n i) = _; ring
      exact (Fintype.linearIndependent_iff.mp (linearIndependent_genC_left cd)) α hsum'
    exact elim_ramified_K_aux (embedKL cd).toRingHom (embedFuncKL cd) (embedFuncKL_injective cd)
      (embedFuncKL_algebraMap cd) (cd.sig KQ cd.hl_absq) (cd.sig cd.L cd.fL_irred)
      (embedFuncKL_sig cd) (fun i => genC cd (Fin.castAdd cd.n i)) hlin
      P P0 hreg0 hval_ag hord_u0 hi0_ord1 (hgenYL_sum ▸ hyP) (hgenYL_sum ▸ hord_y)
  · obtain ⟨hD_ne, hsmooth⟩ := notK_good cd a0 a1 ha_curve hK
    rw [hgenYL_sum] at hord_y
    rw [hgenZL_sum] at hord_z
    exact no_ramified_smooth_point cd ha_curve hD_ne hsmooth P hx_fib hy_fib hord_y hord_z

-- Helper 7: Neither of two distinct places over (y0, z0) lies over a KQ-rational point

private lemma no_K_point_of_two_places (cd : CurveData) :
    letI := planeCoord_isPrime cd.hl_absq
    letI : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
    letI := planeCoord_isPrime cd.fL_irred
    letI : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) :=
      planeFunc_isFunctionField cd cd.fL_irred
    (∀ (P1 P2 : Place KQ (PlaneFunc KQ (fE KQ cd.l))),
      P1 ≠ P2 →
      (∀ i : Fin cd.n, P1.1 (cd.sig KQ cd.hl_absq i) ≤ 1) →
      (∀ i : Fin cd.n, P2.1 (cd.sig KQ cd.hl_absq i) ≤ 1) →
      ∃ i : Fin cd.n, P1.value (cd.sig KQ cd.hl_absq i) ≠ P2.value (cd.sig KQ cd.hl_absq i)) →
    ∀ {y0 z0 : cd.L} (Pa Pb : Place cd.L (PlaneFunc cd.L (fE cd.L cd.l)))
      (pa0 pa1 pb0 pb1 : cd.L),
      Pa ≠ Pb →
      (∀ i : Fin cd.n, Pa.1 (cd.sig cd.L cd.fL_irred i) ≤ 1) →
      (∀ i : Fin cd.n, Pb.1 (cd.sig cd.L cd.fL_irred i) ≤ 1) →
      Pa ∈ fibre cd.L cd.genYL y0 → Pa ∈ fibre cd.L cd.genZL z0 →
      Pb ∈ fibre cd.L cd.genYL y0 → Pb ∈ fibre cd.L cd.genZL z0 →
      Pa ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) pa0 →
      Pa ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) pa1 →
      Pb ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) pb0 →
      Pb ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) pb1 →
      MvPolynomial.aeval ![pb0, pb1] (fE cd.L cd.l) = 0 →
      ¬ (pa0 ∈ Set.range (embedKL cd) ∧ pa1 ∈ Set.range (embedKL cd)) := by
  let _ := planeCoord_isPrime cd.hl_absq
  let _ : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
  let _ := planeCoord_isPrime cd.fL_irred
  let _ : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) :=
    planeFunc_isFunctionField cd cd.fL_irred
  let _ : Algebra KQ cd.L := (embedKL cd).toRingHom.toAlgebra
  intro hsep_pts y0 z0 Pa Pb pa0 pa1 pb0 pb1 hne hregA hregB hyA hzA hyB hzB hxa hya hxb hyb hb_crv hKa
  have hgenYL_sum := genYL_sum_eq cd
  have hgenZL_sum := genZL_sum_eq cd
  rcases hKa with ⟨⟨ca0, hca0⟩, ⟨ca1, hca1⟩⟩
  obtain ⟨Pa0, hPa0, hvalA, _, huniqA⟩ :=
    place_restrict_K cd (a0 := ca0) (a1 := ca1) Pa (by rw [hca0]; exact hxa) (by rw [hca1]; exact hya)
  have hregA0 : ∀ i : Fin cd.n, Pa0.1 (cd.sig KQ cd.hl_absq i) ≤ 1 := fun i => by
    change cd.sig KQ cd.hl_absq i ∈ Pa0.ring; rw [hPa0]
    change Pa.1 (embedFuncKL cd (cd.sig KQ cd.hl_absq i)) ≤ 1; rw [embedFuncKL_sig]; exact hregA i
  have hvalA_sig : ∀ i : Fin cd.n, Pa.value (cd.sig cd.L cd.fL_irred i) =
      embedKL cd (Pa0.value (cd.sig KQ cd.hl_absq i)) := fun i => by
    have := (hvalA (cd.sig KQ cd.hl_absq i) (hregA0 i)).2; rwa [embedFuncKL_sig] at this
  by_cases hKb : pb0 ∈ Set.range (embedKL cd) ∧ pb1 ∈ Set.range (embedKL cd)
  · rcases hKb with ⟨⟨cb0, hcb0⟩, ⟨cb1, hcb1⟩⟩
    obtain ⟨Pb0, hPb0, hvalB, _, _⟩ :=
      place_restrict_K cd (a0 := cb0) (a1 := cb1) Pb (by rw [hcb0]; exact hxb) (by rw [hcb1]; exact hyb)
    have hregB0 : ∀ i : Fin cd.n, Pb0.1 (cd.sig KQ cd.hl_absq i) ≤ 1 := fun i => by
      change cd.sig KQ cd.hl_absq i ∈ Pb0.ring; rw [hPb0]
      change Pb.1 (embedFuncKL cd (cd.sig KQ cd.hl_absq i)) ≤ 1; rw [embedFuncKL_sig]; exact hregB i
    have hvalB_sig : ∀ i : Fin cd.n, Pb.value (cd.sig cd.L cd.fL_irred i) =
        embedKL cd (Pb0.value (cd.sig KQ cd.hl_absq i)) := fun i => by
      have := (hvalB (cd.sig KQ cd.hl_absq i) (hregB0 i)).2; rwa [embedFuncKL_sig] at this
    have hP0_ne : Pa0 ≠ Pb0 := fun heq => hne (huniqA Pb (heq ▸ hPb0)).symm
    obtain ⟨i0, hi0_ne⟩ := hsep_pts Pa0 Pb0 hP0_ne hregA0 hregB0
    have hsumA := sum_val_place_aux Pa (cd.sig cd.L cd.fL_irred) (fun i => genC cd (Fin.castAdd cd.n i))
      y0 hregA (hgenYL_sum ▸ hyA)
    have hsumB := sum_val_place_aux Pb (cd.sig cd.L cd.fL_irred) (fun i => genC cd (Fin.castAdd cd.n i))
      y0 hregB (hgenYL_sum ▸ hyB)
    have hdiff : ∑ i : Fin cd.n, (Pa0.value (cd.sig KQ cd.hl_absq i) -
        Pb0.value (cd.sig KQ cd.hl_absq i)) • genC cd (Fin.castAdd cd.n i) = 0 := by
      have h1 : ∑ i : Fin cd.n, genC cd (Fin.castAdd cd.n i) *
          (Pa.value (cd.sig cd.L cd.fL_irred i) - Pb.value (cd.sig cd.L cd.fL_irred i)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, hsumA, hsumB, sub_self]
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hvalA_sig i, hvalB_sig i]
      change embedKL cd (Pa0.value (cd.sig KQ cd.hl_absq i) - Pb0.value (cd.sig KQ cd.hl_absq i)) *
        genC cd (Fin.castAdd cd.n i) = _
      rw [map_sub]; ring
    have h0_i0 := (Fintype.linearIndependent_iff.mp (linearIndependent_genC_left cd))
      (fun i => Pa0.value (cd.sig KQ cd.hl_absq i) - Pb0.value (cd.sig KQ cd.hl_absq i)) hdiff i0
    exact hi0_ne (sub_eq_zero.mp h0_i0)
  · obtain ⟨hDb_ne, _⟩ := notK_good cd pb0 pb1 hb_crv hKb
    have hvalB_eq : ∀ i : Fin cd.n, Pb.value (cd.sig cd.L cd.fL_irred i) =
        MvPolynomial.aeval ![pb0, pb1] (fE cd.L (cd.r i)) / MvPolynomial.aeval ![pb0, pb1] (fE cd.L cd.D) := by
      intro i
      have hm : Pb ∈ fibre cd.L (cd.sig cd.L cd.fL_irred i)
          (MvPolynomial.aeval ![pb0, pb1] (fE cd.L (cd.r i)) / MvPolynomial.aeval ![pb0, pb1] (fE cd.L cd.D)) := by
        change Pb ∈ fibre cd.L (MvPolynomial.aeval ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred]
          (fE cd.L (cd.r i)) / MvPolynomial.aeval ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred]
          (fE cd.L cd.D)) _
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_mem_fibre (aeval_mem_fibre_two hxb hyb _)
          (inv_mem_fibre (aeval_mem_fibre_two hxb hyb _) hDb_ne)
      exact ((Place.mem_fibre_iff Pb).mp hm).2
    let α : Fin cd.n → cd.L := fun i =>
      Pb.value (cd.sig cd.L cd.fL_irred i) - Pa.value (cd.sig cd.L cd.fL_irred i)
    have hmem_Kb : ∀ p : MvPolynomial (Fin 2) ℤ,
        MvPolynomial.aeval ![pb0, pb1] (MvPolynomial.map (Int.castRingHom cd.L) p) ∈
          IntermediateField.adjoin KQ ({pb0, pb1} : Set cd.L) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C z =>
        simp only [MvPolynomial.map_C, aeval_C]
        rw [show (algebraMap cd.L cd.L) ((Int.castRingHom cd.L) z) = algebraMap KQ cd.L (z : KQ) by simp]
        exact IntermediateField.algebraMap_mem _ _
      | add p1 p2 ih1 ih2 => rw [map_add, map_add]; exact add_mem ih1 ih2
      | mul_X p1 i ih =>
        rw [map_mul, map_mul, MvPolynomial.map_X, aeval_X]
        refine mul_mem ih ?_
        fin_cases i
        · exact IntermediateField.subset_adjoin KQ _ (Set.mem_insert pb0 _)
        · exact IntermediateField.subset_adjoin KQ _ (Set.mem_insert_of_mem pb0 (Set.mem_singleton pb1))
    have hα_Kb : ∀ i : Fin cd.n, α i ∈ IntermediateField.adjoin KQ ({pb0, pb1} : Set cd.L) := fun i => by
      dsimp only [α]
      rw [hvalB_eq i, hvalA_sig i]
      refine sub_mem (div_mem (hmem_Kb _) (hmem_Kb _)) ?_
      exact IntermediateField.algebraMap_mem _ (Pa0.value (cd.sig KQ cd.hl_absq i))
    have hα_ne : ∃ i0 : Fin cd.n, α i0 ≠ 0 := by
      by_contra hall; push Not at hall
      have hx_eq : pb0 = pa0 := by
        have h1 := hall cd.ix
        dsimp only [α] at h1
        rw [cd.sig_ix cd.L cd.fL_irred] at h1
        have hb_x : Pb.value (cd.coordX cd.L cd.fL_irred) = pb0 := ((Place.mem_fibre_iff Pb).mp hxb).2
        have ha_x : Pa.value (cd.coordX cd.L cd.fL_irred) = pa0 := ((Place.mem_fibre_iff Pa).mp hxa).2
        rw [hb_x, ha_x] at h1
        exact sub_eq_zero.mp h1
      have hy_eq : pb1 = pa1 := by
        have h1 := hall cd.iy
        dsimp only [α] at h1
        rw [cd.sig_iy cd.L cd.fL_irred] at h1
        have hb_y : Pb.value (cd.coordY cd.L cd.fL_irred) = pb1 := ((Place.mem_fibre_iff Pb).mp hyb).2
        have ha_y : Pa.value (cd.coordY cd.L cd.fL_irred) = pa1 := ((Place.mem_fibre_iff Pa).mp hya).2
        rw [hb_y, ha_y] at h1
        exact sub_eq_zero.mp h1
      exact hKb ⟨⟨ca0, hca0.trans hx_eq.symm⟩, ⟨ca1, hca1.trans hy_eq.symm⟩⟩
    have hsumY_A := sum_val_place_aux Pa (cd.sig cd.L cd.fL_irred) (fun i => genC cd (Fin.castAdd cd.n i))
      y0 hregA (hgenYL_sum ▸ hyA)
    have hsumY_B := sum_val_place_aux Pb (cd.sig cd.L cd.fL_irred) (fun i => genC cd (Fin.castAdd cd.n i))
      y0 hregB (hgenYL_sum ▸ hyB)
    have hsumZ_A := sum_val_place_aux Pa (cd.sig cd.L cd.fL_irred) (fun i => genC cd (Fin.natAdd cd.n i))
      z0 hregA (hgenZL_sum ▸ hzA)
    have hsumZ_B := sum_val_place_aux Pb (cd.sig cd.L cd.fL_irred) (fun i => genC cd (Fin.natAdd cd.n i))
      z0 hregB (hgenZL_sum ▸ hzB)
    have h1 : ∑ i : Fin cd.n, genC cd (Fin.castAdd cd.n i) * α i = 0 := by
      simp only [α, mul_sub, Finset.sum_sub_distrib, hsumY_B, hsumY_A, sub_self]
    have h2 : ∑ i : Fin cd.n, genC cd (Fin.natAdd cd.n i) * α i = 0 := by
      simp only [α, mul_sub, Finset.sum_sub_distrib, hsumZ_B, hsumZ_A, sub_self]
    exact no_double_linear_relation_on_curve cd hb_crv hα_Kb hα_ne h1 h2

-- Main theorem body parameterized by CurveData

private lemma main_proof_cd (cd : CurveData)
    (hl_one : Irreducible (MvPolynomial.map (Int.castRingHom KQ) (mpoly cd.l)) ∧
      ¬ (Irreducible (MvPolynomial.map (Int.castRingHom KQ) (mpoly cd.l)) ∧
        ∀ E : WeierstrassCurve KQ, ∀ [_h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
          MvPolynomial.aeval ![x, y] (mpoly cd.l) = 0 → IsAlgebraic KQ x ∧ IsAlgebraic KQ y) ∧
      ¬ (∃ x y : RatFunc KQ, MvPolynomial.aeval ![x, y] (mpoly cd.l) = 0 ∧
        ¬ (IsAlgebraic KQ x ∧ IsAlgebraic KQ y)))
    (g : MvPolynomial (Fin 2) cd.R)
    (hg_deg : (MvPolynomial.map (algebraMap cd.R cd.F) g).totalDegree = cd.n)
    (hg_spec : ∀ (x : Fin cd.m → ℚ) (u : cd.V),
      let y := ∑ i : Fin cd.n, (algebraMap ℚ KQ (x (Fin.castAdd cd.n i))) * cd.sec i u
      let z := ∑ i : Fin cd.n, (algebraMap ℚ KQ (x (Fin.natAdd cd.n i))) * cd.sec i u
      MvPolynomial.aeval ![y, z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0)
    (u : cd.L × cd.L)
    (huW : ∀ f ∈ insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g)),
      MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (algebraMap cd.R cd.F) f) = 0) :
    ∃ a : cd.L × cd.L,
      (MvPolynomial.aeval ![a.1, a.2] (mpoly cd.l) = 0 ∧ MvPolynomial.aeval ![a.1, a.2] (mpoly cd.D) ≠ 0) ∧
      (∃ i : Fin 2, MvPolynomial.aeval ![a.1, a.2] (MvPolynomial.pderiv i (mpoly cd.l)) ≠ 0) ∧
      ∃ b : cd.L × cd.L,
        (MvPolynomial.aeval ![b.1, b.2] (mpoly cd.l) = 0 ∧ MvPolynomial.aeval ![b.1, b.2] (mpoly cd.D) ≠ 0) ∧
        a ≠ b ∧
        (∑ i : Fin cd.n, genC cd (Fin.castAdd cd.n i) *
            (MvPolynomial.aeval ![a.1, a.2] (mpoly (cd.r i)) / MvPolynomial.aeval ![a.1, a.2] (mpoly cd.D)),
         ∑ i : Fin cd.n, genC cd (Fin.natAdd cd.n i) *
            (MvPolynomial.aeval ![a.1, a.2] (mpoly (cd.r i)) / MvPolynomial.aeval ![a.1, a.2] (mpoly cd.D))) = u ∧
        (∑ i : Fin cd.n, genC cd (Fin.castAdd cd.n i) *
            (MvPolynomial.aeval ![b.1, b.2] (mpoly (cd.r i)) / MvPolynomial.aeval ![b.1, b.2] (mpoly cd.D)),
         ∑ i : Fin cd.n, genC cd (Fin.natAdd cd.n i) *
            (MvPolynomial.aeval ![b.1, b.2] (mpoly (cd.r i)) / MvPolynomial.aeval ![b.1, b.2] (mpoly cd.D))) = u := by
  classical
  let _ := planeCoord_isPrime cd.hl_absq
  let _ : IsFunctionField KQ (PlaneFunc KQ (fE KQ cd.l)) := planeFunc_isFunctionField cd cd.hl_absq
  let _ := planeCoord_isPrime cd.fF_irred
  let _ := planeCoord_isPrime cd.fL_irred
  let _ : IsFunctionField cd.L (PlaneFunc cd.L (fE cd.L cd.l)) := planeFunc_isFunctionField cd cd.fL_irred
  -- Step 1: Identify gL as irreducible defining equation of (genYL, genZL)
  obtain ⟨hgL_irr, hgF_eval⟩ := identify_generic_equation cd g hg_deg hg_spec
  let gL : MvPolynomial (Fin 2) cd.L := MvPolynomial.map (algebraMap cd.R cd.L) g
  have hgL_eval : MvPolynomial.aeval ![cd.genYL, cd.genZL] gL = 0 := by
    let φFL := planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)
    have h1 := congrArg φFL hgF_eval
    rw [map_zero] at h1
    have hcomp : algebraMap cd.R cd.L = (algebraMap cd.F cd.L).comp (algebraMap cd.R cd.F) :=
      IsScalarTower.algebraMap_eq cd.R cd.F cd.L
    have h2 : φFL (MvPolynomial.aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) g)) =
        MvPolynomial.aeval ![cd.genYL, cd.genZL] gL := by
      dsimp only [gL]
      rw [hcomp, ← MvPolynomial.map_map]
      induction MvPolynomial.map (algebraMap cd.R cd.F) g using MvPolynomial.induction_on with
      | C a =>
        simp only [aeval_C, MvPolynomial.map_C]
        exact φFL.commutes a
      | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
      | mul_X p1 i ih =>
        simp only [map_mul, MvPolynomial.map_X, aeval_X, ih]
        congr 1; fin_cases i <;> rfl
    rw [← h2]; exact h1
  have hrel_gL : ∀ p : MvPolynomial (Fin 2) cd.L, MvPolynomial.aeval ![cd.genYL, cd.genZL] p = 0 ↔ gL ∣ p :=
    aeval_eq_zero_iff_dvd_of_irred_transcendental hgL_irr hgL_eval cd.genYL_transcendental
  rcases u with ⟨y0, z0⟩
  have hgL_u0 : MvPolynomial.aeval ![y0, z0] gL = 0 := by
    have h := huW g (Finset.mem_insert_self g _)
    have hcomp : algebraMap cd.R cd.L = (algebraMap cd.F cd.L).comp (algebraMap cd.R cd.F) :=
      IsScalarTower.algebraMap_eq cd.R cd.F cd.L
    dsimp only [gL]
    rw [hcomp, ← MvPolynomial.map_map, MvPolynomial.aeval_map_algebraMap]
    exact h
  have hgL_dx0 : MvPolynomial.aeval ![y0, z0] (MvPolynomial.pderiv 0 gL) = 0 := by
    have h := huW (MvPolynomial.pderiv 0 g)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩))
    have hcomp : algebraMap cd.R cd.L = (algebraMap cd.F cd.L).comp (algebraMap cd.R cd.F) :=
      IsScalarTower.algebraMap_eq cd.R cd.F cd.L
    dsimp only [gL]
    rw [MvPolynomial.pderiv_map, hcomp, ← MvPolynomial.map_map, MvPolynomial.aeval_map_algebraMap]
    exact h
  have hgL_dy0 : MvPolynomial.aeval ![y0, z0] (MvPolynomial.pderiv 1 gL) = 0 := by
    have h := huW (MvPolynomial.pderiv 1 g)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩))
    have hcomp : algebraMap cd.R cd.L = (algebraMap cd.F cd.L).comp (algebraMap cd.R cd.F) :=
      IsScalarTower.algebraMap_eq cd.R cd.F cd.L
    dsimp only [gL]
    rw [MvPolynomial.pderiv_map, hcomp, ← MvPolynomial.map_map, MvPolynomial.aeval_map_algebraMap]
    exact h
  obtain ⟨hsep_pts, hsep_tan⟩ := linearSysK_separates cd hl_one
  -- Step 2: Two distinct places P1 != P2 over (y0, z0)
  have htwo_places : ∃ P1 P2 : Place cd.L (PlaneFunc cd.L (fE cd.L cd.l)), P1 ≠ P2 ∧
      P1 ∈ fibre cd.L cd.genYL y0 ∧ P1 ∈ fibre cd.L cd.genZL z0 ∧
      P2 ∈ fibre cd.L cd.genYL y0 ∧ P2 ∈ fibre cd.L cd.genZL z0 := by
    rcases singular_point_two_places_or_ramified hrel_gL hgL_u0 hgL_dx0 hgL_dy0 with
      htwo | ⟨P, hyP, hzP, hord_y, hord_z⟩
    · exact htwo
    · exact absurd (elim_ramified_case cd hsep_tan P hyP hzP hord_y hord_z) False.elim
  -- Step 3: Get two distinct points a, b in Y
  rcases htwo_places with ⟨P1, P2, hP_ne, hy1, hz1, hy2, hz2⟩
  have hreg1 : ∀ i : Fin cd.n, P1.1 (cd.sig cd.L cd.fL_irred i) ≤ 1 :=
    place_regular_on_sig cd P1 (fibre.valuation_le_one hy1)
  have hreg2 : ∀ i : Fin cd.n, P2.1 (cd.sig cd.L cd.fL_irred i) ≤ 1 :=
    place_regular_on_sig cd P2 (fibre.valuation_le_one hy2)
  have hx1_le : P1.1 (cd.coordX cd.L cd.fL_irred) ≤ 1 := by rw [← cd.sig_ix cd.L cd.fL_irred]; exact hreg1 cd.ix
  have hy1_le : P1.1 (cd.coordY cd.L cd.fL_irred) ≤ 1 := by rw [← cd.sig_iy cd.L cd.fL_irred]; exact hreg1 cd.iy
  have hx2_le : P2.1 (cd.coordX cd.L cd.fL_irred) ≤ 1 := by rw [← cd.sig_ix cd.L cd.fL_irred]; exact hreg2 cd.ix
  have hy2_le : P2.1 (cd.coordY cd.L cd.fL_irred) ≤ 1 := by rw [← cd.sig_iy cd.L cd.fL_irred]; exact hreg2 cd.iy
  set a0 : cd.L := P1.value (cd.coordX cd.L cd.fL_irred)
  set a1 : cd.L := P1.value (cd.coordY cd.L cd.fL_irred)
  set b0 : cd.L := P2.value (cd.coordX cd.L cd.fL_irred)
  set b1 : cd.L := P2.value (cd.coordY cd.L cd.fL_irred)
  have hx1_fib : P1 ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) a0 := (Place.mem_fibre_iff P1).mpr ⟨hx1_le, rfl⟩
  have hy1_fib : P1 ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) a1 := (Place.mem_fibre_iff P1).mpr ⟨hy1_le, rfl⟩
  have hx2_fib : P2 ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) b0 := (Place.mem_fibre_iff P2).mpr ⟨hx2_le, rfl⟩
  have hy2_fib : P2 ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) b1 := (Place.mem_fibre_iff P2).mpr ⟨hy2_le, rfl⟩
  have ha_curve : MvPolynomial.aeval ![a0, a1] (fE cd.L cd.l) = 0 := by
    have hm := aeval_mem_fibre_two hx1_fib hy1_fib (fE cd.L cd.l)
    have hzero : MvPolynomial.aeval ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred] (fE cd.L cd.l) = 0 :=
      (cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _).mpr dvd_rfl
    rw [hzero] at hm
    exact (fibre.unique (by rw [mem_fibre]; simp) hm).symm
  have hb_curve : MvPolynomial.aeval ![b0, b1] (fE cd.L cd.l) = 0 := by
    have hm := aeval_mem_fibre_two hx2_fib hy2_fib (fE cd.L cd.l)
    have hzero : MvPolynomial.aeval ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred] (fE cd.L cd.l) = 0 :=
      (cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _).mpr dvd_rfl
    rw [hzero] at hm
    exact (fibre.unique (by rw [mem_fibre]; simp) hm).symm
  have ha_notK : ¬ (a0 ∈ Set.range (embedKL cd) ∧ a1 ∈ Set.range (embedKL cd)) :=
    no_K_point_of_two_places cd hsep_pts P1 P2 a0 a1 b0 b1 hP_ne hreg1 hreg2 hy1 hz1 hy2 hz2
      hx1_fib hy1_fib hx2_fib hy2_fib hb_curve
  have hb_notK : ¬ (b0 ∈ Set.range (embedKL cd) ∧ b1 ∈ Set.range (embedKL cd)) :=
    no_K_point_of_two_places cd hsep_pts P2 P1 b0 b1 a0 a1 hP_ne.symm hreg2 hreg1 hy2 hz2 hy1 hz1
      hx2_fib hy2_fib hx1_fib hy1_fib ha_curve
  obtain ⟨hDa_ne, ha_smooth⟩ := notK_good cd a0 a1 ha_curve ha_notK
  obtain ⟨hDb_ne, _⟩ := notK_good cd b0 b1 hb_curve hb_notK
  have hab_ne : (a0, a1) ≠ (b0, b1) := by
    intro heq
    have h0 : a0 = b0 := congrArg Prod.fst heq
    have h1 : a1 = b1 := congrArg Prod.snd heq
    have hG_eval : MvPolynomial.aeval ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred] (fE cd.L cd.l) = 0 :=
      (cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _).mpr dvd_rfl
    have htopL : cd.L⟮cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred⟯ = ⊤ :=
      planeFunc_adjoin_eq_top cd cd.fL_irred
    exact hP_ne (unique_place_of_smooth_point hG_eval htopL ha_curve ha_smooth
      hx1_fib hy1_fib (by rw [h0]; exact hx2_fib) (by rw [h1]; exact hy2_fib))
  have heval_eq : ∀ (a : AList) (u : cd.L × cd.L),
      MvPolynomial.aeval ![u.1, u.2] (mpoly a) = MvPolynomial.aeval ![u.1, u.2] (fE cd.L a) := fun a u => by
    simp only [fE, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
    rw [show (algebraMap cd.L cd.L).comp (Int.castRingHom cd.L) = algebraMap ℤ cd.L from
      Subsingleton.elim _ _]
  have hgenYL_sum := genYL_sum_eq cd
  have hgenZL_sum := genZL_sum_eq cd
  have hf_eq : ∀ (P : Place cd.L (PlaneFunc cd.L (fE cd.L cd.l))) (p0 p1 : cd.L),
      (∀ i : Fin cd.n, P.1 (cd.sig cd.L cd.fL_irred i) ≤ 1) →
      P ∈ fibre cd.L cd.genYL y0 → P ∈ fibre cd.L cd.genZL z0 →
      P ∈ fibre cd.L (cd.coordX cd.L cd.fL_irred) p0 →
      P ∈ fibre cd.L (cd.coordY cd.L cd.fL_irred) p1 →
      MvPolynomial.aeval ![p0, p1] (fE cd.L cd.D) ≠ 0 →
      (∑ i : Fin cd.n, genC cd (Fin.castAdd cd.n i) *
          (MvPolynomial.aeval ![p0, p1] (mpoly (cd.r i)) / MvPolynomial.aeval ![p0, p1] (mpoly cd.D)),
       ∑ i : Fin cd.n, genC cd (Fin.natAdd cd.n i) *
          (MvPolynomial.aeval ![p0, p1] (mpoly (cd.r i)) / MvPolynomial.aeval ![p0, p1] (mpoly cd.D))) = (y0, z0) := by
    intro P p0 p1 hregP hyP hzP hxp hyp hDp_ne
    have hvalP : ∀ i : Fin cd.n, P.value (cd.sig cd.L cd.fL_irred i) =
        MvPolynomial.aeval ![p0, p1] (mpoly (cd.r i)) / MvPolynomial.aeval ![p0, p1] (mpoly cd.D) := by
      intro i
      rw [heval_eq (cd.r i) (p0, p1), heval_eq cd.D (p0, p1)]
      have hm : P ∈ fibre cd.L (cd.sig cd.L cd.fL_irred i)
          (MvPolynomial.aeval ![p0, p1] (fE cd.L (cd.r i)) / MvPolynomial.aeval ![p0, p1] (fE cd.L cd.D)) := by
        change P ∈ fibre cd.L (MvPolynomial.aeval ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred]
          (fE cd.L (cd.r i)) / MvPolynomial.aeval ![cd.coordX cd.L cd.fL_irred, cd.coordY cd.L cd.fL_irred]
          (fE cd.L cd.D)) _
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_mem_fibre (aeval_mem_fibre_two hxp hyp _)
          (inv_mem_fibre (aeval_mem_fibre_two hxp hyp _) hDp_ne)
      exact ((Place.mem_fibre_iff P).mp hm).2
    refine Prod.ext ?_ ?_
    · have h := sum_val_place_aux P (cd.sig cd.L cd.fL_irred) (fun i => genC cd (Fin.castAdd cd.n i))
        y0 hregP (hgenYL_sum ▸ hyP)
      simpa [hvalP] using h
    · have h := sum_val_place_aux P (cd.sig cd.L cd.fL_irred) (fun i => genC cd (Fin.natAdd cd.n i))
        z0 hregP (hgenZL_sum ▸ hzP)
      simpa [hvalP] using h
  have ha_sm : ∃ i : Fin 2, MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv i (mpoly cd.l)) ≠ 0 := by
    have hpd_eq : ∀ i : Fin 2,
        MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv i (mpoly cd.l)) =
        MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv i (fE cd.L cd.l)) := fun i => by
      simp only [fE, MvPolynomial.pderiv_map, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
      rw [show (algebraMap cd.L cd.L).comp (Int.castRingHom cd.L) = algebraMap ℤ cd.L from
        Subsingleton.elim _ _]
    rcases ha_smooth with h0 | h1
    · exact ⟨0, by rwa [hpd_eq 0]⟩
    · exact ⟨1, by rwa [hpd_eq 1]⟩
  refine ⟨(a0, a1), ⟨?_, ?_⟩, ha_sm, (b0, b1), ⟨?_, ?_⟩, hab_ne, ?_, ?_⟩
  · rw [heval_eq cd.l (a0, a1)]; exact ha_curve
  · rw [heval_eq cd.D (a0, a1)]; exact hDa_ne
  · rw [heval_eq cd.l (b0, b1)]; exact hb_curve
  · rw [heval_eq cd.D (b0, b1)]; exact hDb_ne
  · exact hf_eq P1 a0 a1 hreg1 hy1 hz1 hx1_fib hy1_fib hDa_ne
  · exact hf_eq P2 b0 b1 hreg2 hy2 hz2 hx2_fib hy2_fib hDb_ne

end Conjectures.CenterManuscripts.ModelProjectionSingleBranch

theorem Conjectures.CenterManuscripts.ModelProjectionSingleBranch : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let marked := fun l => ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u; ∀ l, one l → (∃ u, bad l u) → ¬ marked l → let n := (poly l).totalDegree; let A := List (ℤ × ℕ × ℕ); ∀ (D : A) (r : Fin n → A), let V := {u : K × K | ev l u = 0 ∧ ev D u ≠ 0}; let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val; (V.Nonempty ∧ (∃ i : Fin n, ∀ u : V, s i u = 1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧ ∀ k : ℕ, 1 ≤ k → Module.finrank K (Submodule.span K (Set.range (fun j : Fin k → Fin n => fun u : V => ∏ i : Fin k, s (j i) u))) = k * n) → let m := n + n; let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ g : MvPolynomial (Fin 2) R, ((MvPolynomial.map (algebraMap R F) g).totalDegree = n ∧ ∀ (x : Fin m → ℚ) (u : V), let y := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.castAdd n i))) * s i u; let z := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.natAdd n i))) * s i u; MvPolynomial.aeval ![y,z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) → let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g)); let L := AlgebraicClosure F; let W := {u : L × L | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0}; let evalL := fun (a : A) (u : L × L) => MvPolynomial.aeval ![u.1,u.2] (poly a); let Y := {u : L × L | evalL l u = 0 ∧ evalL D u ≠ 0}; let t := fun (i : Fin n) (u : L × L) => evalL (r i) u / evalL D u; let c := fun j : Fin m => algebraMap F L (algebraMap R F (MvPolynomial.X j)); let f := fun u : L × L => (∑ i : Fin n, c (Fin.castAdd n i) * t i u, ∑ i : Fin n, c (Fin.natAdd n i) * t i u); let der := fun (a : A) (u : L × L) (i : Fin 2) => MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly a)); let sm := fun (u : L × L) => ∃ i : Fin 2, der l u i ≠ 0; let tan := fun (u : L × L) (a : A) => der l u 1 * der a u 0 - der l u 0 * der a u 1; let v := fun (u : L × L) (i : Fin n) => tan u (r i) * evalL D u - evalL (r i) u * tan u D; let reg := fun u => (∑ i : Fin n, c (Fin.castAdd n i) * v u i) ≠ 0 ∨ (∑ i : Fin n, c (Fin.natAdd n i) * v u i) ≠ 0; (∀ w ∈ W, ∃ u ∈ Y, sm u ∧ f u = w) ∧ ∀ u ∈ Y, sm u → reg u → (∀ b ∈ Y, f b = f u → b = u) → f u ∉ W) := by
  classical
  dsimp only
  intro l hl_one _ _ D r ⟨hV_ne, ⟨i_one, hi_one⟩, ⟨i_x, hi_x⟩, ⟨i_y, hi_y⟩, hdim⟩ g ⟨hg_deg, hg_spec⟩
  let cd : Conjectures.CenterManuscripts.ModelProjectionEquation.CurveData :=
    { l := l
      hl_absq := hl_one.1
      D := D
      r := r
      hV := hV_ne
      h1 := ⟨i_one, hi_one⟩
      hx := ⟨i_x, hi_x⟩
      hy := ⟨i_y, hi_y⟩
      hdim := hdim }
  constructor
  · intro w hwW
    obtain ⟨a, haY, ha_sm, _, _, _, hfa, _⟩ :=
      Conjectures.CenterManuscripts.ModelProjectionSingleBranch.main_proof_cd cd hl_one g hg_deg hg_spec w hwW
    exact ⟨a, haY, ha_sm, hfa⟩
  · intro u huY _ _ huniq hfuW
    obtain ⟨a, haY, _, b, hbY, hab, hfa, hfb⟩ :=
      Conjectures.CenterManuscripts.ModelProjectionSingleBranch.main_proof_cd cd hl_one g hg_deg hg_spec _ hfuW
    exact hab ((huniq a haY hfa).trans (huniq b hbY hfb).symm)
