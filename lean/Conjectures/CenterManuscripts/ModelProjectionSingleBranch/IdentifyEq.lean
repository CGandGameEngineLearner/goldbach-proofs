import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionSingleBranch

open MvPolynomial IntermediateField
open Conjectures.CenterManuscripts.ModelProjectionEquation

private lemma exists_max_deg_monomial {E : Type*} [Field E] {P : MvPolynomial (Fin 2) E} (hP : P ≠ 0) :
    ∃ m ∈ P.support, m 0 + m 1 = P.totalDegree ∧
      ∀ m' ∈ P.support, m' 0 + m' 1 = P.totalDegree → m' 0 ≤ m 0 := by
  classical
  let S := P.support.filter (fun m => m 0 + m 1 = P.totalDegree)
  have hS : S.Nonempty := by
    have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image P.support (fun m => m.sum fun _ e => e) hsupp
    refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
    have hdeg : P.totalDegree = m.sum fun _ e => e := by
      apply le_antisymm
      · exact Finset.sup_le fun m' hm' => hmax m' hm'
      · exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
    rw [hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  obtain ⟨m, hmS, hmax0⟩ := Finset.exists_max_image S (fun m => m 0) hS
  have hm := Finset.mem_filter.mp hmS
  exact ⟨m, hm.1, hm.2, fun m' hm' hdeg' => hmax0 m' (Finset.mem_filter.mpr ⟨hm', hdeg'⟩)⟩

private lemma totalDegree_mul_eq {E : Type*} [Field E] {a b : MvPolynomial (Fin 2) E}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).totalDegree = a.totalDegree + b.totalDegree := by
  classical
  apply le_antisymm (MvPolynomial.totalDegree_mul a b)
  obtain ⟨ma, hma, hda, hmaxa⟩ := exists_max_deg_monomial ha
  obtain ⟨mb, hmb, hdb, hmaxb⟩ := exists_max_deg_monomial hb
  have hcoeff : (a * b).coeff (ma + mb) = a.coeff ma * b.coeff mb := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (ma, mb)]
    · intro p hp hne
      rcases p with ⟨m1, m2⟩
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : m1 ∈ a.support
      · by_cases h2 : m2 ∈ b.support
        · have hle1 : m1 0 + m1 1 ≤ a.totalDegree := by
            have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) h1
            rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
          have hle2 : m2 0 + m2 1 ≤ b.totalDegree := by
            have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) h2
            rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
          have hsum0 : m1 0 + m2 0 = ma 0 + mb 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hp
          have hsum1 : m1 1 + m2 1 = ma 1 + mb 1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hp
          have heq1 : m1 0 + m1 1 = a.totalDegree := by omega
          have heq2 : m2 0 + m2 1 = b.totalDegree := by omega
          have h01 : m1 0 ≤ ma 0 := hmaxa m1 h1 heq1
          have h02 : m2 0 ≤ mb 0 := hmaxb m2 h2 heq2
          have hm10 : m1 0 = ma 0 := by omega
          have hm20 : m2 0 = mb 0 := by omega
          have hm11 : m1 1 = ma 1 := by omega
          have hm21 : m2 1 = mb 1 := by omega
          have hm1 : m1 = ma := by ext i; fin_cases i <;> assumption
          have hm2 : m2 = mb := by ext i; fin_cases i <;> assumption
          exact absurd (Prod.ext hm1 hm2) hne
        · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    · intro hnot; simp at hnot
  have hmem : ma + mb ∈ (a * b).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hma) (MvPolynomial.mem_support_iff.mp hmb)
  have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, Finsupp.add_apply,
    Finsupp.add_apply] at hle
  change ma 0 + mb 0 + (ma 1 + mb 1) ≤ (a * b).totalDegree at hle
  omega

private lemma eq_C_of_totalDegree_eq_zero {E : Type*} [Field E] {P : MvPolynomial (Fin 2) E}
    (h : P.totalDegree = 0) : P = MvPolynomial.C (P.coeff 0) := by
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · subst hm; rfl
  · by_contra hne
    have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
    change m 0 + m 1 ≤ P.totalDegree at hle
    rw [h] at hle
    apply hm
    ext i
    fin_cases i <;> simp <;> omega

lemma dvd_of_forall_eval_dvd {m : ℕ} {fQ : MvPolynomial (Fin 2) ℚ}
    (P : MvPolynomial (Fin 2) (MvPolynomial (Fin m) ℚ))
    (hspec : ∀ x : Fin m → ℚ, fQ ∣ MvPolynomial.map (MvPolynomial.eval x) P) :
    MvPolynomial.map (algebraMap ℚ (MvPolynomial (Fin m) ℚ)) fQ ∣ P := by
  classical
  let R := MvPolynomial (Fin m) ℚ
  let S : Finset (Fin m →₀ ℕ) := P.support.biUnion (fun α => (P.coeff α).support)
  let P_slice : (Fin m →₀ ℕ) → MvPolynomial (Fin 2) ℚ :=
    fun β => ∑ α ∈ P.support, MvPolynomial.monomial α ((P.coeff α).coeff β)
  have hP_decomp : P = ∑ β ∈ S, MvPolynomial.C (MvPolynomial.monomial β (1 : ℚ)) *
      MvPolynomial.map (algebraMap ℚ R) (P_slice β) := by
    ext α m0
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, P_slice,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hα : α ∈ P.support
    · simp only [hα, ↓reduceIte]
      conv_lhs => rw [(P.coeff α).as_sum]
      trans ∑ β ∈ S, (MvPolynomial.monomial β ((P.coeff α).coeff β)).coeff m0
      · rw [MvPolynomial.coeff_sum]
        refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun γ => (P.coeff γ).support) hα) fun β _ hβ => ?_
        rw [MvPolynomial.notMem_support_iff.mp hβ, map_zero, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply]
      · refine Finset.sum_congr rfl fun β _ => ?_
        have hmon : MvPolynomial.monomial β ((P.coeff α).coeff β) =
            MvPolynomial.monomial β (1 : ℚ) * algebraMap ℚ R ((P.coeff α).coeff β) := by
          change MvPolynomial.monomial β ((P.coeff α).coeff β) =
            MvPolynomial.monomial β 1 * MvPolynomial.C ((P.coeff α).coeff β)
          rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]
        rw [hmon]
    · simp only [hα, ↓reduceIte, MvPolynomial.notMem_support_iff.mp hα, map_zero, mul_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finset.sum_const_zero]
  have hslice_dvd : ∀ β ∈ S, fQ ∣ P_slice β := by
    intro β hβ
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {fQ}
    let Q := MvPolynomial (Fin 2) ℚ ⧸ I
    let π : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] Q := I.mkQ.restrictScalars ℚ
    rw [← Ideal.mem_span_singleton]
    change P_slice β ∈ I
    rw [← Submodule.Quotient.mk_eq_zero I]
    by_contra hne
    let b := Module.Basis.ofVectorSpace ℚ Q
    have hrepr : b.repr (π (P_slice β)) ≠ 0 :=
      fun h => hne (b.repr.injective (by change b.repr (π (P_slice β)) = b.repr 0; rw [h, map_zero]))
    obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr
    let φ : Q →ₗ[ℚ] ℚ := b.coord idx
    let G : R := ∑ γ ∈ S, MvPolynomial.monomial γ (φ (π (P_slice γ)))
    have hG_ne : G ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : R => q.coeff β) h0
      dsimp only [G] at hc
      rw [MvPolynomial.coeff_sum] at hc
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h => absurd hβ h), AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] at hc
      exact hidx hc
    obtain ⟨x, hx⟩ := exists_eval_ne_zero_rat G hG_ne
    apply hx
    have hmemI : MvPolynomial.map (MvPolynomial.eval x) P ∈ I :=
      Ideal.mem_span_singleton.mpr (hspec x)
    have hπ0 : π (MvPolynomial.map (MvPolynomial.eval x) P) = 0 :=
      (Submodule.Quotient.mk_eq_zero I).mpr hmemI
    have hmap_decomp : MvPolynomial.map (MvPolynomial.eval x) P =
        ∑ γ ∈ S, (MvPolynomial.eval x (MvPolynomial.monomial γ (1 : ℚ))) • P_slice γ := by
      conv_lhs => rw [hP_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
      have hid : (MvPolynomial.eval x).comp (algebraMap ℚ R) = RingHom.id ℚ := by
        ext a; simp
      rw [hid, MvPolynomial.map_id, MvPolynomial.C_mul']
    have hφ0 := congrArg φ hπ0
    rw [hmap_decomp, map_sum, map_sum, map_zero] at hφ0
    simp only [map_smul, smul_eq_mul] at hφ0
    rw [← hφ0]
    simp only [G, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun γ _ => ?_
    ring
  choose q_slice hq_slice using fun β (hβ : β ∈ S) => hslice_dvd β hβ
  refine ⟨∑ β ∈ S.attach, MvPolynomial.C (MvPolynomial.monomial β.1 (1 : ℚ)) *
    MvPolynomial.map (algebraMap ℚ R) (q_slice β.1 β.2), ?_⟩
  rw [Finset.mul_sum, hP_decomp]
  conv_lhs => rw [← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hq_slice β.1 β.2, map_mul]
  ring

lemma aeval_genYZ_of_specializations (cd : CurveData) (g : MvPolynomial (Fin 2) cd.R)
    (hvanish : ∀ (x : Fin cd.m → ℚ) (u : cd.V),
      let y := ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.castAdd cd.n i)) * cd.sec i u
      let z := ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.natAdd cd.n i)) * cd.sec i u
      aeval ![y, z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) :
    letI := planeCoord_isPrime cd.fF_irred
    aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) g) = 0 := by
  classical
  letI := planeCoord_isPrime cd.fF_irred
  letI := planeCoord_isPrime cd.hl_absq
  let N := g.totalDegree
  let P : MvPolynomial (Fin 2) cd.R := pullWith N g cd.DR cd.Ynum cd.Znum
  have hP_map : MvPolynomial.map (algebraMap cd.R cd.F) P =
      pullWith N (MvPolynomial.map (algebraMap cd.R cd.F) g)
        (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR)
        (MvPolynomial.map (algebraMap cd.R cd.F) cd.Ynum)
        (MvPolynomial.map (algebraMap cd.R cd.F) cd.Znum) :=
    map_pullWith (algebraMap cd.R cd.F) N g cd.DR cd.Ynum cd.Znum
  have hdegF : (MvPolynomial.map (algebraMap cd.R cd.F) g).totalDegree ≤ N :=
    totalDegree_map (algebraMap cd.R cd.F) g
  have hD_ne : cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR) ≠ 0 := by
    rw [cd.DR_map_F]
    exact cd.evalC_D_ne_zero cd.F cd.fF_irred
  have heval_P : cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) P) =
      (cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR)) ^ N *
        aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) g) := by
    rw [hP_map]
    unfold CurveData.evalPoly
    rw [aeval_pullWith N _ _ _ _ hdegF _ hD_ne]
    congr 1
    have hvec : ![cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.Ynum) /
        cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR),
        cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.Znum) /
        cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR)] =
        ![cd.genY, cd.genZ] := by
      rw [← cd.genY_eq_div, ← cd.genZ_eq_div]
    change aeval ![cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.Ynum) /
        cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR),
        cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.Znum) /
        cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR)] _ = _
    rw [hvec]
  suffices hzero : cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) P) = 0 by
    rw [heval_P] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero N hD_ne)
  rw [cd.evalPoly_eq_zero_iff cd.F cd.fF_irred]
  have hspec_dvd : ∀ x : Fin cd.m → ℚ,
      fE ℚ cd.l ∣ MvPolynomial.map (MvPolynomial.eval x) P := by
    intro x
    have hK_dvd : fE KQ cd.l ∣ MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) P) := by
      have hprime : (Ideal.span {fE KQ cd.l}).IsPrime :=
        (Ideal.span_singleton_prime cd.hl_absq.ne_zero).mpr cd.hl_absq.prime
      have hrad : MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) P) * fE KQ cd.D ∈
          (Ideal.span {fE KQ cd.l}).radical := by
        rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := KQ),
          MvPolynomial.mem_vanishingIdeal_iff]
        intro v hv
        have hlv : aeval v (fE KQ cd.l) = 0 :=
          MvPolynomial.mem_zeroLocus_iff.mp hv _ (Ideal.subset_span (Set.mem_singleton _))
        have hv_eq : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
        rw [map_mul]
        by_cases hDv : aeval v (fE KQ cd.D) = 0
        · rw [hDv, mul_zero]
        · have huV : (v 0, v 1) ∈ cd.V := by
            change evK cd.l (v 0, v 1) = 0 ∧ evK cd.D (v 0, v 1) ≠ 0
            rw [evK_eq_eval_fE, evK_eq_eval_fE, hv_eq]
            exact ⟨by simpa [MvPolynomial.aeval_def] using hlv,
              by simpa [MvPolynomial.aeval_def] using hDv⟩
          have hP_x : MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) P) =
              pullWith N (MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) g))
                (MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) cd.DR))
                (MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) cd.Ynum))
                (MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) cd.Znum)) := by
            rw [map_pullWith, map_pullWith]
          rw [hP_x]
          have hDR_x : MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) cd.DR) =
              fE KQ cd.D := by
            simp only [CurveData.DR, fE, MvPolynomial.map_map]
            rw [show (algebraMap ℚ KQ).comp ((MvPolynomial.eval x).comp (Int.castRingHom cd.R)) =
                Int.castRingHom KQ from Subsingleton.elim _ _]
          have hY_x : aeval v (MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) cd.Ynum)) /
              aeval v (fE KQ cd.D) =
              ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.castAdd cd.n i)) * cd.sec i ⟨(v 0, v 1), huV⟩ := by
            simp only [CurveData.Ynum, map_sum, map_mul, map_C, aeval_C, Algebra.algebraMap_self,
              RingHom.id_apply, Finset.sum_div, CurveData.sec, evK_eq_eval_fE, hv_eq]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hri : MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x)
                (MvPolynomial.map (Int.castRingHom cd.R) (mpoly (cd.r i)))) = fE KQ (cd.r i) := by
              simp only [fE, MvPolynomial.map_map]
              rw [show (algebraMap ℚ KQ).comp ((MvPolynomial.eval x).comp (Int.castRingHom cd.R)) =
                  Int.castRingHom KQ from Subsingleton.elim _ _]
            rw [hri, mul_div_assoc]
            simp [MvPolynomial.aeval_def]
          have hZ_x : aeval v (MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) cd.Znum)) /
              aeval v (fE KQ cd.D) =
              ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.natAdd cd.n i)) * cd.sec i ⟨(v 0, v 1), huV⟩ := by
            simp only [CurveData.Znum, map_sum, map_mul, map_C, aeval_C, Algebra.algebraMap_self,
              RingHom.id_apply, Finset.sum_div, CurveData.sec, evK_eq_eval_fE, hv_eq]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hri : MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x)
                (MvPolynomial.map (Int.castRingHom cd.R) (mpoly (cd.r i)))) = fE KQ (cd.r i) := by
              simp only [fE, MvPolynomial.map_map]
              rw [show (algebraMap ℚ KQ).comp ((MvPolynomial.eval x).comp (Int.castRingHom cd.R)) =
                  Int.castRingHom KQ from Subsingleton.elim _ _]
            rw [hri, mul_div_assoc]
            simp [MvPolynomial.aeval_def]
          have hdeg_x : (MvPolynomial.map (algebraMap ℚ KQ) (MvPolynomial.map (MvPolynomial.eval x) g)).totalDegree ≤ N :=
            le_trans (totalDegree_map _ _) (totalDegree_map _ _)
          rw [hDR_x, aeval_pullWith N _ _ _ _ hdeg_x v hDv, hY_x, hZ_x,
            MvPolynomial.aeval_map_algebraMap, hvanish x ⟨(v 0, v 1), huV⟩, mul_zero, zero_mul]
      rw [hprime.radical, Ideal.mem_span_singleton] at hrad
      exact (cd.hl_absq.prime.dvd_or_dvd hrad).resolve_right cd.fK_not_dvd_D
    rcases hK_dvd with ⟨QK, hQK⟩
    let b := Module.Basis.ofVectorSpace ℚ KQ
    have h1_ne : (1 : KQ) ≠ 0 := one_ne_zero
    have hrepr_ne : b.repr (1 : KQ) ≠ 0 := fun h => h1_ne (b.repr.injective (by rw [h, map_zero]))
    obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr_ne
    let lam : KQ →ₗ[ℚ] ℚ := (b.coord idx 1)⁻¹ • b.coord idx
    have hlam1 : lam 1 = 1 := by simp [lam, inv_mul_cancel₀ hidx]
    let proj : MvPolynomial (Fin 2) KQ → MvPolynomial (Fin 2) ℚ :=
      fun q => ∑ α ∈ q.support, MvPolynomial.monomial α (lam (q.coeff α))
    have hproj_coeff : ∀ (q : MvPolynomial (Fin 2) KQ) (α : Fin 2 →₀ ℕ),
        (proj q).coeff α = lam (q.coeff α) := by
      intro q α
      simp only [proj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      by_cases hα : α ∈ q.support
      · rw [ite_eq_left_iff.mpr (fun h => absurd hα h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hα), MvPolynomial.notMem_support_iff.mp hα, map_zero]
    refine ⟨proj QK, ?_⟩
    ext α
    have h1 := congrArg (fun q : MvPolynomial (Fin 2) KQ => lam (q.coeff α)) hQK
    rw [MvPolynomial.coeff_map] at h1
    have hlhs : lam (algebraMap ℚ KQ ((MvPolynomial.map (MvPolynomial.eval x) P).coeff α)) =
        (MvPolynomial.map (MvPolynomial.eval x) P).coeff α := by
      rw [← mul_one (algebraMap ℚ KQ _), ← Algebra.smul_def, map_smul, hlam1, smul_eq_mul, mul_one]
    rw [hlhs] at h1
    rw [h1, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← fE_map (E₁ := ℚ) (E₂ := KQ), MvPolynomial.coeff_map, hproj_coeff,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  obtain ⟨QR, hQR⟩ := dvd_of_forall_eval_dvd P hspec_dvd
  refine ⟨MvPolynomial.map (algebraMap cd.R cd.F) QR, ?_⟩
  have h1 := congrArg (MvPolynomial.map (algebraMap cd.R cd.F)) hQR
  rw [map_mul, MvPolynomial.map_map] at h1
  have hfe : MvPolynomial.map ((algebraMap cd.R cd.F).comp (algebraMap ℚ cd.R)) (fE ℚ cd.l) =
      fE cd.F cd.l := by
    rw [← fE_map (E₁ := ℚ) (E₂ := cd.F),
      show (algebraMap cd.R cd.F).comp (algebraMap ℚ cd.R) = algebraMap ℚ cd.F from
        Subsingleton.elim _ _]
  rwa [hfe] at h1

lemma identify_generic_equation (cd : CurveData) (g : MvPolynomial (Fin 2) cd.R)
    (hg_deg : (MvPolynomial.map (algebraMap cd.R cd.F) g).totalDegree = cd.n)
    (hvanish : ∀ (x : Fin cd.m → ℚ) (u : cd.V),
      let y := ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.castAdd cd.n i)) * cd.sec i u
      let z := ∑ i : Fin cd.n, algebraMap ℚ KQ (x (Fin.natAdd cd.n i)) * cd.sec i u
      aeval ![y, z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) :
    letI := planeCoord_isPrime cd.fF_irred
    Irreducible (MvPolynomial.map (algebraMap cd.R cd.L) g) ∧
    aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) g) = 0 := by
  letI := planeCoord_isPrime cd.fF_irred
  obtain ⟨gF, hgF_irr, hgL_irr, hgF_deg, _, hgF_ker⟩ := cd.exists_generic_equation
  have hg_eval : aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) g) = 0 :=
    aeval_genYZ_of_specializations cd g hvanish
  obtain ⟨q, hq⟩ := hgF_ker _ hg_eval
  have hgF_ne : gF ≠ 0 := hgF_irr.ne_zero
  have hg_ne : MvPolynomial.map (algebraMap cd.R cd.F) g ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hg_deg
    have := cd.n_pos; omega
  have hq_ne : q ≠ 0 := fun h0 => hg_ne (by rw [hq, h0, mul_zero])
  have hq_deg : q.totalDegree = 0 := by
    have hmul := totalDegree_mul_eq hgF_ne hq_ne
    rw [← hq, hg_deg, hgF_deg] at hmul
    omega
  have hqC : q = MvPolynomial.C (q.coeff 0) := eq_C_of_totalDegree_eq_zero hq_deg
  have hqc_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hqC, h0, map_zero])
  have hmapL : MvPolynomial.map (algebraMap cd.R cd.L) g =
      MvPolynomial.map (algebraMap cd.F cd.L) gF * MvPolynomial.C (algebraMap cd.F cd.L (q.coeff 0)) := by
    have hcomp : algebraMap cd.R cd.L = (algebraMap cd.F cd.L).comp (algebraMap cd.R cd.F) :=
      IsScalarTower.algebraMap_eq cd.R cd.F cd.L
    rw [hcomp, ← MvPolynomial.map_map, hq]
    conv_lhs => rw [hqC]
    rw [map_mul, MvPolynomial.map_C]
  refine ⟨?_, hg_eval⟩
  rw [hmapL]
  have hu : IsUnit (MvPolynomial.C (algebraMap cd.F cd.L (q.coeff 0)) : MvPolynomial (Fin 2) cd.L) :=
    (isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors (algebraMap cd.F cd.L)
      (algebraMap cd.F cd.L).injective (mem_nonZeroDivisors_of_ne_zero hqc_ne))).map MvPolynomial.C
  exact (irreducible_mul_isUnit hu).mpr hgL_irr

end Conjectures.CenterManuscripts.ModelProjectionSingleBranch
