import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GouSafeMathlibImports

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.FactorSieve
section
-- Adapted from OddspecUnitSieve by @rinseikensetsu67, eb83da625b.

namespace GammaProg.FactorSieve

open Polynomial UniqueFactorizationMonoid
open scoped Classical

private lemma mkV_degree_lt {F : Type*} [Field F] (k : ℕ) (r : Fin k → F) :
    (∑ i : Fin k, C (r i) * X ^ (i : ℕ)).degree < (k : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun i _ => ?_
  refine (degree_mul_le _ _).trans_lt ?_
  rw [degree_X_pow]
  have h1 : (C (r i)).degree + (i.1 : WithBot ℕ) ≤ 0 + (i.1 : WithBot ℕ) := by
    gcongr
    exact degree_C_le
  rw [zero_add] at h1
  exact lt_of_le_of_lt h1 (WithBot.coe_lt_coe.mpr i.2)

private lemma mkM_monic {F : Type*} [Field F] (k : ℕ) (r : Fin k → F) :
    (X ^ k + ∑ i : Fin k, C (r i) * X ^ (i : ℕ)).Monic := by
  have hdeg : (∑ i : Fin k, C (r i) * X ^ (i : ℕ)).degree < (X ^ k : Polynomial F).degree := by
    rw [degree_X_pow]
    exact mkV_degree_lt k r
  exact (monic_X_pow k).add_of_left hdeg

private lemma mkM_natDegree {F : Type*} [Field F] (k : ℕ) (r : Fin k → F) :
    (X ^ k + ∑ i : Fin k, C (r i) * X ^ (i : ℕ)).natDegree = k := by
  have hdeg : (∑ i : Fin k, C (r i) * X ^ (i : ℕ)).degree < (X ^ k : Polynomial F).degree := by
    rw [degree_X_pow]
    exact mkV_degree_lt k r
  rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

private lemma mkM_coeff_eq {F : Type*} [Field F] {Q : Polynomial F} (hQ : Q.Monic) :
    X ^ Q.natDegree + ∑ i : Fin Q.natDegree, C (Q.coeff (i : ℕ)) * X ^ (i : ℕ) = Q := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (Q.coeff i) * X ^ i)]
  have hsum := (as_sum_range_C_mul_X_pow Q).symm
  rw [Finset.sum_range_succ] at hsum
  have hlead : C (Q.coeff Q.natDegree) * X ^ Q.natDegree = X ^ Q.natDegree := by
    have h1 : Q.coeff Q.natDegree = 1 := hQ.leadingCoeff
    rw [h1, map_one, one_mul]
  rw [hlead, add_comm] at hsum
  exact hsum

private lemma associated_monic_eq {F : Type*} [Field F] {P Q : Polynomial F}
    (hP : P.Monic) (hQ : Q.Monic) (hA : Associated P Q) : P = Q := by
  rcases hA with ⟨u, hu⟩
  have hlc := congrArg Polynomial.leadingCoeff hu
  rw [leadingCoeff_mul, hP.leadingCoeff, hQ.leadingCoeff, one_mul] at hlc
  have hdeg : (u : Polynomial F).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu1 : (u : Polynomial F) = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    have hcoeff : (u : Polynomial F).coeff 0 = 1 := by rw [← hdeg]; exact hlc
    rw [hcoeff, map_one]
  rw [hu1, mul_one] at hu
  exact hu

private lemma monic_of_mem_normalizedFactors {F : Type*} [Field F] {Y P : Polynomial F}
    (hP : P ∈ normalizedFactors Y) : P.Monic := by
  have hirr : Irreducible P := irreducible_of_normalized_factor P hP
  have hnorm : normalize P = P := normalize_normalized_factor P hP
  exact hnorm ▸ Polynomial.monic_normalize hirr.ne_zero

private lemma assoc_of_dvd_irred {F : Type*} [Field F] {P Q : Polynomial F}
    (hP : Irreducible P) (hQ : Irreducible Q) (hdvd : P ∣ Q) : Associated P Q := by
  rcases hdvd with ⟨c, hc⟩
  rcases hQ.isUnit_or_isUnit hc with hu | hu
  · exact absurd hu hP.not_isUnit
  · exact ⟨hu.unit, by rw [hc]; rfl⟩

private lemma prime_dvd_finset_prod {F : Type*} [Field F] {P : Polynomial F} (hP : Prime P)
    (s : Finset (Polynomial F)) (hdvd : P ∣ ∏ Q ∈ s, Q) : ∃ Q ∈ s, P ∣ Q := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (isUnit_of_dvd_one hdvd) hP.not_isUnit
  | @insert Q t hQt ih =>
    rw [Finset.prod_insert hQt] at hdvd
    rcases hP.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨Q, Finset.mem_insert_self Q t, h1⟩
    · rcases ih h2 with ⟨R, hRt, hPR⟩
      exact ⟨R, Finset.mem_insert_of_mem hRt, hPR⟩

private lemma squarefree_prod_distinct_irred {F : Type*} [Field F]
    (T : Finset (Polynomial F)) (hT : ∀ P ∈ T, Irreducible P ∧ P.Monic) :
    Squarefree (∏ P ∈ T, P) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    rw [Finset.prod_insert hPs]
    have hP := hT P (Finset.mem_insert_self P s)
    have hs_sf : Squarefree (∏ Q ∈ s, Q) := ih fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    have hprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP.1
    have hndvd : ¬ P ∣ ∏ Q ∈ s, Q := by
      intro hdvd
      rcases prime_dvd_finset_prod hprime s hdvd with ⟨Q, hQs, hPQ⟩
      have hQ := hT Q (Finset.mem_insert_of_mem hQs)
      have heq : P = Q := associated_monic_eq hP.2 hQ.2 (assoc_of_dvd_irred hP.1 hQ.1 hPQ)
      exact hPs (heq ▸ hQs)
    intro x hx
    by_contra hnu
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_dvd_iff] at hx
      have hprod_ne : P * ∏ Q ∈ s, Q ≠ 0 :=
        mul_ne_zero hP.1.ne_zero (Finset.prod_ne_zero_iff.mpr fun Q hQ => (hT Q (Finset.mem_insert_of_mem hQ)).1.ne_zero)
      exact hprod_ne hx
    obtain ⟨q, hq_irred, hqx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx_ne
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irred
    have hq2 : q * q ∣ P * ∏ Q ∈ s, Q := (mul_dvd_mul hqx hqx).trans hx
    have hq1 : q ∣ P * ∏ Q ∈ s, Q := (dvd_mul_right q q).trans hq2
    rcases hq_prime.dvd_or_dvd hq1 with hqP | hqS
    · have hassoc : Associated q P := assoc_of_dvd_irred hq_irred hP.1 hqP
      have hP2 : P * P ∣ P * ∏ Q ∈ s, Q := (mul_dvd_mul hassoc.symm.dvd hassoc.symm.dvd).trans hq2
      exact hndvd ((mul_dvd_mul_iff_left hP.1.ne_zero).mp hP2)
    · have hcop : IsRelPrime q P :=
        hq_irred.isRelPrime_iff_not_dvd.mpr fun hd =>
          hndvd ((assoc_of_dvd_irred hq_irred hP.1 hd).symm.dvd.trans hqS)
      exact hq_irred.not_isUnit (hs_sf q ((hcop.mul_left hcop).dvd_of_dvd_mul_left hq2))

lemma mem_divs_iff {F : Type*} [Field F] [Fintype F] {H B : Polynomial F} (hH : H ≠ 0) :
    B ∈ (Finset.range (H.natDegree + 1)).biUnion (fun k =>
      ((Finset.univ : Finset (Fin k → F)).image (fun c => X ^ k + ∑ i : Fin k, C (c i) * X ^ (i : ℕ))).filter
        (fun D => D ∣ H)) ↔ B.Monic ∧ B ∣ H := by
  constructor
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨k, _, hk⟩
    rcases Finset.mem_filter.mp hk with ⟨himg, hdvd⟩
    rcases Finset.mem_image.mp himg with ⟨c, _, rfl⟩
    exact ⟨mkM_monic k c, hdvd⟩
  · rintro ⟨hB_monic, hB_dvd⟩
    have hdeg : B.natDegree ≤ H.natDegree := Polynomial.natDegree_le_of_dvd hB_dvd hH
    refine Finset.mem_biUnion.mpr ⟨B.natDegree, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_filter.mpr ⟨?_, hB_dvd⟩
    refine Finset.mem_image.mpr ⟨fun i => B.coeff (i : ℕ), Finset.mem_univ _, mkM_coeff_eq hB_monic⟩

private lemma sum_powerset_neg_one {α : Type*} (s : Finset α) :
    (∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card) = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hpt : ∀ T ∈ s.powerset, (-1 : ℤ) ^ (insert a T).card = -((-1 : ℤ) ^ T.card) := by
          intro T hT
          have haT : a ∉ T := fun h => has (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, pow_succ]
          ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_neg_distrib, add_neg_cancel]
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ := fun h => has (Finset.mem_powerset.mp hT₁ h)
        have ha₂ : a ∉ T₂ := fun h => has (Finset.mem_powerset.mp hT₂ h)
        have h1 := congrArg (fun u => u.erase a) heq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
      exact has (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))

private lemma card_factors_prod_distinct {F : Type*} [Field F]
    (T : Finset (Polynomial F)) (hT : ∀ P ∈ T, Irreducible P ∧ P.Monic) :
    (normalizedFactors (∏ P ∈ T, P)).card = T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    rw [Finset.prod_insert hPs, Finset.card_insert_of_notMem hPs]
    have hP := hT P (Finset.mem_insert_self P s)
    have hs_ne : ∏ Q ∈ s, Q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun Q hQ => (hT Q (Finset.mem_insert_of_mem hQ)).1.ne_zero
    rw [normalizedFactors_mul hP.1.ne_zero hs_ne, Multiset.card_add,
      normalizedFactors_irreducible hP.1, Multiset.card_singleton,
      ih fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ), add_comm]

lemma sum_moebius_divs {F : Type*} [Field F] [Fintype F]
    {g : Polynomial F} (hg : g.Monic) :
    (∑ B ∈ (Finset.range (g.natDegree + 1)).biUnion (fun k =>
      ((Finset.univ : Finset (Fin k → F)).image (fun c => X ^ k + ∑ i : Fin k, C (c i) * X ^ (i : ℕ))).filter
        (fun D => D ∣ g)), (moebius B : ℤ)) = if g = 1 then 1 else 0 := by
  set Dg := (Finset.range (g.natDegree + 1)).biUnion (fun k =>
    ((Finset.univ : Finset (Fin k → F)).image (fun c => X ^ k + ∑ i : Fin k, C (c i) * X ^ (i : ℕ))).filter
      (fun D => D ∣ g))
  set S := (normalizedFactors g).toFinset
  have hS : ∀ P ∈ S, Irreducible P ∧ P.Monic := fun P hP =>
    ⟨irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP),
     monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)⟩
  have hfilt : (∑ B ∈ Dg, moebius B) = ∑ B ∈ Dg.filter Squarefree, moebius B := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hsf : Squarefree B
    · simp [hsf]
    · simp [hsf, moebius_of_not_squarefree hsf]
  rw [hfilt]
  have hbij : (∑ B ∈ Dg.filter Squarefree, moebius B) = ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card := by
    symm
    refine Finset.sum_bij (fun T _ => ∏ P ∈ T, P) ?_ ?_ ?_ ?_
    · intro T hT
      have hT_sub : T ⊆ S := Finset.mem_powerset.mp hT
      have hT_prop : ∀ P ∈ T, Irreducible P ∧ P.Monic := fun P hP => hS P (hT_sub hP)
      have hmon : (∏ P ∈ T, P).Monic := Polynomial.monic_prod_of_monic _ _ fun P hP => (hT_prop P hP).2
      have hsf : Squarefree (∏ P ∈ T, P) := squarefree_prod_distinct_irred T hT_prop
      have hdvd : (∏ P ∈ T, P) ∣ g := by
        have hle : T.val ≤ normalizedFactors g := by
          refine Multiset.le_iff_count.mpr fun P => ?_
          by_cases hP : P ∈ T
          · have h1 : T.val.count P = 1 := Multiset.count_eq_one_of_mem T.nodup hP
            have h2 : 0 < (normalizedFactors g).count P :=
              Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hT_sub hP))
            omega
          · simp [Multiset.count_eq_zero.mpr hP]
        have hprod := Multiset.prod_dvd_prod_of_le hle
        have hpeq : (∏ P ∈ T, P) = T.val.prod := by
          change (T.val.map id).prod = T.val.prod
          simp
        rw [hpeq]
        exact hprod.trans (prod_normalizedFactors hg.ne_zero).dvd
      exact Finset.mem_filter.mpr ⟨(mem_divs_iff hg.ne_zero).mpr ⟨hmon, hdvd⟩, hsf⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hsub₁ := Finset.mem_powerset.mp hT₁
      have hsub₂ := Finset.mem_powerset.mp hT₂
      ext P
      constructor
      · intro hP
        have hP_prop := hS P (hsub₁ hP)
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_prop.1
        have hdvd : P ∣ ∏ Q ∈ T₂, Q := heq ▸ Finset.dvd_prod_of_mem _ hP
        rcases prime_dvd_finset_prod hprime T₂ hdvd with ⟨Q, hQT₂, hPQ⟩
        have hQ_prop := hS Q (hsub₂ hQT₂)
        have hPQ_eq : P = Q := associated_monic_eq hP_prop.2 hQ_prop.2 (assoc_of_dvd_irred hP_prop.1 hQ_prop.1 hPQ)
        exact hPQ_eq ▸ hQT₂
      · intro hP
        have hP_prop := hS P (hsub₂ hP)
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_prop.1
        have hdvd : P ∣ ∏ Q ∈ T₁, Q := heq.symm ▸ Finset.dvd_prod_of_mem _ hP
        rcases prime_dvd_finset_prod hprime T₁ hdvd with ⟨Q, hQT₁, hPQ⟩
        have hQ_prop := hS Q (hsub₁ hQT₁)
        have hPQ_eq : P = Q := associated_monic_eq hP_prop.2 hQ_prop.2 (assoc_of_dvd_irred hP_prop.1 hQ_prop.1 hPQ)
        exact hPQ_eq ▸ hQT₁
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBDg, hB_sf⟩
      rcases (mem_divs_iff hg.ne_zero).mp hBDg with ⟨hB_monic, hB_dvd⟩
      let T := (normalizedFactors B).toFinset
      have hT_sub : T ⊆ S := by
        intro P hP
        have hP_mem := Multiset.mem_toFinset.mp hP
        rcases hB_dvd with ⟨Q, hQ⟩
        have hQ_ne : Q ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hQ; exact hg.ne_zero hQ
        have hmul := normalizedFactors_mul hB_monic.ne_zero hQ_ne
        rw [← hQ] at hmul
        exact Multiset.mem_toFinset.mpr (hmul ▸ Multiset.mem_add.mpr (Or.inl hP_mem))
      have hnodup : (normalizedFactors B).Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro P
        by_contra hgt
        have h2 : 2 ≤ (normalizedFactors B).count P := by omega
        have hmem : P ∈ normalizedFactors B := Multiset.count_pos.mp (by omega)
        have hirr := irreducible_of_normalized_factor P hmem
        have hsub : Multiset.replicate 2 P ≤ normalizedFactors B :=
          Multiset.le_iff_count.mpr fun x => by
            by_cases hx : x = P
            · subst hx; simpa using h2
            · simp [hx]
        have hdvd : P * P ∣ B := by
          have h1 := Multiset.prod_dvd_prod_of_le hsub
          simp only [Multiset.prod_replicate, sq] at h1
          exact h1.trans (prod_normalizedFactors hB_monic.ne_zero).dvd
        exact hirr.not_isUnit (hB_sf P hdvd)
      have hprod : ∏ P ∈ T, P = B := by
        have h1 : (∏ P ∈ T, P) = (normalizedFactors B).prod := by
          dsimp only [T]
          change ((normalizedFactors B).toFinset.val.map id).prod = (normalizedFactors B).prod
          rw [Multiset.map_id, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
        have hmon : (normalizedFactors B).prod.Monic := by
          rw [← h1]
          exact Polynomial.monic_prod_of_monic _ _ fun P hP => (hS P (hT_sub hP)).2
        rw [h1]
        exact associated_monic_eq hmon hB_monic (prod_normalizedFactors hB_monic.ne_zero)
      exact ⟨T, Finset.mem_powerset.mpr hT_sub, hprod⟩
    · intro T hT
      have hT_prop : ∀ P ∈ T, Irreducible P ∧ P.Monic := fun P hP => hS P (Finset.mem_powerset.mp hT hP)
      have hsf := squarefree_prod_distinct_irred T hT_prop
      rw [hsf.moebius_eq]
      have hcard : (factors (∏ P ∈ T, P)).card = T.card := by
        have h1 : (factors (∏ P ∈ T, P)).card = (normalizedFactors (∏ P ∈ T, P)).card := by
          simp [normalizedFactors]
        rw [h1, card_factors_prod_distinct T hT_prop]
      rw [hcard]
  rw [hbij, sum_powerset_neg_one]
  have hiff : S = ∅ ↔ g = 1 := by
    constructor
    · intro h0
      have hnf0 : normalizedFactors g = 0 := by
        ext P
        have hnot : P ∉ normalizedFactors g := fun hmem =>
          (h0 ▸ Finset.notMem_empty P) (Multiset.mem_toFinset.mpr hmem)
        simp [Multiset.count_eq_zero.mpr hnot]
      have hassoc := prod_normalizedFactors hg.ne_zero
      rw [hnf0, Multiset.prod_zero] at hassoc
      exact (associated_monic_eq monic_one hg hassoc).symm
    · intro hg1
      subst hg1
      simp [S]
  simp only [hiff]

end GammaProg.FactorSieve

end
