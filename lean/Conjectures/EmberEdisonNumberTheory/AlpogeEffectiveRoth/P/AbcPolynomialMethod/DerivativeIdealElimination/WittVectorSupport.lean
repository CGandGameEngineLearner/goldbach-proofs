import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem injectiveInProof_43 {d n : ℕ} (l : Fin d) : Function.Injective (elimInr_7 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have hjj : j = j' := congrArg (fun v : elimInr (depInProof d n) => v.1.2) h
  subst hjj
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem finsuppIdentity_31 {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : ProjectiveVarietiesCondition (depInProof 1 n)) :
    mapDomainEqDegree p (mapDomain (elimInr_7 l) J) l' = if l' = l then mapDomainEqDegree p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [mapDomainEqDegree]
  | add J J' hJImpl hJ' =>
    rw [mapDomain_add]
    simp only [mapDomainEqDegree, map_add] at hJImpl hJ' ⊢
    rw [hJImpl, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, mapDomainEqDegree, mapDomainEqDegree, Finsupp.weight_single, Finsupp.weight_single]
    have hvImpl : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [elimInr_7, h, hvImpl]
    · simp [elimInr_7, h, Ne.symm h]

private theorem valueEqZero_268 {d n : ℕ} (p : ℕ) (l : Fin d) (b : ProjectiveVarietiesCondition (depInProof d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : mapDomainEqDegree p b l = 0 := by
  rw [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hvImpl => by simp [hb v hvImpl]

private theorem sumIdentity_399 {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : ProjectiveVarietiesCondition (depInProof d n)) :
    asIdealEqP p 1 a = ∑ l, (mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [depIdentity]
  simp

theorem wittVectorSupport : FactorialConditionMonicCondition_4 := by
  intro algebraMapIdentity_3 g₁ d n M p _ hB K _ _ _ θ Q hθ hQ hspecInProof
  by_contra hAevalGtElim
  have hdegImpl : ∀ (z : Fin d → ℤ) a, a ∈ (algebraicIndependentEqZero _ K (wittVector_2 p K z) Q).support → asIdealEqP p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := existsSupport ha
    refine le_trans ?_ (depIffSupport.1 hQ q hq)
    rw [sumIdentity_399, sumIdentity_399]
    gcongr with l
    exact_mod_cast hle l
  have hAddEqMapAdd : ∀ (x y : ProjectiveVarietiesCondition (depInProof d n)) l, mapDomainEqDegree p (x + y) l = mapDomainEqDegree p x l + mapDomainEqDegree p y l := fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ arithmeticExplicitInequalities d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (algebraicIndependentEqZero _ K (wittVector_2 p K z) Q).support,
        ∀ l ∈ S, (mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : wittVector_2 p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [wittVector_2]
      rw [h0, depEqAlgHom, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 hAevalGtElim
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, hBBound_8, hz0Impl, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := algebraicIndependentEqZero _ K (wittVector_2 p K z) Q with hP
      set b : ProjectiveVarietiesCondition (depInProof d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : ProjectiveVarietiesCondition (depInProof 1 n) := a.comapDomain (elimInr_7 l) (injectiveInProof_43 l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v hvImpl => by
        rw [hb, Finsupp.support_filter] at hvImpl
        exact (Finset.mem_filter.1 hvImpl).2
      have hab : a = b + mapDomain (elimInr_7 l) I := by
        ext v
        by_cases hvImpl : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (elimInr_7 l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext hvImpl.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v : elimInr (depInProof d n) => v.1.1 ≠ l) a (not_not.2 hvImpl),
            zero_add, mapDomain_apply_of_injective (injectiveInProof_43 l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v : elimInr (depInProof d n) => v.1.1 ≠ l) a hvImpl,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact hvImpl (congrArg (fun v : elimInr (depInProof d n) => v.1.1) hw).symm
      obtain ⟨c, hc, htrImpl⟩ := algebraMapIdentity_3 p K d n l b hbl
      have hJlImpl : ∀ J : ProjectiveVarietiesCondition (depInProof 1 n), mapDomainEqDegree p (mapDomain (elimInr_7 l) J) l = mapDomainEqDegree p J 0 := fun J => by
        rw [finsuppIdentity_31]
        simp
      have hAnalyticOrderAtIdentity : ∀ (J : ProjectiveVarietiesCondition (depInProof 1 n)) (l' : Fin d), l' ≠ l → mapDomainEqDegree p (mapDomain (elimInr_7 l) J) l' = 0 :=
        fun J l' h => by
          rw [finsuppIdentity_31]
          simp [h]
      have hcP : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ submoduleDep p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine depIffSupport.2 fun J hJImpl => ?_
        have hJ' : b + mapDomain (elimInr_7 l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 hJImpl
        have h1 := hdegImpl z _ hJ'
        rw [sumIdentity_399] at h1
        rw [sumIdentity_399, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (mapDomainEqDegree p (b + mapDomain (elimInr_7 l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [hAddEqMapAdd, valueEqZero_268 p l b hbl, hJlImpl, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : arithmeticExplicitInequalities 1 n (d * M) = arithmeticExplicitInequalities d n M := by
        simp only [arithmeticExplicitInequalities]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arithmeticExplicitInequalities 1 n (d * M)) ∧
          c P ∉ submoduleDep_4 _ K (wittVector_2 p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact hcP (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have hValueNeZero_18 : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hValueNeZero_18, submoduleDep_4, Submodule.mem_comap, AlgHom.toLinearMap_apply, depIffSupport_5, ← htrImpl] at hnot
      push Not at hnot
      obtain ⟨J, hJImpl, hMapDomain⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (elimInr_7 l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases hilImpl : i = l
        · rw [hilImpl, Pi.add_apply, Pi.single_eq_same, hz0Impl l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne hilImpl, add_zero]
          exact hBBound_8 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, hz0Impl i hi.2]
      · have e : wittVector_2 p K (z + Pi.single l (ω 0)) = wittVector_2 p K (Pi.single l (ω 0)) + wittVector_2 p K z := by
          funext i
          simp [wittVector_2, add_comm]
        rw [e, trdegIdentity_2, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 hJImpl
      · rw [hAddEqMapAdd]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, valueEqZero_268 p l b hbl, zero_add, hJlImpl]
          rw [sumIdentity_399, Fin.sum_univ_one] at hMapDomain
          exact hMapDomain
        · have hNeInProof : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => mapDomainEqDegree p x l') hab
          simp only [hAddEqMapAdd, hAnalyticOrderAtIdentity _ l' hNeInProof, add_zero] at e
          rw [hAnalyticOrderAtIdentity _ l' hNeInProof, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, hBBound_8, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < asIdealEqP p 1 a := depIffSupport_5.1 (hspecInProof z hBBound_8) a ha
  rw [sumIdentity_399] at h2
  have h3 : ∑ l, (mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end Arithmetic.WittCoordinateVanishing
