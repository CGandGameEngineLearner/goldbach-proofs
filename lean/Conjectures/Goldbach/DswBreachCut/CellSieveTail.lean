import Conjectures.Goldbach.DswBreachCut.CompleteCount

noncomputable section

open Polynomial Finset UniqueFactorizationMonoid
open BreachPort
open scoped BigOperators Classical Polynomial ComplexConjugate

namespace DswBreach.CellSieve

open OddTwin OddTwin.AsymmetricRough
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open Conjectures.Goldbach.DswProp26Sieve
open Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
private theorem squarefree_mul_of_isCoprime {a b : K[X]}
    (ha : Squarefree a) (hb : Squarefree b) (hcop : IsCoprime a b) :
    Squarefree (a * b) :=
  squarefree_mul_iff.mpr ⟨hcop.isRelPrime, ha, hb⟩

omit [Fintype K] in
private theorem factorSet_mul_disjoint {a b : K[X]}
    (ha : a.Monic) (hb : b.Monic) (hcop : IsCoprime a b) :
    factorSet (a * b) = factorSet a ∪ factorSet b ∧ Disjoint (factorSet a) (factorSet b) := by
  refine ⟨?_, ?_⟩
  · unfold factorSet
    rw [UniqueFactorizationMonoid.normalizedFactors_mul ha.ne_zero hb.ne_zero, Multiset.toFinset_add]
  · rw [Finset.disjoint_left]
    intro P hPa hPb
    have h1 := (mem_factorSet ha.ne_zero).mp hPa
    have h2 := (mem_factorSet hb.ne_zero).mp hPb
    exact h1.1.not_isUnit (hcop.isUnit_of_dvd' h1.2.2 h2.2.2)

omit [Fintype K] in
private theorem two_pow_card_factorSet_le_monicDivisors {Q : K[X]} (hQm : Q.Monic) :
    (2 : ℝ) ^ (factorSet Q).card ≤ ((monicDivisors Q).card : ℝ) := by
  have hfs : ∀ P ∈ factorSet Q, Irreducible P ∧ P.Monic ∧ P ∣ Q :=
    fun P hP => (mem_factorSet hQm.ne_zero).mp hP
  have hm : Set.MapsTo (fun S : Finset K[X] => ∏ P ∈ S, P)
      ((factorSet Q).powerset : Set _) (monicDivisors Q : Set _) := by
    intro S hS
    have hSs : S ⊆ factorSet Q := mem_powerset.mp hS
    have hSm : (∏ P ∈ S, P).Monic := monic_prod_of_monic _ _ fun P hP => (hfs P (hSs hP)).2.1
    have hcop : (S : Set K[X]).Pairwise IsCoprime := fun P hP R hR hne => by
      have h1 := hfs P (hSs hP)
      have h2 := hfs R (hSs hR)
      exact h1.1.coprime_iff_not_dvd.mpr fun hd =>
        hne (Polynomial.eq_of_monic_of_associated h1.2.1 h2.2.1 (h1.1.associated_of_dvd h2.1 hd))
    have hdvd : (∏ P ∈ S, P) ∣ Q :=
      Finset.prod_dvd_of_coprime hcop fun P hP => (hfs P (hSs hP)).2.2
    exact (mem_monicDivisors_iff hQm.ne_zero).mpr ⟨hSm, hdvd⟩
  have hinj : Set.InjOn (fun S : Finset K[X] => ∏ P ∈ S, P) ((factorSet Q).powerset : Set _) := by
    intro S₁ h₁ S₂ h₂ heq
    dsimp only at heq
    have hf_eq : ∀ S : Finset K[X], S ⊆ factorSet Q → factorSet (∏ P ∈ S, P) = S := by
      intro S hSs
      have hSm : (∏ P ∈ S, P).Monic := monic_prod_of_monic _ _ fun P hP => (hfs P (hSs hP)).2.1
      ext P
      rw [mem_factorSet hSm.ne_zero]
      constructor
      · rintro ⟨hPi, hPm, hdvd⟩
        have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
        obtain ⟨R, hRS, hPR⟩ := Prime.exists_mem_finset_dvd hPp hdvd
        have hR := hfs R (hSs hRS)
        exact (Polynomial.eq_of_monic_of_associated hPm hR.2.1 (hPi.associated_of_dvd hR.1 hPR)) ▸ hRS
      · intro hPS
        have hP := hfs P (hSs hPS)
        exact ⟨hP.1, hP.2.1, Finset.dvd_prod_of_mem _ hPS⟩
    rw [← hf_eq S₁ (mem_powerset.mp h₁), ← hf_eq S₂ (mem_powerset.mp h₂), heq]
  have hnat : 2 ^ (factorSet Q).card ≤ (monicDivisors Q).card := by
    rw [← Finset.card_powerset (factorSet Q)]
    exact Finset.card_le_card_of_injOn _ hm hinj
  exact_mod_cast hnat

/-! ## Section 1: Fixed-Degree Unsigned Bonferroni Sieve Tail Bound -/

set_option maxHeartbeats 1500000 in
theorem fixed_deg_unsigned_tail_bound (hq : 3 ≤ Fintype.card K) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1)
    {n y d₁ d₂ K_sieve D_max gap : ℕ}
    (_hd₁ : d₁ ≤ n) (_hd₂ : d₂ ≤ n)
    (hK : 10 ≤ K_sieve) (hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
    (hR₀_y : Fintype.card K + 46 * y ≤ n - d₁)
    (hD_d₂ : D_max ≤ d₂) (hD_c₀ : D_max ≤ n - d₂) (_hD_d₁ : D_max ≤ d₁)
    (hgap_c₀ : gap ≤ n - d₂) (hgap_d₂ : gap ≤ d₂)
    (hgap_R₀ : (n - d₁) + gap ≤ n)
    (hgap_half : (n - d₁) + D_max ≤ 2 * (n - (n - d₁) - gap))
    {h : K[X]}
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : K[X], f ≠ 0 →
      ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    let R₀ := n - d₁
    let c₀ := n - d₂
    (∑ A₀ ∈ A0Good K R₀ y h,
      ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if A₀.val ∣ J.val * C.val - h then
          eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
            eventAvoidInd (F := K) y (badAt h) (J, C)
        else 0) ≤
      2 * Real.exp (4 * (Fintype.card K : ℝ)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
          (Fintype.card K : ℝ) ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        4 * ((y : ℝ) + 1) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) *
          (Fintype.card K : ℝ) ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) := by
  dsimp only
  let R₀ := n - d₁
  let c₀ := n - d₂
  let q : ℝ := Fintype.card K
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : 1 ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hR₀_le_n : R₀ ≤ n := Nat.sub_le n d₁
  let ε_abs : ℝ := 2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (2 * D_max) * q ^ (n - R₀ - gap)
  have hε_nn : 0 ≤ ε_abs := by positivity
  have hA0_bound : ∀ A₀ ∈ A0Good K R₀ y h,
      (∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if A₀.val ∣ J.val * C.val - h then
          eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
            eventAvoidInd (F := K) y (badAt h) (J, C)
        else 0) ≤
        q ^ (n - R₀) * (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) *
            ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) +
          2 * ((y : ℝ) + 1) * q ^ D_max * ε_abs := by
    intro A₀ hA₀
    obtain ⟨_, hA₀sq, hA₀sm, hA₀h⟩ := mem_filter.mp hA₀
    let Ω : Finset (OddTwin.M K d₂ × OddTwin.M K c₀) :=
      (Finset.univ : Finset (OddTwin.M K d₂ × OddTwin.M K c₀)).filter
        (fun p => A₀.val ∣ p.1.val * p.2.val - h)
    have hΩ_eq :
        (∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            if A₀.val ∣ J.val * C.val - h then
              eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
                eventAvoidInd (F := K) y (badAt h) (J, C)
            else 0) =
          ∑ p ∈ Ω, (eventUpperInd (F := K) y K_sieve (badAt h) p -
            eventAvoidInd (F := K) y (badAt h) p) := by
      dsimp only [Ω]; rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [hΩ_eq]
    let eulerA₀ : ℝ := ∏ P ∈ factorSet A₀.val, (1 - (q ^ P.natDegree)⁻¹)
    have heulerA₀_bounds : 0 ≤ eulerA₀ ∧ eulerA₀ ≤ 1 := by
      constructor
      · refine Finset.prod_nonneg fun P _ => ?_
        have h1 : (1 : ℝ) ≤ q ^ P.natDegree := one_le_pow₀ hq_ge1
        linarith [inv_le_one_of_one_le₀ h1]
      · refine Finset.prod_le_one₀ (fun P _ => ?_) (fun P _ => ?_)
        · have h1 : (1 : ℝ) ≤ q ^ P.natDegree := one_le_pow₀ hq_ge1
          linarith [inv_le_one_of_one_le₀ h1]
        · linarith [show (0 : ℝ) ≤ (q ^ P.natDegree)⁻¹ by positivity]
    let M_W : ℝ := q ^ (n - R₀) * eulerA₀
    have hMW0 : 0 ≤ M_W := mul_nonneg (by positivity) heulerA₀_bounds.1
    have hMW_le : M_W ≤ q ^ (n - R₀) := by
      calc M_W = q ^ (n - R₀) * eulerA₀ := rfl
        _ ≤ q ^ (n - R₀) * 1 := mul_le_mul_of_nonneg_left heulerA₀_bounds.2 (by positivity)
        _ = q ^ (n - R₀) := mul_one _
    have hu0 : ∀ P ∈ smallPrimes (F := K) y, 0 ≤ hitProb K h P :=
      fun _ hP => (hitProb_bounds hq hP).1
    have hu1 : ∀ P ∈ smallPrimes (F := K) y, hitProb K h P ≤ 1 :=
      fun _ hP => (hitProb_bounds hq hP).2.1
    have hu2 : ∀ P ∈ smallPrimes (F := K) y, 2 ≤ P.natDegree →
        hitProb K h P ≤ 3 / (Fintype.card K : ℝ) ^ P.natDegree :=
      fun _ hP => (hitProb_bounds hq hP).2.2
    have hAP : ∀ L ⊆ smallPrimes (F := K) y, (∏ P ∈ L, P).natDegree ≤ D_max →
        |(∑ p ∈ Ω, if ∀ P ∈ L, badAt h p P then (1 : ℝ) else 0) -
          M_W * ∏ P ∈ L, hitProb K h P| ≤ ε_abs := by
      intro L hLsub hLdeg
      have hLHS_exp :
          (∑ p ∈ Ω, if ∀ P ∈ L, badAt h p P then (1 : ℝ) else 0) =
            ∑ f ∈ L.pi (primeChoices h), (∏ P ∈ L.attach, choiceSign (f P.1 P.2)) *
              ∑ p ∈ Ω, if tripleD0 L f ∣ p.2.val ∧ tripleD0' L f ∣ p.1.val ∧
                  tripleW0 L f ∣ p.1.val * p.2.val - h then (1 : ℝ) else 0 := by
        rw [Finset.sum_congr rfl fun p _ => prod_badAt_eq_sum_triples hLsub h p, Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
      have hRHS_exp :
          M_W * (∏ P ∈ L, hitProb K h P) =
            ∑ f ∈ L.pi (primeChoices h), (∏ P ∈ L.attach, choiceSign (f P.1 P.2)) *
              (M_W * ∏ P ∈ L.attach, choiceProb K P.1 (f P.1 P.2)) := by
        rw [prod_hitProb_eq_sum_pi h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hLHS_exp, hRHS_exp, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hf_err : ∀ f ∈ L.pi (primeChoices h),
          |(∏ P ∈ L.attach, choiceSign (f P.1 P.2)) *
              (∑ p ∈ Ω, if tripleD0 L f ∣ p.2.val ∧ tripleD0' L f ∣ p.1.val ∧
                  tripleW0 L f ∣ p.1.val * p.2.val - h then (1 : ℝ) else 0) -
            (∏ P ∈ L.attach, choiceSign (f P.1 P.2)) *
              (M_W * ∏ P ∈ L.attach, choiceProb K P.1 (f P.1 P.2))| ≤
            2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap) := by
        intro f hf
        rw [← mul_sub, abs_mul]
        have hsgn : |∏ P ∈ L.attach, choiceSign (f P.1 P.2)| = 1 := by
          rw [Finset.abs_prod]
          exact Finset.prod_eq_one fun P _ => by unfold choiceSign; split_ifs <;> norm_num
        rw [hsgn, one_mul]
        let D₀ := tripleD0 L f
        let D₀' := tripleD0' L f
        let W₀ := tripleW0 L f
        let T₀ := D₀ * D₀'
        have hD₀m : D₀.Monic := tripleD0_monic hLsub f
        have hD₀'m : D₀'.Monic := tripleD0'_monic hLsub f
        have hW₀m : W₀.Monic := tripleW0_monic hLsub f
        have hW₀sq : Squarefree W₀ := tripleW0_squarefree hLsub f
        have hD₀deg : D₀.natDegree ≤ D_max := (tripleD0_natDegree_le hLsub f).trans hLdeg
        have hD₀'deg : D₀'.natDegree ≤ D_max := (tripleD0'_natDegree_le hLsub f).trans hLdeg
        have hW₀deg : W₀.natDegree ≤ D_max := (tripleW0_natDegree_le hLsub f).trans hLdeg
        have hW₀A₀ : IsCoprime W₀ A₀.val := tripleW0_isCoprime_of_smallAvoid hLsub f hA₀sm
        have hA₀W₀ : IsCoprime A₀.val W₀ := hW₀A₀.symm
        let R' := R₀ + W₀.natDegree
        let d_J := d₂ - D₀'.natDegree
        let c' := c₀ - D₀.natDegree
        let Q : OddTwin.M K R' := ⟨A₀.val * W₀, A₀.2.1.mul hW₀m,
          by rw [A₀.2.1.natDegree_mul hW₀m, A₀.2.2]⟩
        have hQsq : Squarefree Q.val := squarefree_mul_of_isCoprime hA₀sq hW₀sq hA₀W₀
        have hT₀A₀ : IsCoprime T₀ A₀.val := by
          refine IsCoprime.mul_left ?_ ?_
          · unfold D₀ tripleD0
            exact IsCoprime.prod_left fun P _ =>
              (mem_smallPrimes.mp (hLsub P.2)).2.1.coprime_iff_not_dvd.mpr (hA₀sm P.1 (hLsub P.2))
          · unfold D₀' tripleD0'
            exact IsCoprime.prod_left fun P _ =>
              (mem_smallPrimes.mp (hLsub P.2)).2.1.coprime_iff_not_dvd.mpr (hA₀sm P.1 (hLsub P.2))
        have hT₀Q : IsCoprime T₀ Q.val := hT₀A₀.mul_right (tripleW0_isCoprime_D0_mul_D0' hLsub f).symm
        have hhQ : IsCoprime h Q.val := hA₀h.symm.mul_right (tripleW0_isCoprime_h hLsub hf).symm
        have hfact_sum :
            (∑ p ∈ Ω, if D₀ ∣ p.2.val ∧ D₀' ∣ p.1.val ∧ W₀ ∣ p.1.val * p.2.val - h then (1 : ℝ) else 0) =
              ∑ J' : OddTwin.M K d_J, ∑ C' : OddTwin.M K c',
                if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0 := by
          have hL1 : (∑ p ∈ Ω, if D₀ ∣ p.2.val ∧ D₀' ∣ p.1.val ∧ W₀ ∣ p.1.val * p.2.val - h then (1 : ℝ) else 0) =
              ((Ω.filter (fun p => D₀ ∣ p.2.val ∧ D₀' ∣ p.1.val ∧ W₀ ∣ p.1.val * p.2.val - h)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hR1 : (∑ J' : OddTwin.M K d_J, ∑ C' : OddTwin.M K c',
                if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0) =
              ((((Finset.univ : Finset (OddTwin.M K d_J × OddTwin.M K c')).filter
                  (fun p => Q.val ∣ T₀ * p.1.val * p.2.val - h)).card) : ℝ) := by
            have hprod : (∑ J' : OddTwin.M K d_J, ∑ C' : OddTwin.M K c',
                  if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0) =
                ∑ p : OddTwin.M K d_J × OddTwin.M K c',
                  if Q.val ∣ T₀ * p.1.val * p.2.val - h then (1 : ℝ) else 0 :=
              (Fintype.sum_prod_type (fun p : OddTwin.M K d_J × OddTwin.M K c' =>
                if Q.val ∣ T₀ * p.1.val * p.2.val - h then (1 : ℝ) else 0)).symm
            rw [hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hL1, hR1]; norm_cast
          refine Finset.card_bij
            (fun p hp =>
              have hD₀C : D₀ ∣ p.2.val := (mem_filter.mp hp).2.1
              have hD₀'J : D₀' ∣ p.1.val := (mem_filter.mp hp).2.2.1
              (⟨p.1.val / D₀',
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
                  have hlc : (D₀' * (p.1.val / D₀')).leadingCoeff = 1 := by rw [hm]; exact p.1.2.1.leadingCoeff
                  rw [Polynomial.leadingCoeff_mul, hD₀'m.leadingCoeff, one_mul] at hlc; exact hlc,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
                  have hne : p.1.val / D₀' ≠ 0 := fun hz => p.1.2.1.ne_zero (by rw [← hm, hz, mul_zero])
                  have hd := congrArg natDegree hm
                  rw [natDegree_mul hD₀'m.ne_zero hne, p.1.2.2] at hd; omega⟩,
               ⟨p.2.val / D₀,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
                  have hlc : (D₀ * (p.2.val / D₀)).leadingCoeff = 1 := by rw [hm]; exact p.2.2.1.leadingCoeff
                  rw [Polynomial.leadingCoeff_mul, hD₀m.leadingCoeff, one_mul] at hlc; exact hlc,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
                  have hne : p.2.val / D₀ ≠ 0 := fun hz => p.2.2.1.ne_zero (by rw [← hm, hz, mul_zero])
                  have hd := congrArg natDegree hm
                  rw [natDegree_mul hD₀m.ne_zero hne, p.2.2.2] at hd; omega⟩))
            ?_ ?_ ?_
          · intro ⟨J, C⟩ hp
            obtain ⟨hΩp, hD₀C, hD₀'J, hW₀p⟩ := mem_filter.mp hp
            have hA₀p : A₀.val ∣ J.val * C.val - h := (mem_filter.mp hΩp).2
            have hJmul := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
            have hCmul := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
            have hprod_eq : T₀ * (J.val / D₀') * (C.val / D₀) = J.val * C.val := by
              calc
                (D₀ * D₀') * (J.val / D₀') * (C.val / D₀) =
                  (D₀' * (J.val / D₀')) * (D₀ * (C.val / D₀)) := by ring
                _ = J.val * C.val := by rw [hJmul, hCmul]
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            change A₀.val * W₀ ∣ T₀ * (J.val / D₀') * (C.val / D₀) - h
            rw [hprod_eq]
            exact hA₀W₀.mul_dvd hA₀p hW₀p
          · intro ⟨J₁, C₁⟩ h₁ ⟨J₂, C₂⟩ h₂ heq
            have hJeq := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (mem_filter.mp h₁).2.2.1
            have hJeq2 := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (mem_filter.mp h₂).2.2.1
            have hCeq := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (mem_filter.mp h₁).2.1
            have hCeq2 := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (mem_filter.mp h₂).2.1
            have hv1 : J₁.val / D₀' = J₂.val / D₀' := congrArg (fun p => p.1.val) heq
            have hv2 : C₁.val / D₀ = C₂.val / D₀ := congrArg (fun p => p.2.val) heq
            exact Prod.ext (Subtype.ext (by rw [← hJeq, ← hJeq2, hv1]))
              (Subtype.ext (by rw [← hCeq, ← hCeq2, hv2]))
          · intro ⟨J', C'⟩ hp
            have hQp : A₀.val * W₀ ∣ T₀ * J'.val * C'.val - h := (mem_filter.mp hp).2
            let J : OddTwin.M K d₂ := ⟨D₀' * J'.val, hD₀'m.mul J'.2.1,
              by rw [hD₀'m.natDegree_mul J'.2.1, J'.2.2]; omega⟩
            let C : OddTwin.M K c₀ := ⟨D₀ * C'.val, hD₀m.mul C'.2.1,
              by rw [hD₀m.natDegree_mul C'.2.1, C'.2.2]; omega⟩
            have hJC_eq : J.val * C.val = T₀ * J'.val * C'.val := by dsimp only [J, C, T₀]; ring
            refine ⟨(J, C), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
              hJC_eq ▸ (dvd_mul_right A₀.val W₀).trans hQp⟩,
              dvd_mul_right D₀ C'.val, dvd_mul_right D₀' J'.val,
              hJC_eq ▸ (dvd_mul_left W₀ A₀.val).trans hQp⟩, ?_⟩
            refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
            · exact mul_left_cancel₀ hD₀'m.ne_zero
                (EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (dvd_mul_right D₀' J'.val))
            · exact mul_left_cancel₀ hD₀m.ne_zero
                (EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (dvd_mul_right D₀ C'.val))
        have hmain_eq :
            q ^ ((d_J + c' : ℤ) - (R' : ℤ)) * (∏ P ∈ factorSet Q.val, (1 - (q ^ P.natDegree)⁻¹)) =
              M_W * ∏ P ∈ L.attach, choiceProb K P.1 (f P.1 P.2) := by
          obtain ⟨hfac_union, hfac_disj⟩ := factorSet_mul_disjoint A₀.2.1 hW₀m hA₀W₀
          have hfacQ : (∏ P ∈ factorSet Q.val, (1 - (q ^ P.natDegree)⁻¹)) =
              eulerA₀ * ∏ P ∈ factorSet W₀, (1 - (q ^ P.natDegree)⁻¹) := by
            change (∏ P ∈ factorSet (A₀.val * W₀), _) = _
            rw [hfac_union, Finset.prod_union hfac_disj]
          rw [hfacQ, prod_choiceProb_eq hLsub f]
          have hexp_eq : q ^ ((d_J + c' : ℤ) - (R' : ℤ)) =
              q ^ (n - R₀) * (q ^ (D₀.natDegree + D₀'.natDegree + W₀.natDegree))⁻¹ := by
            rw [← zpow_natCast q (n - R₀),
              ← zpow_natCast q (D₀.natDegree + D₀'.natDegree + W₀.natDegree),
              ← zpow_neg, ← zpow_add₀ hq_ne]
            congr 1; dsimp only [d_J, c', R', R₀, c₀]; omega
          rw [hexp_eq]; dsimp only [M_W]; ring
        rw [hfact_sum, ← hmain_eq]
        have hu := unsigned_congr_count_approx (F := K) (R' := R') (d_J := d_J) (c' := c')
          hψ (Q := Q) hQsq hT₀Q hhQ
        refine hu.trans ?_
        have hR'_le_n : R' ≤ n := by dsimp only [R', R₀]; omega
        have htauQ : ((monicDivisors Q.val).card : ℝ) ≤ Cdiv * q ^ (ε₁ * (n : ℝ)) := by
          have h1 := hdiv Q.val Q.2.1.ne_zero
          rw [Q.2.2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hq_ge1
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hR'_le_n) hε₁))
            (by positivity))
        have h2om : (2 : ℝ) ^ (factorSet Q.val).card ≤ Cdiv * q ^ (ε₁ * (n : ℝ)) :=
          (two_pow_card_factorSet_le_monicDivisors Q.2.1).trans htauQ
        have htau1 : ((monicDivisors Q.val).card : ℝ) ≤ Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by
          have hge1 : (1 : ℝ) ≤ Cdiv * q ^ (ε₁ * (n : ℝ)) :=
            one_le_mul_of_one_le_of_one_le hCdiv (Real.one_le_rpow hq_ge1 (by positivity))
          calc
            ((monicDivisors Q.val).card : ℝ) ≤ Cdiv * q ^ (ε₁ * (n : ℝ)) := htauQ
            _ ≤ (Cdiv * q ^ (ε₁ * (n : ℝ))) * (Cdiv * q ^ (ε₁ * (n : ℝ))) :=
                le_mul_of_one_le_right (by positivity) hge1
            _ = Cdiv ^ 2 * (q ^ (ε₁ * (n : ℝ)) * q ^ (ε₁ * (n : ℝ))) := by ring
            _ = Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by rw [← Real.rpow_add hq_pos]; congr 2; ring
        have hterm1 : ((monicDivisors Q.val).card : ℝ) * q ^ ((d_J : ℤ) - (R' : ℤ)) ≤
            Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap) := by
          have hpow : q ^ ((d_J : ℤ) - (R' : ℤ)) ≤ q ^ (n - R₀ - gap) := by
            rw [← zpow_natCast]
            exact zpow_le_zpow_right₀ hq_ge1 (by dsimp only [d_J, R', R₀]; omega)
          exact mul_le_mul htau1 hpow (by positivity) (by positivity)
        have hterm2 : (if d_J < R' then
              if c' < R' then
                (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) *
                  Real.sqrt (q ^ R')
              else
                ((monicDivisors Q.val).card : ℝ) ^ 2 * q ^ (c' - R')
            else 0) ≤ Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap) := by
          split_ifs with hlt hc_lt
          · have hsq_le : Real.sqrt (q ^ R') ≤ q ^ (n - R₀ - gap) := by
              rw [Real.sqrt_le_left (by positivity), ← pow_mul]
              exact pow_le_pow_right₀ hq_ge1 (by dsimp only [R', R₀]; omega)
            have hprod : (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) ≤
                Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by
              calc
                (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ)
                  ≤ (Cdiv * q ^ (ε₁ * (n : ℝ))) * (Cdiv * q ^ (ε₁ * (n : ℝ))) :=
                    mul_le_mul h2om htauQ (Nat.cast_nonneg _) (by positivity)
                _ = Cdiv ^ 2 * (q ^ (ε₁ * (n : ℝ)) * q ^ (ε₁ * (n : ℝ))) := by ring
                _ = Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by
                    rw [← Real.rpow_add hq_pos]; congr 2; ring
            exact mul_le_mul hprod hsq_le (Real.sqrt_nonneg _) (by positivity)
          · have hpow : q ^ (c' - R') ≤ q ^ (n - R₀ - gap) :=
              pow_le_pow_right₀ hq_ge1 (by dsimp only [c', R', R₀, c₀]; omega)
            have hsq : ((monicDivisors Q.val).card : ℝ) ^ 2 ≤
                Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by
              calc
                ((monicDivisors Q.val).card : ℝ) ^ 2
                  ≤ (Cdiv * q ^ (ε₁ * (n : ℝ))) ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) htauQ 2
                _ = Cdiv ^ 2 * (q ^ (ε₁ * (n : ℝ)) * q ^ (ε₁ * (n : ℝ))) := by ring
                _ = Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by
                    rw [← Real.rpow_add hq_pos]; congr 2; ring
            exact mul_le_mul hsq hpow (by positivity) (by positivity)
          · positivity
        linarith
      calc
        ∑ f ∈ L.pi (primeChoices h), _
          ≤ ∑ _f ∈ L.pi (primeChoices h),
              (2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap)) :=
            Finset.sum_le_sum hf_err
        _ = ((L.pi (primeChoices h)).card : ℝ) *
              (2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap)) := by simp
        _ ≤ q ^ (2 * D_max) *
              (2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap)) :=
            mul_le_mul_of_nonneg_right (card_pi_primeChoices_le hLsub hLdeg hq h) (by positivity)
        _ = ε_abs := by dsimp only [ε_abs]; ring
    have hsieve := (dyadic_event_sieve_upper_tail hq hK hDmax Ω (badAt h) (hitProb K h)
      hu0 hu1 hu2 hMW0 hε_nn hAP).2
    have hprod_nn : 0 ≤ ∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P) :=
      Finset.prod_nonneg fun P hP => sub_nonneg.mpr (hu1 P hP)
    have hmain_le :
        M_W * (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) *
            ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) ≤
          q ^ (n - R₀) * (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) *
            ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMW_le hprod_nn) (by positivity)
    linarith
  have hA0_rough : ((A0Good K R₀ y h).card : ℝ) ≤
      2 * Real.exp (2 * q) * q ^ R₀ / ((y : ℝ) + 1) := by
    have hsub : A0Good K R₀ y h ⊆
        (Finset.univ : Finset (OddTwin.M K R₀)).filter
          (fun A => ∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ A.val) :=
      fun _ hA => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2.2.1⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((A0Good K R₀ y h).card : ℝ) ≤ _).trans
      (card_rough_monic_le hq hR₀_y)
  have hA0_triv : ((A0Good K R₀ y h).card : ℝ) ≤ q ^ R₀ := by
    have h1 : (A0Good K R₀ y h).card ≤ Fintype.card (OddTwin.M K R₀) := Finset.card_le_univ _
    rw [OddTwin.card_M K R₀] at h1; dsimp only [q]; exact_mod_cast h1
  have hhit_le : (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) ≤
      (Real.exp (2 * q) / ((y : ℝ) + 1)) * dswDensity K y h := by
    rw [prod_one_sub_hitProb_eq]
    have hd_nn : 0 ≤ dswDensity K y h := by
      rw [dswDensity_eq_smallPrimes]
      refine Finset.prod_nonneg fun P hP => ?_
      have hPd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
      have hq3_local : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
      have hqP3 : (3 : ℝ) ≤ q ^ P.natDegree :=
        hq3_local.trans (by simpa only [pow_one] using pow_le_pow_right₀ hq_ge1 hPd)
      have hnum : (if P ∣ h then 1 else 2 : ℝ) ≤ 2 := by split_ifs <;> norm_num
      have hdiv : (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree ≤ 2 / 3 :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqP3)
      linarith
    exact mul_le_mul_of_nonneg_right (prod_one_sub_inv_le hq y) hd_nn
  have hhit_nn : 0 ≤ ∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P) :=
    Finset.prod_nonneg fun P hP => sub_nonneg.mpr (hitProb_bounds hq hP).2.1
  calc
    (∑ A₀ ∈ A0Good K R₀ y h, _)
      ≤ ∑ _A₀ ∈ A0Good K R₀ y h,
          (q ^ (n - R₀) * (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) *
              ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) +
            2 * ((y : ℝ) + 1) * q ^ D_max * ε_abs) := Finset.sum_le_sum hA0_bound
    _ = ((A0Good K R₀ y h).card : ℝ) *
          (q ^ (n - R₀) * (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) *
            ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve)) +
        ((A0Good K R₀ y h).card : ℝ) * (2 * ((y : ℝ) + 1) * q ^ D_max * ε_abs) := by
          simp [mul_add]
    _ ≤ (2 * Real.exp (2 * q) * q ^ R₀ / ((y : ℝ) + 1)) *
          (q ^ (n - R₀) * ((Real.exp (2 * q) / ((y : ℝ) + 1)) * dswDensity K y h) *
            ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve)) +
        q ^ R₀ * (2 * ((y : ℝ) + 1) * q ^ D_max * ε_abs) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hA0_rough
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hhit_le (by positivity)) (by positivity))
              (mul_nonneg (mul_nonneg (by positivity) hhit_nn) (by positivity)) (by positivity)
          · exact mul_le_mul_of_nonneg_right hA0_triv (by positivity)
    _ = 2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n *
            dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
          4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) *
            q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) := by
          congr 1
          · have hexp4 : Real.exp (2 * q) * Real.exp (2 * q) = Real.exp (4 * q) := by
              rw [← Real.exp_add]; congr 1; ring
            have hqn : q ^ R₀ * q ^ (n - R₀) = q ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hR₀_le_n]
            calc
              2 * Real.exp (2 * q) * q ^ R₀ / ((y : ℝ) + 1) *
                  (q ^ (n - R₀) * (Real.exp (2 * q) / ((y : ℝ) + 1) * dswDensity K y h) *
                    ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve))
                = 2 * (Real.exp (2 * q) * Real.exp (2 * q)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                    (q ^ R₀ * q ^ (n - R₀)) * dswDensity K y h / ((y : ℝ) + 1) ^ 2 := by
                  have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
                  field_simp [hy1]
              _ = 2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n *
                    dswDensity K y h / ((y : ℝ) + 1) ^ 2 := by
                  rw [hexp4, hqn]
          · have hpow : q ^ R₀ * q ^ D_max * q ^ (2 * D_max) * q ^ (n - R₀ - gap) =
                q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← zpow_natCast]
              congr 1; omega
            dsimp only [ε_abs]
            calc
              q ^ R₀ * (2 * ((y : ℝ) + 1) * q ^ D_max *
                  (2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (2 * D_max) * q ^ (n - R₀ - gap)))
                = 4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) *
                    (q ^ R₀ * q ^ D_max * q ^ (2 * D_max) * q ^ (n - R₀ - gap)) := by ring
              _ = 4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) *
                    q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) := by rw [hpow]

/-! ## Section 2: 1D Rough-Möbius Sum Bound for Local Model Cancellation -/

omit [Fintype K] in
private theorem prod_disjoint_block_sum {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (blk : ι → Finset K[X])
    (hdisj : (I : Set ι).PairwiseDisjoint blk)
    (allow : ι → Finset (Finset K[X]))
    (hallow : ∀ i ∈ I, ∀ L ∈ allow i, L ⊆ blk i)
    (g : K[X] → ℝ) (sgn : ι → ℕ → ℝ) :
    (∏ i ∈ I, ∑ Li ∈ allow i, sgn i Li.card * ∏ P ∈ Li, g P) =
      ∑ L ∈ (I.biUnion blk).powerset.filter (fun L => ∀ i ∈ I, L ∩ blk i ∈ allow i),
        (∏ i ∈ I, sgn i (L ∩ blk i).card) * ∏ P ∈ L, g P := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun f _ => I.biUnion (fun i => if h : i ∈ I then f i h else ∅)) ?_ ?_ ?_ ?_
  · intro f hf
    have hfm := Finset.mem_pi.mp hf
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun i hi => ?_⟩
    · intro P hP
      obtain ⟨j, hj, hPj⟩ := mem_biUnion.mp hP
      rw [dite_eq_left hj] at hPj
      exact mem_biUnion.mpr ⟨j, hj, hallow j hj _ (hfm j hj) hPj⟩
    · have hinter : (I.biUnion (fun j => if h : j ∈ I then f j h else ∅)) ∩ blk i = f i hi := by
        ext P
        simp only [mem_inter, mem_biUnion]
        constructor
        · rintro ⟨⟨j, hj, hPj⟩, hPi⟩
          rw [dite_eq_left hj] at hPj
          have hjeq : j = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hj hi hne) (hallow j hj _ (hfm j hj) hPj) hPi
          subst hjeq; exact hPj
        · intro hPi
          exact ⟨⟨i, hi, by rw [dite_eq_left hi]; exact hPi⟩, hallow i hi _ (hfm i hi) hPi⟩
      rw [hinter]
      exact hfm i hi
  · intro f₁ hf₁ f₂ hf₂ heq
    have h1 := Finset.mem_pi.mp hf₁
    have h2 := Finset.mem_pi.mp hf₂
    funext i hi
    have hinter : ∀ (f : ∀ j ∈ I, Finset K[X]), (∀ j (hj : j ∈ I), f j hj ∈ allow j) →
        (I.biUnion (fun j => if h : j ∈ I then f j h else ∅)) ∩ blk i = f i hi := fun f hf => by
      ext P; simp only [mem_inter, mem_biUnion]
      constructor
      · rintro ⟨⟨j, hj, hPj⟩, hPi⟩
        rw [dite_eq_left hj] at hPj
        have hjeq : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hj hi hne) (hallow j hj _ (hf j hj) hPj) hPi
        subst hjeq; exact hPj
      · intro hPi
        exact ⟨⟨i, hi, by rw [dite_eq_left hi]; exact hPi⟩, hallow i hi _ (hf i hi) hPi⟩
    have e1 := hinter f₁ h1
    have e2 := hinter f₂ h2
    rw [← e1, ← e2, heq]
  · intro L hL
    obtain ⟨hLsub, hLallow⟩ := mem_filter.mp hL
    refine ⟨fun i _ => L ∩ blk i, Finset.mem_pi.mpr fun i hi => hLallow i hi, ?_⟩
    ext P
    simp only [mem_biUnion]
    constructor
    · rintro ⟨i, hi, hPi⟩
      rw [dite_eq_left hi] at hPi
      exact (mem_inter.mp hPi).1
    · intro hPL
      obtain ⟨i, hi, hPi⟩ := mem_biUnion.mp (mem_powerset.mp hLsub hPL)
      exact ⟨i, hi, by rw [dite_eq_left hi]; exact mem_inter.mpr ⟨hPL, hPi⟩⟩
  · intro f hf
    have hfm := Finset.mem_pi.mp hf
    have hinter : ∀ i (hi : i ∈ I), (I.biUnion (fun j => if h : j ∈ I then f j h else ∅)) ∩ blk i = f i hi := fun i hi => by
      ext P; simp only [mem_inter, mem_biUnion]
      constructor
      · rintro ⟨⟨j, hj, hPj⟩, hPi⟩
        rw [dite_eq_left hj] at hPj
        have hjeq : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hj hi hne) (hallow j hj _ (hfm j hj) hPj) hPi
        subst hjeq; exact hPj
      · intro hPi
        exact ⟨⟨i, hi, by rw [dite_eq_left hi]; exact hPi⟩, hallow i hi _ (hfm i hi) hPi⟩
    have hdisj_f : (I : Set ι).PairwiseDisjoint (fun j => if h : j ∈ I then f j h else ∅) := by
      intro i hi j hj hne
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      have hj' : j ∈ I := Finset.mem_coe.mp hj
      change Disjoint _ _
      dsimp only
      rw [dite_eq_left hi', dite_eq_left hj']
      exact Disjoint.mono (hallow i hi' _ (hfm i hi')) (hallow j hj' _ (hfm j hj')) (hdisj hi hj hne)
    rw [Finset.prod_mul_distrib, Finset.prod_biUnion hdisj_f]
    congr 1
    · rw [← Finset.prod_attach I (fun i => sgn i _)]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      rw [hinter i hi]
    · rw [← Finset.prod_attach I (fun i => ∏ P ∈ if h : i ∈ I then f i h else ∅, g P)]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      rw [dite_eq_left hi]

theorem expand_P1_P2_product (y K_sieve : ℕ) (g : K[X] → ℝ) :
    let P1 := (smallPrimes (F := K) y).filter (fun P => P.natDegree = 1)
    let P2 := (smallPrimes (F := K) y).filter (fun P => 2 ≤ P.natDegree)
    let J := Finset.range (y + 1)
    let B := dyadicBlock P2 y
    (∏ P ∈ P1, (1 - g P)) *
        (∏ i ∈ J, ∑ Li ∈ (B i).powerset.filter (fun L => L.card ≤ 2 * (K_sieve + i)),
          (-1 : ℝ) ^ Li.card * ∏ P ∈ Li, g P) =
      ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℝ) ^ L.card * ∏ P ∈ L, g P := by
  dsimp only
  let P1 := (smallPrimes (F := K) y).filter (fun P => P.natDegree = 1)
  let P2 := (smallPrimes (F := K) y).filter (fun P => 2 ≤ P.natDegree)
  let J := Finset.range (y + 1)
  let B := dyadicBlock P2 y
  let I : Finset (Option ℕ) := insert none (J.image some)
  let blk : Option ℕ → Finset K[X]
    | none => P1
    | some i => B i
  let allow : Option ℕ → Finset (Finset K[X])
    | none => P1.powerset
    | some i => (B i).powerset.filter (fun L => L.card ≤ 2 * (K_sieve + i))
  have hcov_P2 : J.biUnion B = P2 := dyadicBlock_cover P2 y fun P hP =>
    ⟨(mem_smallPrimes.mp (mem_filter.mp hP).1).2.1.natDegree_pos,
      (mem_smallPrimes.mp (mem_filter.mp hP).1).2.2⟩
  have hcov : I.biUnion blk = smallPrimes (F := K) y := by
    ext P
    simp only [I, mem_biUnion, mem_insert, mem_image]
    constructor
    · rintro ⟨o, rfl | ⟨i, _, rfl⟩, hP⟩
      · exact (mem_filter.mp hP).1
      · exact (mem_filter.mp (mem_filter.mp hP).1).1
    · intro hP
      have hd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
      by_cases h1 : P.natDegree = 1
      · exact ⟨none, Or.inl rfl, mem_filter.mpr ⟨hP, h1⟩⟩
      · have hP2 : P ∈ P2 := mem_filter.mpr ⟨hP, by omega⟩
        rw [← hcov_P2] at hP2
        obtain ⟨i, hi, hPi⟩ := mem_biUnion.mp hP2
        exact ⟨some i, Or.inr ⟨i, hi, rfl⟩, hPi⟩
  have hdisj : (I : Set (Option ℕ)).PairwiseDisjoint blk := by
    intro o₁ _ o₂ _ hne
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact absurd rfl hne
      | some j =>
        change Disjoint P1 (B j)
        rw [Finset.disjoint_left]; intro P h1 h2
        have := (mem_filter.mp h1).2
        have := (mem_filter.mp (mem_filter.mp h2).1).2
        omega
    | some i =>
      cases o₂ with
      | none =>
        change Disjoint (B i) P1
        rw [Finset.disjoint_left]; intro P h1 h2
        have := (mem_filter.mp (mem_filter.mp h1).1).2
        have := (mem_filter.mp h2).2
        omega
      | some j =>
        exact dyadicBlock_disjoint P2 y (fun h => hne (congrArg some h))
  have hallow : ∀ o ∈ I, ∀ L ∈ allow o, L ⊆ blk o := by
    intro o _ L hL
    cases o with
    | none => exact mem_powerset.mp hL
    | some i => exact mem_powerset.mp (mem_filter.mp hL).1
  have hP1 : (∏ P ∈ P1, (1 - g P)) = ∑ L1 ∈ P1.powerset, (-1 : ℝ) ^ L1.card * ∏ P ∈ L1, g P := by
    have hrw : (∏ P ∈ P1, (1 - g P)) = ∏ P ∈ P1, (1 + (-g P)) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [hrw, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun L1 _ => by rw [Finset.prod_neg]
  have hLHS : (∏ P ∈ P1, (1 - g P)) *
      (∏ i ∈ J, ∑ Li ∈ (B i).powerset.filter (fun L => L.card ≤ 2 * (K_sieve + i)),
        (-1 : ℝ) ^ Li.card * ∏ P ∈ Li, g P) =
      ∏ o ∈ I, ∑ Lo ∈ allow o, (-1 : ℝ) ^ Lo.card * ∏ P ∈ Lo, g P := by
    rw [Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h => Option.some.inj h), hP1]
  rw [hLHS, prod_disjoint_block_sum I blk hdisj allow hallow g (fun _ c => (-1 : ℝ) ^ c)]
  refine Finset.sum_congr ?_ fun L hL => ?_
  · ext L
    rw [mem_filter, mem_powerset, mem_validUpperSubsets, hcov]
    constructor
    · rintro ⟨hsub, hall⟩
      refine ⟨hsub, fun i hi => ?_⟩
      have h := hall (some i) (mem_insert_of_mem (mem_image_of_mem some hi))
      exact (mem_filter.mp h).2
    · rintro ⟨hsub, hcard⟩
      refine ⟨hsub, fun o ho => ?_⟩
      rcases mem_insert.mp ho with rfl | hmem
      · exact mem_powerset.mpr Finset.inter_subset_right
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hmem
        exact mem_filter.mpr ⟨mem_powerset.mpr Finset.inter_subset_right, hcard i hi⟩
  · congr 1
    have hLsub : L ⊆ I.biUnion blk := hcov ▸ (mem_validUpperSubsets.mp hL).1
    have hLpart : L = I.biUnion (fun o => L ∩ blk o) := by
      rw [← Finset.inter_biUnion, Finset.inter_eq_left.mpr hLsub]
    have hLdisj : (I : Set (Option ℕ)).PairwiseDisjoint (fun o => L ∩ blk o) := fun o₁ ho₁ o₂ ho₂ hne =>
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj ho₁ ho₂ hne)
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    conv_rhs => rw [hLpart, Finset.card_biUnion hLdisj]

private theorem eventUpperInd_expand {α : Type*} (y K_sieve : ℕ) (bad : α → K[X] → Prop)
    (x : α) :
    eventUpperInd (F := K) y K_sieve bad x =
      ∑ L ∈ validUpperSubsets K y K_sieve,
        (-1 : ℝ) ^ L.card * (if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) := by
  let g : K[X] → ℝ := fun P => if bad x P then 1 else 0
  have hprod_g : ∀ L : Finset K[X], (∏ P ∈ L, g P) = if ∀ P ∈ L, bad x P then (1 : ℝ) else 0 :=
    fun L => by
      by_cases hall : ∀ P ∈ L, bad x P
      · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun P hP => ite_eq_left (hall P hP)
      · rw [ite_eq_right hall]; push Not at hall; obtain ⟨P, hPL, hnot⟩ := hall
        exact Finset.prod_eq_zero hPL (ite_eq_right hnot)
  have hP1 : (∏ P ∈ (smallPrimes (F := K) y).filter (fun P => P.natDegree = 1),
        if bad x P then (0 : ℝ) else 1) =
      ∏ P ∈ (smallPrimes (F := K) y).filter (fun P => P.natDegree = 1), (1 - g P) :=
    Finset.prod_congr rfl fun P _ => by dsimp only [g]; split_ifs <;> ring
  have hBi : ∀ i ∈ Finset.range (y + 1),
      OddTwin.Bonferroni.upper
        ((dyadicBlock ((smallPrimes (F := K) y).filter (fun P => 2 ≤ P.natDegree)) y i).filter
          (bad x)).card (K_sieve + i) =
        ∑ Li ∈ (dyadicBlock ((smallPrimes (F := K) y).filter (fun P => 2 ≤ P.natDegree)) y i).powerset.filter
            (fun L => L.card ≤ 2 * (K_sieve + i)),
          (-1 : ℝ) ^ Li.card * ∏ P ∈ Li, g P := fun i _ => by
    rw [OddTwin.Bonferroni.upper_eq_subset_sum]
    let Bi := dyadicBlock ((smallPrimes (F := K) y).filter (fun P => 2 ≤ P.natDegree)) y i
    have hpart : Bi.powerset.filter (fun L => L.card ≤ 2 * (K_sieve + i)) =
        (Finset.range (2 * (K_sieve + i) + 1)).biUnion (fun r => Bi.powersetCard r) := by
      ext L; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      exact ⟨fun ⟨h1, h2⟩ => ⟨L.card, by omega, h1, rfl⟩, fun ⟨_, hr, h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun L hL => ?_
      rw [(mem_powersetCard.mp hL).2, hprod_g L]
      by_cases hall : ∀ P ∈ L, bad x P <;> simp [hall]
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro L h1 h2; exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  unfold eventUpperInd; dsimp only
  rw [hP1, Finset.prod_congr rfl hBi, expand_P1_P2_product y K_sieve g]
  exact Finset.sum_congr rfl fun L _ => by rw [hprod_g L]

omit [Fintype K] in
private theorem moebius_mul_of_squarefree_left {D A : K[X]} (hDsq : Squarefree D) :
    OddTwin.moebius K (D * A) =
      if IsCoprime D A then OddTwin.moebius K D * OddTwin.moebius K A else 0 := by
  by_cases hcop : IsCoprime D A
  · rw [ite_eq_left hcop]
    by_cases hAsq : Squarefree A
    · have hDAsq : Squarefree (D * A) := squarefree_mul_of_isCoprime hDsq hAsq hcop
      have hD0 : D ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hDsq)
      have hA0 : A ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hAsq)
      unfold OddTwin.moebius
      rw [hDAsq.moebius_eq, hDsq.moebius_eq, hAsq.moebius_eq]
      have hcard : (UniqueFactorizationMonoid.factors (D * A)).card =
          (UniqueFactorizationMonoid.factors D).card +
            (UniqueFactorizationMonoid.factors A).card := by
        simpa only [UniqueFactorizationMonoid.normalizedFactors, Multiset.card_add, Multiset.card_map] using
          congrArg Multiset.card (UniqueFactorizationMonoid.normalizedFactors_mul hD0 hA0)
      rw [hcard, pow_add]
    · have hDAnsq : ¬ Squarefree (D * A) := fun hsq =>
        hAsq (hsq.squarefree_of_dvd (dvd_mul_left A D))
      unfold OddTwin.moebius UniqueFactorizationMonoid.moebius
      rw [ite_eq_right hDAnsq, ite_eq_right hAsq, mul_zero]
  · rw [ite_eq_right hcop]
    have hDAnsq : ¬ Squarefree (D * A) := by
      rw [squarefree_mul_iff]
      exact fun ⟨hrel, _, _⟩ => hcop hrel.isCoprime
    unfold OddTwin.moebius UniqueFactorizationMonoid.moebius
    rw [ite_eq_right hDAnsq]

set_option maxHeartbeats 1500000 in
theorem rough_moebius_1d_bound (hq : 3 ≤ Fintype.card K)
    {n y R₀ K_sieve D_max : ℕ}
    (hK : 10 ≤ K_sieve)
    (hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
    (hDR : D_max ≤ R₀)
    {h N₁ : K[X]} (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n)
    (hN₁m : N₁.Monic) (hN₁_deg : N₁.natDegree ≤ n)
    {ε₂ C_mob : ℝ} (hC_mob : 0 ≤ C_mob) (hε₂ : 0 ≤ ε₂)
    (hmob : ∀ {N₀ : K[X]}, N₀.Monic → ∀ c' : ℕ,
      ‖∑ C ∈ (Finset.univ : Finset (OddTwin.M K c')).filter (fun C => IsCoprime C.val N₀),
          (OddTwin.moebius K C.val : ℂ)‖ ≤
        C_mob * (Fintype.card K : ℝ) ^ (ε₂ * ((c' + N₀.natDegree : ℕ) : ℝ))) :
    ‖∑ A₀ ∈ A0Good K R₀ y h,
        if IsCoprime A₀.val N₁ then (OddTwin.moebius K A₀.val : ℂ) else 0‖ ≤
      (Fintype.card K : ℝ) ^ R₀ *
          (Real.exp (2 * (Fintype.card K : ℝ)) / ((y : ℝ) + 1)) *
          ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) +
        2 * C_mob * (Fintype.card K : ℝ) ^ D_max *
          (Fintype.card K : ℝ) ^ (ε₂ * ((R₀ + 2 * n : ℕ) : ℝ)) := by
  let q : ℝ := Fintype.card K
  have hq_ge1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  let h_mon : K[X] := normalize h
  have hh_mon_m : h_mon.Monic := Polynomial.monic_normalize hh0
  have hh_mon_deg : h_mon.natDegree = h.natDegree :=
    (normalizedFactors_and_natDegree_normalize hh0).2
  let N₀ : K[X] := h_mon * N₁
  have hN₀m : N₀.Monic := hh_mon_m.mul hN₁m
  have hN₀_deg : N₀.natDegree ≤ 2 * n := by
    rw [hh_mon_m.natDegree_mul hN₁m, hh_mon_deg]
    omega
  have hcop_norm : ∀ A : K[X], IsCoprime A h ↔ IsCoprime A h_mon := by
    intro A
    obtain ⟨u, hu⟩ := normalize_associated h
    have h1 : h_mon * (u : K[X]ˣ).val = h := hu
    constructor
    · rintro ⟨s, t, hst⟩
      exact ⟨s, t * (u : K[X]ˣ).val, by linear_combination hst + t * h1⟩
    · rintro ⟨s, t, hst⟩
      refine ⟨s, t * (u⁻¹ : K[X]ˣ).val, ?_⟩
      have hu_inv : (u : K[X]ˣ).val * (u⁻¹ : K[X]ˣ).val = 1 := Units.mul_inv u
      calc
        s * A + t * (u⁻¹ : K[X]ˣ).val * h
          = s * A + t * (u⁻¹ : K[X]ˣ).val * (h_mon * (u : K[X]ˣ).val) := by rw [h1]
        _ = s * A + t * h_mon * ((u : K[X]ˣ).val * (u⁻¹ : K[X]ˣ).val) := by ring
        _ = s * A + t * h_mon := by rw [hu_inv, mul_one]
        _ = 1 := hst
  let bad1 : OddTwin.M K R₀ → K[X] → Prop := fun A P => P ∣ A.val
  let u1 : K[X] → ℝ := fun P => (q ^ P.natDegree)⁻¹
  -- Rewrite LHS over `Finset.univ : Finset (OddTwin.M K R₀)` using `eventAvoidInd`.
  have hLHS :
      (∑ A₀ ∈ A0Good K R₀ y h,
          if IsCoprime A₀.val N₁ then (OddTwin.moebius K A₀.val : ℂ) else 0) =
        ∑ A₀ : OddTwin.M K R₀,
          (eventAvoidInd (F := K) y bad1 A₀ : ℂ) *
            (if IsCoprime A₀.val N₀ then (OddTwin.moebius K A₀.val : ℂ) else 0) := by
    unfold A0Good
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A₀ _ => ?_
    have hcop_iff : IsCoprime A₀.val N₀ ↔ IsCoprime A₀.val h ∧ IsCoprime A₀.val N₁ := by
      dsimp only [N₀]
      rw [IsCoprime.mul_right_iff, ← hcop_norm A₀.val]
    unfold eventAvoidInd
    by_cases hsm : ∀ P ∈ smallPrimes (F := K) y, ¬ bad1 A₀ P
    · rw [ite_eq_left hsm, Complex.ofReal_one, one_mul]
      by_cases hsq : Squarefree A₀.val
      · by_cases hcN₀ : IsCoprime A₀.val N₀
        · obtain ⟨hch, hcN₁⟩ := hcop_iff.mp hcN₀
          rw [ite_eq_left ⟨hsq, hsm, hch⟩, ite_eq_left hcN₁, ite_eq_left hcN₀]
        · by_cases hch : IsCoprime A₀.val h
          · have hncN₁ : ¬ IsCoprime A₀.val N₁ := fun hc1 => hcN₀ (hcop_iff.mpr ⟨hch, hc1⟩)
            rw [ite_eq_left ⟨hsq, hsm, hch⟩, ite_eq_right hncN₁, ite_eq_right hcN₀]
          · rw [ite_eq_right (fun hc => hch hc.2.2), ite_eq_right hcN₀]
      · rw [ite_eq_right (fun hc => hsq hc.1)]
        have hmu0 : (OddTwin.moebius K A₀.val : ℂ) = 0 := by
          unfold OddTwin.moebius UniqueFactorizationMonoid.moebius
          rw [ite_eq_right hsq, Int.cast_zero]
        split_ifs <;> simp [hmu0]
    · rw [ite_eq_right hsm, Complex.ofReal_zero, zero_mul, ite_eq_right (fun hc => hsm hc.2.1)]
  rw [hLHS]
  let S_up : ℂ := ∑ A₀ : OddTwin.M K R₀,
    (eventUpperInd (F := K) y K_sieve bad1 A₀ : ℂ) *
      (if IsCoprime A₀.val N₀ then (OddTwin.moebius K A₀.val : ℂ) else 0)
  have hsplit :
      (∑ A₀ : OddTwin.M K R₀,
          (eventAvoidInd (F := K) y bad1 A₀ : ℂ) *
            (if IsCoprime A₀.val N₀ then (OddTwin.moebius K A₀.val : ℂ) else 0)) =
        S_up -
          ∑ A₀ : OddTwin.M K R₀,
            ((eventUpperInd (F := K) y K_sieve bad1 A₀ -
              eventAvoidInd (F := K) y bad1 A₀ : ℝ) : ℂ) *
              (if IsCoprime A₀.val N₀ then (OddTwin.moebius K A₀.val : ℂ) else 0) := by
    dsimp only [S_up]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A₀ _ => ?_
    push_cast
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  -- Part 1: Bound `‖S_up‖` via `eventUpperInd_expand` + `hmob`!
  have hSup_le :
      ‖S_up‖ ≤ 2 * C_mob * q ^ D_max * q ^ (ε₂ * ((R₀ + 2 * n : ℕ) : ℝ)) := by
    have hexp : S_up =
        ∑ L ∈ validUpperSubsets K y K_sieve, ((-1 : ℂ) ^ L.card) *
          ∑ A₀ : OddTwin.M K R₀,
            if (∀ P ∈ L, P ∣ A₀.val) ∧ IsCoprime A₀.val N₀ then
              (OddTwin.moebius K A₀.val : ℂ) else 0 := by
      dsimp only [S_up]
      simp_rw [eventUpperInd_expand y K_sieve bad1, Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A₀ _ => ?_
      dsimp only [bad1]
      by_cases h1 : ∀ P ∈ L, P ∣ A₀.val <;> by_cases h2 : IsCoprime A₀.val N₀
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]; push_cast; ring
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hc => h2 hc.2)]; ring
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun hc => h1 hc.1)]; push_cast; ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun hc => h1 hc.1)]; ring
    rw [hexp]
    refine (norm_sum_le _ _).trans ?_
    have hL_pt : ∀ L ∈ validUpperSubsets K y K_sieve,
        ‖((-1 : ℂ) ^ L.card) *
            ∑ A₀ : OddTwin.M K R₀,
              if (∀ P ∈ L, P ∣ A₀.val) ∧ IsCoprime A₀.val N₀ then
                (OddTwin.moebius K A₀.val : ℂ) else 0‖ ≤
          C_mob * q ^ (ε₂ * ((R₀ + 2 * n : ℕ) : ℝ)) := by
      intro L hL
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hLsub : L ⊆ smallPrimes (F := K) y := (mem_validUpperSubsets.mp hL).1
      have hLdeg : (∏ P ∈ L, P).natDegree ≤ D_max :=
        (validUpperSubsets_natDegree_le hL).trans hDmax
      let D_L : K[X] := ∏ P ∈ L, P
      have hDLm : D_L.Monic := monic_prod_of_monic _ _ fun P hP => (mem_smallPrimes.mp (hLsub hP)).1
      have hDLle : D_L.natDegree ≤ R₀ := hLdeg.trans hDR
      have hDLsq : Squarefree D_L := by
        have hS : ∀ P ∈ L, P.Monic ∧ Irreducible P := fun P hP =>
          ⟨(mem_smallPrimes.mp (hLsub hP)).1, (mem_smallPrimes.mp (hLsub hP)).2.1⟩
        clear hL hLsub hLdeg hDLm hDLle
        induction L using Finset.induction_on with
        | empty => simp [D_L]
        | @insert P T hPT ih =>
          dsimp only [D_L] at ih ⊢
          rw [Finset.prod_insert hPT]
          have hPm := (hS P (mem_insert_self P T)).1
          have hPi := (hS P (mem_insert_self P T)).2
          have hT : ∀ Q ∈ T, Q.Monic ∧ Irreducible Q := fun Q hQ => hS Q (mem_insert_of_mem hQ)
          have hcop : IsCoprime P (∏ Q ∈ T, Q) := IsCoprime.prod_right fun Q hQ =>
            hPi.coprime_iff_not_dvd.mpr fun hd =>
              hPT ((Polynomial.eq_of_monic_of_associated hPm (hT Q hQ).1
                (hPi.associated_of_dvd (hT Q hQ).2 hd)) ▸ hQ)
          exact squarefree_mul_of_isCoprime hPi.squarefree (ih hT) hcop
      have hdvd_iff : ∀ A : K[X], (∀ P ∈ L, P ∣ A) ↔ D_L ∣ A := fun A => by
        constructor
        · intro hall
          have hcop : (L : Set K[X]).Pairwise IsCoprime := fun P hP Q hQ hne => by
            have hPi := (mem_smallPrimes.mp (hLsub hP)).2.1
            have hQi := (mem_smallPrimes.mp (hLsub hQ)).2.1
            exact hPi.coprime_iff_not_dvd.mpr fun hd =>
              hne (Polynomial.eq_of_monic_of_associated
                (mem_smallPrimes.mp (hLsub hP)).1 (mem_smallPrimes.mp (hLsub hQ)).1
                (hPi.associated_of_dvd hQi hd))
          exact Finset.prod_dvd_of_coprime hcop hall
        · exact fun hDA P hP => (Finset.dvd_prod_of_mem _ hP).trans hDA
      by_cases hDN₀ : IsCoprime D_L N₀
      · let c' := R₀ - D_L.natDegree
        have hbij_sum :
            (∑ A₀ : OddTwin.M K R₀,
                if (∀ P ∈ L, P ∣ A₀.val) ∧ IsCoprime A₀.val N₀ then
                  (OddTwin.moebius K A₀.val : ℂ) else 0) =
              (OddTwin.moebius K D_L : ℂ) *
                ∑ A' ∈ (Finset.univ : Finset (OddTwin.M K c')).filter
                    (fun A' => IsCoprime A'.val (D_L * N₀)),
                  (OddTwin.moebius K A'.val : ℂ) := by
          simp_rw [hdvd_iff]
          rw [Finset.mul_sum, Finset.sum_filter]
          have hrew1 :
              (∑ A₀ : OddTwin.M K R₀,
                  if D_L ∣ A₀.val ∧ IsCoprime A₀.val N₀ then
                    (OddTwin.moebius K A₀.val : ℂ) else 0) =
                ∑ A₀ ∈ (Finset.univ : Finset (OddTwin.M K R₀)).filter (fun A₀ => D_L ∣ A₀.val),
                  if IsCoprime A₀.val N₀ then (OddTwin.moebius K A₀.val : ℂ) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun A₀ _ => ?_
            by_cases h1 : D_L ∣ A₀.val <;> by_cases h2 : IsCoprime A₀.val N₀ <;> simp [h1, h2]
          rw [hrew1]
          refine Finset.sum_bij'
            (fun A₀ hA₀ => ⟨A₀.val / D_L, by
              have hDA := (mem_filter.mp hA₀).2
              have hmul := EuclideanDomain.mul_div_cancel' hDLm.ne_zero hDA
              have hlc : (D_L * (A₀.val / D_L)).leadingCoeff = 1 := by
                rw [hmul]; exact A₀.2.1.leadingCoeff
              rw [Polynomial.leadingCoeff_mul, hDLm.leadingCoeff, one_mul] at hlc
              have hne : A₀.val / D_L ≠ 0 := fun hz =>
                A₀.2.1.ne_zero (by rw [← hmul, hz, mul_zero])
              have hd := congrArg natDegree hmul
              rw [natDegree_mul hDLm.ne_zero hne, A₀.2.2] at hd
              exact ⟨hlc, by omega⟩⟩)
            (fun A' _ => ⟨D_L * A'.val, hDLm.mul A'.2.1,
              by rw [hDLm.natDegree_mul A'.2.1, A'.2.2]; omega⟩)
            (fun _ _ => mem_univ _)
            (fun A' _ => mem_filter.mpr ⟨mem_univ _, dvd_mul_right D_L A'.val⟩)
            (fun A₀ hA₀ => Subtype.ext (EuclideanDomain.mul_div_cancel' hDLm.ne_zero
              (mem_filter.mp hA₀).2))
            (fun A' _ => Subtype.ext (mul_left_cancel₀ hDLm.ne_zero
              (EuclideanDomain.mul_div_cancel' hDLm.ne_zero (dvd_mul_right D_L A'.val))))
            fun A₀ hA₀ => ?_
          have hDA := (mem_filter.mp hA₀).2
          have hmul := EuclideanDomain.mul_div_cancel' hDLm.ne_zero hDA
          let B : K[X] := A₀.val / D_L
          have hmulB : D_L * B = A₀.val := hmul
          change (if IsCoprime A₀.val N₀ then (OddTwin.moebius K A₀.val : ℂ) else 0) =
            if IsCoprime B (D_L * N₀) then
              (OddTwin.moebius K D_L : ℂ) * (OddTwin.moebius K B : ℂ) else 0
          rw [← hmulB, moebius_mul_of_squarefree_left hDLsq]
          have hcop_mul : IsCoprime (D_L * B) N₀ ↔ IsCoprime B N₀ :=
            ⟨fun hc => hc.of_mul_left_right, fun hc => hDN₀.mul_left hc⟩
          have hcop_DB : IsCoprime B (D_L * N₀) ↔ IsCoprime D_L B ∧ IsCoprime B N₀ := by
            rw [IsCoprime.mul_right_iff, isCoprime_comm]
          by_cases h1 : IsCoprime D_L B <;> by_cases h2 : IsCoprime B N₀
          · rw [ite_eq_left (hcop_mul.mpr h2), ite_eq_left h1, ite_eq_left (hcop_DB.mpr ⟨h1, h2⟩)]
            push_cast; rfl
          · rw [ite_eq_right (mt hcop_mul.mp h2), ite_eq_right (fun hc => h2 (hcop_DB.mp hc).2)]
          · rw [ite_eq_left (hcop_mul.mpr h2), ite_eq_right h1, ite_eq_right (fun hc => h1 (hcop_DB.mp hc).1),
              Int.cast_zero]
          · rw [ite_eq_right (mt hcop_mul.mp h2), ite_eq_right (fun hc => h2 (hcop_DB.mp hc).2)]
        rw [hbij_sum, norm_mul]
        have hmuD : ‖(OddTwin.moebius K D_L : ℂ)‖ ≤ 1 := norm_moebius_le_one D_L
        have hbd := hmob (hDLm.mul hN₀m) c'
        have hdeg_le : c' + (D_L * N₀).natDegree ≤ R₀ + 2 * n := by
          rw [hDLm.natDegree_mul hN₀m]
          dsimp only [c']
          omega
        calc
          ‖(OddTwin.moebius K D_L : ℂ)‖ * ‖∑ A' ∈ _, _‖
            ≤ 1 * (C_mob * q ^ (ε₂ * ((c' + (D_L * N₀).natDegree : ℕ) : ℝ))) :=
              mul_le_mul hmuD hbd (norm_nonneg _) zero_le_one
          _ ≤ C_mob * q ^ (ε₂ * ((R₀ + 2 * n : ℕ) : ℝ)) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hq_ge1
                  (mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg_le) hε₂)) hC_mob
      · have hzero :
            (∑ A₀ : OddTwin.M K R₀,
                if (∀ P ∈ L, P ∣ A₀.val) ∧ IsCoprime A₀.val N₀ then
                  (OddTwin.moebius K A₀.val : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun A₀ _ => ite_eq_right fun ⟨hall, hcop⟩ => hDN₀ ?_
          exact hcop.of_isCoprime_of_dvd_left ((hdvd_iff A₀.val).mp hall)
        rw [hzero, norm_zero]
        positivity
    have hcard_L : ((validUpperSubsets K y K_sieve).card : ℝ) ≤ 2 * q ^ D_max := by
      have hsub : validUpperSubsets K y K_sieve ⊆
          (smallPrimes (F := K) y).powerset.filter (fun L => (∏ P ∈ L, P).natDegree ≤ D_max) :=
        fun L hL => mem_filter.mpr ⟨mem_powerset.mpr (mem_validUpperSubsets.mp hL).1,
          (validUpperSubsets_natDegree_le hL).trans hDmax⟩
      exact (by exact_mod_cast Finset.card_le_card hsub :
        ((validUpperSubsets K y K_sieve).card : ℝ) ≤ _).trans card_smallPrimes_subsets_deg_le
    calc
      ∑ L ∈ validUpperSubsets K y K_sieve, ‖_‖
        ≤ ∑ _L ∈ validUpperSubsets K y K_sieve, C_mob * q ^ (ε₂ * ((R₀ + 2 * n : ℕ) : ℝ)) :=
          Finset.sum_le_sum hL_pt
      _ = ((validUpperSubsets K y K_sieve).card : ℝ) *
            (C_mob * q ^ (ε₂ * ((R₀ + 2 * n : ℕ) : ℝ))) := by simp
      _ ≤ (2 * q ^ D_max) * (C_mob * q ^ (ε₂ * ((R₀ + 2 * n : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_L (by positivity)
      _ = 2 * C_mob * q ^ D_max * q ^ (ε₂ * ((R₀ + 2 * n : ℕ) : ℝ)) := by ring
  -- Part 2: Bound the 1D Bonferroni tail via `dyadic_event_sieve_upper_tail` (`ε_abs = 0`)!
  have hTail_le :
      ‖∑ A₀ : OddTwin.M K R₀,
          ((eventUpperInd (F := K) y K_sieve bad1 A₀ -
            eventAvoidInd (F := K) y bad1 A₀ : ℝ) : ℂ) *
            (if IsCoprime A₀.val N₀ then (OddTwin.moebius K A₀.val : ℂ) else 0)‖ ≤
        q ^ R₀ * (Real.exp (2 * q) / ((y : ℝ) + 1)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ A₀ : OddTwin.M K R₀,
        ‖((eventUpperInd (F := K) y K_sieve bad1 A₀ -
            eventAvoidInd (F := K) y bad1 A₀ : ℝ) : ℂ) *
            (if IsCoprime A₀.val N₀ then (OddTwin.moebius K A₀.val : ℂ) else 0)‖ ≤
          eventUpperInd (F := K) y K_sieve bad1 A₀ - eventAvoidInd (F := K) y bad1 A₀ := by
      intro A₀
      have hnn : 0 ≤ eventUpperInd (F := K) y K_sieve bad1 A₀ - eventAvoidInd (F := K) y bad1 A₀ := by
        linarith [(eventUpperInd_bounds (F := K) y K_sieve bad1 A₀).1]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      have hmu : ‖if IsCoprime A₀.val N₀ then (OddTwin.moebius K A₀.val : ℂ) else 0‖ ≤ 1 := by
        split_ifs
        · exact norm_moebius_le_one A₀.val
        · simp
      exact mul_le_of_le_one_right hnn hmu
    refine (Finset.sum_le_sum fun A₀ _ => hpt A₀).trans ?_
    have hu0 : ∀ P ∈ smallPrimes (F := K) y, 0 ≤ u1 P := fun _ _ => by positivity
    have hu1 : ∀ P ∈ smallPrimes (F := K) y, u1 P ≤ 1 := fun P _ =>
      inv_le_one_of_one_le₀ (one_le_pow₀ hq_ge1)
    have hu2 : ∀ P ∈ smallPrimes (F := K) y, 2 ≤ P.natDegree → u1 P ≤ 3 / q ^ P.natDegree :=
      fun P _ _ => by
        dsimp only [u1]
        rw [div_eq_mul_inv]
        linarith [show (0 : ℝ) ≤ (q ^ P.natDegree)⁻¹ by positivity]
    have hAP1 : ∀ L ⊆ smallPrimes (F := K) y, (∏ P ∈ L, P).natDegree ≤ D_max →
        |(∑ x ∈ (Finset.univ : Finset (OddTwin.M K R₀)),
            if ∀ P ∈ L, bad1 x P then (1 : ℝ) else 0) -
          q ^ R₀ * ∏ P ∈ L, u1 P| ≤ 0 := by
      intro L hLsub hLdeg
      let D_L := ∏ P ∈ L, P
      have hDLm : D_L.Monic :=
        monic_prod_of_monic _ _ fun P hP => (mem_smallPrimes.mp (hLsub hP)).1
      have hDLdeg : D_L.natDegree = ∑ P ∈ L, P.natDegree :=
        Polynomial.natDegree_prod_of_monic _ _ fun P hP => (mem_smallPrimes.mp (hLsub hP)).1
      have hiff : ∀ A : OddTwin.M K R₀, (∀ P ∈ L, P ∣ A.val) ↔ D_L ∣ A.val := fun A => by
        constructor
        · intro hall
          have hcop : (L : Set K[X]).Pairwise IsCoprime := fun P hP Q hQ hne => by
            have hPi := (mem_smallPrimes.mp (hLsub hP)).2.1
            have hQi := (mem_smallPrimes.mp (hLsub hQ)).2.1
            exact hPi.coprime_iff_not_dvd.mpr fun hd =>
              hne (Polynomial.eq_of_monic_of_associated
                (mem_smallPrimes.mp (hLsub hP)).1 (mem_smallPrimes.mp (hLsub hQ)).1
                (hPi.associated_of_dvd hQi hd))
          exact Finset.prod_dvd_of_coprime hcop hall
        · exact fun hDA P hP => (Finset.dvd_prod_of_mem _ hP).trans hDA
      have hsum_eq :
          (∑ x ∈ (Finset.univ : Finset (OddTwin.M K R₀)),
              if ∀ P ∈ L, bad1 x P then (1 : ℝ) else 0) =
            (((Finset.univ : Finset (OddTwin.M K R₀)).filter (fun A => D_L ∣ A.val)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext A; simp [bad1, hiff A]
      rw [hsum_eq, card_M_dvd_eq hDLm (hLdeg.trans hDR)]
      have hprod_u : (∏ P ∈ L, u1 P) = (q ^ D_L.natDegree)⁻¹ := by
        dsimp only [u1]
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hDLdeg]
      rw [hprod_u]
      have heq : ((Fintype.card K ^ (R₀ - D_L.natDegree) : ℕ) : ℝ) =
          q ^ R₀ * (q ^ D_L.natDegree)⁻¹ := by
        dsimp only [q]
        push_cast
        have hqpos : (Fintype.card K : ℝ) ^ D_L.natDegree ≠ 0 := by positivity
        rw [← div_eq_mul_inv, eq_div_iff hqpos, ← pow_add,
          Nat.sub_add_cancel (hLdeg.trans hDR)]
      rw [heq, sub_self, abs_zero]
    have hs := (dyadic_event_sieve_upper_tail hq hK hDmax
      (Finset.univ : Finset (OddTwin.M K R₀)) bad1 u1 hu0 hu1 hu2
      (by positivity : (0 : ℝ) ≤ q ^ R₀) le_rfl hAP1).2
    rw [mul_zero, add_zero] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (prod_one_sub_inv_le hq y) (by positivity)) (by positivity))
  linarith

end DswBreach.CellSieve

end
