import Conjectures.Goldbach.SurplusAffineHingeMove.HDefs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/- The divisor expansion and Fourier identities are adapted from the verified
   Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Primes and
   Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.Parseval.
   They are stated for the local hinge H and its local coefficient sinProd. -/
namespace NianAffineMove.Frame
noncomputable section
open Finset
lemma prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd (by norm_num) h) (by have := hp.two_le; omega)
  | insert a t hat ih =>
    intro h
    rw [Finset.prod_insert hat] at h
    rcases hp.dvd_mul.mp h with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · rcases ih ht with ⟨q, hqt, hpq⟩
      exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩

lemma prod_primes_dvd_of_all_dvd {m : ℕ} (s : Finset ℕ)
    (hpr : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha_pr := hpr a (Finset.mem_insert_self a t)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes ha_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hat (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

lemma squarefree_and_moebius_prod_primes (A : Finset ℕ)
    (hpr : ∀ p ∈ A, Nat.Prime p) :
    Squarefree (∏ p ∈ A, p) ∧ (ArithmeticFunction.moebius (∏ p ∈ A, p) : ℝ) = (-1 : ℝ) ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp
  | insert a t hat ih =>
    have ha_pr := hpr a (Finset.mem_insert_self a t)
    have ht := ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes ha_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hat (heq ▸ hq))
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨ha_pr.squarefree, ht.1⟩, ?_⟩
    have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hmul, Int.cast_mul, ht.2, ArithmeticFunction.moebius_apply_prime ha_pr]
    push_cast
    ring

private lemma Dfun_eq_sum_powerset (N n : ℕ) (hn : n ≠ 0) (z : ℝ) :
    H N n z = ∑ S ∈ n.primeFactors.powerset,
      ((-1 : ℝ) ^ S.card) * max 0 (z - Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / Real.log (N : ℝ)) := by
  classical
  unfold H u
  have hfilt : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log (d : ℝ) / Real.log (N : ℝ)) =
      ∑ d ∈ n.divisors.filter Squarefree, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log (d : ℝ) / Real.log (N : ℝ)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro d hd hnd
    have hnsq : ¬ Squarefree d := fun hs => hnd (Finset.mem_filter.mpr ⟨hd, hs⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    simp
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have hdvd : (∏ p ∈ S, p) ∣ n :=
      prod_primes_dvd_of_all_dvd S hpr
        (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp))
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩,
      (squarefree_and_moebius_prod_primes S hpr).1⟩
  · intro A hA B hB hEq
    have hsubA : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hsubB : B ⊆ n.primeFactors := Finset.mem_powerset.mp hB
    have hprA : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsubA hp)
    have hprB : ∀ p ∈ B, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsubB hp)
    ext p
    constructor
    · intro hp
      have hd : p ∣ ∏ q ∈ B, q := hEq ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod (hprA p hp) B hd
      exact ((Nat.prime_dvd_prime_iff_eq (hprA p hp) (hprB q hq)).mp hpq) ▸ hq
    · intro hp
      have hd : p ∣ ∏ q ∈ A, q := hEq.symm ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod (hprB p hp) A hd
      exact ((Nat.prime_dvd_prime_iff_eq (hprB p hp) (hprA q hq)).mp hpq) ▸ hq
  · intro d hd
    obtain ⟨hdv, hsq⟩ := Finset.mem_filter.mp hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hdv).1
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hsq
  · intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    rw [(squarefree_and_moebius_prod_primes S hpr).2]

lemma Dfun_continuous (N n : ℕ) : Continuous (H N n) := by
  unfold H u
  induction n.divisors using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))).add ih

private lemma log_prod_div_log_eq_sum (N : ℕ) (S : Finset ℕ) (hpr : ∀ p ∈ S, Nat.Prime p) :
    Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / Real.log (N : ℝ) =
      ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ) := by
  have hne : ∀ p ∈ S, (p : ℝ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (hpr p hp).ne_zero
  rw [Nat.cast_prod, Real.log_prod hne, Finset.sum_div]

private lemma sum_log_div_mem_Icc (N n : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n) (hnN : n < N)
    (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    0 ≤ ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ) ∧
      ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ) ≤ 1 := by
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  rw [← log_prod_div_log_eq_sum N S hpr]
  have hprod_pos : 1 ≤ ∏ p ∈ S, p := Finset.one_le_prod fun p hp => (hpr p hp).one_le
  have hdvd : (∏ p ∈ S, p) ∣ n :=
    prod_primes_dvd_of_all_dvd S hpr
      (fun p hp => Nat.dvd_of_mem_primeFactors (hS hp))
  have hprod_le : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd (by omega) hdvd
  constructor
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprod_pos)) hlogN.le
  · rw [div_le_one hlogN]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < ∏ p ∈ S, p))
      (by exact_mod_cast (by omega : ∏ p ∈ S, p ≤ N))

private lemma sum_powerset_neg_one_pow {R : Type*} [CommRing R]
    (P : Finset ℕ) (hP : P.Nonempty) :
    ∑ S ∈ P.powerset, (-1 : R) ^ S.card = 0 := by
  classical
  obtain ⟨p, hp⟩ := hP
  let Q := P.erase p
  have hpQ : p ∉ Q := Finset.notMem_erase p P
  have hPQ : P = insert p Q := (Finset.insert_erase hp).symm
  rw [hPQ, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · have hsum : ∑ S ∈ Q.powerset, (-1 : R) ^ (insert p S).card =
          - ∑ S ∈ Q.powerset, (-1 : R) ^ S.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hpS : p ∉ S := fun h => hpQ (Finset.mem_powerset.mp hS h)
        rw [Finset.card_insert_of_notMem hpS, pow_succ]
        ring
      rw [hsum, add_neg_cancel]
    · intro A hA B hB hAB
      have hpA : p ∉ A := fun h => hpQ (Finset.mem_powerset.mp hA h)
      have hpB : p ∉ B := fun h => hpQ (Finset.mem_powerset.mp hB h)
      have := congrArg (fun u => u.erase p) hAB
      simpa [Finset.erase_insert hpA, Finset.erase_insert hpB] using this
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
    exact hpQ (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self p T))

private lemma sum_powerset_filter_subset_neg_one_pow {R : Type*} [CommRing R]
    (P T : Finset ℕ) (hTP : T ⊆ P) (hlt : T.card < P.card) :
    ∑ S ∈ P.powerset.filter (fun S => T ⊆ S), (-1 : R) ^ S.card = 0 := by
  classical
  have hne : (P \ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hPT : P ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcard_le : P.card ≤ T.card := Finset.card_le_card hPT
    omega
  have hbij : ∑ S ∈ P.powerset.filter (fun S => T ⊆ S), (-1 : R) ^ S.card =
      ∑ U ∈ (P \ T).powerset, (-1 : R) ^ (T ∪ U).card := by
    symm
    refine Finset.sum_bij (fun U _ => T ∪ U) ?_ ?_ ?_ ?_
    · intro U hU
      have hUsub : U ⊆ P \ T := Finset.mem_powerset.mp hU
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
      exact Finset.union_subset hTP (hUsub.trans Finset.sdiff_subset)
    · intro U₁ hU₁ U₂ hU₂ hEq
      have hd1 : Disjoint T U₁ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₁)
      have hd2 : Disjoint T U₂ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂)
      have := congrArg (fun S => S \ T) hEq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
    · intro S hS
      obtain ⟨hSP, hTS⟩ := Finset.mem_filter.mp hS
      refine ⟨S \ T, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hTS⟩
      exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSP) (Finset.Subset.refl T)
    · intro _ _
      rfl
  rw [hbij]
  have hfactor : ∑ U ∈ (P \ T).powerset, (-1 : R) ^ (T ∪ U).card =
      (-1 : R) ^ T.card * ∑ U ∈ (P \ T).powerset, (-1 : R) ^ U.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hdisj : Disjoint T U :=
      Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU)
    rw [Finset.card_union_of_disjoint hdisj, pow_add]
  rw [hfactor, sum_powerset_neg_one_pow (P \ T) hne, mul_zero]

private lemma sum_powerset_moment_one {R : Type*} [CommRing R]
    (P : Finset ℕ) (w : ℕ → R) (hcard : 2 ≤ P.card) :
    ∑ S ∈ P.powerset, (-1 : R) ^ S.card * (∑ p ∈ S, w p) = 0 := by
  classical
  have hrewrite : ∀ S ∈ P.powerset,
      (-1 : R) ^ S.card * (∑ p ∈ S, w p) =
        ∑ p ∈ P, if ({p} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * w p else 0 := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    rw [Finset.mul_sum]
    have hfilt : (∑ p ∈ P, if ({p} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * w p else 0) =
        ∑ p ∈ P.filter (fun p => p ∈ S), (-1 : R) ^ S.card * w p := by
      simp [Finset.sum_filter]
    rw [hfilt]
    have hPf : P.filter (fun p => p ∈ S) = S := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hSP h, h⟩⟩
    rw [hPf]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hfilt : (∑ S ∈ P.powerset, if ({p} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * w p else 0) =
      (∑ S ∈ P.powerset.filter (fun S => ({p} : Finset ℕ) ⊆ S), (-1 : R) ^ S.card) * w p := by
    rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hfilt, sum_powerset_filter_subset_neg_one_pow P {p} (Finset.singleton_subset_iff.mpr hp)
    (by simp; omega), zero_mul]

private lemma sum_powerset_moment_two {R : Type*} [CommRing R]
    (P : Finset ℕ) (w : ℕ → R) (hcard : 3 ≤ P.card) :
    ∑ S ∈ P.powerset, (-1 : R) ^ S.card * (∑ p ∈ S, w p) ^ 2 = 0 := by
  classical
  have hrewrite : ∀ S ∈ P.powerset,
      (-1 : R) ^ S.card * (∑ p ∈ S, w p) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P,
          if ({p, q} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * (w p * w q) else 0 := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hinner : ∀ p ∈ P,
        (∑ q ∈ P, if ({p, q} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * (w p * w q) else 0) =
          if p ∈ S then ∑ q ∈ S, (-1 : R) ^ S.card * (w p * w q) else 0 := by
      intro p _
      by_cases hpS : p ∈ S
      · simp only [hpS, ↓reduceIte]
        have hcond : ∀ q ∈ P,
            (if ({p, q} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * (w p * w q) else 0) =
              if q ∈ S then (-1 : R) ^ S.card * (w p * w q) else 0 := by
          intro q _
          have hiff : ({p, q} : Finset ℕ) ⊆ S ↔ q ∈ S := by
            simp [Finset.insert_subset_iff, hpS]
          simp [hiff]
        rw [Finset.sum_congr rfl hcond, ← Finset.sum_filter]
        have hPf : P.filter (fun q => q ∈ S) = S := by
          ext q; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hSP h, h⟩⟩
        rw [hPf]
      · simp only [hpS, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => ?_
        have hnot : ¬ ({p, q} : Finset ℕ) ⊆ S := fun h => hpS (h (by simp))
        simp [hnot]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hPf : P.filter (fun p => p ∈ S) = S := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hSP h, h⟩⟩
    rw [hPf]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hfilt : (∑ S ∈ P.powerset,
        if ({p, q} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * (w p * w q) else 0) =
      (∑ S ∈ P.powerset.filter (fun S => ({p, q} : Finset ℕ) ⊆ S), (-1 : R) ^ S.card) *
        (w p * w q) := by
    rw [← Finset.sum_filter, Finset.sum_mul]
  have hsub : ({p, q} : Finset ℕ) ⊆ P := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hcard_le : ({p, q} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  rw [hfilt, sum_powerset_filter_subset_neg_one_pow P {p, q} hsub (by omega), zero_mul]

private lemma hinge_integral_zero (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ z in (0 : ℝ)..(1 : ℝ), ((max 0 (z - x) : ℝ) : ℂ) =
      (1 / 2 : ℂ) - (x : ℂ) + (x : ℂ) ^ 2 / 2 := by
  have hcont : Continuous (fun z : ℝ => ((max 0 (z - x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_id.sub continuous_const))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)]
  have hleft : ∫ z in (0 : ℝ)..x, ((max 0 (z - x) : ℝ) : ℂ) = 0 := by
    have hcongr : ∫ z in (0 : ℝ)..x, ((max 0 (z - x) : ℝ) : ℂ) =
        ∫ _z in (0 : ℝ)..x, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hx0] at hz
      have hmax : max (0 : ℝ) (z - x) = 0 := max_eq_left (by linarith [hz.2])
      simp [hmax]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ z in x..(1 : ℝ), ((max 0 (z - x) : ℝ) : ℂ) =
      (1 / 2 : ℂ) - (x : ℂ) + (x : ℂ) ^ 2 / 2 := by
    have hcongr : ∫ z in x..(1 : ℝ), ((max 0 (z - x) : ℝ) : ℂ) =
        ∫ z in x..(1 : ℝ), ((z : ℂ) - (x : ℂ)) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hx1] at hz
      have hmax : max (0 : ℝ) (z - x) = z - x := max_eq_right (by linarith [hz.1])
      simp [hmax]
    rw [hcongr]
    have hderiv : ∀ z ∈ Set.uIcc x 1,
        HasDerivAt (fun t : ℝ => ((t : ℂ) - (x : ℂ)) ^ 2 / 2) ((z : ℂ) - (x : ℂ)) z := by
      intro z _
      have hc : HasDerivAt (fun w : ℂ => (w - (x : ℂ)) ^ 2 / 2) ((z : ℂ) - (x : ℂ)) (z : ℂ) := by
        have h1 : HasDerivAt (fun w : ℂ => w - (x : ℂ)) 1 (z : ℂ) :=
          (hasDerivAt_id (z : ℂ)).sub_const (x : ℂ)
        have h2 := (h1.pow 2).div_const (2 : ℂ)
        convert h2 using 1
        ring
      exact hc.comp_ofReal
    have hint : IntervalIntegrable (fun z : ℝ => (z : ℂ) - (x : ℂ)) MeasureTheory.volume x 1 :=
      (Complex.continuous_ofReal.sub continuous_const).intervalIntegrable x 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Complex.ofReal_one]
    ring
  rw [hleft, zero_add, hright]

private lemma hinge_integral_nonzero (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (m : ℤ) (hm : m ≠ 0) :
    let α : ℂ := -(2 : ℂ) * (Real.pi : ℂ) * (m : ℂ) * Complex.I
    ∫ z in (0 : ℝ)..(1 : ℝ), Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ) =
      (1 / α - 1 / α ^ 2) - (1 / α) * (x : ℂ) + (1 / α ^ 2) * Complex.exp (α * (x : ℂ)) := by
  intro α
  have hα : α ≠ 0 := by
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpiC) hmC) Complex.I_ne_zero
  have hcont : Continuous (fun z : ℝ => Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_const.max (continuous_id.sub continuous_const)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)]
  have hleft : ∫ z in (0 : ℝ)..x, Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ) = 0 := by
    have hcongr : ∫ z in (0 : ℝ)..x, Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ) =
        ∫ _z in (0 : ℝ)..x, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hx0] at hz
      have hmax : max (0 : ℝ) (z - x) = 0 := max_eq_left (by linarith [hz.2])
      simp [hmax]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ z in x..(1 : ℝ), Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ) =
      (1 / α - 1 / α ^ 2) - (1 / α) * (x : ℂ) + (1 / α ^ 2) * Complex.exp (α * (x : ℂ)) := by
    have hcongr : ∫ z in x..(1 : ℝ), Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ) =
        ∫ z in x..(1 : ℝ), Complex.exp (α * (z : ℂ)) * ((z : ℂ) - (x : ℂ)) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hx1] at hz
      have hmax : max (0 : ℝ) (z - x) = z - x := max_eq_right (by linarith [hz.1])
      simp [hmax]
    rw [hcongr]
    let H : ℂ → ℂ := fun w => ((w - (x : ℂ)) / α - 1 / α ^ 2) * Complex.exp (α * w)
    have hderiv : ∀ z ∈ Set.uIcc x 1,
        HasDerivAt (fun t : ℝ => H (t : ℂ))
          (Complex.exp (α * (z : ℂ)) * ((z : ℂ) - (x : ℂ))) z := by
      intro z _
      have hc : HasDerivAt H (Complex.exp (α * (z : ℂ)) * ((z : ℂ) - (x : ℂ))) (z : ℂ) := by
        have h1 : HasDerivAt (fun w : ℂ => (w - (x : ℂ)) / α - 1 / α ^ 2) (1 / α) (z : ℂ) :=
          (((hasDerivAt_id (z : ℂ)).sub_const (x : ℂ)).div_const α).sub_const (1 / α ^ 2)
        have h2 : HasDerivAt (fun w : ℂ => Complex.exp (α * w))
            (Complex.exp (α * (z : ℂ)) * α) (z : ℂ) := by
          have hmul : HasDerivAt (fun w : ℂ => α * w) α (z : ℂ) := by
            simpa using (hasDerivAt_id (z : ℂ)).const_mul α
          exact hmul.cexp
        convert h1.mul h2 using 1
        field_simp [hα]
        ring
      exact hc.comp_ofReal
    have hint : IntervalIntegrable
        (fun z : ℝ => Complex.exp (α * (z : ℂ)) * ((z : ℂ) - (x : ℂ)))
        MeasureTheory.volume x 1 :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.sub continuous_const)).intervalIntegrable x 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp α = 1 := by
      have heq : α = ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [α, Int.cast_neg]
        ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    simp only [H, Complex.ofReal_one, mul_one, hexp1, sub_self, zero_div, zero_sub]
    ring
  rw [hleft, zero_add, hright]

lemma norm_one_sub_exp_neg_two_pi_I_sq (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-(2 : ℂ) * (Real.pi : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 =
      4 * (Real.sin (Real.pi * θ)) ^ 2 := by
  have heq : -(2 : ℂ) * (Real.pi : ℂ) * (θ : ℂ) * Complex.I =
      ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_add,
    Real.cos_neg, Real.sin_neg, zero_sub, neg_neg]
  have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
    have h2 := Real.cos_two_mul (Real.pi * θ)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
    have harg : 2 * (Real.pi * θ) = 2 * Real.pi * θ := by ring
    rw [harg] at h2
    linarith
  have hsc2 := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  nlinarith

lemma fourierCoeffOn_Dfun_zero (N n : ℕ) (hN : 2 ≤ N) (hn2 : 2 ≤ n) (hnN : n < N)
    (hcard : 3 ≤ n.primeFactors.card) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun z => (H N n z : ℂ)) 0 = 0 := by
  classical
  have hn0 : n ≠ 0 := by omega
  let w : ℕ → ℂ := fun p => ((Real.log (p : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ)
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, neg_zero, fourier_zero, smul_eq_mul, one_mul]
  have hD : ∀ z : ℝ, (H N n z : ℂ) =
      ∑ S ∈ n.primeFactors.powerset,
        (-1 : ℂ) ^ S.card *
          ((max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) : ℝ) : ℂ) := by
    intro z
    have hDR : H N n z = ∑ S ∈ n.primeFactors.powerset,
        ((-1 : ℝ) ^ S.card) *
          max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) := by
      rw [Dfun_eq_sum_powerset N n hn0 z]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
      rw [log_prod_div_log_eq_sum N S hpr]
    rw [hDR]
    push_cast
    rfl
  simp_rw [hD]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ S ∈ n.primeFactors.powerset,
        (∫ z in (0 : ℝ)..(1 : ℝ), (-1 : ℂ) ^ S.card *
          ((max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) : ℝ) : ℂ)) =
        (-1 : ℂ) ^ S.card * ((1 / 2 : ℂ) - (∑ p ∈ S, w p) + (∑ p ∈ S, w p) ^ 2 / 2) := by
      intro S hS
      rw [intervalIntegral.integral_const_mul]
      have hIcc := sum_log_div_mem_Icc N n hN (by omega) hnN S (Finset.mem_powerset.mp hS)
      rw [hinge_integral_zero _ hIcc.1 hIcc.2]
      simp only [w, Complex.ofReal_sum]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : ∑ S ∈ n.primeFactors.powerset,
          (-1 : ℂ) ^ S.card * ((1 / 2 : ℂ) - (∑ p ∈ S, w p) + (∑ p ∈ S, w p) ^ 2 / 2) =
        (1 / 2 : ℂ) * (∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card) -
        (∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card * (∑ p ∈ S, w p)) +
        (1 / 2 : ℂ) * (∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card * (∑ p ∈ S, w p) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      ring
    rw [hsplit]
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    rw [sum_powerset_neg_one_pow n.primeFactors hne,
      sum_powerset_moment_one n.primeFactors w (by omega),
      sum_powerset_moment_two n.primeFactors w hcard]
    ring
  · intro S _
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_id.sub continuous_const)))).intervalIntegrable 0 1

lemma norm_sq_fourierCoeffOn_Dfun_nonzero (N n : ℕ) (hN : 2 ≤ N) (hn2 : 2 ≤ n)
    (hnN : n < N) (hcard : 3 ≤ n.primeFactors.card) (m : ℤ) (hm : m ≠ 0) :
    ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun z => (H N n z : ℂ)) m‖ ^ 2 =
      sinProd N m.natAbs n / (16 * Real.pi ^ 4 * (m.natAbs : ℝ) ^ 4) := by
  classical
  have hn0 : n ≠ 0 := by omega
  let α : ℂ := -(2 : ℂ) * (Real.pi : ℂ) * (m : ℂ) * Complex.I
  let w : ℕ → ℂ := fun p => ((Real.log (p : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ)
  have hfc : fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun z => (H N n z : ℂ)) m =
      (1 / α ^ 2) * ∏ p ∈ n.primeFactors, (1 - Complex.exp (α * w p)) := by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    have hf_exp : ∀ z : ℝ,
        fourier (-m) (z : AddCircle (1 - 0 : ℝ)) = Complex.exp (α * (z : ℂ)) := by
      intro z
      rw [fourier_coe_apply]
      congr 1
      simp only [α, sub_zero, Complex.ofReal_one, div_one, Int.cast_neg]
      ring
    simp_rw [hf_exp]
    have hD : ∀ z : ℝ, Complex.exp (α * (z : ℂ)) * (H N n z : ℂ) =
        ∑ S ∈ n.primeFactors.powerset,
          (-1 : ℂ) ^ S.card *
            (Complex.exp (α * (z : ℂ)) *
              ((max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) : ℝ) : ℂ)) := by
      intro z
      have hDR : H N n z = ∑ S ∈ n.primeFactors.powerset,
          ((-1 : ℝ) ^ S.card) *
            max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) := by
        rw [Dfun_eq_sum_powerset N n hn0 z]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
        rw [log_prod_div_log_eq_sum N S hpr]
      rw [hDR]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      ring
    simp_rw [hD]
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ S ∈ n.primeFactors.powerset,
          (∫ z in (0 : ℝ)..(1 : ℝ), (-1 : ℂ) ^ S.card *
            (Complex.exp (α * (z : ℂ)) *
              ((max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) : ℝ) : ℂ))) =
          (-1 : ℂ) ^ S.card *
            ((1 / α - 1 / α ^ 2) - (1 / α) * (∑ p ∈ S, w p) +
              (1 / α ^ 2) * Complex.exp (α * (∑ p ∈ S, w p))) := by
        intro S hS
        rw [intervalIntegral.integral_const_mul]
        have hIcc := sum_log_div_mem_Icc N n hN (by omega) hnN S (Finset.mem_powerset.mp hS)
        rw [hinge_integral_nonzero _ hIcc.1 hIcc.2 m hm]
        simp only [w, Complex.ofReal_sum]
        rfl
      rw [Finset.sum_congr rfl hterm]
      have hsplit : ∑ S ∈ n.primeFactors.powerset,
            (-1 : ℂ) ^ S.card *
              ((1 / α - 1 / α ^ 2) - (1 / α) * (∑ p ∈ S, w p) +
                (1 / α ^ 2) * Complex.exp (α * (∑ p ∈ S, w p))) =
          (1 / α - 1 / α ^ 2) * (∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card) -
          (1 / α) * (∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card * (∑ p ∈ S, w p)) +
          (1 / α ^ 2) * (∑ S ∈ n.primeFactors.powerset,
            (-1 : ℂ) ^ S.card * Complex.exp (α * (∑ p ∈ S, w p))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        ring
      rw [hsplit]
      have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      rw [sum_powerset_neg_one_pow n.primeFactors hne,
        sum_powerset_moment_one n.primeFactors w (by omega),
        mul_zero, mul_zero, sub_zero, zero_add]
      congr 1
      have hprod_sum : ∑ S ∈ n.primeFactors.powerset,
            (-1 : ℂ) ^ S.card * Complex.exp (α * (∑ p ∈ S, w p)) =
          ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, (-Complex.exp (α * w p)) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum, Complex.exp_sum, Finset.prod_neg]
      rw [hprod_sum, ← Finset.prod_one_add]
      refine Finset.prod_congr rfl fun p _ => ?_
      ring
    · intro S _
      exact (continuous_const.mul
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp
            (continuous_const.max (continuous_id.sub continuous_const))))).intervalIntegrable 0 1
  rw [hfc, norm_mul, mul_pow, norm_div, norm_one, norm_pow, div_pow, one_pow]
  have hnorm_α : ‖α‖ = 2 * Real.pi * (m.natAbs : ℝ) := by
    simp only [α, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_intCast, Complex.norm_I, mul_one, abs_of_pos Real.pi_pos,
      Nat.cast_natAbs, Int.cast_abs]
  have hnorm_α4 : (‖α‖ ^ 2) ^ 2 = 16 * Real.pi ^ 4 * (m.natAbs : ℝ) ^ 4 := by
    rw [hnorm_α]
    ring
  rw [hnorm_α4, norm_prod, ← Finset.prod_pow]
  have hprod_eq : ∏ p ∈ n.primeFactors, ‖(1 : ℂ) - Complex.exp (α * w p)‖ ^ 2 =
      sinProd N m.natAbs n := by
    unfold sinProd
    refine Finset.prod_congr rfl fun p _ => ?_
    have harg : α * w p = -(2 : ℂ) * (Real.pi : ℂ) *
        (((m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      simp only [α, w]
      push_cast
      ring
    rw [harg, norm_one_sub_exp_neg_two_pi_I_sq]
    have hsin_sq : (Real.sin (Real.pi * ((m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)))) ^ 2 =
        (Real.sin (Real.pi * (m.natAbs : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 := by
      rcases Int.natAbs_eq m with hmpos | hmneg
      · have hcast : (m : ℝ) = (m.natAbs : ℝ) := by
          conv_lhs => rw [hmpos]
          simp
        rw [hcast]
        congr 2; ring
      · have hcast : (m : ℝ) = -(m.natAbs : ℝ) := by
          conv_lhs => rw [hmneg]
          simp
        rw [hcast]
        have hneg : Real.pi * (-(m.natAbs : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)) =
            -(Real.pi * (m.natAbs : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)) := by ring
        rw [hneg, Real.sin_neg, neg_sq]
    rw [hsin_sq]
  rw [hprod_eq]
  ring

lemma sq_integral_abs_le_integral_sq {u : ℝ → ℝ} (hu : Continuous u) :
    (∫ z in (0 : ℝ)..(1 : ℝ), |u z|) ^ 2 ≤ ∫ z in (0 : ℝ)..(1 : ℝ), (u z) ^ 2 := by
  let I1 : ℝ := ∫ z in (0 : ℝ)..(1 : ℝ), |u z|
  let I2 : ℝ := ∫ z in (0 : ℝ)..(1 : ℝ), (u z) ^ 2
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..(1 : ℝ), (|u z| - I1) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun z _ => sq_nonneg _
  have hexpand : ∀ z : ℝ, (|u z| - I1) ^ 2 = (u z) ^ 2 - 2 * I1 * |u z| + I1 ^ 2 := by
    intro z
    have habs2 : |u z| ^ 2 = (u z) ^ 2 := sq_abs (u z)
    linarith [show (|u z| - I1) ^ 2 = |u z| ^ 2 - 2 * I1 * |u z| + I1 ^ 2 by ring]
  simp_rw [hexpand] at hnn
  have h1 : IntervalIntegrable (fun z => (u z) ^ 2) MeasureTheory.volume 0 1 :=
    (hu.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun z => 2 * I1 * |u z|) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hu.abs).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun _ => I1 ^ 2) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  change 0 ≤ I2 - 2 * I1 * I1 + (1 - 0) * I1 ^ 2 at hnn
  linarith

lemma sum_Ico_one_two_pow (J : ℕ) (u : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico 1 (2 ^ J), u k =
      ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), u k := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : 1 ≤ 2 ^ J := Nat.one_le_pow J 2 (by norm_num)
    have h2 : 2 ^ J ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J)
    exact (Finset.sum_Ico_consecutive u h1 h2).symm


end
end NianAffineMove.Frame
