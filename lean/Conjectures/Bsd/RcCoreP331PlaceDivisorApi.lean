import Mathlib
import Conjectures.Bsd.ClosureRcCoreP331V1

/- SPDX-License-Identifier: Apache-2.0
Proof of Conjectures.Bsd.RcCoreP331PlaceDivisorApi
(Conjectures.Bsd.RcCoreP331V1.PlaceCore.PlaceDivisorAndApiProp).
Ported and adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
(OAI/NumberTheory/RankCircuits/Place/{Basic,Product,Divisor,API}.lean, Apache-2.0).
-/

noncomputable section

namespace RcCoreP331PlaceDivisorApiProof

open NumberField Module Filter Real Polynomial
open Conjectures.Bsd.RcCoreP331V1.PlaceCore

section PadicHelpers

private lemma cp_norm_rat (p : Nat.Primes) (x : ℚ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have hcast : (x : PadicComplex p.val) = algebraMap (Padic p.val) (PadicComplex p.val) (x : Padic p.val) :=
    (map_ratCast (algebraMap (Padic p.val) (PadicComplex p.val)) x).symm
  change ‖(x : PadicComplex p.val)‖ = ‖(x : Padic p.val)‖
  rw [hcast, norm_algebraMap, norm_one, mul_one]

private lemma cp_norm_nat (p : Nat.Primes) (x : ℕ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  simpa using cp_norm_rat p x

private lemma cp_norm_int (p : Nat.Primes) (x : ℤ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  simpa using cp_norm_rat p x

private lemma cp_norm_p (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact (cp_norm_nat p p.val).trans Padic.norm_p

private lemma cp_norm_nat_lt {p : Nat.Primes} {x : ℕ} :
    (letI : Fact p.val.Prime := ⟨p.property⟩; ‖(x : Cp p)‖ < 1) ↔ p.val ∣ x := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [cp_norm_nat, lt_iff_le_and_ne]
  have h : ‖(x : Padic p.val)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p.val) x
  simp [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd, h]

private lemma cp_norm_nat_unit {p : Nat.Primes} {x : ℕ} :
    (letI : Fact p.val.Prime := ⟨p.property⟩; ‖(x : Cp p)‖ = 1) ↔ ¬ p.val ∣ x := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [cp_norm_nat, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

private lemma cp_norm_int_unit {p : Nat.Primes} {x : ℤ} :
    (letI : Fact p.val.Prime := ⟨p.property⟩; ‖(x : Cp p)‖ = 1) ↔ ¬ (p.val : ℤ) ∣ x := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [cp_norm_int, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]

private lemma cofinite_nat_unit {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, (letI : Fact p.val.Prime := ⟨p.property⟩; ‖(n : Cp p)‖ = 1) := by
  have h : ∀ᶠ p : ℕ in cofinite, p ∉ n.primeFactors := by
    simp only [eventually_cofinite, not_not]
    exact n.primeFactors.finite_toSet
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with p hp
  exact cp_norm_nat_unit.mpr fun hd => hp (Nat.mem_primeFactors.mpr ⟨p.prop, hd, hn⟩)

private lemma diffLog_nonneg (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    0 ≤ diffLog K p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [diffLog, cp_norm_int]
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (Padic.norm_int_le_one _)))
    (by positivity)

private lemma unram_diffLog_eq {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (h : Unram K p) : diffLog K p = 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [diffLog, cp_norm_int_unit.mpr h]
  simp

private lemma cofinite_unram (K : Type) [Field K] [NumberField K] :
    ∀ᶠ p : Nat.Primes in cofinite, Unram K p := by
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact cp_norm_nat_unit.mp hp

end PadicHelpers

section RatProduct

private def adel (x : ℚ) : ℝ :=
  Real.log |(x : ℝ)| + ∑ᶠ p : Nat.Primes, (letI : Fact p.val.Prime := ⟨p.property⟩; Real.log ‖(x : Cp p)‖)

private lemma cofinite_rat_log (x : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite,
      (letI : Fact p.val.Prime := ⟨p.property⟩; Real.log ‖(x : Cp p)‖ = 0) := by
  by_cases hx : x = 0
  · subst hx
    exact Eventually.of_forall fun p => by
      have : Fact p.val.Prime := ⟨p.property⟩
      simp
  have hnum : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  filter_upwards [cofinite_nat_unit x.den_ne_zero, cofinite_nat_unit hnum] with p hden hnum1
  have : Fact p.val.Prime := ⟨p.property⟩
  have hnumI : ‖(x.num : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hnum1
  have hmul : ‖(x.den : Cp p)‖ * ‖(x : Cp p)‖ = 1 := by
    rw [← norm_mul, ← Rat.cast_natCast, ← Rat.cast_mul, x.den_mul_eq_num, Rat.cast_intCast, hnumI]
  have hx1 : ‖(x : Cp p)‖ = 1 := by
    rw [hden, one_mul] at hmul
    exact hmul
  rw [hx1, Real.log_one]

private lemma adel_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adel (x * y) = adel x + adel y := by
  have h (p : Nat.Primes) :
      (letI : Fact p.val.Prime := ⟨p.property⟩; Real.log ‖((x * y : ℚ) : Cp p)‖) =
      (letI : Fact p.val.Prime := ⟨p.property⟩; Real.log ‖(x : Cp p)‖) +
      (letI : Fact p.val.Prime := ⟨p.property⟩; Real.log ‖(y : Cp p)‖) := by
    have : Fact p.val.Prime := ⟨p.property⟩
    rw [Rat.cast_mul, norm_mul, Real.log_mul] <;> simp [hx, hy]
  simp only [adel, h, finsum_add_distrib (cofinite_rat_log x) (cofinite_rat_log y)]
  rw [Rat.cast_mul, abs_mul, Real.log_mul] <;> simp [hx, hy]
  ring

private lemma adel_nat (n : ℕ) : adel n = 0 := by
  induction n using Nat.recOnMul with
  | zero =>
    simp [adel]
  | one =>
    simp [adel]
  | prime q hq =>
    simp only [adel, Rat.cast_natCast]
    rw [finsum_eq_single _ ⟨q, hq⟩]
    · have : Fact q.Prime := ⟨hq⟩
      rw [cp_norm_p (p := ⟨q, hq⟩)]
      simp
    · intro p hp
      have : Fact p.val.Prime := ⟨p.property⟩
      rw [cp_norm_nat_unit.mpr, Real.log_one]
      exact fun h => hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop hq).mp h))
  | mul a b ha hb =>
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp_all [adel_mul]

private lemma adel_int (n : ℤ) : adel n = 0 := by
  cases n with
  | ofNat k => simpa using adel_nat k
  | negSucc k =>
    have h (x : ℚ) : adel (-x) = adel x := by simp [adel]
    change adel (↑(-(k + 1 : ℕ) : ℤ)) = 0
    rw [Int.cast_neg, h, Int.cast_natCast, adel_nat]

private lemma rat_product_formula (x : ℚ) : adel x = 0 := by
  by_cases hx : x = 0
  · simp [adel, hx]
  have h := adel_mul (by exact_mod_cast x.den_ne_zero) hx (x := (x.den : ℚ))
  rw [x.den_mul_eq_num, adel_nat, adel_int, zero_add] at h
  exact h.symm

end RatProduct

section DivisorAndApi

private def cpInt (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ValuationSubring (Cp p) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ⟨⟨⟨⟨⟨{x | ‖x‖ ≤ 1},
    fun {x y} hx hy => by
      change ‖x‖ ≤ 1 at hx
      change ‖y‖ ≤ 1 at hy
      show ‖x * y‖ ≤ 1
      rw [norm_mul]
      nlinarith [norm_nonneg x, norm_nonneg y]⟩,
    by simp⟩,
    fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy),
    by simp⟩,
    fun {x} hx => by simpa using hx⟩,
    fun x => by
      show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀⟩

private lemma finEmb_norm_le_one {K : Type} [Field K] {p : Nat.Primes}
    (v : FinEmb K p) (x : 𝓞 K) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖v x‖ ≤ 1 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have h : IsIntegral (cpInt p) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim ..) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

private lemma rat_integer {x : ℚ}
    (hx : ∀ p : Nat.Primes, (letI : Fact p.val.Prime := ⟨p.property⟩; ‖(x : Cp p)‖ ≤ 1)) :
    ∃ z : ℤ, (z : ℚ) = x := by
  suffices x.den = 1 from ⟨_, by simpa [this] using (Rat.den_mul_eq_num x).symm⟩
  by_contra ne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ne
  let p : Nat.Primes := ⟨q, hq⟩
  have : Fact p.val.Prime := ⟨p.property⟩
  have hn : ¬ q ∣ x.num.natAbs := hq.coprime_iff_not_dvd.mp
    (x.reduced.symm.of_dvd_left hd)
  have eq := congrArg (fun z : ℚ => ‖(z : Cp p)‖) (Rat.den_mul_eq_num x)
  push_cast at eq
  have h1 : ‖(x.num : Cp p)‖ = 1 :=
    cp_norm_int_unit.mpr (by rw [← Int.dvd_natAbs]; exact_mod_cast hn)
  rw [norm_mul, h1] at eq
  have hlt : ‖(q : Cp p)‖ < 1 := cp_norm_nat_lt.mpr dvd_rfl
  have hlt_den : ‖(x.den : Cp p)‖ < 1 := cp_norm_nat_lt.mpr hd
  have hle_x : ‖(x : Cp p)‖ ≤ 1 := hx p
  have hprod : ‖(x.den : Cp p)‖ * ‖(x : Cp p)‖ < 1 := by
    nlinarith [norm_nonneg (x.den : Cp p), norm_nonneg (x : Cp p)]
  exact hprod.ne eq

private lemma integral_of_fin {K : Type} [Field K] [NumberField K] {x : K}
    (hx : ∀ (p : Nat.Primes) (v : FinEmb K p), (letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x‖ ≤ 1)) :
    IsIntegral ℤ x := by
  classical
  have hm := minpoly.monic (IsIntegral.of_finite ℚ x)
  suffices minpoly ℚ x ∈ lifts (algebraMap ℤ ℚ) by
    obtain ⟨P, hP⟩ := (mem_lifts _).mp this
    refine ⟨P, monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (hP.symm ▸ hm), ?_⟩
    show aeval x P = 0
    rw [← aeval_map_algebraMap ℚ, hP, minpoly.aeval]
  rw [lifts_iff_coeff_lifts]
  intro n
  apply rat_integer
  intro p
  have : Fact p.val.Prime := ⟨p.property⟩
  let R := cpInt p
  suffices h : (minpoly ℚ x).map (algebraMap ℚ (Cp p)) ∈ lifts (algebraMap R (Cp p)) by
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp h n
    rw [coeff_map, eq_ratCast] at hc
    rw [← hc]
    exact c.2
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map _)]
  apply Multiset.prod_induction _ _ (fun _ _ => mul_mem) (one_mem _)
  intro b hb
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hb
  have hmem : z ∈ (minpoly ℚ x).rootSet (Cp p) := by simpa [rootSet_def] using hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hmem
  obtain ⟨v, rfl⟩ := hmem
  exact ⟨X - C (⟨_, hx p v⟩ : R), by simp⟩

private lemma finite_finEmb (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    Finite (FinEmb K p) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact Finite.of_equiv (K →ₐ[ℚ] Cp p) (RingHom.equivRatAlgHom K (Cp p)).symm

private lemma cofinite_finPlace {K : Type} [Field K] [NumberField K] (P : FinPlace K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ p in cofinite, ∀ v, P ⟨p, v⟩ := by
  classical
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    apply (h.image Sigma.fst).subset
    intro p hp
    obtain ⟨v, hv⟩ := not_forall.mp hp
    exact ⟨⟨p, v⟩, hv, rfl⟩
  · intro h
    have hfin : (⋃ p ∈ h.toFinset, Set.range (fun v : FinEmb K p => (⟨p, v⟩ : FinPlace K))).Finite :=
      h.toFinset.finite_toSet.biUnion fun p _ => by
        have := finite_finEmb K p
        exact Set.finite_range _
    refine hfin.subset ?_
    rintro ⟨p, v⟩ hp
    refine Set.mem_iUnion₂.mpr ⟨p, h.mem_toFinset.mpr fun hall => hp (hall v), ⟨v, rfl⟩⟩

private lemma cofinite_place {K : Type} [Field K] [NumberField K] (P : Place K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ v in cofinite, P (.fin v) := by
  constructor
  · exact fun h => Function.Injective.tendsto_cofinite (f := Place.fin)
      (fun _ _ => Place.fin.inj) |>.eventually h
  rw [eventually_cofinite, eventually_cofinite]
  intro h
  apply ((Set.finite_range Place.arch).union (h.image Place.fin)).subset
  rintro (σ | v) hv
  · exact .inl ⟨σ, rfl⟩
  · exact .inr ⟨v, hv, rfl⟩

private lemma integral_multiple {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x) := by
  have h := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ x).isAlgebraic
  simpa [zsmul_eq_mul] using h.exists_integral_multiple

private lemma cofinite_abs_le_one {K : Type} [Field K] [NumberField K] (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abs x ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  have : Fact p.val.Prime := ⟨p.property⟩
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n * x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  change ‖v x‖ ≤ 1
  simpa [hu, norm_mul] using h

private lemma arch_fin_ne {K : Type} [Field K] (σ : Arch K) (w : FinPlace K) :
    (Place.arch σ).abs ≠ (Place.fin w).abs := by
  have : Fact w.1.val.Prime := ⟨w.1.property⟩
  intro h
  have heq : (w.1.val : ℝ) = (w.1.val : ℝ)⁻¹ := by
    have := congrArg (fun f : AbsoluteValue K ℝ => f (w.1.val : K)) h
    simpa [Place.abs, cp_norm_p] using this
  have hgt : (1 : ℝ) < w.1.val := by exact_mod_cast w.1.prop.one_lt
  exact ((inv_lt_one_of_one_lt₀ hgt).trans hgt).ne' heq

private def divAdd {K : Type} [Field K] (a b : Divisor K) : Divisor K where
  val := fun v => a.val v + b.val v
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := fun h => by rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    have : Fact v.1.val.Prime := ⟨v.1.property⟩
    obtain ⟨x, hx⟩ := a.realized v
    obtain ⟨y, hy⟩ := b.realized v
    exact ⟨x * y, by rw [map_mul, norm_mul, hx, hy, Real.exp_add]⟩

private def divSub {K : Type} [Field K] (a b : Divisor K) : Divisor K where
  val := fun v => a.val v - b.val v
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := fun h => by rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    have : Fact v.1.val.Prime := ⟨v.1.property⟩
    obtain ⟨x, hx⟩ := a.realized v
    obtain ⟨y, hy⟩ := b.realized v
    exact ⟨x * y⁻¹, by rw [map_mul, map_inv₀, norm_mul, norm_inv, hx, hy, Real.exp_sub, div_eq_mul_inv]⟩

private def divArch {K : Type} [Field K] [NumberField K] (r : ℝ) : Divisor K where
  val
    | .arch _ => r
    | .fin _ => 0
  cofinite := (cofinite_place _).mpr (Eventually.of_forall fun _ => rfl)
  consistent := by
    rintro (σ | v) (τ | w) h
    · rfl
    · exact (arch_fin_ne σ w h).elim
    · exact (arch_fin_ne τ v h.symm).elim
    · rfl
  realized := fun v => by
    have : Fact v.1.val.Prime := ⟨v.1.property⟩
    exact ⟨1, by simp⟩

private def divBill {K : Type} [Field K] [NumberField K] (x : K) : Divisor K where
  val := fun v => Real.posLog (v.abs x)
  cofinite := by
    filter_upwards [cofinite_abs_le_one x] with v hv
    exact max_eq_left (Real.log_nonpos (v.abs.nonneg x) hv)
  consistent := fun h => by rw [h]
  realized := by
    intro v
    have : Fact v.1.val.Prime := ⟨v.1.property⟩
    by_cases hle : ‖v.2 x‖ ≤ 1
    · refine ⟨1, ?_⟩
      have hz : Real.posLog ((Place.fin v).abs x) = 0 :=
        max_eq_left (Real.log_nonpos ((Place.fin v).abs.nonneg x) hle)
      rw [hz, Real.exp_zero, map_one, norm_one]
    · push Not at hle
      refine ⟨x, ?_⟩
      have hpos : 0 < ‖v.2 x‖ := by linarith
      have hpl : Real.posLog ((Place.fin v).abs x) = Real.log ‖v.2 x‖ := by
        change max 0 (Real.log ‖v.2 x‖) = Real.log ‖v.2 x‖
        exact max_eq_right (Real.log_nonneg hle.le)
      rw [hpl, Real.exp_log hpos]

private lemma deg_divSub {K : Type} [Field K] [NumberField K] (a b : Divisor K) :
    (divSub a b).deg = a.deg - b.deg := by
  rw [Divisor.deg, Divisor.deg, Divisor.deg, psum, psum, psum, ← sub_div]
  congr 1
  exact finsum_sub_distrib a.cofinite b.cofinite

private lemma deg_divArch {K : Type} [Field K] [NumberField K] (r : ℝ) :
    (divArch (K := K) r).deg = r := by
  let a : Arch K ↪ Place K := ⟨Place.arch, fun _ _ h => Place.arch.inj h⟩
  rw [Divisor.deg, psum]
  have hsupp : Function.support (divArch (K := K) r).val ⊆ (Finset.univ.map a : Set (Place K)) := by
    rintro (σ | v) hv
    · rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
      exact ⟨σ, rfl⟩
    · exact (hv rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_map]
  have hsum : (∑ σ : Arch K, (divArch (K := K) r).val (a σ)) = (Module.finrank ℚ K : ℝ) * r := by
    change (∑ _σ : Arch K, r) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Embeddings.card]
  rw [hsum, mul_div_cancel_left₀ r (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

private lemma cost_divArch {K : Type} [Field K] [NumberField K] {r : ℝ} {x : K} :
    (divArch r).Cost x ↔ IsIntegral ℤ x ∧ ∀ σ : Arch K, ‖σ x‖ ≤ Real.exp r := by
  constructor
  · intro h
    refine ⟨integral_of_fin fun p v => ?_, fun σ => h (.arch σ)⟩
    have : Fact p.val.Prime := ⟨p.property⟩
    simpa [divArch, Place.abs] using h (.fin ⟨p, v⟩)
  · rintro ⟨hx, h⟩ (σ | v)
    · exact h σ
    · have : Fact v.1.val.Prime := ⟨v.1.property⟩
      have hle : ‖v.2 x‖ ≤ 1 := finEmb_norm_le_one v.2 ⟨x, hx⟩
      simpa [divArch, Place.abs] using hle

private lemma cost_divBill {K : Type} [Field K] [NumberField K] (x : K) :
    (divBill x).Cost x := by
  intro v
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact (Real.exp_pos _).le
  have hpos : 0 < v.abs x := v.abs.pos hx
  have hle : Real.log (v.abs x) ≤ (divBill x).val v := le_max_right 0 (Real.log (v.abs x))
  calc v.abs x = Real.exp (Real.log (v.abs x)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp ((divBill x).val v) := Real.exp_le_exp.mpr hle

private lemma exists_num_den {K : Type} [Field K] [NumberField K] [PlaceAPI] (x : K) :
    ∃ a b : 𝓞 K, b ≠ 0 ∧ (a : K) = (b : K) * x ∧
      (∀ σ : Arch K, ‖σ (a : K)‖ ≤ Real.exp (ht x + adelicCost K)) ∧
      (∀ σ : Arch K, ‖σ (b : K)‖ ≤ Real.exp (ht x + adelicCost K)) := by
  let r := ht x + adelicCost K
  let d := divSub (divArch (K := K) r) (divBill x)
  have hdeg : adelicCost K ≤ d.deg := by
    rw [deg_divSub, deg_divArch]
    change adelicCost K ≤ ht x + adelicCost K - ht x
    linarith
  obtain ⟨b, hb, hdb⟩ := PlaceAPI.approx d hdeg (fun _ => 0) (by simp) (by simp)
  have hcost_d : d.Cost b := fun v => by simpa [sub_zero] using hdb v
  have hcost_bx : (divArch r).Cost (b * x) := by
    intro v
    have h1 := hcost_d v
    have h2 := cost_divBill x v
    have hval : (divArch r).val v = d.val v + (divBill x).val v := by
      simp [d, divSub]
    rw [map_mul, hval, Real.exp_add]
    exact mul_le_mul h1 h2 (v.abs.nonneg x) (Real.exp_pos _).le
  have hcost_b : (divArch r).Cost b := by
    intro v
    have hle : d.val v ≤ (divArch r).val v := by
      have hnn : 0 ≤ (divBill x).val v := Real.posLog_nonneg
      simp only [d, divSub]
      linarith
    exact (hcost_d v).trans (Real.exp_le_exp.mpr hle)
  obtain ⟨hbx_int, hbx_arch⟩ := cost_divArch.mp hcost_bx
  obtain ⟨hb_int, hb_arch⟩ := cost_divArch.mp hcost_b
  refine ⟨⟨b * x, hbx_int⟩, ⟨b, hb_int⟩, ?_, rfl, hbx_arch, hb_arch⟩
  exact fun hn => hb (congrArg Subtype.val hn)

end DivisorAndApi

end RcCoreP331PlaceDivisorApiProof

theorem Conjectures.Bsd.RcCoreP331PlaceDivisorApi : (Conjectures.Bsd.RcCoreP331V1.PlaceCore.PlaceDivisorAndApiProp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ p
    exact ⟨RcCoreP331PlaceDivisorApiProof.diffLog_nonneg K p,
      RcCoreP331PlaceDivisorApiProof.unram_diffLog_eq⟩
  · intro K _ _
    exact RcCoreP331PlaceDivisorApiProof.cofinite_unram K
  · intro q
    exact RcCoreP331PlaceDivisorApiProof.rat_product_formula q
  · intro K _ _ a b
    exact ⟨RcCoreP331PlaceDivisorApiProof.divAdd a b, fun _ => rfl⟩
  · intro K _ _ _ x
    exact RcCoreP331PlaceDivisorApiProof.exists_num_den x
