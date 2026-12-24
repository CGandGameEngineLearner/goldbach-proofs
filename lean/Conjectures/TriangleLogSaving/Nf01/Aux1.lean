import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.BrunTitchmarshFull

noncomputable section

namespace Nf01Proof

open Finset Filter MeasureTheory Set
open scoped Classical

abbrev lixiangPiAP := LixiangAnalyticNumberTheory.PrimeDistribution.piAP
abbrev lixiangLogIntegral := LixiangAnalyticNumberTheory.PrimeDistribution.logIntegral
abbrev btPiAP := AnalyticNumberTheory.PrimeDistribution.piAP

/-! ### Section 1: Elementary integral, `piAP`, and arithmetic-progression helpers -/

lemma intervalIntegrable_one_div_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => 1 / Real.log y) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  refine continuousOn_const.div ?_ fun y hy => (Real.log_pos (lt_of_lt_of_le ha hy.1)).ne'
  exact Real.continuousOn_log.mono fun y hy => (lt_trans zero_lt_one (lt_of_lt_of_le ha hy.1)).ne'

lemma integral_one_div_log_ge {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b - a) / Real.log b ≤ ∫ y in a..b, 1 / Real.log y := by
  have hconst : ∫ _y in a..b, (1 / Real.log b) = (b - a) / Real.log b := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hconst]
  refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (intervalIntegrable_one_div_log ha hab) fun y hy => ?_
  have hy1 : 1 < y := lt_of_lt_of_le ha hy.1
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  exact one_div_le_one_div_of_le hlogy (Real.log_le_log (zero_lt_one.trans hy1) hy.2)

lemma integral_one_div_log_le {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ y in a..b, 1 / Real.log y ≤ (b - a) / Real.log a := by
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hconst : ∫ _y in a..b, (1 / Real.log a) = (b - a) / Real.log a := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hconst]
  refine intervalIntegral.integral_mono_on hab (intervalIntegrable_one_div_log ha hab)
    intervalIntegrable_const fun y hy => ?_
  exact one_div_le_one_div_of_le hloga (Real.log_le_log (zero_lt_one.trans ha) hy.1)

lemma integral_one_div_log_nonneg {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    0 ≤ ∫ y in a..b, 1 / Real.log y :=
  le_trans (div_nonneg (sub_nonneg.mpr hab) (Real.log_pos (lt_of_lt_of_le ha hab)).le)
    (integral_one_div_log_ge ha hab)

lemma logIntegral_sub_eq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    lixiangLogIntegral b - lixiangLogIntegral a = ∫ y in a..b, 1 / Real.log y := by
  have h1 : IntervalIntegrable (fun y : ℝ => (Real.log y)⁻¹) volume 2 a := by
    simpa only [one_div] using intervalIntegrable_one_div_log one_lt_two ha
  have h2 : IntervalIntegrable (fun y : ℝ => (Real.log y)⁻¹) volume a b := by
    simpa only [one_div] using intervalIntegrable_one_div_log (lt_of_lt_of_le one_lt_two ha) hab
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have heq : (∫ y in a..b, (Real.log y)⁻¹) = ∫ y in a..b, 1 / Real.log y := by
    simp only [one_div]
  change (∫ t in (2 : ℝ)..b, (Real.log t)⁻¹) - (∫ t in (2 : ℝ)..a, (Real.log t)⁻¹) = _
  linarith

lemma card_primes_Ioc_modEq_eq_sub_Icc (u v q a : ℕ) (huv : u ≤ v) :
    (((Finset.Ioc u v).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) =
      (((Finset.Icc 1 v).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) -
      (((Finset.Icc 1 u).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) := by
  have hsub : (Finset.Icc 1 u).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) ⊆
      (Finset.Icc 1 v).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans huv⟩, hp.2⟩
  have hsdiff :
      ((Finset.Icc 1 v).filter (fun p => p.Prime ∧ p ≡ a [MOD q])) \
      ((Finset.Icc 1 u).filter (fun p => p.Prime ∧ p ≡ a [MOD q])) =
      (Finset.Ioc u v).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hpv⟩, hp⟩, hnot⟩
      refine ⟨⟨?_, hpv⟩, hp⟩
      by_contra hle
      push_neg at hle
      exact hnot ⟨⟨hp.1.one_lt.le, hle⟩, hp⟩
    · rintro ⟨⟨hup, hpv⟩, hp⟩
      exact ⟨⟨⟨hp.1.one_lt.le, hpv⟩, hp⟩, fun h => by omega⟩
  rw [← hsdiff, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]

lemma card_primes_Ioc_modEq_eq_lixiang {x y : ℝ} (hxy : x ≤ y) (q a : ℕ) :
    (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) =
      lixiangPiAP y q a - lixiangPiAP x q a := by
  simpa only [lixiangPiAP, LixiangAnalyticNumberTheory.PrimeDistribution.piAP,
    LixiangAnalyticNumberTheory.PrimeDistribution.primeCountingAP] using
    card_primes_Ioc_modEq_eq_sub_Icc ⌊x⌋₊ ⌊y⌋₊ q a (Nat.floor_mono hxy)

lemma card_primes_Ioc_modEq_eq_bt {x y : ℝ} (hxy : x ≤ y) (q a : ℕ) :
    (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) =
      btPiAP y q a - btPiAP x q a := by
  simpa only [btPiAP, AnalyticNumberTheory.PrimeDistribution.piAP,
    AnalyticNumberTheory.PrimeDistribution.primeCountingAP] using
    card_primes_Ioc_modEq_eq_sub_Icc ⌊x⌋₊ ⌊y⌋₊ q a (Nat.floor_mono hxy)

lemma card_Ico_mod_ge {u v m r : ℕ} (hm : 0 < m) (hr : r < m) :
    (v - u) / m ≤ ((Finset.Ico u v).filter (fun q => q % m = r)).card := by
  let δ : ℕ := (r + m - u % m) % m
  have hδ : δ < m := Nat.mod_lt _ hm
  let f : ℕ → ℕ := fun i => u + i * m + δ
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    have : i * m = j * m := by omega
    exact Nat.eq_of_mul_eq_mul_right hm this
  have hsub : (Finset.range ((v - u) / m)).image f ⊆
      (Finset.Ico u v).filter (fun q => q % m = r) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hmul : (i + 1) * m ≤ v - u := by
      calc (i + 1) * m ≤ ((v - u) / m) * m := Nat.mul_le_mul_right m hi
        _ ≤ v - u := Nat.div_mul_le_self (v - u) m
    have hlt : u + i * m + δ < v := by
      have : i * m + δ < (i + 1) * m := by nlinarith
      omega
    refine ⟨⟨by dsimp [f]; omega, hlt⟩, ?_⟩
    dsimp [f, δ]
    have hmod : (u + i * m + (r + m - u % m) % m) % m =
        (u % m + (r + m - u % m)) % m := by
      simp only [Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
    rw [hmod]
    have hum : u % m < m := Nat.mod_lt u hm
    have heq : u % m + (r + m - u % m) = r + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  calc (v - u) / m = (Finset.range ((v - u) / m)).card := (Finset.card_range _).symm
    _ = ((Finset.range ((v - u) / m)).image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.Ico u v).filter (fun q => q % m = r)).card := Finset.card_le_card hsub

lemma le_mul_min_of_le_mul {u c K : ℕ} (hK : 1 ≤ K) (h : u ≤ K * c) :
    u ≤ K * min u c := by
  by_cases huc : u ≤ c
  · rw [min_eq_left huc]
    exact Nat.le_mul_of_pos_left u (by omega)
  · rw [min_eq_right (le_of_not_ge huc)]
    exact h

lemma two_pow_odd_mod_three (n : ℕ) : (2 ^ (2 * n + 1)) % 3 = 2 := by
  rw [pow_succ, pow_mul]
  norm_num [Nat.mul_mod, Nat.pow_mod]

lemma coprime_mod_left_iff {a m : ℕ} : (a % m).Coprime m ↔ a.Coprime m := by
  rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]

lemma zmod_natCast_mod (a n : ℕ) : ((a % n : ℕ) : ZMod n) = (a : ZMod n) :=
  (ZMod.natCast_eq_natCast_iff (a % n) a n).mpr (Nat.mod_modEq a n)

lemma sum_Ico_sub_self (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    ring

lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have hdisj := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

/-! ### Section 2: Modulus `M = Nat.lcmUpto D`, totient, fibers, and good residues -/

lemma lcmUpto_le_rpow_six {L : ℝ} (hL : 1 ≤ L) :
    ((Nat.lcmUpto ⌊Real.log L⌋₊ : ℕ) : ℝ) ≤ L ^ (6 : ℕ) := by
  set D := ⌊Real.log L⌋₊
  have hMpos : (0 : ℝ) < (Nat.lcmUpto D : ℕ) := by exact_mod_cast Nat.lcmUpto_pos D
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlog4 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4)]
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hDle : (D : ℝ) ≤ Real.log L := Nat.floor_le (Real.log_nonneg hL)
  have hlogM : Real.log (Nat.lcmUpto D : ℝ) ≤ 6 * Real.log L := by
    rw [← Chebyshev.psi_eq_log_lcmUpto D]
    calc Chebyshev.psi (D : ℝ) ≤ (Real.log 4 + 4) * (D : ℝ) :=
          Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg D)
      _ ≤ 6 * (D : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
      _ ≤ 6 * Real.log L := by nlinarith
  calc ((Nat.lcmUpto D : ℕ) : ℝ)
      = Real.exp (Real.log (Nat.lcmUpto D : ℝ)) := (Real.exp_log hMpos).symm
    _ ≤ Real.exp (6 * Real.log L) := Real.exp_le_exp.mpr hlogM
    _ = Real.exp (Real.log (L ^ (6 : ℕ))) := by rw [Real.log_pow]; norm_num
    _ = L ^ (6 : ℕ) := Real.exp_log (pow_pos hLpos 6)

lemma prod_div_sub_one_Icc (D : ℕ) (hD : 1 ≤ D) :
    ∏ j ∈ Finset.Icc 2 D, ((j : ℝ) / ((j : ℝ) - 1)) = (D : ℝ) := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
    rw [hIcc, Finset.prod_insert hnot, ih]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast
    field_simp [hn0]
    ring

lemma lcmUpto_le_mul_totient (D : ℕ) (hD : 1 ≤ D) :
    ((Nat.lcmUpto D : ℕ) : ℝ) ≤ (D : ℝ) * ((Nat.lcmUpto D).totient : ℝ) := by
  set M := Nat.lcmUpto D
  have hMpos : 0 < M := Nat.lcmUpto_pos D
  have hphi : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  have heq : (M.totient : ℝ) * ∏ p ∈ M.primeFactors, (p : ℝ) =
      (M : ℝ) * ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) := by
    have hnat := Nat.totient_mul_prod_primeFactors M
    have hcast : ((M.totient * ∏ p ∈ M.primeFactors, p : ℕ) : ℝ) =
        ((M * ∏ p ∈ M.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    refine hcast.trans ?_
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub hp2, Nat.cast_one]
  have hprod_sub_pos : 0 < ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hsub : M.primeFactors ⊆ Finset.Icc 2 D := by
    rw [Nat.primeFactors_lcmUpto]
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩
  have hratio : ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (D : ℝ) := by
    rw [← prod_div_sub_one_Icc D hD]
    have hcompl : Finset.Icc 2 D = M.primeFactors ∪ (Finset.Icc 2 D \ M.primeFactors) :=
      (Finset.union_sdiff_of_subset hsub).symm
    rw [hcompl, Finset.prod_union disjoint_sdiff_self_right]
    have hge1 : 1 ≤ ∏ j ∈ Finset.Icc 2 D \ M.primeFactors, ((j : ℝ) / ((j : ℝ) - 1)) := by
      have haux : ∀ s : Finset ℕ, (∀ j ∈ s, (1 : ℝ) ≤ (j : ℝ) / ((j : ℝ) - 1)) →
          1 ≤ ∏ j ∈ s, ((j : ℝ) / ((j : ℝ) - 1)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro h
          rw [Finset.prod_insert ha]
          have h1 := h a (Finset.mem_insert_self a s)
          have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
          nlinarith
      refine haux _ fun j hj => ?_
      have hj2 : (2 : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1
      rw [one_le_div (by linarith)]
      linarith
    have hnn : 0 ≤ ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by linarith) (by linarith)
    nlinarith
  have hdiv : (M : ℝ) / (M.totient : ℝ) = ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hphi.ne' hprod_sub_pos.ne']
    linarith
  rw [← div_le_iff₀ hphi, hdiv]
  exact hratio

lemma dvd_lcmUpto_of_mem_Icc {D d : ℕ} (hd : d ∈ Finset.Icc 1 D) :
    d ∣ Nat.lcmUpto D := by
  exact Finset.dvd_lcm hd

lemma card_coprime_fiber {M d a : ℕ} (hM : 0 < M) (hd : d ∣ M) (ha : a < d)
    (hcop : a.Coprime d) :
    ((Finset.range M).filter (fun a' => a'.Coprime M ∧ a' % d = a)).card * d.totient = M.totient := by
  have hd0 : 0 < d := by omega
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI : NeZero d := ⟨hd0.ne'⟩
  let f : (ZMod M)ˣ →* (ZMod d)ˣ := ZMod.unitsMap hd
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective hd
  have hu_a : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr hcop
  let y₀ : (ZMod d)ˣ := hu_a.unit
  have hfib_eq : ∀ y : (ZMod d)ˣ,
      (Finset.univ.filter (fun u : (ZMod M)ˣ => f u = y)).card =
      (Finset.univ.filter (fun u : (ZMod M)ˣ => f u = y₀)).card := by
    intro y
    obtain ⟨g, hg⟩ := hsurj (y * y₀⁻¹)
    refine Finset.card_bij (fun u _ => g⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [map_mul, map_inv, hg, hu]
      group
    · intro u₁ _ u₂ _ h
      exact mul_left_cancel h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨g * v, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_mul, hg, hv]
      group
  have htot : (Finset.univ.filter (fun u : (ZMod M)ˣ => f u = y₀)).card * d.totient = M.totient := by
    have hsum : (Finset.univ : Finset (ZMod M)ˣ).card =
        ∑ y : (ZMod d)ˣ, (Finset.univ.filter (fun u : (ZMod M)ˣ => f u = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u; simp
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hsum2 : ∑ y : (ZMod d)ˣ, (Finset.univ.filter (fun u : (ZMod M)ˣ => f u = y)).card =
        (Finset.univ.filter (fun u : (ZMod M)ˣ => f u = y₀)).card * Fintype.card (ZMod d)ˣ := by
      rw [Finset.sum_congr rfl fun y _ => hfib_eq y, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_comm]
    rw [Finset.card_univ, ZMod.card_units_eq_totient, hsum2, ZMod.card_units_eq_totient] at hsum
    exact hsum.symm
  rw [← htot]
  congr 1
  symm
  refine Finset.card_bij (fun u _ => (u : ZMod M).val) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt _, ?_, ?_⟩
    · have hisu : IsUnit (((u : ZMod M).val : ℕ) : ZMod M) := by
        rw [ZMod.natCast_zmod_val]
        exact u.isUnit
      exact (ZMod.isUnit_iff_coprime _ M).mp hisu
    · have hval : ((f u : ZMod d)).val = a := by
        rw [hu]
        change ((hu_a.unit : ZMod d)).val = a
        rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt ha]
      rw [← hval]
      have hcast : (f u : ZMod d) = (((u : ZMod M).val : ℕ) : ZMod d) := by
        change ZMod.castHom hd (ZMod d) (u : ZMod M) = _
        conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod M), map_natCast]
      rw [hcast, ZMod.val_natCast]
  · intro u₁ _ u₂ _ h
    apply Units.ext
    exact ZMod.val_injective M h
  · intro a' ha'
    rw [Finset.mem_filter, Finset.mem_range] at ha'
    have hisu : IsUnit (a' : ZMod M) := (ZMod.isUnit_iff_coprime a' M).mpr ha'.2.1
    refine ⟨hisu.unit, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Units.ext
      change ZMod.castHom hd (ZMod d) (hisu.unit : ZMod M) = (hu_a.unit : ZMod d)
      rw [IsUnit.unit_spec, IsUnit.unit_spec, map_natCast]
      rw [← zmod_natCast_mod a' d, ha'.2.2]
    · rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt ha'.1]

def goodSet (M c : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun a => a.Coprime M ∧ IsUnit ((c : ZMod M) - (a : ZMod M))

lemma goodSet_card_eq_zmod (M c : ℕ) [NeZero M] :
    (goodSet M c).card =
      (Finset.univ.filter (fun z : ZMod M => IsUnit z ∧ IsUnit ((c : ZMod M) - z))).card := by
  symm
  refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [goodSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt z, ?_, ?_⟩
    · exact (ZMod.isUnit_iff_coprime z.val M).mp (by simpa [ZMod.natCast_zmod_val] using hz.1)
    · simpa [ZMod.natCast_zmod_val] using hz.2
  · intro z₁ _ z₂ _ h
    exact ZMod.val_injective M h
  · intro a ha
    simp only [goodSet, Finset.mem_filter, Finset.mem_range] at ha
    refine ⟨(a : ZMod M), ?_, ZMod.val_natCast_of_lt ha.1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(ZMod.isUnit_iff_coprime a M).mpr ha.2.1, ha.2.2⟩

lemma card_goodSet_mul {m₁ m₂ c : ℕ} (h1 : 0 < m₁) (h2 : 0 < m₂) (hcop : m₁.Coprime m₂) :
    (goodSet (m₁ * m₂) c).card = (goodSet m₁ c).card * (goodSet m₂ c).card := by
  have : NeZero m₁ := ⟨h1.ne'⟩
  have : NeZero m₂ := ⟨h2.ne'⟩
  have : NeZero (m₁ * m₂) := ⟨(Nat.mul_pos h1 h2).ne'⟩
  rw [goodSet_card_eq_zmod (m₁ * m₂) c,
    goodSet_card_eq_zmod m₁ c, goodSet_card_eq_zmod m₂ c, ← Finset.card_product]
  let e : ZMod (m₁ * m₂) ≃+* ZMod m₁ × ZMod m₂ := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have hzu : IsUnit (e z) := e.toRingHom.isUnit_map hz.1
    have hcu : IsUnit (e ((c : ZMod (m₁ * m₂)) - z)) := e.toRingHom.isUnit_map hz.2
    rw [map_sub, map_natCast] at hcu
    rw [Prod.isUnit_iff] at hzu hcu
    exact ⟨⟨Finset.mem_univ _, hzu.1, hcu.1⟩, ⟨Finset.mem_univ _, hzu.2, hcu.2⟩⟩
  · intro z₁ _ z₂ _ h
    exact e.injective h
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1u : IsUnit p := Prod.isUnit_iff.mpr ⟨hp.1.2.1, hp.2.2.1⟩
    have h2u : IsUnit (((c : ZMod m₁) - p.1, (c : ZMod m₂) - p.2)) :=
      Prod.isUnit_iff.mpr ⟨hp.1.2.2, hp.2.2.2⟩
    refine ⟨e.symm.toRingHom.isUnit_map h1u, ?_⟩
    have hsub : e.symm (((c : ZMod m₁) - p.1, (c : ZMod m₂) - p.2)) =
        (c : ZMod (m₁ * m₂)) - e.symm p := by
      apply e.injective
      rw [e.apply_symm_apply, map_sub, map_natCast, e.apply_symm_apply]
      rfl
    rw [← hsub]
    exact e.symm.toRingHom.isUnit_map h2u

lemma card_goodSet_prime_pow {p e c : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (if p ∣ c then p ^ (e - 1) * (p - 1) else p ^ (e - 1) * (p - 2)) ≤
      (goodSet (p ^ e) c).card := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpe_eq : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  have hmem_iff : ∀ a < p ^ e, a ∈ goodSet (p ^ e) c ↔ ¬ p ∣ a ∧ ¬ p ∣ (c + p ^ e - a) := by
    intro a ha
    rw [goodSet, Finset.mem_filter, Finset.mem_range]
    have hcop1 : a.Coprime (p ^ e) ↔ ¬ p ∣ a := by
      rw [Nat.coprime_pow_right_iff (by omega : 0 < e), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    have hcast_eq : ((c : ZMod (p ^ e)) - (a : ZMod (p ^ e))) = (((c + p ^ e - a : ℕ)) : ZMod (p ^ e)) := by
      have hle : a ≤ c + p ^ e := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
    have hcop2 : IsUnit ((c : ZMod (p ^ e)) - (a : ZMod (p ^ e))) ↔ ¬ p ∣ (c + p ^ e - a) := by
      rw [hcast_eq, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < e),
        Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨hcop1.mp h1, hcop2.mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨ha, hcop1.mpr h1, hcop2.mpr h2⟩⟩
  let R : Finset ℕ := (Finset.range p).filter (fun r => r ≠ 0 ∧ r ≠ c % p)
  have hR_card : (if p ∣ c then p - 1 else p - 2) ≤ R.card := by
    split_ifs with hdc
    · have hcm : c % p = 0 := Nat.mod_eq_zero_of_dvd hdc
      have hReq : R = (Finset.range p).erase 0 := by
        ext r
        simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_range, hcm]
        tauto
      rw [hReq, Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range]
    · have hcm_ne : c % p ≠ 0 := fun h => hdc (Nat.dvd_of_mod_eq_zero h)
      have hcm_lt : c % p < p := Nat.mod_lt c hp.pos
      have hReq : R = ((Finset.range p).erase 0).erase (c % p) := by
        ext r
        simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        tauto
      rw [hReq, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos),
        Finset.card_range]
      · omega
      · exact Finset.mem_erase.mpr ⟨hcm_ne, Finset.mem_range.mpr hcm_lt⟩
  let f : ℕ × ℕ → ℕ := fun qr => qr.1 * p + qr.2
  have hinj : Set.InjOn f ((Finset.range (p ^ (e - 1)) ×ˢ R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨q₁, r₁⟩ h1 ⟨q₂, r₂⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range, R] at h1 h2
    dsimp [f] at heq
    have hr : r₁ = r₂ := by
      have := congrArg (· % p) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt h1.2.1, Nat.mod_eq_of_lt h2.2.1] at this
      exact this
    subst hr
    have hq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_right hp.pos (by omega)
    exact Prod.ext hq rfl
  have hsub : ((Finset.range (p ^ (e - 1)) ×ˢ R).image f) ⊆ goodSet (p ^ e) c := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨⟨q, r⟩, hqr, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, R] at hqr
    have hlt : q * p + r < p ^ e := by
      rw [hpe_eq]
      have : (q + 1) * p ≤ p ^ (e - 1) * p := Nat.mul_le_mul_right p hqr.1
      nlinarith [hqr.2.1]
    rw [hmem_iff (q * p + r) hlt]
    refine ⟨?_, ?_⟩
    · intro hdvd
      have hmod := Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hqr.2.1] at hmod
      exact hqr.2.2.1 hmod
    · intro hdvd
      have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
      have hmod : (c + p ^ e - (q * p + r) + (q * p + r)) % p = (q * p + r) % p := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
      have hsum : c + p ^ e - (q * p + r) + (q * p + r) = c + p ^ e := by omega
      rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hp_dvd_pe, add_zero, Nat.mod_mod,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hqr.2.1] at hmod
      exact hqr.2.2.2 hmod.symm
  have hcard_le : p ^ (e - 1) * R.card ≤ (goodSet (p ^ e) c).card := by
    calc p ^ (e - 1) * R.card
        = (Finset.range (p ^ (e - 1)) ×ˢ R).card := by rw [Finset.card_product, Finset.card_range]
      _ = ((Finset.range (p ^ (e - 1)) ×ˢ R).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (goodSet (p ^ e) c).card := Finset.card_le_card hsub
  refine le_trans ?_ hcard_le
  split_ifs with hdc
  · exact Nat.mul_le_mul_left _ (by simpa [hdc] using hR_card)
  · exact Nat.mul_le_mul_left _ (by simpa [hdc] using hR_card)

lemma prod_sub_two_div_sub_one_Icc (D : ℕ) (hD : 5 ≤ D) :
    ∏ j ∈ Finset.Icc 5 D, (((j : ℝ) - 2) / ((j : ℝ) - 1)) = 3 / ((D : ℝ) - 1) := by
  induction D, hD using Nat.le_induction with
  | base =>
    norm_num [Finset.Icc_self]
  | succ n hn ih =>
    have hIcc : Finset.Icc 5 (n + 1) = insert (n + 1) (Finset.Icc 5 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 5 n := by simp
    rw [hIcc, Finset.prod_insert hnot, ih]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast
    field_simp [hn1, hn0]
    ring

lemma card_goodSet_eq_prod_primeFactors (M c : ℕ) (hM : 0 < M) :
    (goodSet M c).card = ∏ p ∈ M.primeFactors, (goodSet (p ^ (M.factorization p)) c).card := by
  have hMne : M ≠ 0 := hM.ne'
  have hprod : M = ∏ p ∈ M.primeFactors, p ^ (M.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hMne).symm
  suffices ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (goodSet (∏ p ∈ S, p ^ (M.factorization p)) c).card =
      ∏ p ∈ S, (goodSet (p ^ (M.factorization p)) c).card by
    conv_lhs => rw [hprod]
    exact this M.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty]
    have hfilt : goodSet 1 c = {0} := by
      ext a
      simp only [goodSet, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; exact ⟨by omega, Nat.coprime_one_right 0, isUnit_of_subsingleton _⟩
    rw [hfilt, Finset.card_singleton]
  | insert p s hp ih =>
    intro hprimes
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hp_prime : p.Prime := hprimes p (Finset.mem_insert_self p s)
    have hs_primes : ∀ q ∈ s, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    have h1 : 0 < p ^ (M.factorization p) := pow_pos hp_prime.pos _
    have h2 : 0 < ∏ q ∈ s, q ^ (M.factorization q) :=
      Finset.prod_pos fun q hq => pow_pos (hs_primes q hq).pos _
    have hcop : (p ^ (M.factorization p)).Coprime (∏ q ∈ s, q ^ (M.factorization q)) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes hp_prime (hs_primes q hq)).mpr (fun h => hp (h ▸ hq))
    rw [card_goodSet_mul h1 h2 hcop, ih hs_primes]

lemma card_goodSet_lcmUpto_ge {D c : ℕ} (hD : 5 ≤ D) (h2 : 2 ∣ c) :
    (3 / (2 * (D : ℝ))) * ((Nat.lcmUpto D).totient : ℝ) ≤
      ((goodSet (Nat.lcmUpto D) c).card : ℝ) := by
  set M := Nat.lcmUpto D
  have hMpos : 0 < M := Nat.lcmUpto_pos D
  have hMne : M ≠ 0 := hMpos.ne'
  have hpf : M.primeFactors = Nat.primesLE D := Nat.primeFactors_lcmUpto D
  have h2mem : 2 ∈ M.primeFactors := by
    rw [hpf]
    exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have h3mem : 3 ∈ M.primeFactors := by
    rw [hpf]
    exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_three⟩
  have hphi_prod : (M.totient : ℝ) =
      ∏ p ∈ M.primeFactors, ((p ^ (M.factorization p)).totient : ℝ) := by
    have hnat : M.totient = ∏ p ∈ M.primeFactors, (p ^ (M.factorization p)).totient := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hMne]
      have hcop : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          (∏ p ∈ S, p ^ (M.factorization p)).totient =
          ∏ p ∈ S, (p ^ (M.factorization p)).totient := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert p s hp ih =>
          intro hpr
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          have hpp := hpr p (Finset.mem_insert_self p s)
          have hsp : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
          have hc : (p ^ (M.factorization p)).Coprime (∏ q ∈ s, q ^ (M.factorization q)) :=
            Nat.Coprime.prod_right fun q hq =>
              Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp (hsp q hq)).mpr (fun h => hp (h ▸ hq)))
          rw [Nat.totient_mul hc, ih hsp]
      exact hcop M.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    exact_mod_cast hnat
  have hgood_prod : ((goodSet M c).card : ℝ) =
      ∏ p ∈ M.primeFactors, ((goodSet (p ^ (M.factorization p)) c).card : ℝ) := by
    rw [card_goodSet_eq_prod_primeFactors M c hMpos, Nat.cast_prod]
  let f : ℕ → ℝ := fun p =>
    if p = 2 then 1 else if p = 3 then (1 / 2 : ℝ) else ((p : ℝ) - 2) / ((p : ℝ) - 1)
  have hterm : ∀ p ∈ M.primeFactors,
      f p * ((p ^ (M.factorization p)).totient : ℝ) ≤
      ((goodSet (p ^ (M.factorization p)) c).card : ℝ) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have he : 1 ≤ M.factorization p := by
      have hpos : 0 < M.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization M ▸ hp))
      omega
    have htot : ((p ^ (M.factorization p)).totient : ℝ) =
        ((p ^ (M.factorization p - 1) : ℕ) : ℝ) * ((p : ℝ) - 1) := by
      rw [Nat.totient_prime_pow hpp he]
      push_cast
      rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
    have hlb := card_goodSet_prime_pow (c := c) hpp he
    have hlbR : ((if p ∣ c then p ^ (M.factorization p - 1) * (p - 1)
        else p ^ (M.factorization p - 1) * (p - 2) : ℕ) : ℝ) ≤
        ((goodSet (p ^ (M.factorization p)) c).card : ℝ) := by exact_mod_cast hlb
    refine le_trans ?_ hlbR
    dsimp [f]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [ite_true, one_mul, h2, htot]
      norm_num
    · simp only [hp2, ite_false]
      by_cases hp3 : p = 3
      · subst hp3
        simp only [ite_true, htot]
        split_ifs
        · push_cast
          have hnn3 : (0 : ℝ) ≤ (3 : ℝ) ^ (M.factorization 3 - 1) := by positivity
          nlinarith
        · push_cast
          have hnn3 : (0 : ℝ) ≤ (3 : ℝ) ^ (M.factorization 3 - 1) := by positivity
          nlinarith
      · simp only [hp3, ite_false, htot]
        have hp5 : 5 ≤ p := by
          have := hpp.two_le
          have h4 : p ≠ 4 := fun h => by subst h; exact absurd hpp (by decide)
          omega
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          linarith
        have heq1 : ((p : ℝ) - 2) / ((p : ℝ) - 1) *
            (((p ^ (M.factorization p - 1) : ℕ) : ℝ) * ((p : ℝ) - 1)) =
            ((p ^ (M.factorization p - 1) : ℕ) : ℝ) * ((p : ℝ) - 2) := by
          field_simp [hp1_pos.ne']
        rw [heq1]
        split_ifs
        · push_cast
          rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
          have hnnp : (0 : ℝ) ≤ (p : ℝ) ^ (M.factorization p - 1) := by positivity
          nlinarith
        · push_cast
          rw [Nat.cast_sub (by omega : 2 ≤ p)]
          norm_num
  have hprod_le : (∏ p ∈ M.primeFactors, f p) * (M.totient : ℝ) ≤ ((goodSet M c).card : ℝ) := by
    rw [hphi_prod, hgood_prod, ← Finset.prod_mul_distrib]
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ f p * ((p ^ (M.factorization p)).totient : ℝ)) →
        (∀ p ∈ s, f p * ((p ^ (M.factorization p)).totient : ℝ) ≤
          ((goodSet (p ^ (M.factorization p)) c).card : ℝ)) →
        ∏ p ∈ s, (f p * ((p ^ (M.factorization p)).totient : ℝ)) ≤
          ∏ p ∈ s, ((goodSet (p ^ (M.factorization p)) c).card : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
        intro hnn hle
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have h1 := hnn a (Finset.mem_insert_self a s)
        have h2 := hle a (Finset.mem_insert_self a s)
        have h3 := Finset.prod_nonneg fun b hb => hnn b (Finset.mem_insert_of_mem hb)
        have h4 := ih (fun b hb => hnn b (Finset.mem_insert_of_mem hb))
          (fun b hb => hle b (Finset.mem_insert_of_mem hb))
        exact mul_le_mul h2 h4 h3 (h1.trans h2)
    refine haux M.primeFactors (fun p hp => ?_) hterm
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hf0 : 0 ≤ f p := by
      dsimp [f]
      split_ifs
      · norm_num
      · norm_num
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        exact div_nonneg (by linarith) (by linarith)
    exact mul_nonneg hf0 (Nat.cast_nonneg _)
  have hrest_ge : 3 / (2 * (D : ℝ)) ≤ ∏ p ∈ M.primeFactors, f p := by
    have hsplit : M.primeFactors =
        insert 2 (insert 3 (M.primeFactors.filter (fun p => 5 ≤ p))) := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have h2le := hpp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; exact absurd hpp (by decide)
        by_cases h2p : p = 2
        · exact Or.inl h2p
        · by_cases h3p : p = 3
          · exact Or.inr (Or.inl h3p)
          · exact Or.inr (Or.inr ⟨hp, by omega⟩)
      · rintro (rfl | rfl | ⟨hp, _⟩)
        · exact h2mem
        · exact h3mem
        · exact hp
    have h2not : 2 ∉ insert 3 (M.primeFactors.filter (fun p => 5 ≤ p)) := by simp
    have h3not : 3 ∉ M.primeFactors.filter (fun p => 5 ≤ p) := by simp
    rw [hsplit, Finset.prod_insert h2not, Finset.prod_insert h3not]
    have hf2 : f 2 = 1 := by simp [f]
    have hf3 : f 3 = 1 / 2 := by simp [f]
    rw [hf2, hf3, one_mul]
    have hsub5 : M.primeFactors.filter (fun p => 5 ≤ p) ⊆ Finset.Icc 5 D := by
      intro p hp
      rw [Finset.mem_filter, hpf] at hp
      exact Finset.mem_Icc.mpr ⟨hp.2, Nat.le_of_mem_primesLE hp.1⟩
    have hprod_eq : ∏ p ∈ M.primeFactors.filter (fun p => 5 ≤ p), f p =
        ∏ p ∈ M.primeFactors.filter (fun p => 5 ≤ p), (((p : ℝ) - 2) / ((p : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have h2p : p ≠ 2 := by omega
      have h3p : p ≠ 3 := by omega
      simp [f, h2p, h3p]
    rw [hprod_eq]
    have hsub_ge : ∏ j ∈ Finset.Icc 5 D, (((j : ℝ) - 2) / ((j : ℝ) - 1)) ≤
        ∏ p ∈ M.primeFactors.filter (fun p => 5 ≤ p), (((p : ℝ) - 2) / ((p : ℝ) - 1)) := by
      have hcompl : Finset.Icc 5 D = (M.primeFactors.filter (fun p => 5 ≤ p)) ∪
          (Finset.Icc 5 D \ M.primeFactors.filter (fun p => 5 ≤ p)) :=
        (Finset.union_sdiff_of_subset hsub5).symm
      rw [hcompl, Finset.prod_union disjoint_sdiff_self_right]
      have hle1 : ∏ j ∈ Finset.Icc 5 D \ M.primeFactors.filter (fun p => 5 ≤ p),
          (((j : ℝ) - 2) / ((j : ℝ) - 1)) ≤ 1 := by
        have haux : ∀ s : Finset ℕ, (∀ j ∈ s, 0 ≤ ((j : ℝ) - 2) / ((j : ℝ) - 1) ∧
            ((j : ℝ) - 2) / ((j : ℝ) - 1) ≤ 1) →
            ∏ j ∈ s, (((j : ℝ) - 2) / ((j : ℝ) - 1)) ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro h
            rw [Finset.prod_insert ha]
            have h1 := h a (Finset.mem_insert_self a s)
            have h2 := Finset.prod_nonneg fun b hb => (h b (Finset.mem_insert_of_mem hb)).1
            have h3 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
            nlinarith
        refine haux _ fun j hj => ?_
        have hj5 : (5 : ℝ) ≤ (j : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1
        exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      have hnn : 0 ≤ ∏ p ∈ M.primeFactors.filter (fun p => 5 ≤ p),
          (((p : ℝ) - 2) / ((p : ℝ) - 1)) := by
        refine Finset.prod_nonneg fun p hp => ?_
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        exact div_nonneg (by linarith) (by linarith)
      nlinarith
    rw [prod_sub_two_div_sub_one_Icc D hD] at hsub_ge
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hD1pos : (0 : ℝ) < (D : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    have h3le : 3 / (2 * (D : ℝ)) ≤ (1 / 2 : ℝ) * (3 / ((D : ℝ) - 1)) := by
      have h1 : 3 / (2 * (D : ℝ)) = (1 / 2 : ℝ) * (3 / (D : ℝ)) := by ring
      have : 3 / (D : ℝ) ≤ 3 / ((D : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by norm_num) hD1pos (by linarith)
      linarith
    exact le_trans h3le (by nlinarith)
  exact le_trans (mul_le_mul_of_nonneg_right hrest_ge (Nat.cast_nonneg _)) hprod_le

lemma goodSet_mod_three {D X : ℕ} (hD : 3 ≤ D) (hX3 : X % 3 = 2) :
    (∀ a ∈ goodSet (Nat.lcmUpto D) X, a % 3 = 1) ∧
    (∀ a ∈ goodSet (Nat.lcmUpto D) (X + 2), a % 3 = 2) ∧
    Disjoint (goodSet (Nat.lcmUpto D) X) (goodSet (Nat.lcmUpto D) (X + 2)) := by
  set M := Nat.lcmUpto D
  have h3M : 3 ∣ M := dvd_lcmUpto_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, hD⟩)
  have hX : ∀ a ∈ goodSet M X, a % 3 = 1 := by
    intro a ha
    rw [goodSet, Finset.mem_filter] at ha
    have ha3 : a % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ a := Nat.dvd_of_mod_eq_zero h0
      have hg : 3 ∣ Nat.gcd a M := Nat.dvd_gcd hd h3M
      rw [ha.2.1.gcd_eq_one] at hg
      omega
    have hsub3 : (X : ZMod 3) - (a : ZMod 3) ≠ 0 := by
      intro h0
      have hu3 : IsUnit (ZMod.castHom h3M (ZMod 3) ((X : ZMod M) - (a : ZMod M))) :=
        (ZMod.castHom h3M (ZMod 3)).isUnit_map ha.2.2
      rw [map_sub, map_natCast, map_natCast, h0] at hu3
      exact not_isUnit_zero hu3
    have ha2 : a % 3 ≠ 2 := by
      intro h2
      apply hsub3
      rw [← zmod_natCast_mod X 3, ← zmod_natCast_mod a 3, hX3, h2, sub_self]
    omega
  have hT : ∀ a ∈ goodSet M (X + 2), a % 3 = 2 := by
    intro a ha
    rw [goodSet, Finset.mem_filter] at ha
    have ha3 : a % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ a := Nat.dvd_of_mod_eq_zero h0
      have hg : 3 ∣ Nat.gcd a M := Nat.dvd_gcd hd h3M
      rw [ha.2.1.gcd_eq_one] at hg
      omega
    have hsub3 : ((X + 2 : ℕ) : ZMod 3) - (a : ZMod 3) ≠ 0 := by
      intro h0
      have hu3 : IsUnit (ZMod.castHom h3M (ZMod 3) (((X + 2 : ℕ) : ZMod M) - (a : ZMod M))) :=
        (ZMod.castHom h3M (ZMod 3)).isUnit_map ha.2.2
      rw [map_sub, map_natCast, map_natCast, h0] at hu3
      exact not_isUnit_zero hu3
    have ha1 : a % 3 ≠ 1 := by
      intro h1
      apply hsub3
      have hX23 : (X + 2) % 3 = 1 := by omega
      rw [← zmod_natCast_mod (X + 2) 3, ← zmod_natCast_mod a 3, hX23, h1, sub_self]
    omega
  refine ⟨hX, hT, ?_⟩
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  have := hX a ha1
  have := hT a ha2
  omega

/-! ### Section 3: Dyadic reciprocal prime sum bounds -/

lemma sum_inv_primes_band_ge {n : ℕ} {α β C_sw c_sw : ℝ}
    (hn : 4 ≤ n) (hα : 1 / 4 ≤ α) (hαβ : α < β) (hβ : β ≤ 1 / 2) (hc_sw : 0 < c_sw)
    (hsw : ∀ (x : ℝ) (q a : ℕ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (12 : ℝ) → a.Coprime q →
      |lixiangPiAP x q a - lixiangLogIntegral x / (q.totient : ℝ)| ≤
        C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    (hu2 : 2 ≤ (n : ℝ) ^ α)
    (hRge : 4 ≤ ⌊(β - α) * Real.log n / Real.log 2⌋₊)
    (herr : 6 * C_sw * Real.exp (-c_sw * Real.sqrt (α * Real.log n)) ≤ 1 / (2 * Real.log n)) :
    (β - α) / 8 ≤
      ∑ p ∈ (Finset.Icc 2 n).filter
        (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n),
        (1 / (p : ℝ)) := by
  set P := (Finset.Icc 2 n).filter
    (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n)
  set u : ℝ := (n : ℝ) ^ α
  set R : ℕ := ⌊(β - α) * Real.log n / Real.log 2⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let blk : ℕ → Finset ℕ := fun r =>
    (Finset.Ioc ⌊(2 : ℝ) ^ r * u⌋₊ ⌊(2 : ℝ) ^ (r + 1) * u⌋₊).filter Nat.Prime
  have hsub : (Finset.range R).biUnion blk ⊆ P := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
    rw [Finset.mem_range] at hr
    simp only [blk, Finset.mem_filter, Finset.mem_Ioc] at hpr
    have hy1 : (2 : ℝ) ^ r * u < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hpr.1.1
    have hy2 : (p : ℝ) ≤ (2 : ℝ) ^ (r + 1) * u :=
      le_trans (by exact_mod_cast hpr.1.2) (Nat.floor_le (by positivity))
    have hu_le : u ≤ (2 : ℝ) ^ r * u :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have hv_le : (2 : ℝ) ^ (r + 1) * u ≤ (n : ℝ) ^ β := by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr
      have hRle : (R : ℝ) ≤ (β - α) * Real.log n / Real.log 2 :=
        Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hlogn_pos.le) hlog2_pos.le)
      have hlog_le : ((r + 1 : ℕ) : ℝ) * Real.log 2 + α * Real.log n ≤ β * Real.log n := by
        have := (le_div_iff₀ hlog2_pos).mp (hr1.trans hRle)
        linarith
      dsimp only [u]
      rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos]
      have h2pow : (2 : ℝ) ^ (r + 1) = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      rw [h2pow, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hp_lt_u : u < (p : ℝ) := lt_of_le_of_lt hu_le hy1
    have hp_le_v : (p : ℝ) ≤ (n : ℝ) ^ β := hy2.trans hv_le
    have hp_le_n : p ≤ n := by
      have h1 : (n : ℝ) ^ β ≤ (n : ℝ) := by
        calc (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
          _ = (n : ℝ) := Real.rpow_one _
      exact_mod_cast (hp_le_v.trans h1)
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hpr.2.two_le, hp_le_n⟩, hpr.2, ?_, ?_⟩
    · have hlu : Real.log u = α * Real.log n := by
        dsimp [u]; rw [Real.log_rpow hn_pos]
      rw [← hlu]
      exact Real.log_lt_log (by positivity) hp_lt_u
    · have hlv : Real.log ((n : ℝ) ^ β) = β * Real.log n := Real.log_rpow hn_pos β
      rw [← hlv]
      exact Real.log_le_log (by exact_mod_cast hpr.2.pos) hp_le_v
  have hdisj : Set.PairwiseDisjoint (Finset.range R : Set ℕ) blk := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [blk, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (2 : ℝ) ^ (r₁ + 1) * u ≤ (2 : ℝ) ^ r₂ * u :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) (by positivity)
      have := Nat.floor_mono hle
      omega
    · have hle : (2 : ℝ) ^ (r₂ + 1) * u ≤ (2 : ℝ) ^ r₁ * u :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hgt) (by positivity)
      have := Nat.floor_mono hle
      omega
  have hsum_blk : ∀ r ∈ Finset.range R, 1 / (4 * Real.log n) ≤ ∑ p ∈ blk r, (1 / (p : ℝ)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    set y := (2 : ℝ) ^ r * u
    have hy_ge_u : u ≤ y := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have hy2 : 2 ≤ y := hu2.trans hy_ge_u
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_two hy2
    have h2y_eq : (2 : ℝ) ^ (r + 1) * u = 2 * y := by dsimp [y]; ring
    have h2y_le_n : 2 * y ≤ (n : ℝ) := by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr
      have hRle : (R : ℝ) ≤ (β - α) * Real.log n / Real.log 2 :=
        Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hlogn_pos.le) hlog2_pos.le)
      have hlog_le : ((r + 1 : ℕ) : ℝ) * Real.log 2 + α * Real.log n ≤ β * Real.log n := by
        have := (le_div_iff₀ hlog2_pos).mp (hr1.trans hRle)
        linarith
      rw [← h2y_eq]
      calc (2 : ℝ) ^ (r + 1) * u
          = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log 2 + α * Real.log n) := by
            dsimp only [u]
            rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity),
              mul_comm α (Real.log n), ← Real.rpow_def_of_pos hn_pos]
        _ ≤ Real.exp (β * Real.log n) := Real.exp_le_exp.mpr hlog_le
        _ = (n : ℝ) ^ β := by rw [mul_comm β (Real.log n)]; exact (Real.rpow_def_of_pos hn_pos β).symm
        _ ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
        _ = (n : ℝ) := Real.rpow_one _
    have hcard_eq : ((blk r).card : ℝ) = lixiangPiAP (2 * y) 1 0 - lixiangPiAP y 1 0 := by
      rw [← card_primes_Ioc_modEq_eq_lixiang (by linarith : y ≤ 2 * y) 1 0]
      congr 2
      dsimp only [blk]
      rw [h2y_eq]
      ext p
      simp [y, Nat.ModEq, Nat.mod_one]
    have hlog1 : (1 : ℝ) ≤ Real.log y ^ (12 : ℝ) := by
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        rw [← Real.log_exp (1 / 2 : ℝ)]
        exact Real.log_le_log (Real.exp_pos _) this
      have hR4 : (4 : ℝ) ≤ (β - α) * Real.log n / Real.log 2 :=
        le_trans (by exact_mod_cast hRge) (Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hlogn_pos.le) hlog2_pos.le))
      have hln : (8 : ℝ) ≤ Real.log n := by
        have := (le_div_iff₀ hlog2_pos).mp hR4
        nlinarith
      have hly1 : (1 : ℝ) ≤ Real.log y := by
        have hlu : (2 : ℝ) ≤ Real.log u := by
          dsimp [u]; rw [Real.log_rpow hn_pos]; nlinarith
        linarith [Real.log_le_log (by positivity) hy_ge_u]
      exact Real.one_le_rpow hly1 (by norm_num)
    have hlog2y1 : (1 : ℝ) ≤ Real.log (2 * y) ^ (12 : ℝ) := by
      have hle : Real.log y ≤ Real.log (2 * y) := Real.log_le_log hy_pos (by linarith)
      have hly1 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
      exact hlog1.trans (Real.rpow_le_rpow hly1 hle (by norm_num))
    have hsw1 := hsw y 1 0 hy2 le_rfl (by simpa using hlog1) (Nat.coprime_one_right 0)
    have hsw2 := hsw (2 * y) 1 0 (by linarith) le_rfl (by simpa using hlog2y1) (Nat.coprime_one_right 0)
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hsw1 hsw2
    have hli : y / Real.log n ≤ lixiangLogIntegral (2 * y) - lixiangLogIntegral y := by
      rw [logIntegral_sub_eq hy2 (by linarith)]
      calc y / Real.log n
          = (2 * y - y) / Real.log n := by ring
        _ ≤ (2 * y - y) / Real.log (2 * y) :=
            div_le_div_of_nonneg_left (by linarith) (Real.log_pos (by linarith))
              (Real.log_le_log (by linarith) h2y_le_n)
        _ ≤ ∫ t in y..(2 * y), 1 / Real.log t :=
            integral_one_div_log_ge (lt_of_lt_of_le one_lt_two hy2) (by linarith)
    have hrt1 : Real.sqrt (α * Real.log n) ≤ Real.sqrt (Real.log y) := by
      refine Real.sqrt_le_sqrt ?_
      rw [← Real.log_rpow hn_pos α]
      exact Real.log_le_log (by positivity) hy_ge_u
    have hrt2 : Real.sqrt (α * Real.log n) ≤ Real.sqrt (Real.log (2 * y)) :=
      hrt1.trans (Real.sqrt_le_sqrt (Real.log_le_log hy_pos (by linarith)))
    have hc_sw_nn : 0 ≤ c_sw := hc_sw.le
    have hcard_ge : y / (2 * Real.log n) ≤ ((blk r).card : ℝ) := by
      rw [hcard_eq]
      have he1 : Real.exp (-c_sw * Real.sqrt (Real.log y)) ≤
          Real.exp (-c_sw * Real.sqrt (α * Real.log n)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have he2 : Real.exp (-c_sw * Real.sqrt (Real.log (2 * y))) ≤
          Real.exp (-c_sw * Real.sqrt (α * Real.log n)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hC_nn : 0 ≤ C_sw := by
        have h0 := abs_nonneg (lixiangPiAP y 1 0 - lixiangLogIntegral y)
        have h1 := h0.trans hsw1
        have hpos : 0 < y * Real.exp (-c_sw * Real.sqrt (Real.log y)) := by positivity
        nlinarith
      have htot_err : C_sw * (2 * y) * Real.exp (-c_sw * Real.sqrt (Real.log (2 * y))) +
          C_sw * y * Real.exp (-c_sw * Real.sqrt (Real.log y)) ≤ y / (2 * Real.log n) := by
        calc C_sw * (2 * y) * Real.exp (-c_sw * Real.sqrt (Real.log (2 * y))) +
              C_sw * y * Real.exp (-c_sw * Real.sqrt (Real.log y))
            ≤ C_sw * (2 * y) * Real.exp (-c_sw * Real.sqrt (α * Real.log n)) +
              C_sw * y * Real.exp (-c_sw * Real.sqrt (α * Real.log n)) := by
              gcongr
          _ = 3 * C_sw * Real.exp (-c_sw * Real.sqrt (α * Real.log n)) * y := by ring
          _ ≤ (1 / (2 * Real.log n)) * y := by
              have : 3 * C_sw * Real.exp (-c_sw * Real.sqrt (α * Real.log n)) ≤ 1 / (2 * Real.log n) := by
                have : 0 ≤ C_sw * Real.exp (-c_sw * Real.sqrt (α * Real.log n)) := by positivity
                linarith
              exact mul_le_mul_of_nonneg_right this hy_pos.le
          _ = y / (2 * Real.log n) := by ring
      have ha1 := (abs_le.mp hsw1).2
      have ha2 := (abs_le.mp hsw2).1
      have hhalf : y / Real.log n = 2 * (y / (2 * Real.log n)) := by ring
      linarith
    have hterm_ge : ∀ p ∈ blk r, 1 / (2 * y) ≤ 1 / (p : ℝ) := by
      intro p hp
      simp only [blk, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_le : (p : ℝ) ≤ 2 * y := by
        rw [← h2y_eq]
        exact le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le (by positivity))
      exact one_div_le_one_div_of_le (by exact_mod_cast hp.2.pos) hp_le
    calc 1 / (4 * Real.log n)
        = (y / (2 * Real.log n)) * (1 / (2 * y)) := by field_simp [hy_pos.ne', hlogn_pos.ne']; ring
      _ ≤ ((blk r).card : ℝ) * (1 / (2 * y)) :=
          mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ = ∑ _p ∈ blk r, (1 / (2 * y)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ blk r, (1 / (p : ℝ)) := Finset.sum_le_sum hterm_ge
  have hsum_union : (R : ℝ) / (4 * Real.log n) ≤ ∑ p ∈ P, (1 / (p : ℝ)) := by
    calc (R : ℝ) / (4 * Real.log n)
        = ∑ _r ∈ Finset.range R, (1 / (4 * Real.log n)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ r ∈ Finset.range R, ∑ p ∈ blk r, (1 / (p : ℝ)) := Finset.sum_le_sum hsum_blk
      _ = ∑ p ∈ (Finset.range R).biUnion blk, (1 / (p : ℝ)) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ p ∈ P, (1 / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  have hR_lb : (β - α) / 8 ≤ (R : ℝ) / (4 * Real.log n) := by
    have hRgt : (β - α) * Real.log n / Real.log 2 - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
    have hR4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRge
    have hlog2_lt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp zero_lt_two]
      linarith [Real.exp_one_gt_d9]
    have hR_half : (β - α) * Real.log n / 2 ≤ (R : ℝ) := by
      have h1 : (β - α) * Real.log n / Real.log 2 ≤ (R : ℝ) + 1 := by linarith
      have h2 : (β - α) * Real.log n ≤ (β - α) * Real.log n / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        nlinarith [mul_nonneg (sub_nonneg.mpr hαβ.le) hlogn_pos.le]
      nlinarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact hR_lb.trans hsum_union

lemma sum_inv_primes_band_le {n : ℕ} {α β : ℝ}
    (hn : 4 ≤ n) (hα : 34 / 100 ≤ α) (hαβ : α < β) (hβ : β ≤ 1 / 2)
    (hu2 : 2 ≤ (n : ℝ) ^ α) (hlogn : 10 ≤ Real.log n) :
    ∑ p ∈ (Finset.Icc 2 n).filter
        (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n),
        (1 / (p : ℝ)) ≤ 25 := by
  set P := (Finset.Icc 2 n).filter
    (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n)
  set u : ℝ := (n : ℝ) ^ α
  set R : ℕ := ⌊(β - α) * Real.log n / Real.log 2⌋₊ + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log n := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let blk : ℕ → Finset ℕ := fun r =>
    (Finset.Ioc ⌊(2 : ℝ) ^ r * u⌋₊ ⌊(2 : ℝ) ^ (r + 1) * u⌋₊).filter Nat.Prime
  have hcov : P ⊆ (Finset.range R).biUnion blk := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.1.pos
    have hu_lt_p : u < (p : ℝ) := by
      have hlu : Real.log u = α * Real.log n := by dsimp [u]; rw [Real.log_rpow hn_pos]
      exact (Real.log_lt_log_iff (by positivity) hp_pos).mp (hlu.symm ▸ hp.2.2.1)
    have hp_le_v : (p : ℝ) ≤ (n : ℝ) ^ β := by
      have hlv : Real.log ((n : ℝ) ^ β) = β * Real.log n := Real.log_rpow hn_pos β
      exact (Real.log_le_log_iff hp_pos (by positivity)).mp (hlv.symm ▸ hp.2.2.2)
    have hq_gt1 : 1 < (p : ℝ) / u := (one_lt_div (by positivity)).mpr hu_lt_p
    let r : ℕ := ⌊Real.log ((p : ℝ) / u) / Real.log 2⌋₊
    have hr_lt : r < R := by
      have hle1 : Real.log ((p : ℝ) / u) ≤ (β - α) * Real.log n := by
        rw [Real.log_div hp_pos.ne' (by positivity), show Real.log u = α * Real.log n by
          dsimp [u]; rw [Real.log_rpow hn_pos]]
        linarith [hp.2.2.2]
      have hle2 : Real.log ((p : ℝ) / u) / Real.log 2 ≤ (β - α) * Real.log n / Real.log 2 :=
        div_le_div_of_nonneg_right hle1 hlog2_pos.le
      have : r ≤ ⌊(β - α) * Real.log n / Real.log 2⌋₊ := Nat.floor_mono hle2
      omega
    rw [Finset.mem_biUnion]
    have hlog_ge : (r : ℝ) * Real.log 2 ≤ Real.log ((p : ℝ) / u) := by
      have := Nat.floor_le (div_nonneg (Real.log_nonneg hq_gt1.le) hlog2_pos.le)
      exact (le_div_iff₀ hlog2_pos).mp this
    have hlog_lt : Real.log ((p : ℝ) / u) < ((r + 1 : ℕ) : ℝ) * Real.log 2 := by
      have := Nat.lt_floor_add_one (Real.log ((p : ℝ) / u) / Real.log 2)
      push_cast
      exact (div_lt_iff₀ hlog2_pos).mp this
    have h2r_le : (2 : ℝ) ^ r * u ≤ (p : ℝ) := by
      have h1 : (2 : ℝ) ^ r ≤ (p : ℝ) / u := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ r), Real.log_pow,
          ← Real.exp_log (by positivity : (0 : ℝ) < (p : ℝ) / u)]
        exact Real.exp_le_exp.mpr hlog_ge
      exact (le_div_iff₀ (by positivity)).mp h1
    have hp_lt_2r1 : (p : ℝ) < (2 : ℝ) ^ (r + 1) * u := by
      have h1 : (p : ℝ) / u < (2 : ℝ) ^ (r + 1) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (r + 1)), Real.log_pow,
          ← Real.exp_log (by positivity : (0 : ℝ) < (p : ℝ) / u)]
        exact Real.exp_lt_exp.mpr hlog_lt
      exact (div_lt_iff₀ (by positivity)).mp h1
    rcases lt_or_eq_of_le h2r_le with hlt | heq
    · refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
      simp only [blk, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨(Nat.floor_lt (by positivity)).mpr hlt, Nat.le_floor hp_lt_2r1.le⟩, hp.2.1⟩
    · have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, pow_zero, one_mul] at heq
        linarith
      refine ⟨r - 1, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [blk, Finset.mem_filter, Finset.mem_Ioc]
      have hpow_eq : (r - 1) + 1 = r := by omega
      rw [hpow_eq, heq, Nat.floor_natCast]
      have hlt_prev : (2 : ℝ) ^ (r - 1) * u < (p : ℝ) := by
        have h2mul : 2 * ((2 : ℝ) ^ (r - 1) * u) = (2 : ℝ) ^ r * u := by
          rw [← mul_assoc, ← pow_succ', hpow_eq]
        have hpos : 0 < (2 : ℝ) ^ (r - 1) * u := by positivity
        linarith
      exact ⟨⟨(Nat.floor_lt (by positivity)).mpr hlt_prev, le_rfl⟩, hp.2.1⟩
  have hsum_blk : ∀ r ∈ Finset.range R, ∑ p ∈ blk r, (1 / (p : ℝ)) ≤ 2 / (α * Real.log n) := by
    intro r _
    set y := (2 : ℝ) ^ r * u
    have hy_ge_u : u ≤ y := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have hy2 : 2 ≤ y := hu2.trans hy_ge_u
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_two hy2
    have h2y_eq : (2 : ℝ) ^ (r + 1) * u = y + y := by dsimp [y]; ring
    have hcard_le : ((blk r).card : ℝ) ≤ 2 * y / (α * Real.log n) := by
      have hcard_eq : ((blk r).card : ℝ) = btPiAP (y + y) 1 0 - btPiAP y 1 0 := by
        rw [← card_primes_Ioc_modEq_eq_bt (by linarith : y ≤ y + y) 1 0]
        congr 2
        dsimp only [blk]
        rw [h2y_eq]
        ext p
        simp [y, Nat.ModEq, Nat.mod_one]
      rw [hcard_eq]
      have hbt := AnalyticNumberTheory.SieveMethods.brun_titchmarsh_two
        (x := y) (y := y) (q := 1) (a := 0) hy_pos.le le_rfl (by norm_num; linarith)
      simp only [Nat.totient_one, Nat.cast_one, one_mul, div_one] at hbt
      have hlog_ge : α * Real.log n ≤ Real.log y := by
        rw [← Real.log_rpow hn_pos α]
        exact Real.log_le_log (by positivity) hy_ge_u
      exact hbt.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge)
    have hterm_le : ∀ p ∈ blk r, 1 / (p : ℝ) ≤ 1 / y := by
      intro p hp
      simp only [blk, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hy_lt : y < (p : ℝ) := (Nat.floor_lt hy_pos.le).mp hp.1.1
      exact one_div_le_one_div_of_le hy_pos hy_lt.le
    calc ∑ p ∈ blk r, (1 / (p : ℝ))
        ≤ ∑ _p ∈ blk r, (1 / y) := Finset.sum_le_sum hterm_le
      _ = ((blk r).card : ℝ) * (1 / y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * y / (α * Real.log n)) * (1 / y) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 / (α * Real.log n) := by field_simp [hy_pos.ne']
  have hsum_cov : ∑ p ∈ P, (1 / (p : ℝ)) ≤ (R : ℝ) * (2 / (α * Real.log n)) := by
    calc ∑ p ∈ P, (1 / (p : ℝ))
        ≤ ∑ p ∈ (Finset.range R).biUnion blk, (1 / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun p _ _ => by positivity
      _ ≤ ∑ r ∈ Finset.range R, ∑ p ∈ blk r, (1 / (p : ℝ)) :=
          sum_biUnion_le_sum (Finset.range R) blk (fun p => 1 / (p : ℝ)) (fun p => by positivity)
      _ ≤ ∑ _r ∈ Finset.range R, (2 / (α * Real.log n)) := Finset.sum_le_sum hsum_blk
      _ = (R : ℝ) * (2 / (α * Real.log n)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) this
  have hR_le : (R : ℝ) ≤ 2 * (β - α) * Real.log n + 1 := by
    have hfl : ((⌊(β - α) * Real.log n / Real.log 2⌋₊ : ℕ) : ℝ) ≤
        (β - α) * Real.log n / Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hlogn_pos.le) hlog2_pos.le)
    have hdiv : (β - α) * Real.log n / Real.log 2 ≤ 2 * (β - α) * Real.log n := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith [mul_nonneg (sub_nonneg.mpr hαβ.le) hlogn_pos.le]
    push_cast [R]
    linarith
  have hfinal : (R : ℝ) * (2 / (α * Real.log n)) ≤ 25 := by
    have h1 : (R : ℝ) * (2 / (α * Real.log n)) ≤
        (2 * (β - α) * Real.log n + 1) * (2 / (α * Real.log n)) :=
      mul_le_mul_of_nonneg_right hR_le (by positivity)
    refine h1.trans ?_
    have hαl : 0 < α * Real.log n := by positivity
    rw [mul_div_assoc', div_le_iff₀ hαl]
    nlinarith
  exact hsum_cov.trans hfinal


end Nf01Proof
