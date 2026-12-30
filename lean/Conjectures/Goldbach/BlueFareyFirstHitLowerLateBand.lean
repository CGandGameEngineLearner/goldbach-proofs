import Mathlib
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.Defs
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch
import Conjectures.Goldbach.FareyLatePrimeSquareLoss
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals
import Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.RankTwo
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.Pointwise
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.Complement
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.Recovery
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.RecoveryBridge
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.RecoveryRows
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.BjsRecursion
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.PrimeRow
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.PrimeRowMap
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.FareyRemainder
open scoped BigOperators
open Filter Finset
namespace Conjectures.Goldbach
noncomputable section
private lemma blueI_symm {n u : ℕ} (he : Even n) (hu : u ∈ blueI n) :
    n - u ∈ blueI n := by
  rcases he with ⟨k, rfl⟩
  simp only [blueI, Finset.mem_Icc] at hu ⊢
  omega
private lemma blueRoughRowCoprime_sub_Icc {n p : ℕ} (hp : 0 < p) :
    blueRoughRowCoprime n p ⊆ Finset.Icc (blueQlo n p) (blueQhi n p) := by
  intro q hq
  rw [blueRoughRowCoprime, Finset.mem_filter, blueRoughRow, Finset.mem_filter,
    Finset.mem_range] at hq
  obtain ⟨⟨hq_lt, hqprime, hq_gt, hpqI, hrough⟩, hqcop⟩ := hq
  rw [Finset.mem_Icc]
  exact (blue_mem_I_iff_quot hp).mp hpqI
private lemma blueRoughRowCoprime_card_le_Icc {n p : ℕ} (hp : 0 < p) :
    (blueRoughRowCoprime n p).card ≤
      (Finset.Icc (blueQlo n p) (blueQhi n p)).card :=
  Finset.card_le_card (blueRoughRowCoprime_sub_Icc hp)
private lemma blueRoughRowCoprime_sub_range {n p : ℕ} (hp : 0 < p) :
    blueRoughRowCoprime n p ⊆ Finset.range (blueQhi n p + 1) := by
  intro q hq
  have h := blueRoughRowCoprime_sub_Icc hp hq
  rw [Finset.mem_Icc] at h
  rcases h with ⟨hlo, hhi⟩
  rw [Finset.mem_range]
  omega
private lemma blue_factor_nonneg {z p : ℕ} (hp : p ∈ blueP z) :
    0 ≤ 1 - 2 / (p : ℝ) := by
  have hpprime : p.Prime := by
    exact (Finset.mem_filter.mp hp).2
  have hp2 : (2 : ℝ) ≤ p := by
    exact_mod_cast hpprime.two_le
  have hp0 : (0 : ℝ) < p := by
    exact_mod_cast hpprime.pos
  rw [sub_nonneg, div_le_one hp0]
  exact hp2
private lemma blue_factor_le_one {z p : ℕ} (hp : p ∈ blueP z) :
    1 - 2 / (p : ℝ) ≤ 1 := by
  have hpprime : p.Prime := by
    exact (Finset.mem_filter.mp hp).2
  have hp0 : (0 : ℝ) < p := by
    exact_mod_cast hpprime.pos
  have hquot : 0 ≤ 2 / (p : ℝ) := by positivity
  linarith
private lemma blue_prod_nonneg {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ p ∈ s, 0 ≤ f p) : 0 ≤ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_nonneg (h a (Finset.mem_insert_self a s))
        (ih fun p hp => h p (Finset.mem_insert_of_mem hp))
private lemma blue_prod_le_one {s : Finset ℕ} {f : ℕ → ℝ}
    (h0 : ∀ p ∈ s, 0 ≤ f p) (h1 : ∀ p ∈ s, f p ≤ 1) :
    ∏ p ∈ s, f p ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h0s : ∀ p ∈ s, 0 ≤ f p :=
        fun p hp => h0 p (Finset.mem_insert_of_mem hp)
      have h1s : ∀ p ∈ s, f p ≤ 1 :=
        fun p hp => h1 p (Finset.mem_insert_of_mem hp)
      have hpa : 0 ≤ ∏ p ∈ s, f p := blue_prod_nonneg h0s
      calc
        f a * ∏ p ∈ s, f p ≤ 1 * ∏ p ∈ s, f p :=
          mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s)) hpa
        _ = ∏ p ∈ s, f p := one_mul _
        _ ≤ 1 := ih h0s h1s
private lemma blueV_nonneg (n z : ℕ) : 0 ≤ blueV n z := by
  unfold blueV
  have hscale : (0 : ℝ) ≤ ((blueI n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) := by
    positivity
  exact mul_nonneg hscale
    (blue_prod_nonneg fun p hp =>
      blue_factor_nonneg (Finset.mem_filter.mp hp).1)
private lemma blueV_antitone (n : ℕ) {z y : ℕ} (hzy : z ≤ y) :
    blueV n y ≤ blueV n z := by
  unfold blueV
  have hsub : (blueP z).filter (fun p => ¬ p ∣ n) ⊆
      (blueP y).filter (fun p => ¬ p ∣ n) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hpn⟩
    refine Finset.mem_filter.mpr ⟨?_, hpn⟩
    rcases Finset.mem_filter.mp hpP with ⟨hpI, hprime⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hp2, hpz⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp2, hpz.trans hzy⟩, hprime⟩
  have h0 : ∀ p ∈ (blueP y).filter (fun p => ¬ p ∣ n),
      0 ≤ 1 - 2 / (p : ℝ) := by
    intro p hp
    exact blue_factor_nonneg (Finset.mem_filter.mp hp).1
  have h1 : ∀ p ∈ (blueP y).filter (fun p => ¬ p ∣ n),
      1 - 2 / (p : ℝ) ≤ 1 := by
    intro p hp
    exact blue_factor_le_one (Finset.mem_filter.mp hp).1
  have hscale : 0 ≤ ((blueI n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) := by
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hscale
  rw [← Finset.prod_sdiff hsub]
  have hd : ∏ p ∈ (blueP y).filter (fun p => ¬ p ∣ n) \
        (blueP z).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ)) ≤ 1 :=
    blue_prod_le_one
      (fun p hp => h0 p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => h1 p (Finset.mem_sdiff.mp hp).1)
  have hn : 0 ≤ ∏ p ∈ (blueP z).filter (fun p => ¬ p ∣ n),
      (1 - 2 / (p : ℝ)) :=
    blue_prod_nonneg fun p hp => h0 p (hsub hp)
  calc
    (∏ p ∈ (blueP y).filter (fun p => ¬ p ∣ n) \
          (blueP z).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ))) *
        ∏ p ∈ (blueP z).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ))
      ≤ 1 * ∏ p ∈ (blueP z).filter (fun p => ¬ p ∣ n),
          (1 - 2 / (p : ℝ)) := mul_le_mul_of_nonneg_right hd hn
    _ = ∏ p ∈ (blueP z).filter (fun p => ¬ p ∣ n),
          (1 - 2 / (p : ℝ)) := one_mul _
private lemma blueV_sub_nonneg (n z : ℕ) :
    0 ≤ blueV n z - blueV n (z + 1) :=
  sub_nonneg.mpr (blueV_antitone n (Nat.le_succ z))
private lemma blue_positive_part_sum_le_hit_sum (n : ℕ) :
    (∑ p ∈ blueBand n,
        max (0 : ℝ) ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)))
      ≤ ∑ p ∈ blueBand n, (blueHit n p : ℝ) := by
  apply Finset.sum_le_sum
  intro p hp
  have hpP : p ∈ blueP ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ :=
    (Finset.mem_filter.mp hp).1
  have hpprime : p.Prime := (Finset.mem_filter.mp hpP).2
  have hp2 : 2 ≤ p := hpprime.two_le
  have hpsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
  have hd : 0 ≤ blueV n (p - 1) - blueV n p := by
    simpa [hpsub] using blueV_sub_nonneg n (p - 1)
  have hh : 0 ≤ (blueHit n p : ℝ) := Nat.cast_nonneg _
  apply max_le hh
  linarith
private lemma blueExcess_nonneg (n : ℕ) : 0 ≤ blueExcess n := by
  unfold blueExcess
  exact sum_nonneg fun p hp => le_max_left 0 _
private lemma blue_mem_P_iff {z p : ℕ} :
    p ∈ blueP z ↔ 2 ≤ p ∧ p ≤ z ∧ p.Prime := by
  simp only [blueP, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h2, hle⟩, hp⟩
    exact ⟨h2, hle, hp⟩
  · rintro ⟨h2, hle, hp⟩
    exact ⟨⟨h2, hle⟩, hp⟩
private lemma blue_mem_P {z p : ℕ} (hp : p ∈ blueP z) :
    2 ≤ p ∧ p ≤ z ∧ p.Prime :=
  blue_mem_P_iff.mp hp
private lemma blueP_mono {a b : ℕ} (h : a ≤ b) : blueP a ⊆ blueP b := by
  intro p hp
  rcases blue_mem_P hp with ⟨hp2, hpa, hpp⟩
  exact blue_mem_P_iff.mpr ⟨hp2, hpa.trans h, hpp⟩
private lemma blueP_eq_primesUpTo (z : ℕ) :
    blueP z = ErdosStraus.PrimeEstimates.Mertens.primesUpTo z := by
  ext p
  rw [blueP, ErdosStraus.PrimeEstimates.Mertens.primesUpTo]
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h2, hle⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hp.two_le, by omega⟩, hp⟩
private lemma blueV_eq_vol (n z : ℕ) :
    blueV n z = GoldbachLateDensity.vol n z := by
  simp only [blueV, blueI, GoldbachLateDensity.vol,
    GoldbachLateDensity.factors, blueP_eq_primesUpTo]
private lemma blueV_pos {n z : ℕ} (hn : 64 ≤ n) (he : Even n) :
    0 < blueV n z := by
  rcases Nat.lt_or_ge z 2 with hz | hz
  · have hI : 0 < ((blueI n).card : ℝ) := by
      have hpos : 0 < (blueI n).card := by
        refine Finset.card_pos.mpr ⟨(n + 2) / 3, ?_⟩
        simp only [blueI, Finset.mem_Icc]
        omega
      exact_mod_cast hpos
    have hφ : 0 < (n.totient : ℝ) := by
      have : 0 < n.totient := Nat.totient_pos.mpr (by omega)
      exact_mod_cast this
    have hP : (blueP z).filter (fun p => ¬ p ∣ n) = ∅ := by
      rw [blueP, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ z)]
      simp
    unfold blueV
    rw [hP, Finset.prod_empty, mul_one]
    positivity
  · rw [blueV_eq_vol]
    exact GoldbachLateDensity.vol_pos n z hn he
private lemma blueP_succ_of_not_prime {z : ℕ} (h : ¬ (z + 1).Prime) :
    blueP (z + 1) = blueP z := by
  ext q
  simp only [blueP, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h2, hle⟩, hq⟩
    have hne : q ≠ z + 1 := by
      rintro rfl
      exact h hq
    exact ⟨⟨h2, by omega⟩, hq⟩
  · rintro ⟨⟨h2, hle⟩, hq⟩
    exact ⟨⟨h2, by omega⟩, hq⟩
private lemma blueV_succ_of_not_prime {n z : ℕ} (h : ¬ (z + 1).Prime) :
    blueV n (z + 1) = blueV n z := by
  unfold blueV
  rw [blueP_succ_of_not_prime h]
private lemma blue_sum_Ico_diff (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ z ∈ Finset.Ico a b, (f z - f (z + 1)) = f a - f b := by
  have hsub : ∀ m : ℕ,
      ∑ z ∈ Finset.range m, (f z - f (z + 1)) = f 0 - f m := by
    intro m
    have h := Finset.sum_range_sub f m
    calc
      ∑ z ∈ Finset.range m, (f z - f (z + 1))
          = ∑ z ∈ Finset.range m, (-(f (z + 1) - f z)) := by
              simp_rw [neg_sub]
        _ = -(∑ z ∈ Finset.range m, (f (z + 1) - f z)) := by
              rw [Finset.sum_neg_distrib]
        _ = -(f m - f 0) := by rw [h]
        _ = f 0 - f m := by ring
  have hsplit := Finset.sum_Ico_eq_sub (fun z => f z - f (z + 1)) hab
  rw [hsplit, hsub b, hsub a]
  ring
private lemma blue_band_sum_shift (n a b : ℕ) :
    ∑ z ∈ (Finset.Ico a b).filter (fun z => (z + 1).Prime),
        (blueV n z - blueV n (z + 1))
      = ∑ p ∈ (blueP b).filter (fun p => a < p),
          (blueV n (p - 1) - blueV n p) := by
  refine Finset.sum_bij (fun z _ => z + 1) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hIco, hz1⟩ := Finset.mem_filter.mp hz
    obtain ⟨hza, hzb⟩ := Finset.mem_Ico.mp hIco
    exact Finset.mem_filter.mpr
      ⟨blue_mem_P_iff.mpr ⟨hz1.two_le, by omega, hz1⟩, by omega⟩
  · intro z1 _ z2 _ heq
    omega
  · intro p hp
    obtain ⟨h2, hle, hpp⟩ := blue_mem_P_iff.mp (Finset.mem_filter.mp hp).1
    have hap : a < p := (Finset.mem_filter.mp hp).2
    refine ⟨p - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rwa [Nat.sub_one_add_one (by omega : p ≠ 0)]
    · show p - 1 + 1 = p
      exact Nat.sub_one_add_one (by omega : p ≠ 0)
  · intro z _
    simp only [Nat.add_sub_cancel]
private lemma blueV_telescope (n a b : ℕ) (hab : a ≤ b) :
    ∑ p ∈ (blueP b).filter (fun p => a < p),
        (blueV n (p - 1) - blueV n p) = blueV n a - blueV n b := by
  have hzero : ∀ z ∈ (Finset.Ico a b).filter (fun z => ¬ (z + 1).Prime),
      (blueV n z - blueV n (z + 1)) = 0 := by
    intro z hz
    have hnot : ¬ (z + 1).Prime := (Finset.mem_filter.mp hz).2
    rw [blueV_succ_of_not_prime hnot]
    ring
  have hsum_zero : ∑ z ∈ (Finset.Ico a b).filter (fun z => ¬ (z + 1).Prime),
      (blueV n z - blueV n (z + 1)) = 0 := Finset.sum_eq_zero hzero
  have hfilter : ∑ z ∈ Finset.Ico a b, (blueV n z - blueV n (z + 1))
      = ∑ z ∈ (Finset.Ico a b).filter (fun z => (z + 1).Prime),
          (blueV n z - blueV n (z + 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Ico a b)
      (p := fun z => (z + 1).Prime) (f := fun z => blueV n z - blueV n (z + 1)),
      hsum_zero, add_zero]
  have h1 := (blue_band_sum_shift n a b).symm
  have h3 : ∑ z ∈ Finset.Ico a b, (blueV n z - blueV n (z + 1))
      = blueV n a - blueV n b :=
    blue_sum_Ico_diff (fun z => blueV n z) hab
  exact h1.trans (hfilter.symm.trans h3)
private lemma blue_sq_le_of_le_hz {n p : ℕ} (hn : 1 ≤ n) (hp : p ≤ blueHz n) :
    p ^ 2 ≤ n := by
  have hx0 : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by positivity
  have hle : (p : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) :=
    (Nat.le_floor_iff hx0).mp hp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (p : ℝ) ^ 2 ≤ ((n : ℝ) ^ (3 / 8 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  have hbase : ((n : ℝ) ^ (3 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 8 : ℝ)) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    congr 1
    norm_num
  have hmono : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hreal : (p : ℝ) ^ 2 ≤ (n : ℝ) := by
    calc
      (p : ℝ) ^ 2 ≤ ((n : ℝ) ^ (3 / 8 : ℝ)) ^ 2 := hsq
      _ = (n : ℝ) ^ (3 / 4 : ℝ) := hbase
      _ ≤ (n : ℝ) ^ (1 : ℝ) := hmono
      _ = (n : ℝ) := Real.rpow_one _
  exact_mod_cast hreal
private lemma blue_cube_gt_of_z1_lt {n p : ℕ} (hn : 1 ≤ n) (hp : blueZ1 n < p) :
    n < p ^ 3 := by
  have hx0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hfloor : blueZ1 n < p := hp
  have hreal : (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ) :=
    (Nat.floor_lt hx0).mp hfloor
  have hcube : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (p : ℝ) ^ (3 : ℕ) := by
    exact pow_lt_pow_left₀ hreal (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have hbase : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_num
  rw [hbase] at hcube
  exact_mod_cast hcube
private lemma blue_pow_eight_le_cube {n p : ℕ} (hn : 1 ≤ n) (hp : p ≤ blueHz n) :
    p ^ 8 ≤ n ^ 3 := by
  have hx0 : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by positivity
  have hle : (p : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) :=
    (Nat.le_floor_iff hx0).mp hp
  have hp8 : (p : ℝ) ^ (8 : ℕ) ≤ ((n : ℝ) ^ (3 / 8 : ℝ)) ^ (8 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hle 8
  have hbase : ((n : ℝ) ^ (3 / 8 : ℝ)) ^ (8 : ℕ) = (n : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 8 : ℝ)) 8,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_num
  rw [hbase] at hp8
  exact_mod_cast hp8
private lemma blue_gap_le_third_eventually :
    ∀ᶠ N : ℕ in Filter.atTop, RR.gap N ≤ (N : ℝ) / 3 := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop (2 : ℝ), Filter.eventually_ge_atTop 4]
    with N hNlog hN4
  unfold RR.gap
  have hNpos : 0 < (N : ℝ) := by positivity
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hLpow : (8 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNlog 3
    norm_num at h
    exact h
  rw [div_le_iff₀ (pow_pos hLpos 3)]
  have h3 : (3 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := by linarith
  have hNmul : (N : ℝ) * 3 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
    mul_le_mul_of_nonneg_left h3 hNpos.le
  nlinarith
private lemma blue_hz_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    blueHz n ≤ Nat.sqrt n := by
  refine Nat.le_sqrt'.mpr ?_
  exact blue_sq_le_of_le_hz hn le_rfl
private lemma blueZ1_le_hz {n : ℕ} (hn : 1 ≤ n) :
    blueZ1 n ≤ blueHz n := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  calc
    blueZ1 n = ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := rfl
    _ ≤ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ := Nat.floor_mono hle
    _ = blueHz n := rfl
private lemma blue_excess_le_abs_sum (n : ℕ) :
    blueExcess n ≤
      ∑ p ∈ blueBand n, |(blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)| := by
  unfold blueExcess
  refine Finset.sum_le_sum ?_
  intro p _
  exact max_le (abs_nonneg _) (le_abs_self _)
private lemma blueExcess_le_of_pointwise {n : ℕ} (C : ℝ) (e : ℕ → ℝ)
    (hC : 1 ≤ C)
    (h : ∀ p ∈ blueBand n,
      (blueHit n p : ℝ) ≤ C * (blueV n (p - 1) - blueV n p) + e p)
    (he : ∀ p ∈ blueBand n, 0 ≤ e p)
    (hZ : blueZ1 n ≤ blueHz n) :
    blueExcess n ≤
      (C - 1) * (blueV n (blueZ1 n) - blueV n (blueHz n)) +
        ∑ p ∈ blueBand n, e p := by
  unfold blueExcess
  have hle : ∑ p ∈ blueBand n,
        max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p))
      ≤ ∑ p ∈ blueBand n,
        ((C - 1) * (blueV n (p - 1) - blueV n p) + e p) := by
    refine Finset.sum_le_sum ?_
    intro p hp
    have hpP : p ∈ blueP ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ :=
      (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hp2 : 2 ≤ p := hpprime.two_le
    have hpsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
    have hd : 0 ≤ blueV n (p - 1) - blueV n p := by
      simpa [hpsub] using blueV_sub_nonneg n (p - 1)
    have hhit := h p hp
    have hsub : (blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)
        ≤ (C - 1) * (blueV n (p - 1) - blueV n p) + e p := by
      linarith [hhit]
    have hC0 : 0 ≤ C - 1 := by linarith
    have hprod : 0 ≤ (C - 1) * (blueV n (p - 1) - blueV n p) :=
      mul_nonneg hC0 hd
    have hrhs_nn : 0 ≤ (C - 1) * (blueV n (p - 1) - blueV n p) + e p := by
      linarith [hprod, he p hp]
    calc
      max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p))
          ≤ max 0 ((C - 1) * (blueV n (p - 1) - blueV n p) + e p) :=
            max_le_max le_rfl hsub
      _ = (C - 1) * (blueV n (p - 1) - blueV n p) + e p :=
            max_eq_right hrhs_nn
  have hsum_eq : ∑ p ∈ blueBand n,
        ((C - 1) * (blueV n (p - 1) - blueV n p) + e p)
      = (C - 1) * (∑ p ∈ blueBand n, (blueV n (p - 1) - blueV n p)) +
          ∑ p ∈ blueBand n, e p := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hV : (∑ p ∈ blueBand n, (blueV n (p - 1) - blueV n p))
      = blueV n (blueZ1 n) - blueV n (blueHz n) := by
    simpa only [blueBand] using blueV_telescope n (blueZ1 n) (blueHz n) hZ
  calc
    blueExcess n
        = ∑ p ∈ blueBand n,
            max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)) := rfl
    _ ≤ ∑ p ∈ blueBand n,
          ((C - 1) * (blueV n (p - 1) - blueV n p) + e p) := hle
    _ = (C - 1) * (∑ p ∈ blueBand n, (blueV n (p - 1) - blueV n p)) +
          ∑ p ∈ blueBand n, e p := hsum_eq
    _ = (C - 1) * (blueV n (blueZ1 n) - blueV n (blueHz n)) +
          ∑ p ∈ blueBand n, e p := by rw [hV]
private lemma blueP_succ_of_prime {p : ℕ} (hp : p.Prime) :
    blueP p = insert p (blueP (p - 1)) := by
  ext q
  simp only [blueP, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨h2, hle⟩, hq⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inr ⟨⟨h2, by omega⟩, hq⟩
    · exact Or.inl heq
  · rintro (rfl | ⟨⟨h2, hle⟩, hq⟩)
    · exact ⟨⟨hp.two_le, le_rfl⟩, hp⟩
    · exact ⟨⟨h2, by omega⟩, hq⟩
private lemma blue_filter_succ_of_prime_of_not_dvd {n p : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ n) :
    (blueP p).filter (fun q => ¬ q ∣ n)
      = insert p ((blueP (p - 1)).filter (fun q => ¬ q ∣ n)) := by
  rw [blueP_succ_of_prime hp, Finset.filter_insert, if_pos hpn]
private lemma blue_filter_succ_of_prime_of_dvd {n p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) :
    (blueP p).filter (fun q => ¬ q ∣ n)
      = (blueP (p - 1)).filter (fun q => ¬ q ∣ n) := by
  rw [blueP_succ_of_prime hp, Finset.filter_insert, if_neg (fun h => h hpn)]
private lemma blueV_succ_of_prime_of_not_dvd {n p : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ n) :
    blueV n p = blueV n (p - 1) * (1 - 2 / (p : ℝ)) := by
  have hnot : p ∉ (blueP (p - 1)).filter (fun q => ¬ q ∣ n) := by
    intro h
    have h1 : p ∈ blueP (p - 1) := (Finset.mem_filter.mp h).1
    have h2 : p ≤ p - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have hp1 : 1 ≤ p := hp.one_lt.le
    omega
  unfold blueV
  rw [blue_filter_succ_of_prime_of_not_dvd hp hpn, Finset.prod_insert hnot]
  ring
private lemma blueV_succ_of_prime_of_dvd {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    blueV n p = blueV n (p - 1) := by
  unfold blueV
  rw [blue_filter_succ_of_prime_of_dvd hp hpn]
private lemma blueV_step_of_prime_of_not_dvd {n p : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ n) :
    blueV n (p - 1) - blueV n p = blueV n (p - 1) * (2 / (p : ℝ)) := by
  rw [blueV_succ_of_prime_of_not_dvd hp hpn]
  ring
private lemma blue_drop_nonneg {n p : ℕ} (hp : p.Prime) :
    0 ≤ blueV n (p - 1) - blueV n p := by
  by_cases hpn : p ∣ n
  · rw [blueV_succ_of_prime_of_dvd hp hpn]
    simp
  · rw [blueV_step_of_prime_of_not_dvd hp hpn]
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    exact mul_nonneg (blueV_nonneg n (p - 1))
      (div_nonneg (by norm_num) (le_of_lt hp0))
private lemma blueHit_eq_zero_of_dvd {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    blueHit n p = 0 := by
  by_contra hne
  have hpos : 0 < blueHit n p := Nat.pos_of_ne_zero hne
  unfold blueHit at hpos
  rw [Finset.card_pos] at hpos
  obtain ⟨u, hu⟩ := hpos
  rw [Finset.mem_filter] at hu
  obtain ⟨huI, hcop, hmin⟩ := hu
  have hpdiv : p ∣ u * (n - u) := hmin ▸ Nat.minFac_dvd (u * (n - u))
  have hgcd : Nat.gcd u n = 1 := hcop
  have hun : u ≤ n := by
    have h2 : u ≤ (2 * n) / 3 := (Finset.mem_Icc.mp huI).2
    omega
  rcases hp.dvd_mul.mp hpdiv with hpu | hnu
  · have hg : p ∣ Nat.gcd u n := Nat.dvd_gcd hpu hpn
    rw [hgcd] at hg
    exact hp.not_dvd_one hg
  · have hpu : p ∣ u := by
      have hsub : p ∣ n - (n - u) := Nat.dvd_sub hpn hnu
      rwa [Nat.sub_sub_self hun] at hsub
    have hg : p ∣ Nat.gcd u n := Nat.dvd_gcd hpu hpn
    rw [hgcd] at hg
    exact hp.not_dvd_one hg
private lemma blue_factor_prime_of_hit_side {n p x q u : ℕ}
    (hn : 125 ≤ n) (hp : p.Prime) (hp_lo : blueZ1 n < p)
    (hp_hi : p ≤ blueHz n) (hxI : x ∈ blueI n)
    (hxdiv : x ∣ u * (n - u)) (hmin : (u * (n - u)).minFac = p)
    (hxq : x = p * q) : q.Prime ∧ p < q := by
  have hxpos : 0 < x := by
    have h := (Finset.mem_Icc.mp hxI).1
    omega
  have hxlt : x < n := by
    have h := (Finset.mem_Icc.mp hxI).2
    omega
  have hqpos : 0 < q := by
    by_contra hq
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.mul_zero] at hxq
    omega
  have hfactor_ge : ∀ r : ℕ, r.Prime → r ∣ q → p ≤ r := by
    intro r hr hrd
    have hrx : r ∣ x := by
      rw [hxq]
      exact dvd_mul_of_dvd_right hrd p
    have hrprod : r ∣ u * (n - u) := dvd_trans hrx hxdiv
    have hle := Nat.minFac_le_of_dvd hr.two_le hrprod
    omega
  have hq_ne_one : q ≠ 1 := by
    intro hq1
    have hxp : x = p := by simpa [hq1] using hxq
    have hn3p : n ≤ 3 * p := by
      have hlow := (Finset.mem_Icc.mp hxI).1
      omega
    have hp2n : p ^ 2 ≤ n := blue_sq_le_of_le_hz (by omega) hp_hi
    have hp_le_three : p ≤ 3 := by
      have hpp : p * p ≤ p * 3 := by
        calc
          p * p = p ^ 2 := by ring
          _ ≤ n := hp2n
          _ ≤ 3 * p := hn3p
          _ = p * 3 := by ring
      exact le_of_mul_le_mul_left hpp hp.pos
    omega
  have hqprime : q.Prime := by
    by_contra hqnot
    have hqminp : q.minFac.Prime := Nat.minFac_prime (by omega : q ≠ 1)
    have hp_le_min : p ≤ q.minFac := hfactor_ge q.minFac hqminp (Nat.minFac_dvd q)
    have hmin_sq : q.minFac ^ 2 ≤ q :=
      Nat.minFac_sq_le_self (by omega : 0 < q) hqnot
    have hp2q : p ^ 2 ≤ q :=
      le_trans (Nat.pow_le_pow_left hp_le_min 2) hmin_sq
    have hp3x : p ^ 3 ≤ x := by
      calc
        p ^ 3 = p * p ^ 2 := by ring
        _ ≤ p * q := Nat.mul_le_mul_left p hp2q
        _ = x := hxq.symm
    have hnx : n < p ^ 3 := blue_cube_gt_of_z1_lt (by omega) hp_lo
    omega
  have hpq_le : p ≤ q := hfactor_ge q hqprime (dvd_refl q)
  refine ⟨hqprime, lt_of_le_of_ne hpq_le ?_⟩
  intro hpq
  subst q
  have hn_le : n ≤ 3 * p ^ 2 := by
    have hlow := (Finset.mem_Icc.mp hxI).1
    have hxp : x = p * p := by simpa using hxq
    have hdiv :=
      (Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 3)).mp hlow
    norm_num at hdiv
    have hn3x : n ≤ 3 * x := by omega
    calc
      n ≤ 3 * x := hn3x
      _ = 3 * p ^ 2 := by rw [hxp]; ring
  have hpow8 : p ^ 8 ≤ n ^ 3 :=
    blue_pow_eight_le_cube (by omega) hp_hi
  have hn3 : n ^ 3 ≤ (3 * p ^ 2) ^ 3 := Nat.pow_le_pow_left hn_le 3
  have hcube : (3 * p ^ 2) ^ 3 = 27 * p ^ 6 := by ring
  have hp8le : p ^ 8 ≤ 27 * p ^ 6 := hpow8.trans (hn3.trans_eq hcube)
  have hmul : p ^ 2 * p ^ 6 ≤ 27 * p ^ 6 := by
    have hpow : p ^ 8 = p ^ 2 * p ^ 6 := by ring
    rwa [hpow] at hp8le
  have hp2le27 : p ^ 2 ≤ 27 :=
    le_of_mul_le_mul_right hmul (pow_pos hp.pos 6)
  have hp_le_five : p ≤ 5 := by
    by_contra hle
    have hp6 : 6 ≤ p := by omega
    have h36 : 6 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp6 2
    norm_num at h36
    omega
  have hp3le : p ^ 3 ≤ 5 ^ 3 := Nat.pow_le_pow_left hp_le_five 3
  norm_num at hp3le
  have hnp3 : n < p ^ 3 := blue_cube_gt_of_z1_lt (by omega) hp_lo
  omega
private lemma blue_prime_le_of_dvd_product {u n p y : ℕ}
    (hmin : (u * (n - u)).minFac = p) (hy : y ∣ u * (n - u)) :
    ∀ r ∈ y.primeFactors, p ≤ r := by
  intro r hr
  have hrprime : r.Prime := (Nat.mem_primeFactors.mp hr).1
  have hry : r ∣ y := (Nat.mem_primeFactors.mp hr).2.1
  have hrprod : r ∣ u * (n - u) := dvd_trans hry hy
  have hle := Nat.minFac_le_of_dvd hrprime.two_le hrprod
  omega
private lemma blue_minFac_mul_pq {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq_gt : p < q) (hmpos : 0 < m)
    (hrough : ∀ r ∈ m.primeFactors, p ≤ r) :
    ((p * q) * m).minFac = p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hmul_ne_one : (p * q) * m ≠ 1 := by
    intro h1
    have hpd : p ∣ (p * q) * m := ⟨q * m, by ring⟩
    rw [h1] at hpd
    exact hp.not_dvd_one hpd
  have hle : ((p * q) * m).minFac ≤ p := by
    have hpd : p ∣ (p * q) * m := ⟨q * m, by ring⟩
    exact Nat.minFac_le_of_dvd hp.two_le hpd
  have hge : p ≤ ((p * q) * m).minFac := by
    have hminprime : ((p * q) * m).minFac.Prime := Nat.minFac_prime hmul_ne_one
    have hmin_dvd : ((p * q) * m).minFac ∣ (p * q) * m := Nat.minFac_dvd _
    rcases (hminprime.dvd_mul.mp hmin_dvd) with hpq | hm
    · rcases (hminprime.dvd_mul.mp hpq) with hpp | hqq
      · have heq : ((p * q) * m).minFac = p :=
          (Nat.prime_dvd_prime_iff_eq hminprime hp).mp hpp
        omega
      · have heq : ((p * q) * m).minFac = q :=
          (Nat.prime_dvd_prime_iff_eq hminprime hq).mp hqq
        omega
    · have hmem : ((p * q) * m).minFac ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hminprime, hm, hmpos.ne'⟩
      exact hrough ((p * q) * m).minFac hmem
  exact le_antisymm hle hge
private lemma blue_rough_rank_le_two {n p m : ℕ} (hp : p.Prime)
    (hmpos : 0 < m) (hmn : m < n) (hncube : n < p ^ 3)
    (hrough : ∀ r ∈ m.primeFactors, p ≤ r) :
    m.primeFactorsList.length ≤ 2 := by
  by_contra hle
  have hlen : 3 ≤ m.primeFactorsList.length := by omega
  have hpow : p ^ m.primeFactorsList.length ≤ m := by
    calc
      p ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod := by
        apply List.pow_length_le_prod
        intro r hr
        obtain ⟨hrp, hrd⟩ := (Nat.mem_primeFactorsList hmpos.ne').mp hr
        exact hrough r (Nat.mem_primeFactors.mpr ⟨hrp, hrd, hmpos.ne'⟩)
      _ = m := Nat.prod_primeFactorsList hmpos.ne'
  have hp3le : p ^ 3 ≤ p ^ m.primeFactorsList.length :=
    Nat.pow_le_pow_right hp.pos hlen
  omega
private lemma blue_rough_rank_eq_one_or_two {n p m : ℕ} (hp : p.Prime)
    (hm2 : 2 ≤ m) (hmn : m < n) (hncube : n < p ^ 3)
    (hrough : ∀ r ∈ m.primeFactors, p ≤ r) :
    m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2 := by
  have hle := blue_rough_rank_le_two hp (by omega) hmn hncube hrough
  have hne : m.primeFactorsList.length ≠ 0 := by
    rw [Ne, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil]
    omega
  omega
private lemma blueRoughRowCoprime_card_eq_prime_add_composite (n p : ℕ) :
    (blueRoughRowCoprime n p).card =
      (blueRoughRowPrime n p).card + (blueRoughRowComposite n p).card := by
  classical
  symm
  unfold blueRoughRowPrime blueRoughRowComposite
  exact Finset.card_filter_add_card_filter_not
    (s := blueRoughRowCoprime n p) (p := fun q => (n - p * q).Prime)
private lemma blue_hit_le_two_hitRow {n p : ℕ} (hn : 125 ≤ n) (he : Even n)
    (hp : p.Prime) (hp_lo : blueZ1 n < p) (hp_hi : p ≤ blueHz n) :
    blueHit n p ≤ 2 * (blueHitRow n p).card := by
  classical
  let H : Finset ℕ :=
    (blueI n).filter
      (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p)
  let T : Finset (Bool × ℕ) :=
    (Finset.univ : Finset Bool) ×ˢ blueHitRow n p
  let f : ℕ → Bool × ℕ := fun u =>
    if p ∣ u then (false, u / p) else (true, (n - u) / p)
  have hmap : ∀ u ∈ H, f u ∈ T := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨huI, hcop, hmin⟩ := hu
    have huln : u < n := by
      have h := (Finset.mem_Icc.mp huI).2
      omega
    have hu_le_n : u ≤ n := le_of_lt huln
    have hpdiv : p ∣ u * (n - u) := hmin ▸ Nat.minFac_dvd _
    simp only [T, Finset.mem_product, Finset.mem_univ, true_and]
    by_cases hpu : p ∣ u
    · have hxq : u = p * (u / p) := (Nat.mul_div_cancel' hpu).symm
      have hfu : f u = (false, u / p) := by simp [f, hpu]
      rw [hfu]
      have hfactor := blue_factor_prime_of_hit_side hn hp hp_lo hp_hi
        huI (dvd_mul_right u (n - u)) hmin hxq
      have hq_lt : u / p < n := by
        have hle := Nat.div_le_self u p
        omega
      have hqcop : (u / p).Coprime n := by
        have hqd : u / p ∣ u := ⟨p, hxq.trans (Nat.mul_comm p (u / p))⟩
        exact Nat.Coprime.of_dvd_left hqd hcop
      rw [blueHitRow, Finset.mem_filter, blueRoughRowCoprime,
        Finset.mem_filter, blueRoughRow,
        Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨⟨hq_lt, hfactor.1, hfactor.2, ?_, ?_⟩, hqcop⟩, ?_⟩
      · rw [← hxq]
        exact huI
      · have hydiv : n - p * (u / p) ∣ u * (n - u) := by
          rw [← hxq]
          exact dvd_mul_of_dvd_right (dvd_refl (n - u)) u
        exact blue_prime_le_of_dvd_product hmin hydiv
      · rw [← hxq]
        exact hcop
    · have hnu : p ∣ n - u := by
        rcases hp.dvd_mul.mp hpdiv with h | h
        · exact False.elim (hpu h)
        · exact h
      have hxq : n - u = p * ((n - u) / p) := (Nat.mul_div_cancel' hnu).symm
      have hnuI : n - u ∈ blueI n := blueI_symm he huI
      have hfu : f u = (true, (n - u) / p) := by simp [f, hpu]
      rw [hfu]
      have hfactor := blue_factor_prime_of_hit_side hn hp hp_lo hp_hi
        hnuI (dvd_mul_of_dvd_right (dvd_refl (n - u)) u) hmin hxq
      have hcopnu : (n - u).Coprime n :=
        (Nat.coprime_self_sub_left hu_le_n).mpr hcop
      have hqcop : ((n - u) / p).Coprime n := by
        have hqd : (n - u) / p ∣ n - u :=
          ⟨p, hxq.trans (Nat.mul_comm p ((n - u) / p))⟩
        exact Nat.Coprime.of_dvd_left hqd hcopnu
      have hq_lt : (n - u) / p < n := by
        have hle := Nat.div_le_self (n - u) p
        have hupos : 0 < u := by
          have hlow := (Finset.mem_Icc.mp huI).1
          omega
        have hsub_lt : n - u < n := Nat.sub_lt (by omega) hupos
        omega
      rw [blueHitRow, Finset.mem_filter, blueRoughRowCoprime,
        Finset.mem_filter, blueRoughRow,
        Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨⟨hq_lt, hfactor.1, hfactor.2, ?_, ?_⟩, hqcop⟩, ?_⟩
      · rw [← hxq]
        exact hnuI
      · have hsub : n - p * ((n - u) / p) = u := by
          rw [← hxq]
          omega
        rw [hsub]
        exact blue_prime_le_of_dvd_product hmin (dvd_mul_right u (n - u))
      · rw [← hxq]
        exact hcopnu
  have hinj : Set.InjOn f H := by
    intro u hu v hv heq
    change u ∈ H at hu
    change v ∈ H at hv
    rw [Finset.mem_filter] at hu hv
    obtain ⟨huI, hcopu, hminu⟩ := hu
    obtain ⟨hvI, hcopv, hminv⟩ := hv
    have hu_le_n : u ≤ n := by
      have h := (Finset.mem_Icc.mp huI).2
      omega
    have hv_le_n : v ≤ n := by
      have h := (Finset.mem_Icc.mp hvI).2
      omega
    have hpu_prod : p ∣ u * (n - u) := hminu ▸ Nat.minFac_dvd _
    have hpv_prod : p ∣ v * (n - v) := hminv ▸ Nat.minFac_dvd _
    by_cases hpu : p ∣ u <;> by_cases hpv : p ∣ v
    · have hq : u / p = v / p := by
        simpa [f, hpu, hpv] using heq
      calc
        u = p * (u / p) := (Nat.mul_div_cancel' hpu).symm
        _ = p * (v / p) := by rw [hq]
        _ = v := Nat.mul_div_cancel' hpv
    · simp [f, hpu, hpv] at heq
    · simp [f, hpu, hpv] at heq
    · have hnu : p ∣ n - u := by
        rcases hp.dvd_mul.mp hpu_prod with h | h
        · exact False.elim (hpu h)
        · exact h
      have hnv : p ∣ n - v := by
        rcases hp.dvd_mul.mp hpv_prod with h | h
        · exact False.elim (hpv h)
        · exact h
      have hq : (n - u) / p = (n - v) / p := by
        simpa [f, hpu, hpv] using heq
      have hsub : n - u = n - v := by
        calc
          n - u = p * ((n - u) / p) := (Nat.mul_div_cancel' hnu).symm
          _ = p * ((n - v) / p) := by rw [hq]
          _ = n - v := Nat.mul_div_cancel' hnv
      omega
  have hcard := Finset.card_le_card_of_injOn f hmap hinj
  have hT : T.card = 2 * (blueHitRow n p).card := by
    simp [T]
  change H.card ≤ 2 * (blueHitRow n p).card
  exact hcard.trans_eq hT
private lemma blue_hit_le_two_roughRowCoprime {n p : ℕ} (hn : 125 ≤ n) (he : Even n)
    (hp : p.Prime) (hp_lo : blueZ1 n < p) (hp_hi : p ≤ blueHz n) :
    blueHit n p ≤ 2 * (blueRoughRowCoprime n p).card := by
  refine (blue_hit_le_two_hitRow hn he hp hp_lo hp_hi).trans ?_
  exact Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)
private lemma blue_hitRow_props {n p q : ℕ} (hq : q ∈ blueHitRow n p) :
    q.Prime ∧ p < q ∧ p * q ∈ blueI n ∧
      q.Coprime n ∧ (p * q).Coprime n ∧
      ∀ r ∈ (n - p * q).primeFactors, p ≤ r := by
  rw [blueHitRow, Finset.mem_filter, blueRoughRowCoprime, Finset.mem_filter,
    blueRoughRow, Finset.mem_filter, Finset.mem_range] at hq
  obtain ⟨⟨⟨hq_lt, hqprime, hq_gt, hpqI, hrough⟩, hqcop⟩, hpqcop⟩ := hq
  exact ⟨hqprime, hq_gt, hpqI, hqcop, hpqcop, hrough⟩
private lemma blueHitRow_avoid_primes {n p q r : ℕ} (he : Even n) (hp : 0 < p)
    (hq : q ∈ blueHitRow n p)
    (hr : r.Prime) (hrp : r < p) :
    ¬ r ∣ q ∧ ¬ r ∣ (n - p * q) := by
  obtain ⟨hqprime, hq_gt, hpqI, hqcop, hpqcop, hrough⟩ := blue_hitRow_props hq
  have hq_pos : 0 < q := hqprime.pos
  constructor
  · intro hdvd
    have hmem : r ∈ q.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hdvd, hq_pos.ne'⟩
    rw [hqprime.primeFactors] at hmem
    rw [Finset.mem_singleton] at hmem
    subst r
    omega
  · intro hdvd
    have hmI : n - p * q ∈ blueI n := blueI_symm he hpqI
    have hpq2 : 2 ≤ p * q := by
      have hp1 : 1 ≤ p := hp
      have hm := Nat.mul_le_mul hp1 hqprime.two_le
      omega
    have hpos : 0 < n - p * q := by
      have hup : p * q ≤ (2 * n) / 3 := (Finset.mem_Icc.mp hpqI).2
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)] at hup
      have hn3 : 3 ≤ n := by omega
      have hlow := (Finset.mem_Icc.mp hmI).1
      have hmin : 1 ≤ (n + 2) / 3 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
        omega
      omega
    have hmem : r ∈ (n - p * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hdvd, hpos.ne'⟩
    have hge := hrough r hmem
    omega
private lemma blueHitRowAux_card_eq_bjsSieve (n p : ℕ) :
    ((blueHitRowAux n p).card : ℝ) =
      BlueFareyBjs.sieveSum (blueHitRowAuxBase n p) (fun _ => (1 : ℝ))
        (blueSievePrimes p) (blueTwoResidueBad n p) := by
  classical
  unfold BlueFareyBjs.sieveSum
  have hfilter :
      (blueHitRowAuxBase n p).filter
          (fun q => ∀ r ∈ blueSievePrimes p,
            ¬ blueTwoResidueBad n p r q) =
        blueHitRowAux n p := by
    ext q
    simp only [blueHitRowAuxBase, blueHitRowAux, blueTwoResidueBad,
      blueSievePrimes,
      Finset.mem_filter, Finset.mem_Icc, not_or]
    tauto
  rw [hfilter]
  simp [Finset.sum_const]

private lemma blueHitRowAux_card_le_of_bjsStageBounds {n p : ℕ}
    (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ q ∈ L, q ∈ blueSievePrimes p) (a : ℕ → ℝ)
    (C : ℝ) (err : ℕ → ℝ)
    (hstage : ∀ j, j ≤ L.length →
      (-1 : ℝ) ^ j *
          BlueFareyBjs.switchStageMass (blueHitRowAuxBase n p)
            (fun _ => (1 : ℝ)) (blueSievePrimes p)
            (blueTwoResidueBad n p) L j ≤
        (-1 : ℝ) ^ j *
          (C * BlueFareyBjs.switchNormalizedMain a L.length j) + err j) :
    ((blueHitRowAux n p).card : ℝ) ≤
      C + ∑ j ∈ Finset.range (L.length + 1), err j := by
  rw [blueHitRowAux_card_eq_bjsSieve]
  exact BlueFareyBjs.sieveSum_le_of_normalized_stage_bounds
    (blueHitRowAuxBase n p) (fun _ => (1 : ℝ))
    (blueSievePrimes p) (blueTwoResidueBad n p)
    L hnd hL a C err hstage

private lemma blueHitRow_sub_aux {n p : ℕ} (he : Even n) (hp : 0 < p) :
    blueHitRow n p ⊆ blueHitRowAux n p := by
  intro q hq
  obtain ⟨hqprime, hq_gt, hpqI, hqcop, hpqcop, hrough⟩ := blue_hitRow_props hq
  rw [blueHitRowAux, Finset.mem_filter]
  refine ⟨?hmem, hqcop, hpqcop, hq_gt, ?havoid⟩
  · rw [Finset.mem_Icc]
    exact (blue_mem_I_iff_quot hp).mp hpqI
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrI, hrprime⟩
    rcases Finset.mem_Icc.mp hrI with ⟨hr2, hrle⟩
    exact blueHitRow_avoid_primes he hp hq hrprime (by omega)
private lemma blueHitRow_card_le_aux {n p : ℕ} (he : Even n) (hp : 0 < p) :
    (blueHitRow n p).card ≤ (blueHitRowAux n p).card :=
  Finset.card_le_card (blueHitRow_sub_aux (n := n) (p := p) he hp)

private lemma blue_hit_le_two_mul_aux {n p : ℕ} (hn : 125 ≤ n) (he : Even n)
    (hp : p.Prime) (hp_lo : blueZ1 n < p) (hp_hi : p ≤ blueHz n) :
    blueHit n p ≤ 2 * (blueHitRowAux n p).card := by
  exact (blue_hit_le_two_hitRow hn he hp hp_lo hp_hi).trans
    (Nat.mul_le_mul_left 2 (blueHitRow_card_le_aux he hp.pos))

private lemma blue_hit_le_two_mul_of_bjsStageBounds {n p : ℕ}
    (hn : 125 ≤ n) (he : Even n) (hp : p.Prime)
    (hp_lo : blueZ1 n < p) (hp_hi : p ≤ blueHz n)
    (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ q ∈ L, q ∈ blueSievePrimes p) (a : ℕ → ℝ)
    (C : ℝ) (err : ℕ → ℝ)
    (hstage : ∀ j, j ≤ L.length →
      (-1 : ℝ) ^ j *
          BlueFareyBjs.switchStageMass (blueHitRowAuxBase n p)
            (fun _ => (1 : ℝ)) (blueSievePrimes p)
            (blueTwoResidueBad n p) L j ≤
        (-1 : ℝ) ^ j *
          (C * BlueFareyBjs.switchNormalizedMain a L.length j) + err j) :
    (blueHit n p : ℝ) ≤
      2 * (C + ∑ j ∈ Finset.range (L.length + 1), err j) := by
  have hnat := blue_hit_le_two_mul_aux hn he hp hp_lo hp_hi
  have hhit : (blueHit n p : ℝ) ≤
      2 * ((blueHitRowAux n p).card : ℝ) := by
    exact_mod_cast hnat
  have haux := blueHitRowAux_card_le_of_bjsStageBounds
    L hnd hL a C err hstage
  exact hhit.trans (mul_le_mul_of_nonneg_left haux (by norm_num))

private lemma blue_hit_le_drop_add_of_bjsStageBounds {n p : ℕ}
    (hn : 125 ≤ n) (he : Even n) (hp : p.Prime)
    (hp_lo : blueZ1 n < p) (hp_hi : p ≤ blueHz n)
    (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ q ∈ L, q ∈ blueSievePrimes p) (a : ℕ → ℝ)
    (err : ℕ → ℝ)
    (hstage : ∀ j, j ≤ L.length →
      (-1 : ℝ) ^ j *
          BlueFareyBjs.switchStageMass (blueHitRowAuxBase n p)
            (fun _ => (1 : ℝ)) (blueSievePrimes p)
            (blueTwoResidueBad n p) L j ≤
        (-1 : ℝ) ^ j *
          (((blueV n (p - 1) - blueV n p) / 2) *
            BlueFareyBjs.switchNormalizedMain a L.length j) + err j) :
    (blueHit n p : ℝ) ≤
      (blueV n (p - 1) - blueV n p) +
        2 * (∑ j ∈ Finset.range (L.length + 1), err j) := by
  have h := blue_hit_le_two_mul_of_bjsStageBounds
    hn he hp hp_lo hp_hi L hnd hL a
    ((blueV n (p - 1) - blueV n p) / 2) err hstage
  calc
    (blueHit n p : ℝ) ≤
        2 * (((blueV n (p - 1) - blueV n p) / 2) +
          ∑ j ∈ Finset.range (L.length + 1), err j) := h
    _ = (blueV n (p - 1) - blueV n p) +
          2 * (∑ j ∈ Finset.range (L.length + 1), err j) := by ring

private lemma blueConclusion_of_bjsStageBounds {n : ℕ}
    (hn : 125 ≤ n) (he : Even n)
    (L : ℕ → List ℕ) (a : ℕ → ℕ → ℝ) (err : ℕ → ℕ → ℝ)
    (hnd : ∀ p ∈ blueBand n, (L p).Nodup)
    (hL : ∀ p ∈ blueBand n, ∀ q ∈ L p, q ∈ blueSievePrimes p)
    (hstage : ∀ p ∈ blueBand n, ∀ j, j ≤ (L p).length →
      (-1 : ℝ) ^ j *
          BlueFareyBjs.switchStageMass (blueHitRowAuxBase n p)
            (fun _ => (1 : ℝ)) (blueSievePrimes p)
            (blueTwoResidueBad n p) (L p) j ≤
        (-1 : ℝ) ^ j *
          (((blueV n (p - 1) - blueV n p) / 2) *
            BlueFareyBjs.switchNormalizedMain (a p) (L p).length j) +
          err p j)
    (herr : ∀ p ∈ blueBand n, ∀ j ≤ (L p).length, 0 ≤ err p j)
    (hbudget :
      (∑ p ∈ blueBand n,
          2 * (∑ j ∈ Finset.range ((L p).length + 1), err p j)) ≤
        (1 / 10 : ℝ) * blueV n (blueZ2 n)) :
    blueConclusion n := by
  let e : ℕ → ℝ := fun p =>
    2 * (∑ j ∈ Finset.range ((L p).length + 1), err p j)
  have hpoint : ∀ p ∈ blueBand n,
      (blueHit n p : ℝ) ≤
        (1 : ℝ) * (blueV n (p - 1) - blueV n p) + e p := by
    intro p hp
    have hpP : p ∈ blueP (blueHz n) := (Finset.mem_filter.mp hp).1
    have hpPrime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hp_lo : blueZ1 n < p := (Finset.mem_filter.mp hp).2
    have hp_hi : p ≤ blueHz n :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
    have h := blue_hit_le_drop_add_of_bjsStageBounds
      hn he hpPrime hp_lo hp_hi (L p) (hnd p hp)
      (hL p hp) (a p) (err p) (hstage p hp)
    simpa [e] using h
  have he_nonneg : ∀ p ∈ blueBand n, 0 ≤ e p := by
    intro p hp
    dsimp [e]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj =>
      herr p hp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hZ : blueZ1 n ≤ blueHz n := blueZ1_le_hz (by omega)
  have hex := blueExcess_le_of_pointwise (n := n) 1 e (by norm_num)
    hpoint he_nonneg hZ
  unfold blueConclusion
  calc
    blueExcess n ≤
        ((1 : ℝ) - 1) * (blueV n (blueZ1 n) - blueV n (blueHz n)) +
          ∑ p ∈ blueBand n, e p := hex
    _ = ∑ p ∈ blueBand n, e p := by ring
    _ ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n) := hbudget

private lemma blue_frozenStatement_of_bjsStageBounds
    (h : ∃ N₀ : ℕ, 125 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n →
      ∃ (L : ℕ → List ℕ) (a err : ℕ → ℕ → ℝ),
        (∀ p ∈ blueBand n, (L p).Nodup) ∧
        (∀ p ∈ blueBand n, ∀ q ∈ L p, q ∈ blueSievePrimes p) ∧
        (∀ p ∈ blueBand n, ∀ j, j ≤ (L p).length →
          (-1 : ℝ) ^ j *
              BlueFareyBjs.switchStageMass (blueHitRowAuxBase n p)
                (fun _ => (1 : ℝ)) (blueSievePrimes p)
                (blueTwoResidueBad n p) (L p) j ≤
            (-1 : ℝ) ^ j *
              (((blueV n (p - 1) - blueV n p) / 2) *
                BlueFareyBjs.switchNormalizedMain (a p) (L p).length j) +
              err p j) ∧
        (∀ p ∈ blueBand n, ∀ j, j ≤ (L p).length → 0 ≤ err p j) ∧
        (∑ p ∈ blueBand n,
          2 * (∑ j ∈ Finset.range ((L p).length + 1), err p j)) ≤
          (1 / 10 : ℝ) * blueV n (blueZ2 n)) :
    blueFrozenStatement := by
  rcases h with ⟨N₀, hN, hmain⟩
  refine ⟨N₀, by omega, fun n hn he => ?_⟩
  obtain ⟨L, a, err, hnd, hL, hst, herr, hbud⟩ := hmain n hn he
  exact blueConclusion_of_bjsStageBounds (by omega) he
    L a err hnd hL hst herr hbud

private lemma blueHitRowAux_sub_range {n p : ℕ} :
    blueHitRowAux n p ⊆ Finset.range (blueQhi n p + 1) := by
  intro q hq
  rcases Finset.mem_filter.mp hq with ⟨hqIcc, hrest⟩
  rcases Finset.mem_Icc.mp hqIcc with ⟨hlo, hhi⟩
  rw [Finset.mem_range]
  omega
private lemma blueHitRowAux_card_le_Qhi {n p : ℕ} :
    (blueHitRowAux n p).card ≤ blueQhi n p + 1 := by
  have h := Finset.card_le_card (blueHitRowAux_sub_range (n := n) (p := p))
  simpa using h
private lemma blueHitRow_card_le_Qhi {n p : ℕ} (he : Even n) (hp : 0 < p) :
    (blueHitRow n p).card ≤ blueQhi n p + 1 :=
  (blueHitRow_card_le_aux (n := n) (p := p) he hp).trans
    (blueHitRowAux_card_le_Qhi (n := n) (p := p))
private lemma blueHitRowAux_card_le_twoResidueSieve
    {n p R : ℕ} (hn : 0 < n) (he : Even n) (hp : p.Prime) (hR : 2 ≤ R) :
    (blueHitRowAux n p).card ≤ (blueTwoResidueT n p).card ∧
      ((blueTwoResidueT n p).card : ℝ) ≤
        ((blueQhi n p - blueQlo n p + 1 : ℕ) : ℝ) / blueSieveZ n p R +
          ((R : ℝ) * (1 + Real.log (R : ℝ))) ^ 2 := by
  classical
  let M := blueQhi n p - blueQlo n p + 1
  have hP : ∀ r ∈ blueSievePrimes p, r.Prime ∧ ¬ r ∣ p := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrI, hrprime⟩
    rcases Finset.mem_Icc.mp hrI with ⟨hr2, hrle⟩
    refine ⟨hrprime, ?_⟩
    intro hdiv
    rcases hp.eq_one_or_self_of_dvd r hdiv with rfl | rfl <;> omega
  have hmap : ∀ q ∈ blueHitRowAux n p,
      q - blueQlo n p ∈ blueTwoResidueT n p := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqIcc, hqcop, hpqcop, hpqgt, havoid⟩
    rcases Finset.mem_Icc.mp hqIcc with ⟨hlo, hhi⟩
    rw [blueTwoResidueT]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrI, hrprime⟩
      rcases Finset.mem_Icc.mp hrI with ⟨hr2, hrle⟩
      have hrlt : r < p := by omega
      have ha := havoid r hr
      have hqi : blueQlo n p + (q - blueQlo n p) = q :=
        Nat.add_sub_of_le hlo
      have hx : p * blueQlo n p + p * (q - blueQlo n p) = p * q := by
        rw [← Nat.mul_add, hqi]
      constructor
      · rw [hx]
        intro hdvd
        rcases hrprime.dvd_mul.mp hdvd with hrp | hrq
        · exfalso
          rcases hp.eq_one_or_self_of_dvd r hrp with rfl | rfl <;> omega
        · exact ha.1 hrq
      · intro hmod
        have hpqI : p * q ∈ blueI n :=
          (blue_mem_I_iff_quot hp.pos).mpr ⟨hlo, hhi⟩
        have hpq_le_n : p * q ≤ n := by
          have hle := (Finset.mem_Icc.mp hpqI).2
          omega
        have hmodeq : Nat.ModEq r (p * q) n := by
          rw [Nat.ModEq, ← hx]
          exact hmod
        have hdvd : r ∣ n - p * q :=
          (Nat.modEq_iff_dvd' hpq_le_n).mp hmodeq
        exact ha.2 hdvd
  have hinj : Set.InjOn (fun q : ℕ => q - blueQlo n p)
      (blueHitRowAux n p) := by
    intro q hq q' hq' heq
    have hlo : blueQlo n p ≤ q :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hlo' : blueQlo n p ≤ q' :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
    simp only at heq
    omega
  have hcard := Finset.card_le_card_of_injOn
    (fun q : ℕ => q - blueQlo n p) hmap hinj
  have hsieve := Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
    n (p * blueQlo n p) p M R hn he hp.pos hR
    (blueSievePrimes p) hP
  have hreal : ((blueTwoResidueT n p).card : ℝ) ≤
      (M : ℝ) / blueSieveZ n p R +
        ((R : ℝ) * (1 + Real.log (R : ℝ))) ^ 2 := by
    simpa only [M, blueTwoResidueT, blueSieveZ, blueSieveDivisors,
      blueSieveMu, blueSievePrimes] using hsieve.1
  exact ⟨hcard, hreal⟩
private lemma blueExcess_le_of_aux_bound {n : ℕ} (hn : 125 ≤ n) (he : Even n)
    (C : ℝ) (e : ℕ → ℝ) (hC : 1 ≤ C)
    (h : ∀ p ∈ blueBand n,
      ((2 * (blueHitRowAux n p).card : ℕ) : ℝ) ≤
        C * (blueV n (p - 1) - blueV n p) + e p)
    (he0 : ∀ p ∈ blueBand n, 0 ≤ e p) :
    blueExcess n ≤
      (C - 1) * (blueV n (blueZ1 n) - blueV n (blueHz n)) +
        ∑ p ∈ blueBand n, e p := by
  have hpoint : ∀ p ∈ blueBand n,
      (blueHit n p : ℝ) ≤ C * (blueV n (p - 1) - blueV n p) + e p := by
    intro p hp
    have hpP : p ∈ blueP (blueHz n) := (Finset.mem_filter.mp hp).1
    have hpLo : blueZ1 n < p := (Finset.mem_filter.mp hp).2
    have hpIcc : p ∈ Finset.Icc 2 (blueHz n) := (Finset.mem_filter.mp hpP).1
    have hpPrime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hpHi : p ≤ blueHz n := (Finset.mem_Icc.mp hpIcc).2
    have hbase := blue_hit_le_two_hitRow hn he hpPrime hpLo hpHi
    have haux := blueHitRow_card_le_aux (n := n) (p := p) he hpPrime.pos
    have hle : blueHit n p ≤ 2 * (blueHitRowAux n p).card :=
      hbase.trans (Nat.mul_le_mul_left 2 haux)
    calc
      (blueHit n p : ℝ)
          ≤ ((2 * (blueHitRowAux n p).card : ℕ) : ℝ) := by
              exact Nat.cast_le.mpr hle
      _ ≤ C * (blueV n (p - 1) - blueV n p) + e p := h p hp
  exact blueExcess_le_of_pointwise C e hC hpoint he0 (blueZ1_le_hz (by omega))
private lemma blueExcess_le_of_twoResidueSelberg {n : ℕ}
    (hn : 125 ≤ n) (he : Even n) (R : ℕ → ℕ)
    (hR : ∀ p ∈ blueBand n, 2 ≤ R p) :
    blueExcess n ≤
      ∑ p ∈ blueBand n,
        2 * (((blueQhi n p - blueQlo n p + 1 : ℕ) : ℝ) /
            blueSieveZ n p (R p) +
          ((R p : ℝ) * (1 + Real.log (R p : ℝ))) ^ 2) := by
  classical
  let e : ℕ → ℝ := fun p =>
    2 * (((blueQhi n p - blueQlo n p + 1 : ℕ) : ℝ) /
        blueSieveZ n p (R p) +
      ((R p : ℝ) * (1 + Real.log (R p : ℝ))) ^ 2)
  have he0 : ∀ p ∈ blueBand n, 0 ≤ e p := by
    intro p hp
    have hpP : p ∈ blueP (blueHz n) := (Finset.mem_filter.mp hp).1
    have hpPrime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hs := blueHitRowAux_card_le_twoResidueSieve
      (n := n) (p := p) (R := R p) (by omega) he hpPrime (hR p hp)
    have hT0 : (0 : ℝ) ≤ ((blueTwoResidueT n p).card : ℝ) := Nat.cast_nonneg _
    have hmain0 :
        0 ≤ ((blueQhi n p - blueQlo n p + 1 : ℕ) : ℝ) /
            blueSieveZ n p (R p) +
          ((R p : ℝ) * (1 + Real.log (R p : ℝ))) ^ 2 :=
      hT0.trans hs.2
    exact mul_nonneg (by norm_num) hmain0
  have hpoint : ∀ p ∈ blueBand n,
      ((2 * (blueHitRowAux n p).card : ℕ) : ℝ) ≤
        (1 : ℝ) * (blueV n (p - 1) - blueV n p) + e p := by
    intro p hp
    have hpP : p ∈ blueP (blueHz n) := (Finset.mem_filter.mp hp).1
    have hpPrime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hs := blueHitRowAux_card_le_twoResidueSieve
      (n := n) (p := p) (R := R p) (by omega) he hpPrime (hR p hp)
    have hcard : ((blueHitRowAux n p).card : ℝ) ≤
        ((blueQhi n p - blueQlo n p + 1 : ℕ) : ℝ) /
            blueSieveZ n p (R p) +
          ((R p : ℝ) * (1 + Real.log (R p : ℝ))) ^ 2 :=
      (Nat.cast_le.mpr hs.1).trans hs.2
    have hdouble :
        ((2 * (blueHitRowAux n p).card : ℕ) : ℝ) ≤ e p := by
      dsimp only [e]
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hcard (by norm_num)
    have hdrop : 0 ≤ blueV n (p - 1) - blueV n p := blue_drop_nonneg hpPrime
    have hzero : 0 ≤ (1 : ℝ) * (blueV n (p - 1) - blueV n p) := by
      simpa using hdrop
    linarith
  simpa only [e, sub_self, zero_mul, zero_add] using
    blueExcess_le_of_aux_bound hn he 1 e (by norm_num) hpoint he0
private lemma blueExcess_le_auxExcess {n : ℕ} (hn : 125 ≤ n) (he : Even n) :
    blueExcess n ≤ blueAuxExcess n := by
  unfold blueExcess blueAuxExcess
  refine Finset.sum_le_sum ?_
  intro p hp
  have hpP : p ∈ blueP (blueHz n) := (Finset.mem_filter.mp hp).1
  have hpLo : blueZ1 n < p := (Finset.mem_filter.mp hp).2
  have hpIcc : p ∈ Finset.Icc 2 (blueHz n) := (Finset.mem_filter.mp hpP).1
  have hpPrime : p.Prime := (Finset.mem_filter.mp hpP).2
  have hpHi : p ≤ blueHz n := (Finset.mem_Icc.mp hpIcc).2
  have hbase := blue_hit_le_two_hitRow hn he hpPrime hpLo hpHi
  have haux := blueHitRow_card_le_aux (n := n) (p := p) he hpPrime.pos
  have hmul : 2 * (blueHitRow n p).card ≤ 2 * (blueHitRowAux n p).card :=
    Nat.mul_le_mul_left 2 haux
  have hleNat : blueHit n p ≤ 2 * (blueHitRowAux n p).card :=
    hbase.trans hmul
  have hle : (blueHit n p : ℝ) ≤ ((2 * (blueHitRowAux n p).card : ℕ) : ℝ) := by
    exact_mod_cast hleNat
  have hsub : (blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)
      ≤ ((2 * (blueHitRowAux n p).card : ℕ) : ℝ) -
          (blueV n (p - 1) - blueV n p) := by
    linarith [hle]
  exact max_le_max le_rfl hsub
private lemma blue_frozenStatement_of_auxExcess
    (h : ∃ N₁ : ℕ, 125 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n →
      blueAuxExcess n ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n)) :
    blueFrozenStatement := by
  obtain ⟨N₁, hN₁, hmain⟩ := h
  refine ⟨N₁, le_trans (by omega : 64 ≤ (125 : ℕ)) hN₁, fun n hn he => ?_⟩
  have hn125 : 125 ≤ n := le_trans hN₁ hn
  unfold blueConclusion
  exact (blueExcess_le_auxExcess hn125 he).trans (hmain n hn he)
private lemma blue_two_hitRow_le_hit {n p : ℕ} (hn : 125 ≤ n) (he : Even n)
    (hp : p.Prime) (hp_lo : blueZ1 n < p) (hp_hi : p ≤ blueHz n) :
    2 * (blueHitRow n p).card ≤ blueHit n p := by
  classical
  let H : Finset ℕ :=
    (blueI n).filter
      (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p)
  let T : Finset (Bool × ℕ) :=
    (Finset.univ : Finset Bool) ×ˢ blueHitRow n p
  let g : Bool × ℕ → ℕ := fun z =>
    if z.1 then n - p * z.2 else p * z.2
  have hgmap : ∀ z ∈ T, g z ∈ H := by
    intro z hz
    rcases z with ⟨b, q⟩
    change (b, q) ∈ T at hz
    simp only [T, Finset.mem_product, Finset.mem_univ, true_and] at hz
    obtain ⟨hqprime, hq_gt, hpqI, hqcop, hpqcop, hrough⟩ := blue_hitRow_props hz
    have hpq_le_n : p * q ≤ n := by
      have h := (Finset.mem_Icc.mp hpqI).2
      omega
    have hmI : n - p * q ∈ blueI n := blueI_symm he hpqI
    have hmpos : 0 < n - p * q := by
      have h := (Finset.mem_Icc.mp hmI).1
      omega
    have hpq_mem : p * q ∈ H := by
      rw [Finset.mem_filter]
      refine ⟨hpqI, hpqcop, ?_⟩
      exact blue_minFac_mul_pq hp hqprime hq_gt hmpos hrough
    have hnpq_mem : n - p * q ∈ H := by
      rw [Finset.mem_filter]
      refine ⟨hmI, ?_, ?_⟩
      · exact (Nat.coprime_self_sub_left hpq_le_n).mpr hpqcop
      · have hmin := blue_minFac_mul_pq hp hqprime hq_gt hmpos hrough
        have hnv : n - (n - p * q) = p * q := Nat.sub_sub_self hpq_le_n
        rw [hnv, Nat.mul_comm]
        exact hmin
    by_cases hbt : b = true
    · simp only [g, hbt]
      exact hnpq_mem
    · have hbf : b = false := by cases b <;> simp at hbt ⊢
      simp only [g, hbf]
      exact hpq_mem
  have hginj : Set.InjOn g T := by
    intro z hz w hw heq
    rcases z with ⟨b, q⟩
    rcases w with ⟨b', q'⟩
    change (b, q) ∈ T at hz
    change (b', q') ∈ T at hw
    simp only [T, Finset.mem_product, Finset.mem_univ, true_and] at hz hw
    obtain ⟨hqprime, hq_gt, hpqI, _, hpqcop, _⟩ := blue_hitRow_props hz
    obtain ⟨hqprime', hq_gt', hpqI', _, hpqcop', _⟩ := blue_hitRow_props hw
    have hpq_le_n : p * q ≤ n := by
      have h := (Finset.mem_Icc.mp hpqI).2
      omega
    have hpq'_le_n : p * q' ≤ n := by
      have h := (Finset.mem_Icc.mp hpqI').2
      omega
    by_cases hbt : b = true <;> by_cases hbt' : b' = true
    · simp only [g, hbt, hbt'] at heq
      have hn1 : n = (n - p * q') + p * q :=
        (Nat.sub_eq_iff_eq_add hpq_le_n).mp heq
      have hn2 : n = (n - p * q') + p * q' :=
        (Nat.sub_eq_iff_eq_add hpq'_le_n).mp
          (rfl : n - p * q' = n - p * q')
      have hmul : p * q = p * q' := by omega
      have hle1 : q ≤ q' :=
        le_of_mul_le_mul_left (hmul ▸ (le_rfl : p * q ≤ p * q)) hp.pos
      have hle2 : q' ≤ q :=
        le_of_mul_le_mul_left (hmul.symm ▸ (le_rfl : p * q' ≤ p * q')) hp.pos
      have hqeq : q = q' := le_antisymm hle1 hle2
      rw [hbt, hbt', hqeq]
    · have hbf' : b' = false := by cases b' <;> simp at hbt' ⊢
      simp only [g, hbt, hbf'] at heq
      have hn_eq : n = p * q' + p * q := (Nat.sub_eq_iff_eq_add hpq_le_n).mp heq
      have hpd : p ∣ n := ⟨q' + q, by rw [hn_eq]; ring⟩
      have hpcop : p.Coprime n := Nat.Coprime.of_dvd_left (⟨q, rfl⟩ : p ∣ p * q) hpqcop
      exact False.elim ((Nat.Prime.coprime_iff_not_dvd hp).mp hpcop hpd)
    · have hbf : b = false := by cases b <;> simp at hbt ⊢
      simp only [g, hbt', hbf] at heq
      have hn_eq : n = p * q + p * q' := (Nat.sub_eq_iff_eq_add hpq'_le_n).mp heq.symm
      have hpd : p ∣ n := ⟨q + q', by rw [hn_eq]; ring⟩
      have hpcop : p.Coprime n := Nat.Coprime.of_dvd_left (⟨q, rfl⟩ : p ∣ p * q) hpqcop
      exact False.elim ((Nat.Prime.coprime_iff_not_dvd hp).mp hpcop hpd)
    · have hbf : b = false := by cases b <;> simp at hbt ⊢
      have hbf' : b' = false := by cases b' <;> simp at hbt' ⊢
      simp only [g, hbf, hbf'] at heq
      have hmul : p * q = p * q' := heq
      have hle1 : q ≤ q' :=
        le_of_mul_le_mul_left (hmul ▸ (le_rfl : p * q ≤ p * q)) hp.pos
      have hle2 : q' ≤ q :=
        le_of_mul_le_mul_left (hmul.symm ▸ (le_rfl : p * q' ≤ p * q')) hp.pos
      have hqeq : q = q' := le_antisymm hle1 hle2
      rw [hbf, hbf', hqeq]
  have hcard := Finset.card_le_card_of_injOn g hgmap hginj
  have hT : T.card = 2 * (blueHitRow n p).card := by simp [T]
  change 2 * (blueHitRow n p).card ≤ H.card
  have hle : 2 * (blueHitRow n p).card ≤ H.card := by
    rw [← hT]
    exact hcard
  exact hle
private lemma blue_hit_eq_two_hitRow {n p : ℕ} (hn : 125 ≤ n) (he : Even n)
    (hp : p.Prime) (hp_lo : blueZ1 n < p) (hp_hi : p ≤ blueHz n) :
    blueHit n p = 2 * (blueHitRow n p).card := by
  exact le_antisymm (blue_hit_le_two_hitRow hn he hp hp_lo hp_hi)
    (blue_two_hitRow_le_hit hn he hp hp_lo hp_hi)
private lemma blueHitRow_card_eq_prime_add_composite (n p : ℕ) :
    (blueHitRow n p).card =
      (blueHitRowPrime n p).card + (blueHitRowComposite n p).card := by
  classical
  symm
  unfold blueHitRowPrime blueHitRowComposite
  exact Finset.card_filter_add_card_filter_not
    (s := blueHitRow n p) (p := fun q => (n - p * q).Prime)
private lemma blue_excess_le_exact_prime_add_composite (n : ℕ)
    (hn : 125 ≤ n) (he : Even n) :
    blueExcess n ≤
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowPrime n p).card : ℝ)
          - (blueV n (p - 1) - blueV n p) / 2)) +
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowComposite n p).card : ℝ)
          - (blueV n (p - 1) - blueV n p) / 2)) := by
  unfold blueExcess
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro p hp
  obtain ⟨hpP, hp_lo⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpI, hp_prime⟩ := Finset.mem_filter.mp hpP
  have hp_hi : p ≤ blueHz n := (Finset.mem_Icc.mp hpI).2
  have hhit := blue_hit_eq_two_hitRow hn he hp_prime hp_lo hp_hi
  have hcard := blueHitRow_card_eq_prime_add_composite n p
  have hhitR : (blueHit n p : ℝ) ≤
      2 * (((blueHitRowPrime n p).card : ℝ) +
        ((blueHitRowComposite n p).card : ℝ)) := by
    have hcardR : ((blueHitRow n p).card : ℝ) =
        ((blueHitRowPrime n p).card : ℝ) +
          ((blueHitRowComposite n p).card : ℝ) := by
      exact_mod_cast hcard
    have hhitC : (blueHit n p : ℝ) =
        2 * ((blueHitRow n p).card : ℝ) := by
      exact_mod_cast hhit
    rw [hhitC, hcardR]
  let d := blueV n (p - 1) - blueV n p
  let x := 2 * ((blueHitRowPrime n p).card : ℝ) - d / 2
  let y := 2 * ((blueHitRowComposite n p).card : ℝ) - d / 2
  have hsub : (blueHit n p : ℝ) - d ≤ x + y := by
    dsimp [x, y, d]
    linarith
  calc
    max 0 ((blueHit n p : ℝ) - d)
        ≤ max 0 (x + y) := max_le_max le_rfl hsub
    _ ≤ max 0 x + max 0 y := BlueFareyPointwise.max_zero_add_le x y
private lemma blue_frozenStatement_of_exact_split
    (h : ∃ N₁ : ℕ, 125 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n →
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowPrime n p).card : ℝ)
          - (blueV n (p - 1) - blueV n p) / 2)) +
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowComposite n p).card : ℝ)
          - (blueV n (p - 1) - blueV n p) / 2))
        ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n)) :
    blueFrozenStatement := by
  obtain ⟨N₁, hN₁, hmain⟩ := h
  refine ⟨max N₁ 125, ?_, fun n hn he => ?_⟩
  · exact le_trans (by omega : 64 ≤ (125 : ℕ)) (le_max_right N₁ 125)
  · have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ 125) hn
    have hn125 : 125 ≤ n := le_trans (le_max_right N₁ 125) hn
    have hs := hmain n hn1 he
    unfold blueConclusion
    exact (blue_excess_le_exact_prime_add_composite n hn125 he).trans hs
private lemma blueExcess_split_at (n c : ℕ) :
    blueExcess n = blueExcessAbove n c + blueExcessAtMost n c := by
  unfold blueExcess blueExcessAbove blueExcessAtMost blueTile
  rw [← Finset.sum_filter_add_sum_filter_not (s := blueBand n)
        (p := fun p => c < p)
        (f := fun p =>
          max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)))]
private lemma blueConclusion_of_band_split (n c : ℕ)
    (h : blueExcessAbove n c + blueExcessAtMost n c
      ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n)) :
    blueConclusion n := by
  unfold blueConclusion
  rw [blueExcess_split_at n c]
  exact h
private lemma blue_frozenStatement_of_band_split (cut : ℕ → ℕ)
    (h : ∃ N₁ : ℕ, 125 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n →
      blueExcessAbove n (cut n) + blueExcessAtMost n (cut n)
        ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n)) :
    blueFrozenStatement := by
  obtain ⟨N₁, hN₁, hmain⟩ := h
  refine ⟨N₁, le_trans (by omega : 64 ≤ (125 : ℕ)) hN₁, fun n hn he => ?_⟩
  exact blueConclusion_of_band_split n (cut n) (hmain n hn he)
private lemma blue_hit_le_two_roughRow {n p : ℕ} (hn : 125 ≤ n) (he : Even n)
    (hp : p.Prime) (hp_lo : blueZ1 n < p) (hp_hi : p ≤ blueHz n) :
    blueHit n p ≤ 2 * (blueRoughRow n p).card := by
  refine (blue_hit_le_two_roughRowCoprime hn he hp hp_lo hp_hi).trans ?_
  exact Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)
private lemma blueExcess_le_prime_add_composite (n : ℕ) (hn : 125 ≤ n) (he : Even n) :
    blueExcess n ≤
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueRoughRowPrime n p).card : ℝ)
          - (blueV n (p - 1) - blueV n p) / 2)) +
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueRoughRowComposite n p).card : ℝ)
          - (blueV n (p - 1) - blueV n p) / 2)) := by
  unfold blueExcess
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro p hp
  obtain ⟨hpP, hp_lo⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpI, hp_prime⟩ := Finset.mem_filter.mp hpP
  have hp_hi : p ≤ blueHz n := (Finset.mem_Icc.mp hpI).2
  have hhit := blue_hit_le_two_roughRowCoprime hn he hp_prime hp_lo hp_hi
  have hcard := blueRoughRowCoprime_card_eq_prime_add_composite n p
  have hhitR : (blueHit n p : ℝ) ≤
      2 * (((blueRoughRowPrime n p).card : ℝ) +
        ((blueRoughRowComposite n p).card : ℝ)) := by
    have hcardR : ((blueRoughRowCoprime n p).card : ℝ) =
        ((blueRoughRowPrime n p).card : ℝ) +
          ((blueRoughRowComposite n p).card : ℝ) := by
      exact_mod_cast hcard
    rw [← hcardR]
    exact_mod_cast hhit
  let d := blueV n (p - 1) - blueV n p
  let x := 2 * ((blueRoughRowPrime n p).card : ℝ) - d / 2
  let y := 2 * ((blueRoughRowComposite n p).card : ℝ) - d / 2
  have hsub : (blueHit n p : ℝ) - d ≤ x + y := by
    dsimp [x, y, d]
    linarith
  calc
    max 0 ((blueHit n p : ℝ) - d)
        ≤ max 0 (x + y) := max_le_max le_rfl hsub
    _ ≤ max 0 x + max 0 y := BlueFareyPointwise.max_zero_add_le x y
private lemma blue_frozenStatement_of_split
    (h : ∃ N₁ : ℕ, 125 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n →
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueRoughRowPrime n p).card : ℝ)
          - (blueV n (p - 1) - blueV n p) / 2)) +
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueRoughRowComposite n p).card : ℝ)
          - (blueV n (p - 1) - blueV n p) / 2))
        ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n)) :
    blueFrozenStatement := by
  obtain ⟨N₁, hN₁, hmain⟩ := h
  refine ⟨max N₁ 125, ?_, fun n hn he => ?_⟩
  · exact le_trans (by omega : 64 ≤ (125 : ℕ)) (le_max_right N₁ 125)
  · have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ 125) hn
    have hn125 : 125 ≤ n := le_trans (le_max_right N₁ 125) hn
    have hs := hmain n hn1 he
    unfold blueConclusion
    exact (blueExcess_le_prime_add_composite n hn125 he).trans hs
private lemma blue_RR_H_eq_one_of_rough {N m d : ℕ} {g : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hg : 0 < g)
    (hRd : ⌊(N : ℝ) ^ g⌋₊ < d) (hm : 0 < m)
    (hrough : ∀ r ∈ m.primeFactors, d ≤ r) :
    RR.H g N m = 1 := by
  classical
  let R : ℕ := ⌊(N : ℝ) ^ g⌋₊
  have hR1 : 1 ≤ R := by
    apply Nat.le_floor
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    simpa using Real.one_le_rpow hN1 hg.le
  have hD1 : 1 ∈ RR.D N R := by
    simp [RR.D, hR1]
  have hfilterD : (RR.D N R).filter (fun k => k ∣ m) = {1} := by
    ext k
    constructor
    · intro hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hkD, hkm⟩ := hk
      have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hkD).1
      have hkpos : 1 ≤ k := hkI.1
      have hkR : k ≤ R := hkI.2
      have hk1 : k = 1 := by
        by_contra hkne
        have hk2 : 2 ≤ k := by omega
        have hminprime : k.minFac.Prime := Nat.minFac_prime hkne
        have hminle : k.minFac ≤ k := Nat.minFac_le (by omega : 0 < k)
        have hmindvd : k.minFac ∣ m :=
          dvd_trans (Nat.minFac_dvd k) hkm
        have hminmem : k.minFac ∈ m.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hminprime, hmindvd, by omega⟩
        have hdmin := hrough k.minFac hminmem
        have hRlt : R < d := hRd
        omega
      simpa [hk1]
    · intro hk
      rw [Finset.mem_singleton] at hk
      subst k
      exact Finset.mem_filter.mpr ⟨hD1, one_dvd m⟩
  have hZne : RR.Z N R ≠ 0 := by
    intro hZ0
    have hterm_nonneg : ∀ k ∈ RR.D N R, 0 ≤ (RR.ψ k)⁻¹ := by
      intro k hk
      apply inv_nonneg.mpr
      unfold RR.ψ
      apply Finset.prod_nonneg
      intro r hr
      have hrprime : r.Prime := (Nat.mem_primeFactors.mp hr).1
      have hrdvd : r ∣ k := (Nat.mem_primeFactors.mp hr).2.1
      have hcop : k.Coprime N := (Finset.mem_filter.mp hk).2.2
      have hrne2 : r ≠ 2 := by
        intro hr2
        subst r
        have h2k : 2 ∣ k := hrdvd
        have h2N : 2 ∣ N := even_iff_two_dvd.mp he
        have h2g : 2 ∣ Nat.gcd k N := Nat.dvd_gcd h2k h2N
        rw [hcop] at h2g
        norm_num at h2g
      have hr3 : 3 ≤ r := by
        have h2 := hrprime.two_le
        omega
      have hr3r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hZ0
    have h1zero := hzero 1 hD1
    simp [RR.ψ] at h1zero
  unfold RR.H
  dsimp only
  let c : ℕ → ℝ := fun k =>
    (ArithmeticFunction.moebius k : ℝ) * (k.totient : ℝ) / RR.Z N R *
      ∑ j ∈ (RR.D N R).filter (fun j => k ∣ j), (RR.ψ j)⁻¹
  change (∑ k ∈ (RR.D N R).filter (fun k => k ∣ m), c k) ^ 2 = 1
  rw [hfilterD, Finset.sum_singleton]
  have hc1 : c 1 = 1 := by
    dsimp [c]
    have hone : (RR.D N R).filter (fun j => 1 ∣ j) = RR.D N R := by
      ext j
      simp
    rw [hone]
    have hZsum : (∑ j ∈ RR.D N R, (RR.ψ j)⁻¹) = RR.Z N R := rfl
    rw [hZsum]
    simp
    field_simp [hZne]
  rw [hc1]
  norm_num
private lemma blueRoughRow_subset_pexCore {n p : ℕ} (hn : 125 ≤ n)
    (hp : p.Prime) (hgap : RR.gap n ≤ (n : ℝ) / 3) :
    blueRoughRow n p ⊆
      (PEx.core n (blueQlo n) (blueQhi n) p).filter
        (fun q => ∀ r ∈ (n - p * q).primeFactors, p ≤ r) := by
  intro q hq
  rw [blueRoughRow, Finset.mem_filter, Finset.mem_range] at hq
  obtain ⟨hqltn, hqprime, hpqt, hpqI, hrough⟩ := hq
  rw [Finset.mem_filter]
  constructor
  · rw [PEx.core, Finset.mem_filter]
    constructor
    · rw [PEx.I, Finset.mem_filter]
      constructor
      · rw [PEx.Q, Finset.mem_filter, Finset.mem_range]
        refine ⟨hqltn, hqprime, ?_, ?_⟩
        · have hup := (Finset.mem_Icc.mp hpqI).2
          omega
        · intro r hr
          rw [hp.primeFactors] at hr
          rw [Finset.mem_singleton] at hr
          subst r
          exact hpqt
      · exact (blue_mem_I_iff_quot hp.pos).mp hpqI
    · have hup : p * q ≤ (2 * n) / 3 := (Finset.mem_Icc.mp hpqI).2
      have h1 : ((p * q : ℕ) : ℝ) ≤ (((2 * n) / 3 : ℕ) : ℝ) := by
        exact_mod_cast hup
      have h2 : (((2 * n) / 3 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) / 3 :=
        Nat.cast_div_le
      have h2' : ((2 * n : ℕ) : ℝ) / 3 = (2 * (n : ℝ)) / 3 := by
        push_cast
        ring
      rw [h2'] at h2
      have hpqR : ((p * q : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / 3 := h1.trans h2
      linarith
  · exact hrough
private lemma blue_pex_rough_excess {a ε K : ℝ}
    (ha : 0 < a) (ha' : a < 1 / 4) (hε : 0 < ε) (hK : 0 < K) :
    ∀ᶠ N : ℕ in Filter.atTop,
      4 ≤ N → Even N → ∀ z : ℝ, (N : ℝ) ^ a ≤ z →
      Real.log N *
          (∑ d ∈ PEx.D N z, ((PEx.Q N d).card : ℝ)) / (N : ℝ) ≤ K →
      ∀ l h : ℕ → ℕ,
        (∑ d ∈ PEx.D N z,
          max 0
            ((bluePexRough (1 / (4 + ε / (2 * (K + 1)))) N d l h : ℝ) -
              4 * RR.S N * ((PEx.I N l h d).card : ℝ) / Real.log N)) ≤
          ε * (RR.S N * (N : ℝ) / Real.log N ^ 2) := by
  classical
  let δ : ℝ := ε / (2 * (K + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let g : ℝ := 1 / (4 + δ)
  have hg : 0 < g := by dsimp [g]; positivity
  have hg' : g < 1 / 4 := by
    dsimp [g]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  obtain ⟨c, hc, hc'⟩ := RR.series_min
  obtain ⟨P, hP⟩ := PEx.sift ha ha' hg hg' hδ
  filter_upwards [Filter.eventually_ge_atTop P] with N hNP
  intro hN heven z hz hb l h
  have hx : 0 < (N : ℝ) := by positivity
  have hL : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let B : ℕ → ℝ := fun d => ((PEx.I N l h d).card : ℝ)
  let R : ℕ → ℝ := fun d => (bluePexRough g N d l h : ℝ)
  let F : Finset ℕ :=
    (PEx.D N z).filter (fun d => 4 * RR.S N * B d / Real.log N < R d)
  have hFsub : F ⊆ PEx.D N z := Finset.filter_subset _ _
  have hne : ∀ d ∈ F, (PEx.Q N d).Nonempty := by
    intro d hd
    have hgt := (Finset.mem_filter.mp hd).2
    by_contra hQempty
    have hcore : PEx.core N l h d = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have hqI : q ∈ PEx.I N l h d := (Finset.mem_filter.mp hq).1
      have hqQ : q ∈ PEx.Q N d := (Finset.mem_filter.mp hqI).1
      exact hQempty ⟨q, hqQ⟩
    have hR0 : bluePexRough g N d l h = 0 := by
      simp [bluePexRough, hcore]
    have hbase : 0 ≤ 4 * RR.S N * B d / Real.log N := by
      have hSpos : 0 < RR.S N := lt_of_lt_of_le hc (hc' N)
      positivity
    simp only [R, hR0, Nat.cast_zero] at hgt
    linarith
  have hw := hP N hNP hN heven z hz l h F hFsub hne
  have hw' : Real.log N / RR.S N *
      (∑ d ∈ F, ∑ q ∈ PEx.core N l h d, RR.H g N (N - d * q)) ≤
      (4 + δ + δ) *
          (∑ d ∈ F, ((PEx.I N l h d).card : ℝ)) +
        δ * (N : ℝ) / Real.log N := by
    have hg_inv : 1 / g = 4 + δ := by
      dsimp [g]
      rw [one_div, one_div, inv_inv]
    simpa [Finset.mul_sum, B, hg_inv, add_assoc] using hw
  have hsum : (∑ d ∈ F, R d) ≤
      ∑ d ∈ F, ∑ q ∈ PEx.core N l h d, RR.H g N (N - d * q) := by
    apply Finset.sum_le_sum
    intro d hd
    have hgt := (Finset.mem_filter.mp hd).2
    have hSpos : 0 < RR.S N := lt_of_lt_of_le hc (hc' N)
    have hbase : 0 ≤ 4 * RR.S N * B d / Real.log N := by positivity
    have hRpos : 0 < bluePexRough g N d l h := by
      have : 0 < R d := by linarith
      change 0 < (bluePexRough g N d l h : ℝ) at this
      exact_mod_cast this
    have hdgt : ⌊(N : ℝ) ^ g⌋₊ < d := by
      by_contra hnot
      have hR0 : bluePexRough g N d l h = 0 := by
        simp [bluePexRough, hnot]
      omega
    let C : Finset ℕ :=
      (PEx.core N l h d).filter
        (fun q => ∀ r ∈ (N - d * q).primeFactors, d ≤ r)
    have hRC : bluePexRough g N d l h = C.card := by
      simp [bluePexRough, hdgt, C]
    have hcount : (C.card : ℝ) ≤
        ∑ q ∈ PEx.core N l h d, RR.H g N (N - d * q) := by
      calc
        (C.card : ℝ) = ∑ q ∈ C, (1 : ℝ) := by simp
        _ = ∑ q ∈ C, RR.H g N (N - d * q) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hqcore := (Finset.mem_filter.mp hq).1
          have hqI := (Finset.mem_filter.mp hqcore).1
          have hqQ := (Finset.mem_filter.mp hqI).1
          have hqlt : d * q < N := (Finset.mem_filter.mp hqQ).2.2.1
          have hmpos : 0 < N - d * q := Nat.sub_pos_of_lt hqlt
          have hrough := (Finset.mem_filter.mp hq).2
          exact (blue_RR_H_eq_one_of_rough hN heven hg hdgt hmpos hrough).symm
        _ ≤ ∑ q ∈ PEx.core N l h d, RR.H g N (N - d * q) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro q _ _
          unfold RR.H
          exact sq_nonneg _
    change R d ≤ _
    rw [show R d = (bluePexRough g N d l h : ℝ) by rfl, hRC]
    exact hcount
  have hb' : Real.log N * (∑ d ∈ F, B d) / (N : ℝ) ≤ K := by
    apply le_trans _ hb
    apply div_le_div_of_nonneg_right _ hx.le
    apply mul_le_mul_of_nonneg_left _ hL.le
    calc
      ∑ d ∈ F, B d ≤ ∑ d ∈ F, ((PEx.Q N d).card : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      _ ≤ ∑ d ∈ PEx.D N z, ((PEx.Q N d).card : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hFsub
        intro d _ _
        positivity
  have hzero : (0 : ℝ) ≤ c * (δ * (N : ℝ) / Real.log N) := by positivity
  have hk : 2 * δ * (K + 1) = ε := by
    dsimp [δ]
    field_simp
  have hstep := BlueFareyPointwise.calc_upper (t := 0) hL hx hc (hc' N) hδ hk hb'
    (by simpa using hsum)
    (by simpa using hzero) hw'
  convert hstep using 1
  rw [mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  unfold F
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  split
  next hh => exact max_eq_right (sub_nonneg.mpr hh.le)
  next hh => exact max_eq_left (sub_nonpos.mpr (le_of_not_gt hh))
private lemma blue_excess_term_eq_zero_of_dvd {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)) = 0 := by
  rw [blueHit_eq_zero_of_dvd hp hpn, blueV_succ_of_prime_of_dvd hp hpn]
  simp
private lemma blueExcess_eq_sum_not_dvd (n : ℕ) :
    blueExcess n =
      ∑ p ∈ (blueBand n).filter (fun p => ¬ p ∣ n),
        max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)) := by
  unfold blueExcess
  have hzero : ∑ p ∈ (blueBand n).filter (fun p => ¬ (¬ p ∣ n)),
      max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpband : p ∈ blueBand n := (Finset.mem_filter.mp hp).1
    have hpn : p ∣ n := by
      by_contra h
      exact (Finset.mem_filter.mp hp).2 h
    have hpprime : p.Prime :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hpband).1).2
    exact blue_excess_term_eq_zero_of_dvd hpprime hpn
  rw [← Finset.sum_filter_add_sum_filter_not (s := blueBand n)
    (p := fun p => ¬ p ∣ n)
    (f := fun p => max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p))),
    hzero, add_zero]
private lemma blueSurvivors_antitone (n : ℕ) {z y : ℕ} (hzy : z ≤ y) :
    blueSurvivors n y ≤ blueSurvivors n z := by
  unfold blueSurvivors
  apply Finset.card_le_card
  intro u hu
  rcases Finset.mem_filter.mp hu with ⟨huI, hcop, hlt⟩
  exact Finset.mem_filter.mpr ⟨huI, hcop, by omega⟩
private lemma blueSR_antitone (n : ℕ) {z y : ℕ} (hzy : z ≤ y) :
    blueSR n y ≤ blueSR n z := by
  unfold blueSR
  exact_mod_cast (blueSurvivors_antitone n hzy)
private lemma blueSR_nonneg (n z : ℕ) : 0 ≤ blueSR n z := by
  unfold blueSR
  exact Nat.cast_nonneg _
private lemma blueSurvivors_succ_of_not_prime {n z : ℕ} (hn : 64 ≤ n)
    (hnot : ¬ (z + 1).Prime) :
    blueSurvivors n (z + 1) = blueSurvivors n z := by
  unfold blueSurvivors
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨huI, hcop, hlt⟩
    exact ⟨huI, hcop, by omega⟩
  · rintro ⟨huI, hcop, hlt⟩
    refine ⟨huI, hcop, ?_⟩
    by_contra hcon
    have hle : (u * (n - u)).minFac ≤ z + 1 :=
      Nat.le_of_not_lt hcon
    obtain ⟨hu3, hu2⟩ := Finset.mem_Icc.mp huI
    have hu22 : 22 ≤ u := by omega
    have hnu22 : 22 ≤ n - u := by
      have hnu : n - u ≤ n := Nat.sub_le n u
      omega
    have hprod : 1 < u * (n - u) := by
      have hmul : 22 * 22 ≤ u * (n - u) :=
        Nat.mul_le_mul hu22 hnu22
      omega
    have hpmin : (u * (n - u)).minFac.Prime :=
      Nat.minFac_prime (by omega : u * (n - u) ≠ 1)
    have heq : (u * (n - u)).minFac = z + 1 := by omega
    exact hnot (heq ▸ hpmin)
private lemma blueHit_eq_survivors_sub (n p : ℕ) (hp : 1 ≤ p) :
    blueHit n p = blueSurvivors n (p - 1) - blueSurvivors n p := by
  let H : Finset ℕ :=
    (blueI n).filter
      (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p)
  let Sprev : Finset ℕ :=
    (blueI n).filter
      (fun u => u.Coprime n ∧ p - 1 < (u * (n - u)).minFac)
  let Sp : Finset ℕ :=
    (blueI n).filter
      (fun u => u.Coprime n ∧ p < (u * (n - u)).minFac)
  have hpart : Sprev = H ∪ Sp := by
    ext u
    simp only [Sprev, Sp, H, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨huI, hcop, hlt⟩
      have hle : p ≤ (u * (n - u)).minFac := by omega
      rcases eq_or_lt_of_le hle with heq | hgt
      · exact Or.inl ⟨huI, hcop, heq.symm⟩
      · exact Or.inr ⟨huI, hcop, hgt⟩
    · rintro (⟨huI, hcop, heq⟩ | ⟨huI, hcop, hgt⟩)
      · exact ⟨huI, hcop, by omega⟩
      · exact ⟨huI, hcop, by omega⟩
  have hdisj : Disjoint H Sp := by
    rw [Finset.disjoint_left]
    intro u hu hv
    rcases Finset.mem_filter.mp hu with ⟨_, _, heq⟩
    rcases Finset.mem_filter.mp hv with ⟨_, _, hlt⟩
    omega
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  change (Sprev.card : ℕ) = (H.card : ℕ) + Sp.card at hcard
  change H.card = Sprev.card - Sp.card
  omega
private lemma blue_band_survivor_sum_shift (n a b : ℕ) :
    ∑ z ∈ (Finset.Ico a b).filter (fun z => (z + 1).Prime),
        (blueSR n z - blueSR n (z + 1))
      = ∑ p ∈ (blueP b).filter (fun p => a < p),
          (blueSR n (p - 1) - blueSR n p) := by
  refine Finset.sum_bij (fun z _ => z + 1) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hIco, hz1⟩ := Finset.mem_filter.mp hz
    obtain ⟨hza, hzb⟩ := Finset.mem_Ico.mp hIco
    exact Finset.mem_filter.mpr
      ⟨blue_mem_P_iff.mpr ⟨hz1.two_le, by omega, hz1⟩, by omega⟩
  · intro z1 _ z2 _ heq
    omega
  · intro p hp
    obtain ⟨h2, hle, hpp⟩ := blue_mem_P_iff.mp (Finset.mem_filter.mp hp).1
    have hap : a < p := (Finset.mem_filter.mp hp).2
    refine ⟨p - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rwa [Nat.sub_one_add_one (by omega : p ≠ 0)]
    · show p - 1 + 1 = p
      exact Nat.sub_one_add_one (by omega : p ≠ 0)
  · intro z _
    simp only [Nat.add_sub_cancel]
private lemma blueSurvivors_telescope (n a b : ℕ) (hn : 64 ≤ n) (hab : a ≤ b) :
    ∑ p ∈ (blueP b).filter (fun p => a < p),
        (blueSR n (p - 1) - blueSR n p) = blueSR n a - blueSR n b := by
  have hzero : ∀ z ∈ (Finset.Ico a b).filter (fun z => ¬ (z + 1).Prime),
      (blueSR n z - blueSR n (z + 1)) = 0 := by
    intro z hz
    have hnot : ¬ (z + 1).Prime := (Finset.mem_filter.mp hz).2
    rw [blueSR, blueSR, blueSurvivors_succ_of_not_prime hn hnot]
    ring
  have hsum_zero : ∑ z ∈ (Finset.Ico a b).filter (fun z => ¬ (z + 1).Prime),
      (blueSR n z - blueSR n (z + 1)) = 0 := Finset.sum_eq_zero hzero
  have hfilter : ∑ z ∈ Finset.Ico a b, (blueSR n z - blueSR n (z + 1))
      = ∑ z ∈ (Finset.Ico a b).filter (fun z => (z + 1).Prime),
          (blueSR n z - blueSR n (z + 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Ico a b)
      (p := fun z => (z + 1).Prime) (f := fun z => blueSR n z - blueSR n (z + 1)),
      hsum_zero, add_zero]
  have h1 := (blue_band_survivor_sum_shift n a b).symm
  have h3 : ∑ z ∈ Finset.Ico a b, (blueSR n z - blueSR n (z + 1))
      = blueSR n a - blueSR n b :=
    blue_sum_Ico_diff (fun z => blueSR n z) hab
  exact h1.trans (hfilter.symm.trans h3)
private lemma blue_hit_sum_eq_survivors_drop (n : ℕ) (hn : 64 ≤ n) :
    ∑ p ∈ blueBand n, (blueHit n p : ℝ)
      = blueSR n (blueZ1 n) - blueSR n (blueHz n) := by
  have hZ : blueZ1 n ≤ blueHz n := blueZ1_le_hz (by omega)
  have hcast (p : ℕ) (hp : p ∈ blueBand n) :
      (blueHit n p : ℝ) = blueSR n (p - 1) - blueSR n p := by
    have hpP := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hp1 : 1 ≤ p := hpprime.one_lt.le
    rw [blueHit_eq_survivors_sub n p hp1]
    have hsub : blueSurvivors n p ≤ blueSurvivors n (p - 1) := by
      unfold blueSurvivors
      apply Finset.card_le_card
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hcop, hlt⟩
      exact Finset.mem_filter.mpr ⟨huI, hcop, by omega⟩
    rw [blueSR, blueSR, ← Nat.cast_sub hsub]
  calc
    ∑ p ∈ blueBand n, (blueHit n p : ℝ)
        = ∑ p ∈ blueBand n, (blueSR n (p - 1) - blueSR n p) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact hcast p hp
    _ = blueSR n (blueZ1 n) - blueSR n (blueHz n) := by
          simpa only [blueBand] using
            blueSurvivors_telescope n (blueZ1 n) (blueHz n) hn hZ
private lemma blueExcess_le_survivors_drop (n : ℕ) (hn : 64 ≤ n) :
    blueExcess n ≤ blueSR n (blueZ1 n) - blueSR n (blueHz n) := by
  calc
    blueExcess n
        ≤ ∑ p ∈ blueBand n, (blueHit n p : ℝ) :=
            blue_positive_part_sum_le_hit_sum n
    _ = blueSR n (blueZ1 n) - blueSR n (blueHz n) :=
          blue_hit_sum_eq_survivors_drop n hn
private lemma blueConclusion_of_survivors_drop (n : ℕ) (hn : 64 ≤ n)
    (h : blueSR n (blueZ1 n) - blueSR n (blueHz n)
      ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n)) :
    blueConclusion n := by
  unfold blueConclusion
  calc
    blueExcess n
        ≤ ∑ p ∈ blueBand n, (blueHit n p : ℝ) :=
            blue_positive_part_sum_le_hit_sum n
    _ = blueSR n (blueZ1 n) - blueSR n (blueHz n) :=
          blue_hit_sum_eq_survivors_drop n hn
    _ ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n) := h
private lemma blue_frozenStatement_of_survivors_drop
    (h : ∃ N₁ : ℕ, 64 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n →
      blueSR n (blueZ1 n) - blueSR n (blueHz n)
        ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n)) :
    blueFrozenStatement := by
  obtain ⟨N₁, hN₁, hmain⟩ := h
  refine ⟨N₁, hN₁, fun n hn he => ?_⟩
  exact blueConclusion_of_survivors_drop n (le_trans hN₁ hn) (hmain n hn he)
private lemma blue_target_of_abs_sieve_at (n : ℕ) (c : ℝ)
    (habs : ∑ p ∈ blueBand n,
        |(blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)|
          ≤ c * (blueV n (blueZ1 n) - blueV n (blueHz n)))
    (hbud : c * (blueV n (blueZ1 n) - blueV n (blueHz n))
      ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n)) :
    blueConclusion n := by
  unfold blueConclusion
  exact (blue_excess_le_abs_sum n).trans (habs.trans hbud)
private lemma blueV_ratio (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 64 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
      |blueV n (blueZ1 n) / blueV n (blueZ2 n) - 9 / 4| ≤ ε := by
  obtain ⟨N, hN, h⟩ :=
    Conjectures.Goldbach.FareyCubeSqrtDensityRatio ε hε
  refine ⟨N, hN, fun n hn he => ?_⟩
  simpa [blueV, blueI, blueP, blueZ1, blueZ2] using h n hn he
private lemma blue_budget_of_ratio {n : ℕ} (hn : 64 ≤ n) (he : Even n)
    (hr : blueV n (blueZ1 n) ≤ (47 / 20 : ℝ) * blueV n (blueZ2 n))
    (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 2 / 27) :
    c * (blueV n (blueZ1 n) - blueV n (blueHz n))
      ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n) := by
  have hn1 : 1 ≤ n := by omega
  have hZ : blueZ1 n ≤ blueHz n := blueZ1_le_hz hn1
  have hzZ : blueHz n ≤ blueZ2 n := blue_hz_le_sqrt hn1
  have hpos : 0 < blueV n (blueZ2 n) := blueV_pos hn he
  have hmono : blueV n (blueZ2 n) ≤ blueV n (blueHz n) :=
    blueV_antitone n hzZ
  have hD0 : 0 ≤ blueV n (blueZ1 n) - blueV n (blueHz n) := by
    have hanti : blueV n (blueHz n) ≤ blueV n (blueZ1 n) :=
      blueV_antitone n hZ
    linarith
  have hD : blueV n (blueZ1 n) - blueV n (blueHz n)
      ≤ (27 / 20 : ℝ) * blueV n (blueZ2 n) := by
    have h1 : blueV n (blueZ1 n) - blueV n (blueHz n)
        ≤ blueV n (blueZ1 n) - blueV n (blueZ2 n) := by linarith
    have h2 : blueV n (blueZ1 n) - blueV n (blueZ2 n)
        ≤ (27 / 20 : ℝ) * blueV n (blueZ2 n) := by linarith
    linarith
  have hV : (0 : ℝ) ≤ (27 / 20 : ℝ) * blueV n (blueZ2 n) :=
    mul_nonneg (by norm_num) (le_of_lt hpos)
  calc
    c * (blueV n (blueZ1 n) - blueV n (blueHz n))
        ≤ c * ((27 / 20 : ℝ) * blueV n (blueZ2 n)) :=
            mul_le_mul_of_nonneg_left hD hc0
    _ ≤ (2 / 27 : ℝ) * ((27 / 20 : ℝ) * blueV n (blueZ2 n)) :=
            mul_le_mul_of_nonneg_right hc hV
    _ = (1 / 10 : ℝ) * blueV n (blueZ2 n) := by ring
private lemma blue_target_of_abs_sieve_063 (n : ℕ) (hn : 64 ≤ n) (he : Even n)
    (hr : blueV n (blueZ1 n) ≤ (47 / 20 : ℝ) * blueV n (blueZ2 n))
    (habs : ∑ p ∈ blueBand n,
        |(blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)|
          ≤ (63 / 1000 : ℝ) *
            (blueV n (blueZ1 n) - blueV n (blueHz n))) :
    blueConclusion n :=
  blue_target_of_abs_sieve_at n (63 / 1000)
    habs (blue_budget_of_ratio hn he hr (63 / 1000) (by norm_num) (by norm_num))
private lemma blue_frozenStatement_of_abs_sieve
    (h : ∃ N₁ : ℕ, 64 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n →
      ∑ p ∈ blueBand n,
        |(blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)|
          ≤ (63 / 1000 : ℝ) *
            (blueV n (blueZ1 n) - blueV n (blueHz n))) :
    blueFrozenStatement := by
  obtain ⟨N₁, hN₁, hmain⟩ := h
  obtain ⟨N₂, hN₂, hratio⟩ := blueV_ratio (1 / 10) (by norm_num)
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun n hn he => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
  have hn64 : 64 ≤ n := le_trans hN₁ hn1
  have hx : blueV n (blueZ1 n) / blueV n (blueZ2 n) ≤ (47 / 20 : ℝ) := by
    have hle := (abs_le.mp (hratio n hn2 he)).2
    linarith
  have hpos : 0 < blueV n (blueZ2 n) := blueV_pos hn64 he
  have hr : blueV n (blueZ1 n) ≤ (47 / 20 : ℝ) * blueV n (blueZ2 n) :=
    (div_le_iff₀ hpos).mp hx
  exact blue_target_of_abs_sieve_063 n hn64 he hr (hmain n hn1 he)
theorem BlueFareyFirstHitLowerLateBand_of_abs_sieve :
    (∃ N₁ : ℕ, 64 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n →
      ∑ p ∈ blueBand n,
        |(blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p)|
          ≤ (63 / 1000 : ℝ) *
            (blueV n (blueZ1 n) - blueV n (blueHz n))) →
    blueFrozenStatement := by
  intro h
  exact blue_frozenStatement_of_abs_sieve h
private lemma blueZ1_two_le {n : ℕ} (hn : 64 ≤ n) : 2 ≤ blueZ1 n := by
  have h8le : (8 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 8 ≤ n by omega)
  have hpow8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_num
    rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  have hmono : (8 : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) h8le (by norm_num)
  have hpow : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    rwa [hpow8] at hmono
  unfold blueZ1
  exact Nat.le_floor hpow
private lemma blue_log_blueZ1_pos {n : ℕ} (hn : 64 ≤ n) :
    0 < Real.log (blueZ1 n : ℝ) := by
  have h2 : (2 : ℝ) ≤ (blueZ1 n : ℝ) := by
    exact_mod_cast blueZ1_two_le hn
  exact Real.log_pos (by linarith)
private lemma blueExcess_le_of_log_relative_at {n : ℕ} (hn : 64 ≤ n)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ p ∈ blueBand n,
      (blueHit n p : ℝ) ≤ (1 + C / Real.log (p : ℝ)) *
        (blueV n (p - 1) - blueV n p)) :
    blueExcess n ≤
      C * (blueV n (blueZ1 n) - blueV n (blueHz n)) /
        Real.log (blueZ1 n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hZ : blueZ1 n ≤ blueHz n := blueZ1_le_hz hn1
  let e : ℕ → ℝ := fun p =>
    (C / Real.log (p : ℝ)) * (blueV n (p - 1) - blueV n p)
  have hdnonneg : ∀ p ∈ blueBand n,
      0 ≤ blueV n (p - 1) - blueV n p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, _⟩
    obtain ⟨hp2, _, hpp⟩ := blue_mem_P hpP
    have hpsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
    simpa [hpsub] using blueV_sub_nonneg n (p - 1)
  have he : ∀ p ∈ blueBand n, 0 ≤ e p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hpgt⟩
    obtain ⟨hp2, _, hpp⟩ := blue_mem_P hpP
    have hppos : 1 < p := by omega
    have hlogp : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast hppos)
    exact mul_nonneg (div_nonneg hC hlogp.le) (hdnonneg p hp)
  have hpoint : ∀ p ∈ blueBand n,
      (blueHit n p : ℝ) ≤
        1 * (blueV n (p - 1) - blueV n p) + e p := by
    intro p hp
    have hp' := h p hp
    have hsplit : (1 + C / Real.log (p : ℝ)) *
        (blueV n (p - 1) - blueV n p)
        = 1 * (blueV n (p - 1) - blueV n p) +
          (C / Real.log (p : ℝ)) * (blueV n (p - 1) - blueV n p) := by
      ring
    calc
      (blueHit n p : ℝ)
          ≤ (1 + C / Real.log (p : ℝ)) *
              (blueV n (p - 1) - blueV n p) := hp'
      _ = 1 * (blueV n (p - 1) - blueV n p) + e p := by
            rw [hsplit]
  have hmain := blueExcess_le_of_pointwise (n := n) 1 e
    (by norm_num) hpoint he hZ
  have hfirst : blueExcess n ≤ ∑ p ∈ blueBand n, e p := by
    have hzero : (1 - 1 : ℝ) = 0 := by norm_num
    simpa [hzero] using hmain
  have hlogZ : 0 < Real.log (blueZ1 n : ℝ) := blue_log_blueZ1_pos hn
  have hterm : ∑ p ∈ blueBand n, e p ≤
      ∑ p ∈ blueBand n, (C / Real.log (blueZ1 n : ℝ)) *
        (blueV n (p - 1) - blueV n p) := by
    apply Finset.sum_le_sum
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hpgt⟩
    obtain ⟨hp2, _, hpp⟩ := blue_mem_P hpP
    have hppos : 1 < p := by omega
    have hlogp : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast hppos)
    have hlog_le : Real.log (blueZ1 n : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < blueZ1 n by
        have h2 := blueZ1_two_le hn; omega))
        (by exact_mod_cast le_of_lt hpgt)
    have hinv : (Real.log (p : ℝ))⁻¹ ≤
        (Real.log (blueZ1 n : ℝ))⁻¹ :=
      inv_anti₀ hlogZ hlog_le
    have hcoef : C / Real.log (p : ℝ) ≤
        C / Real.log (blueZ1 n : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hC
    exact mul_le_mul_of_nonneg_right hcoef (hdnonneg p hp)
  have hsum : ∑ p ∈ blueBand n, (C / Real.log (blueZ1 n : ℝ)) *
        (blueV n (p - 1) - blueV n p)
      = (C / Real.log (blueZ1 n : ℝ)) *
          (blueV n (blueZ1 n) - blueV n (blueHz n)) := by
    rw [← Finset.mul_sum]
    congr 1
    simpa only [blueBand] using blueV_telescope n (blueZ1 n) (blueHz n) hZ
  calc
    blueExcess n ≤ ∑ p ∈ blueBand n, e p := hfirst
    _ ≤ ∑ p ∈ blueBand n, (C / Real.log (blueZ1 n : ℝ)) *
          (blueV n (p - 1) - blueV n p) := hterm
    _ = (C / Real.log (blueZ1 n : ℝ)) *
          (blueV n (blueZ1 n) - blueV n (blueHz n)) := hsum
    _ = C * (blueV n (blueZ1 n) - blueV n (blueHz n)) /
          Real.log (blueZ1 n : ℝ) := by ring
private lemma blue_logZ1_eventually_ge (K : ℝ) (hK : 0 < K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ Real.log (blueZ1 n : ℝ) := by
  let E : ℝ := Real.exp K
  have hEpos : 0 < E := Real.exp_pos K
  have hE1 : 1 ≤ E := by
    have h := Real.exp_le_exp.mpr hK.le
    simpa [E] using h
  let A : ℝ := 2 * E
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA2 : 2 ≤ A := by dsimp [A]; linarith
  let N : ℕ := Nat.floor (A ^ 3) + 1
  refine ⟨N, ?_⟩
  intro n hn
  have hA3lt : A ^ 3 < (N : ℝ) := by
    have h := Nat.lt_floor_add_one (A ^ 3)
    have hNcast : (N : ℝ) = (Nat.floor (A ^ 3) : ℝ) + 1 := by
      simp [N]
    linarith
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hA3le : A ^ 3 ≤ (n : ℝ) := le_trans (le_of_lt hA3lt) hnN
  have hrpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ A ^ 3)
    hA3le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
  have hbase : (A ^ 3) ^ (1 / 3 : ℝ) = A := by
    have hcast : A ^ 3 = A ^ ((3 : ℕ) : ℝ) :=
      (Real.rpow_natCast A 3).symm
    rw [hcast, ← Real.rpow_mul hA0]
    have hexp : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  have hAle : A ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    rwa [hbase] at hrpow
  have hE_le_rpow : E ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hEA : E ≤ A := by dsimp [A]; linarith
    exact le_trans hEA hAle
  let m : ℕ := Nat.floor E + 1
  have hmE : E ≤ (m : ℝ) := by
    have h := Nat.lt_floor_add_one E
    have hmcast : (m : ℝ) = (Nat.floor E : ℝ) + 1 := by
      simp [m]
    linarith
  have hm_le_A : (m : ℝ) ≤ A := by
    have hfloor := Nat.floor_le hEpos.le
    have hmcast : (m : ℝ) = (Nat.floor E : ℝ) + 1 := by
      simp [m]
    dsimp [A]
    linarith
  have hm_le_rpow : (m : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    le_trans hm_le_A hAle
  have hm_le_Z1 : m ≤ blueZ1 n := by
    unfold blueZ1
    exact Nat.le_floor hm_le_rpow
  have hE_le_Z1 : E ≤ (blueZ1 n : ℝ) :=
    le_trans hmE (by exact_mod_cast hm_le_Z1)
  have hlog := Real.log_le_log hEpos hE_le_Z1
  have hlogE : Real.log E = K := by
    dsimp [E]
    exact Real.log_exp K
  rwa [hlogE] at hlog
private lemma blue_log_blueZ1_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ => Real.log (blueZ1 n : ℝ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro K
  by_cases hK : K ≤ 0
  · refine ⟨64, ?_⟩
    intro n hn
    have hpos : 0 < Real.log (blueZ1 n : ℝ) :=
      blue_log_blueZ1_pos (n := n) hn
    linarith
  · have hKpos : 0 < K := lt_of_not_ge hK
    obtain ⟨N, hN⟩ := blue_logZ1_eventually_ge K hKpos
    refine ⟨max N 64, ?_⟩
    intro n hn
    exact hN n (le_trans (le_max_left N 64) hn)
private lemma blueConclusion_eventually_of_log_relative
    (C : ℝ) (hC : 0 < C)
    (h : ∃ N₁ : ℕ, 64 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n →
      ∀ p ∈ blueBand n,
        (blueHit n p : ℝ) ≤ (1 + C / Real.log (p : ℝ)) *
          (blueV n (p - 1) - blueV n p)) :
    ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n → blueConclusion n := by
  rcases h with ⟨N₁, hN₁, hrel⟩
  obtain ⟨N₂, hN₂, hratio⟩ := blueV_ratio (1 / 4) (by norm_num)
  have hKpos : 0 < 10 * C * (9 / 4 + 1 / 4 : ℝ) := by positivity
  obtain ⟨N₃, hN₃⟩ :=
    blue_logZ1_eventually_ge (10 * C * (9 / 4 + 1 / 4 : ℝ)) hKpos
  refine ⟨max (max N₁ N₂) N₃, ?_, ?_⟩
  · exact le_trans hN₁
      (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) N₃))
  · intro n hn he
    have hn1 : N₁ ≤ n :=
      le_trans (le_trans (le_max_left N₁ N₂)
        (le_max_left (max N₁ N₂) N₃)) hn
    have hn2 : N₂ ≤ n :=
      le_trans (le_trans (le_max_right N₁ N₂)
        (le_max_left (max N₁ N₂) N₃)) hn
    have hn3 : N₃ ≤ n :=
      le_trans (le_max_right (max N₁ N₂) N₃) hn
    have hn64 : 64 ≤ n := le_trans hN₁ hn1
    have hlogZ := hN₃ n hn3
    have hle_ratio : blueV n (blueZ1 n) ≤
        (9 / 4 + 1 / 4 : ℝ) * blueV n (blueZ2 n) := by
      have hpos : 0 < blueV n (blueZ2 n) := blueV_pos hn64 he
      have hab := (abs_le.mp (hratio n hn2 he)).2
      have hquot : blueV n (blueZ1 n) / blueV n (blueZ2 n) ≤
          9 / 4 + 1 / 4 := by linarith
      exact (div_le_iff₀ hpos).mp hquot
    have hDle : blueV n (blueZ1 n) - blueV n (blueHz n) ≤
        blueV n (blueZ1 n) := by
      have hnn := blueV_nonneg n (blueHz n)
      linarith
    have hlogpos : 0 < Real.log (blueZ1 n : ℝ) := blue_log_blueZ1_pos hn64
    have hex := blueExcess_le_of_log_relative_at hn64 C hC.le (hrel n hn1 he)
    have hstep1 : C * (blueV n (blueZ1 n) - blueV n (blueHz n)) /
        Real.log (blueZ1 n : ℝ) ≤
        C * blueV n (blueZ1 n) / Real.log (blueZ1 n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hlogpos.le
      exact mul_le_mul_of_nonneg_left hDle hC.le
    have hstep2 : C * blueV n (blueZ1 n) / Real.log (blueZ1 n : ℝ) ≤
        C * ((9 / 4 + 1 / 4 : ℝ) * blueV n (blueZ2 n)) /
          Real.log (blueZ1 n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hlogpos.le
      exact mul_le_mul_of_nonneg_left hle_ratio hC.le
    have hstep3 : C * ((9 / 4 + 1 / 4 : ℝ) * blueV n (blueZ2 n)) /
        Real.log (blueZ1 n : ℝ) ≤
        (1 / 10 : ℝ) * blueV n (blueZ2 n) := by
      rw [div_le_iff₀ hlogpos]
      have hmul : (1 / 10 : ℝ) * blueV n (blueZ2 n) *
          (10 * C * (9 / 4 + 1 / 4 : ℝ)) ≤
          (1 / 10 : ℝ) * blueV n (blueZ2 n) *
            Real.log (blueZ1 n : ℝ) := by
        have hV10 : 0 ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n) :=
          mul_nonneg (by norm_num) (blueV_nonneg n (blueZ2 n))
        exact mul_le_mul_of_nonneg_left hlogZ hV10
      have heq : (1 / 10 : ℝ) * blueV n (blueZ2 n) *
          (10 * C * (9 / 4 + 1 / 4 : ℝ)) =
          C * ((9 / 4 + 1 / 4 : ℝ) * blueV n (blueZ2 n)) := by ring
      linarith
    unfold blueConclusion
    exact le_trans hex (le_trans hstep1 (le_trans hstep2 hstep3))
theorem BlueFareyFirstHitLowerLateBand_of_log_relative
    (C : ℝ) (hC : 0 < C)
    (h : ∃ N₁ : ℕ, 64 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n →
      ∀ p ∈ blueBand n,
        (blueHit n p : ℝ) ≤ (1 + C / Real.log (p : ℝ)) *
          (blueV n (p - 1) - blueV n p)) :
    blueFrozenStatement :=
  blueConclusion_eventually_of_log_relative C hC h
private lemma blue_rpow_eighth_le_of_z1_lt {n p : ℕ} (hn : 1 ≤ n)
    (hp : blueZ1 n < p) (hp2 : 2 ≤ p) :
    (n : ℝ) ^ (1 / 8 : ℝ) ≤ (p : ℝ) := by
  have hcube : (n : ℝ) ≤ (p : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast (Nat.le_of_lt (blue_cube_gt_of_z1_lt hn hp))
  have hle : (n : ℝ) ^ (1 / 8 : ℝ) ≤
      ((p : ℝ) ^ (3 : ℕ)) ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hcube (by norm_num)
  have hbase : ((p : ℝ) ^ (3 : ℕ)) ^ (1 / 8 : ℝ) =
      (p : ℝ) ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_natCast (p : ℝ) 3,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))]
    norm_num
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hmono : (p : ℝ) ^ (3 / 8 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  calc
    (n : ℝ) ^ (1 / 8 : ℝ) ≤ ((p : ℝ) ^ (3 : ℕ)) ^ (1 / 8 : ℝ) := hle
    _ = (p : ℝ) ^ (3 / 8 : ℝ) := hbase
    _ ≤ (p : ℝ) ^ (1 : ℝ) := hmono
    _ = (p : ℝ) := Real.rpow_one _
private lemma blue_mem_PExD_of_mem_band {n p : ℕ} (hn : 64 ≤ n)
    (hp : p ∈ blueBand n) :
    p ∈ PEx.D n ((n : ℝ) ^ (1 / 8 : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hpP : p ∈ blueP (blueHz n) := (Finset.mem_filter.mp hp).1
  have hpLo : blueZ1 n < p := (Finset.mem_filter.mp hp).2
  rcases blue_mem_P_iff.mp hpP with ⟨hp2, hpHz, hpPrime⟩
  have hpsq : p ^ 2 ≤ n := blue_sq_le_of_le_hz hn1 hpHz
  have hplt : p < n := by
    have hsq : p < p ^ 2 := by
      nlinarith [hp2]
    exact lt_of_lt_of_le hsq hpsq
  rw [PEx.D, Finset.mem_filter]
  refine ⟨Finset.mem_Ico.mpr ⟨hp2, hplt⟩, hpPrime.squarefree, ?_⟩
  rw [hpPrime.primeFactors]
  intro r hr
  rw [Finset.mem_singleton] at hr
  subst r
  exact blue_rpow_eighth_le_of_z1_lt hn1 hpLo hp2
private lemma blueRoughRowPrime_card_le_pex
    {n p : ℕ} (hn : 64 ≤ n) (hp : p ∈ blueBand n) :
    (blueRoughRowPrime n p).card ≤
      ((PEx.I n (fun d => blueQlo n d) (fun d => blueQhi n d) p).filter
        (fun q => (n - p * q).Prime)).card := by
  apply Finset.card_le_card
  intro q hq
  rcases Finset.mem_filter.mp hq with ⟨hqCop, hqComplementPrime⟩
  rcases Finset.mem_filter.mp hqCop with ⟨hqRow, _⟩
  rcases Finset.mem_filter.mp hqRow with ⟨hqRange, hqData⟩
  rcases hqData with ⟨hqPrime, hpq, hpqI, hRough⟩
  have hpP : p ∈ blueP (blueHz n) := (Finset.mem_filter.mp hp).1
  have hpPrime : p.Prime := (blue_mem_P_iff.mp hpP).2.2
  have hpqLt : p * q < n := by
    have hup : p * q ≤ (2 * n) / 3 := (Finset.mem_Icc.mp hpqI).2
    omega
  have hQmem : q ∈ PEx.Q n p := by
    rw [PEx.Q, Finset.mem_filter]
    refine ⟨hqRange, hqPrime, hpqLt, ?_⟩
    rw [hpPrime.primeFactors]
    intro r hr
    rw [Finset.mem_singleton] at hr
    subst r
    exact hpq
  have hWindow : blueQlo n p ≤ q ∧ q ≤ blueQhi n p :=
    (blue_mem_I_iff_quot hpPrime.pos).mp hpqI
  rw [Finset.mem_filter]
  refine ⟨?_, hqComplementPrime⟩
  rw [PEx.I, Finset.mem_filter]
  exact ⟨hQmem, hWindow.1, hWindow.2⟩
private lemma blue_prime_excess_le_pex {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 64 ≤ M ∧ ∀ n : ℕ, M ≤ n → Even n →
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueRoughRowPrime n p).card : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2)) ≤
      (∑ p ∈ blueBand n,
        max 0 (8 * RR.S n *
            ((PEx.I n (fun d => blueQlo n d) (fun d => blueQhi n d) p).card : ℝ) /
              Real.log (n : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2)) +
        2 * (ε * (RR.S n * (n : ℝ) / Real.log (n : ℝ) ^ 2)) := by
  obtain ⟨M, hM, hPex⟩ :=
    Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals
      (1 / 8 : ℝ) ε (by norm_num) (by norm_num) hε
  refine ⟨max M 64, le_max_right M 64, ?_⟩
  intro n hn he
  have hnM : M ≤ n := le_trans (le_max_left M 64) hn
  have hn64 : 64 ≤ n := le_trans (le_max_right M 64) hn
  let L : ℝ := Real.log (n : ℝ)
  let D : Finset ℕ := PEx.D n ((n : ℝ) ^ (1 / 8 : ℝ))
  let I : ℕ → Finset ℕ := fun p =>
    PEx.I n (fun d => blueQlo n d) (fun d => blueQhi n d) p
  let R : ℕ → ℝ := fun p =>
    ((I p).filter (fun q => (n - p * q).Prime)).card
  let B : ℕ → ℝ := fun p => 4 * RR.S n * ((I p).card : ℝ) / L
  let e : ℕ → ℝ := fun p => max 0 (R p - B p)
  have hDsum : (∑ d ∈ D, e d) ≤
      ε * (RR.S n * (n : ℝ) / L ^ 2) := by
    have h := (hPex n hnM he ((n : ℝ) ^ (1 / 8 : ℝ)) le_rfl).1
      (fun d => blueQlo n d) (fun d => blueQhi n d)
    dsimp only [e, R, B, I, D, L] at h ⊢
    exact h
  have hBandSum : (∑ p ∈ blueBand n, e p) ≤
      ε * (RR.S n * (n : ℝ) / L ^ 2) := by
    have hsub : (∑ p ∈ blueBand n, e p) ≤ ∑ d ∈ D, e d :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => blue_mem_PExD_of_mem_band hn64 hp)
        (fun p _ _ => le_max_left 0 _)
    exact hsub.trans hDsum
  calc
    (∑ p ∈ blueBand n,
        max 0 (2 * ((blueRoughRowPrime n p).card : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2))
        ≤ ∑ p ∈ blueBand n,
            (max 0 (2 * B p - (blueV n (p - 1) - blueV n p) / 2) +
              2 * e p) := by
          apply Finset.sum_le_sum
          intro p hp
          have hcard : ((blueRoughRowPrime n p).card : ℝ) ≤ R p := by
            dsimp only [R]
            exact_mod_cast blueRoughRowPrime_card_le_pex hn64 hp
          have hR : R p ≤ B p + e p := by
            have hd : R p - B p ≤ e p := le_max_right 0 (R p - B p)
            linarith
          exact BlueFareyPointwise.max_zero_two_mul_le_of_le_add
            (le_max_left 0 (R p - B p)) (hcard.trans hR)
    _ = (∑ p ∈ blueBand n,
          max 0 (2 * B p -
            (blueV n (p - 1) - blueV n p) / 2)) +
        2 * (∑ p ∈ blueBand n, e p) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ p ∈ blueBand n,
          max 0 (8 * RR.S n * ((I p).card : ℝ) / L -
            (blueV n (p - 1) - blueV n p) / 2)) +
        2 * (ε * (RR.S n * (n : ℝ) / L ^ 2)) := by
          have hbase : ∀ p, 2 * B p = 4 * RR.S n * 2 * ((I p).card : ℝ) / L := by
            intro p
            dsimp only [B]
            ring
          have hbase' :
              (∑ p ∈ blueBand n,
                  max 0 (2 * B p -
                    (blueV n (p - 1) - blueV n p) / 2)) =
                ∑ p ∈ blueBand n,
                  max 0 (8 * RR.S n * ((I p).card : ℝ) / L -
                    (blueV n (p - 1) - blueV n p) / 2) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [hbase p]
            ring_nf
          rw [hbase']
          have herr2 : 2 * (∑ p ∈ blueBand n, e p) ≤
              2 * (ε * (RR.S n * (n : ℝ) / L ^ 2)) :=
            mul_le_mul_of_nonneg_left hBandSum (by norm_num : (0 : ℝ) ≤ 2)
          exact add_le_add_right herr2
            (∑ p ∈ blueBand n,
              max 0 (8 * RR.S n * ((I p).card : ℝ) / L -
                (blueV n (p - 1) - blueV n p) / 2))
private lemma blue_hitRowComposite_exists_semiprime
    {n p q : ℕ} (hn : 125 ≤ n) (he : Even n) (hp : p ∈ blueBand n)
    (hq : q ∈ blueHitRowComposite n p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p < r ∧ p < s ∧ r ≤ s ∧
      n - p * q = r * s := by
  have hpP : p ∈ blueP (blueHz n) := (Finset.mem_filter.mp hp).1
  have hpPrime : p.Prime := (blue_mem_P_iff.mp hpP).2.2
  rcases Finset.mem_filter.mp hq with ⟨hqHit, hmNotPrime⟩
  rcases Finset.mem_filter.mp hqHit with ⟨hqRoughCop, hpqCop⟩
  rcases Finset.mem_filter.mp hqRoughCop with ⟨hqRough, _⟩
  rcases Finset.mem_filter.mp hqRough with ⟨hqRange, hqData⟩
  rcases hqData with ⟨hqPrime, hpq, hpqI, hrough⟩
  let m := n - p * q
  have hmI : m ∈ blueI n := by
    dsimp only [m]
    exact blueI_symm he hpqI
  have hm2 : 2 ≤ m := by
    have hlow := (Finset.mem_Icc.mp hmI).1
    omega
  have hpqPos : 0 < p * q := Nat.mul_pos hpPrime.pos hqPrime.pos
  have hmLt : m < n := by
    dsimp only [m]
    exact Nat.sub_lt (by omega) hpqPos
  have hncube : n < p ^ 3 :=
    blue_cube_gt_of_z1_lt (by omega) (Finset.mem_filter.mp hp).2
  have hrank12 : m.primeFactorsList.length = 1 ∨
      m.primeFactorsList.length = 2 :=
    blue_rough_rank_eq_one_or_two hpPrime hm2 hmLt hncube hrough
  have hrank : m.primeFactorsList.length = 2 := by
    rcases hrank12 with h1 | h2
    · exfalso
      cases hl : m.primeFactorsList with
      | nil => simp [hl] at h1
      | cons a t =>
          cases t with
          | nil =>
              have haPrime : a.Prime :=
                Nat.prime_of_mem_primeFactorsList (n := m) (p := a)
                  (by simp [hl])
              have hmEq : m = a := by
                have hp := Nat.prod_primeFactorsList (by omega : m ≠ 0)
                rw [hl] at hp
                simpa using hp.symm
              apply hmNotPrime
              change m.Prime
              rw [hmEq]
              exact haPrime
          | cons b u => simp [hl] at h1
    · exact h2
  obtain ⟨r₀, s₀, hlist⟩ := List.length_eq_two.mp hrank
  have hr₀Prime : r₀.Prime :=
    Nat.prime_of_mem_primeFactorsList (n := m) (p := r₀)
      (by rw [hlist]; simp)
  have hs₀Prime : s₀.Prime :=
    Nat.prime_of_mem_primeFactorsList (n := m) (p := s₀)
      (by rw [hlist]; simp)
  have hmul : m = r₀ * s₀ := by
    have hp := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    rw [hlist] at hp
    simpa using hp.symm
  have hpqLe : p * q ≤ n := by
    have hu := (Finset.mem_Icc.mp hpqI).2
    omega
  have hgtOfMem : ∀ a : ℕ, a ∈ m.primeFactorsList → p < a := by
    intro a ha
    have haPrime : a.Prime :=
      Nat.prime_of_mem_primeFactorsList (n := m) (p := a) ha
    have hpaLe : p ≤ a :=
      hrough a (Nat.mem_primeFactors.mpr
        ⟨haPrime, Nat.dvd_of_mem_primeFactorsList ha, by omega⟩)
    have hpNe : p ≠ a := by
      intro hpa
      subst a
      have hpDivU : p ∣ p * q := dvd_mul_right p q
      have hpDivM : p ∣ m := Nat.dvd_of_mem_primeFactorsList ha
      have hpDivN : p ∣ n := by
        have hsum : p * q + m = n := Nat.add_sub_of_le hpqLe
        rw [← hsum]
        exact Nat.dvd_add hpDivU hpDivM
      have hpDivG : p ∣ Nat.gcd (p * q) n :=
        Nat.dvd_gcd hpDivU hpDivN
      rw [show Nat.gcd (p * q) n = 1 from hpqCop] at hpDivG
      exact hpPrime.ne_one (Nat.eq_one_of_dvd_one hpDivG)
    exact lt_of_le_of_ne hpaLe hpNe
  have hr₀Gt : p < r₀ := hgtOfMem r₀ (by rw [hlist]; simp)
  have hs₀Gt : p < s₀ := hgtOfMem s₀ (by rw [hlist]; simp)
  rcases le_total r₀ s₀ with hrs | hsr
  · exact ⟨r₀, s₀, hr₀Prime, hs₀Prime, hr₀Gt, hs₀Gt, hrs, hmul⟩
  · refine ⟨s₀, r₀, hs₀Prime, hr₀Prime, hs₀Gt, hr₀Gt, hsr, ?_⟩
    change m = s₀ * r₀
    rw [hmul, mul_comm]
private lemma blueHitRowComposite_card_split (n p : ℕ) :
    (blueHitRowComposite n p).card =
      (blueHitRowCompositeSquare n p).card +
        (blueHitRowCompositeNonsquare n p).card := by
  classical
  rw [blueHitRowCompositeSquare, blueHitRowCompositeNonsquare]
  exact (Finset.card_filter_add_card_filter_not
    (fun q => ∃ r : ℕ, r.Prime ∧ n - p * q = r * r)
    (s := blueHitRowComposite n p)).symm
private lemma blue_squareComplementHit_total_le_sqrt {n : ℕ} (hn : 125 ≤ n) :
    (∑ p ∈ blueBand n, (blueHitRowCompositeSquare n p).card) ≤ Nat.sqrt n := by
  classical
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (blueBand n).sigma (fun p => blueHitRowCompositeSquare n p)
  let rOf : (Σ _ : ℕ, ℕ) → ℕ := fun x =>
    if h : ∃ r : ℕ, r.Prime ∧ n - x.1 * x.2 = r * r then
      Classical.choose h
    else 0
  have hsum : (∑ p ∈ blueBand n, (blueHitRowCompositeSquare n p).card) = S.card := by
    calc
      (∑ p ∈ blueBand n, (blueHitRowCompositeSquare n p).card)
          = ∑ p ∈ blueBand n, ∑ q ∈ blueHitRowCompositeSquare n p, (1 : ℕ) := by
              apply Finset.sum_congr rfl
              intro p _
              simp
      _ = ∑ x ∈ S, (1 : ℕ) := by
            exact (Finset.sum_sigma (blueBand n)
              (fun p => blueHitRowCompositeSquare n p) (fun _ => (1 : ℕ))).symm
      _ = S.card := by simp
  have hmaps : Set.MapsTo rOf (S : Set (Σ _ : ℕ, ℕ))
      (Finset.Icc 2 (Nat.sqrt n) : Set ℕ) := by
    intro x hx
    have hx' := Finset.mem_sigma.mp hx
    have hq : x.2 ∈ blueHitRowCompositeSquare n x.1 := hx'.2
    rw [blueHitRowCompositeSquare] at hq
    rcases Finset.mem_filter.mp hq with ⟨hqRow, hex⟩
    have hrEq : rOf x = Classical.choose hex := by
      simp only [rOf, dif_pos hex]
    have hr := Classical.choose_spec hex
    rw [hrEq]
    change Classical.choose hex ∈ Finset.Icc 2 (Nat.sqrt n)
    rw [Finset.mem_Icc]
    constructor
    · exact hr.1.two_le
    · apply (Nat.le_sqrt).2
      have hpqLe : x.1 * x.2 ≤ n := by
        rcases Finset.mem_filter.mp hqRow with ⟨hqHit, _⟩
        rcases Finset.mem_filter.mp hqHit with ⟨hqRowCop, _⟩
        rcases Finset.mem_filter.mp hqRowCop with ⟨hqRough, _⟩
        rcases Finset.mem_filter.mp hqRough with ⟨_, hqData⟩
        rcases hqData with ⟨_, _, hpqI, _⟩
        have hupper := (Finset.mem_Icc.mp hpqI).2
        omega
      have hmulLe : Classical.choose hex * Classical.choose hex ≤ n := by omega
      simpa [pow_two] using hmulLe
  have hinj : (S : Set (Σ _ : ℕ, ℕ)).InjOn rOf := by
    rintro ⟨p, q⟩ hx ⟨p', q'⟩ hy hxy
    have hxMem := Finset.mem_sigma.mp hx
    have hyMem := Finset.mem_sigma.mp hy
    have hq : q ∈ blueHitRowCompositeSquare n p := hxMem.2
    have hq' : q' ∈ blueHitRowCompositeSquare n p' := hyMem.2
    rw [blueHitRowCompositeSquare] at hq hq'
    rcases Finset.mem_filter.mp hq with ⟨hqRow, hex⟩
    rcases Finset.mem_filter.mp hq' with ⟨hqRow', hex'⟩
    have hrxEq : rOf ⟨p, q⟩ = Classical.choose hex := by
      simp only [rOf, dif_pos hex]
    have hryEq : rOf ⟨p', q'⟩ = Classical.choose hex' := by
      simp only [rOf, dif_pos hex']
    have hr := Classical.choose_spec hex
    have hr' := Classical.choose_spec hex'
    have hchoose : Classical.choose hex = Classical.choose hex' := by
      simpa [hrxEq, hryEq] using hxy
    have hsub : n - p * q = n - p' * q' := by
      calc
        n - p * q = Classical.choose hex * Classical.choose hex := hr.2
        _ = Classical.choose hex' * Classical.choose hex' := by rw [hchoose]
        _ = n - p' * q' := hr'.2.symm
    have hpqLe : p * q ≤ n := by
      rcases Finset.mem_filter.mp hqRow with ⟨hqHit, _⟩
      rcases Finset.mem_filter.mp hqHit with ⟨hqRowCop, _⟩
      rcases Finset.mem_filter.mp hqRowCop with ⟨hqRough, _⟩
      rcases Finset.mem_filter.mp hqRough with ⟨_, hqData⟩
      rcases hqData with ⟨_, _, hpqI, _⟩
      have hupper := (Finset.mem_Icc.mp hpqI).2
      omega
    have hp'q'Le : p' * q' ≤ n := by
      rcases Finset.mem_filter.mp hqRow' with ⟨hqHit, _⟩
      rcases Finset.mem_filter.mp hqHit with ⟨hqRowCop, _⟩
      rcases Finset.mem_filter.mp hqRowCop with ⟨hqRough, _⟩
      rcases Finset.mem_filter.mp hqRough with ⟨_, hqData⟩
      rcases hqData with ⟨_, _, hpqI, _⟩
      have hupper := (Finset.mem_Icc.mp hpqI).2
      omega
    have hpPrime : p.Prime := by
      have hband := hxMem.1
      have hpP := (Finset.mem_filter.mp hband).1
      exact (Finset.mem_filter.mp hpP).2
    have hp'Prime : p'.Prime := by
      have hband := hyMem.1
      have hpP := (Finset.mem_filter.mp hband).1
      exact (Finset.mem_filter.mp hpP).2
    have hqPrimeAndLt : q.Prime ∧ p < q := by
      rcases Finset.mem_filter.mp hqRow with ⟨hqHit, _⟩
      rcases Finset.mem_filter.mp hqHit with ⟨hqRowCop, _⟩
      rcases Finset.mem_filter.mp hqRowCop with ⟨hqRough, _⟩
      rcases Finset.mem_filter.mp hqRough with ⟨_, hqData⟩
      exact ⟨hqData.1, hqData.2.1⟩
    have hq'PrimeAndLt : q'.Prime ∧ p' < q' := by
      rcases Finset.mem_filter.mp hqRow' with ⟨hqHit, _⟩
      rcases Finset.mem_filter.mp hqHit with ⟨hqRowCop, _⟩
      rcases Finset.mem_filter.mp hqRowCop with ⟨hqRough, _⟩
      rcases Finset.mem_filter.mp hqRough with ⟨_, hqData⟩
      exact ⟨hqData.1, hqData.2.1⟩
    have hprod : p * q = p' * q' := by omega
    have huniq := BlueFareyPointwise.prime_product_unique_of_lt
      hpPrime hqPrimeAndLt.1
      hp'Prime hq'PrimeAndLt.1 hqPrimeAndLt.2 hq'PrimeAndLt.2 hprod
    exact Sigma.ext huniq.1 (heq_of_eq huniq.2)
  have hcard := Finset.card_le_card_of_injOn rOf hmaps hinj
  rw [hsum]
  refine hcard.trans ?_
  rw [Nat.card_Icc]
  have hsqrt : 2 ≤ Nat.sqrt n := by
    apply (Nat.le_sqrt).2
    omega
  omega
private lemma blue_excess_nonsq_add_sq (n : ℕ) :
    (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowComposite n p).card : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2)) ≤
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowCompositeNonsquare n p).card : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2)) +
        2 * (∑ p ∈ blueBand n, ((blueHitRowCompositeSquare n p).card : ℝ)) := by
  calc
    (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowComposite n p).card : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2))
        ≤ ∑ p ∈ blueBand n,
            (max 0 (2 * ((blueHitRowCompositeNonsquare n p).card : ℝ) -
                (blueV n (p - 1) - blueV n p) / 2) +
              2 * ((blueHitRowCompositeSquare n p).card : ℝ)) := by
            apply Finset.sum_le_sum
            intro p _
            let a : ℝ :=
              2 * ((blueHitRowCompositeNonsquare n p).card : ℝ) -
                (blueV n (p - 1) - blueV n p) / 2
            let b : ℝ := 2 * ((blueHitRowCompositeSquare n p).card : ℝ)
            have hcard := blueHitRowComposite_card_split n p
            have hcardR : ((blueHitRowComposite n p).card : ℝ) =
                ((blueHitRowCompositeSquare n p).card : ℝ) +
                  ((blueHitRowCompositeNonsquare n p).card : ℝ) := by
              exact_mod_cast hcard
            have harg : 2 * ((blueHitRowComposite n p).card : ℝ) -
                  (blueV n (p - 1) - blueV n p) / 2 = a + b := by
              dsimp [a, b]
              rw [hcardR]
              ring
            rw [harg]
            calc
              max 0 (a + b) ≤ max 0 a + max 0 b :=
                BlueFareyPointwise.max_zero_add_le a b
              _ = max 0 a + b := by
                    rw [max_eq_right (by positivity : (0 : ℝ) ≤ b)]
    _ = (∑ p ∈ blueBand n,
          max 0 (2 * ((blueHitRowCompositeNonsquare n p).card : ℝ) -
            (blueV n (p - 1) - blueV n p) / 2)) +
        2 * (∑ p ∈ blueBand n, ((blueHitRowCompositeSquare n p).card : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
private lemma blue_excess_nonsq_sqrt (n : ℕ) (hn : 125 ≤ n) :
    (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowComposite n p).card : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2)) ≤
      (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowCompositeNonsquare n p).card : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2)) +
        2 * (Nat.sqrt n : ℝ) := by
  have hsquare := blue_squareComplementHit_total_le_sqrt hn
  have hsquareR :
      (∑ p ∈ blueBand n, ((blueHitRowCompositeSquare n p).card : ℝ)) ≤
        (Nat.sqrt n : ℝ) := by
    exact_mod_cast hsquare
  have htwo : 2 * (∑ p ∈ blueBand n,
        ((blueHitRowCompositeSquare n p).card : ℝ)) ≤
      2 * (Nat.sqrt n : ℝ) :=
    mul_le_mul_of_nonneg_left hsquareR (by norm_num)
  have h := blue_excess_nonsq_add_sq n
  linarith
private lemma blue_nonsq_exists_distinct
    {n p q : ℕ} (hn : 125 ≤ n) (he : Even n) (hp : p ∈ blueBand n)
    (hq : q ∈ blueHitRowCompositeNonsquare n p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p < r ∧ p < s ∧ r < s ∧
      n - p * q = r * s ∧ Squarefree (r * s) ∧ p * q ∈ blueI n := by
  classical
  rw [blueHitRowCompositeNonsquare] at hq
  rcases Finset.mem_filter.mp hq with ⟨hqRow, hnotSquare⟩
  obtain ⟨r, s, hr, hs, hpr, hps, hrsle, hmul⟩ :=
    blue_hitRowComposite_exists_semiprime hn he hp hqRow
  have hne : r ≠ s := by
    intro hEq
    subst s
    exact hnotSquare ⟨r, hr, hmul⟩
  have hlt : r < s := lt_of_le_of_ne hrsle hne
  have hcop : r.Coprime s :=
    BlueFareyRankTwo.prime_coprime_of_ne hr hs hne
  have hsq : Squarefree (r * s) :=
    (Nat.squarefree_mul hcop).mpr ⟨hr.squarefree, hs.squarefree⟩
  have hpqI : p * q ∈ blueI n := by
    rw [blueHitRowComposite] at hqRow
    rcases Finset.mem_filter.mp hqRow with ⟨hqHit, _⟩
    rw [blueHitRow] at hqHit
    rcases Finset.mem_filter.mp hqHit with ⟨hqRoughCop, _⟩
    rw [blueRoughRowCoprime] at hqRoughCop
    rcases Finset.mem_filter.mp hqRoughCop with ⟨hqRough, _⟩
    rw [blueRoughRow] at hqRough
    rcases Finset.mem_filter.mp hqRough with ⟨_, hqData⟩
    exact hqData.2.2.1
  exact ⟨r, s, hr, hs, hpr, hps, hlt, hmul, hsq, hpqI⟩
private lemma blue_nonsq_weight_ge
    {n p q : ℕ} (hn : 125 ≤ n) (he : Even n) (hp : p ∈ blueBand n)
    (hq : q ∈ blueHitRowCompositeNonsquare n p) :
    (8 / 9 : ℝ) ≤ Recov.W (n - p * q) := by
  classical
  obtain ⟨r, s, hr, hs, hpr, hps, hrs, hmul, _, hpqI⟩ :=
    blue_nonsq_exists_distinct hn he hp hq
  have hncube : n < p ^ 3 :=
    blue_cube_gt_of_z1_lt (by omega) (Finset.mem_filter.mp hp).2
  have hprR : (p : ℝ) < (r : ℝ) := by exact_mod_cast hpr
  have hpsR : (p : ℝ) < (s : ℝ) := by exact_mod_cast hps
  have hpCubeR_R : (p : ℝ) ^ 3 < (r : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hprR (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have hpCubeS_R : (p : ℝ) ^ 3 < (s : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hpsR (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnrCube : (n : ℝ) < (r : ℝ) ^ 3 := by
    have hnP_R : (n : ℝ) < (p : ℝ) ^ 3 := by exact_mod_cast hncube
    nlinarith
  have hnsCube : (n : ℝ) < (s : ℝ) ^ 3 := by
    have hnP_R : (n : ℝ) < (p : ℝ) ^ 3 := by exact_mod_cast hncube
    nlinarith
  have hlogN_lt_r : Real.log (n : ℝ) < 3 * Real.log (r : ℝ) := by
    calc
      Real.log (n : ℝ) < Real.log ((r : ℝ) ^ 3) :=
        Real.log_lt_log hnR hnrCube
      _ = 3 * Real.log (r : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogN_lt_s : Real.log (n : ℝ) < 3 * Real.log (s : ℝ) := by
    calc
      Real.log (n : ℝ) < Real.log ((s : ℝ) ^ 3) :=
        Real.log_lt_log hnR hnsCube
      _ = 3 * Real.log (s : ℝ) := by rw [Real.log_pow]; norm_num
  let m := n - p * q
  have hmI : m ∈ blueI n := by
    dsimp [m]
    exact blueI_symm he hpqI
  have hm2 : 2 ≤ m := by
    have hlow := (Finset.mem_Icc.mp hmI).1
    omega
  have hmposR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpqPos : 0 < p * q := by
    have hlow := (Finset.mem_Icc.mp hpqI).1
    omega
  have hmLt : m < n := by
    dsimp [m]
    exact Nat.sub_lt (by omega) hpqPos
  have hmLtR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmLt
  have hlogM_lt_N : Real.log (m : ℝ) < Real.log (n : ℝ) :=
    Real.log_lt_log hmposR hmLtR
  have hrm_m : (1 / 3 : ℝ) * Real.log (m : ℝ) < Real.log (r : ℝ) := by
    linarith
  have hsm_m : (1 / 3 : ℝ) * Real.log (m : ℝ) < Real.log (s : ℝ) := by
    linarith
  rw [show n - p * q = r * s from hmul]
  apply BlueFareyRankTwo.W_two_ge hr hs hrs
  · simpa [m, hmul] using hrm_m
  · simpa [m, hmul] using hsm_m
private lemma blue_nonsq_card_le_weighted (n p : ℕ) (hn : 125 ≤ n) (he : Even n)
    (hp : p ∈ blueBand n) :
    ((blueHitRowCompositeNonsquare n p).card : ℝ) ≤
      (9 / 8 : ℝ) *
        ∑ q ∈ blueHitRowCompositeNonsquare n p, Recov.W (n - p * q) := by
  have hsum : ((blueHitRowCompositeNonsquare n p).card : ℝ) * (8 / 9 : ℝ) ≤
      ∑ q ∈ blueHitRowCompositeNonsquare n p, Recov.W (n - p * q) := by
    calc ((blueHitRowCompositeNonsquare n p).card : ℝ) * (8 / 9 : ℝ)
        = ∑ _q ∈ blueHitRowCompositeNonsquare n p, (8 / 9 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ blueHitRowCompositeNonsquare n p, Recov.W (n - p * q) :=
          Finset.sum_le_sum fun q hq => blue_nonsq_weight_ge hn he hp hq
  nlinarith [hsum]
private lemma blue_nonsq_weighted_sum_le_candidates
    {n p : ℕ} (hn : 125 ≤ n) (he : Even n) (hp : p ∈ blueBand n) :
    (∑ q ∈ blueHitRowCompositeNonsquare n p, Recov.W (n - p * q)) ≤
      ∑ m ∈ BlueFareyComplement.candidates (blueI n) n p, Recov.W m := by
  classical
  have hpPrime : p.Prime := by
    have hpP : p ∈ blueP (blueHz n) := (Finset.mem_filter.mp hp).1
    exact (blue_mem_P_iff.mp hpP).2.2
  apply BlueFareyComplement.sum_le_candidates
  · exact hpPrime.pos
  · intro q hq
    obtain ⟨r, s, hr, hs, hpr, hps, hrs, hmul, hsq, hpqI⟩ :=
      blue_nonsq_exists_distinct hn he hp hq
    have hle : p * q ≤ n := by
      have hu := (Finset.mem_Icc.mp hpqI).2
      omega
    refine ⟨hle, blueI_symm he hpqI, ?_, r, s, hr, hs, hpr, hps, hrs, hmul⟩
    rw [hmul]
    exact hsq
  · intro m _
    exact le_max_right _ _
private lemma blue_composite_excess_le_weighted (n : ℕ) (hn : 125 ≤ n) (he : Even n) :
    (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowComposite n p).card : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2)) ≤
      (∑ p ∈ blueBand n,
        max 0 ((9 / 4 : ℝ) *
            (∑ m ∈ BlueFareyComplement.candidates (blueI n) n p,
              Recov.W m) -
          (blueV n (p - 1) - blueV n p) / 2)) +
        2 * (Nat.sqrt n : ℝ) := by
  have hsq := blue_excess_nonsq_sqrt n hn
  have hweighted :
      (∑ p ∈ blueBand n,
          max 0 (2 * ((blueHitRowCompositeNonsquare n p).card : ℝ) -
            (blueV n (p - 1) - blueV n p) / 2)) ≤
        ∑ p ∈ blueBand n,
          max 0 ((9 / 4 : ℝ) *
              (∑ m ∈ BlueFareyComplement.candidates (blueI n) n p,
                Recov.W m) -
            (blueV n (p - 1) - blueV n p) / 2) := by
    apply Finset.sum_le_sum
    intro p hp
    have hcard := blue_nonsq_card_le_weighted n p hn he hp
    have hcand := blue_nonsq_weighted_sum_le_candidates hn he hp
    have htwo : 2 * ((blueHitRowCompositeNonsquare n p).card : ℝ) ≤
        (9 / 4 : ℝ) *
          (∑ m ∈ BlueFareyComplement.candidates (blueI n) n p,
            Recov.W m) := by
      have hscaled := mul_le_mul_of_nonneg_left hcand
        (by norm_num : (0 : ℝ) ≤ 9 / 4)
      nlinarith [hcard, hscaled]
    exact max_le_max le_rfl (sub_le_sub_right htwo _)
  linarith [hsq, hweighted]
private lemma blue_excess_le_pexPrime_add_composite {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 125 ≤ M ∧ ∀ n : ℕ, M ≤ n → Even n →
      blueExcess n ≤
        (∑ p ∈ blueBand n,
          max 0 (8 * RR.S n *
              ((PEx.I n (fun d => blueQlo n d) (fun d => blueQhi n d) p).card : ℝ) /
                Real.log (n : ℝ) -
            (blueV n (p - 1) - blueV n p) / 2)) +
          2 * (ε * (RR.S n * (n : ℝ) / Real.log (n : ℝ) ^ 2)) +
        ((∑ p ∈ blueBand n,
          max 0 ((9 / 4 : ℝ) *
              (∑ m ∈ BlueFareyComplement.candidates (blueI n) n p,
                Recov.W m) -
            (blueV n (p - 1) - blueV n p) / 2)) +
        2 * (Nat.sqrt n : ℝ)) := by
  obtain ⟨M, hM, hPex⟩ := blue_prime_excess_le_pex hε
  refine ⟨max M 125, le_max_right M 125, ?_⟩
  intro n hn he
  have hnM : M ≤ n := le_trans (le_max_left M 125) hn
  have hn125 : 125 ≤ n := le_trans (le_max_right M 125) hn
  have hsplit := blue_excess_le_exact_prime_add_composite n hn125 he
  have hprime : (∑ p ∈ blueBand n,
        max 0 (2 * ((blueHitRowPrime n p).card : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2)) ≤
      ∑ p ∈ blueBand n,
        max 0 (2 * ((blueRoughRowPrime n p).card : ℝ) -
          (blueV n (p - 1) - blueV n p) / 2) := by
    apply Finset.sum_le_sum
    intro p _
    have hsub : blueHitRowPrime n p ⊆ blueRoughRowPrime n p := by
      intro q hq
      rw [blueHitRowPrime, Finset.mem_filter] at hq
      rw [blueRoughRowPrime, Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hq.1).1, hq.2⟩
    have hcard : ((blueHitRowPrime n p).card : ℝ) ≤
        (blueRoughRowPrime n p).card := by
      exact_mod_cast Finset.card_le_card hsub
    have hdouble : 2 * ((blueHitRowPrime n p).card : ℝ) ≤
        2 * ((blueRoughRowPrime n p).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard (by norm_num)
    exact max_le_max le_rfl (by linarith)
  have hpex := hPex n hnM he
  calc
    blueExcess n
        ≤ (∑ p ∈ blueBand n,
              max 0 (2 * ((blueHitRowPrime n p).card : ℝ) -
                (blueV n (p - 1) - blueV n p) / 2)) +
            ∑ p ∈ blueBand n,
              max 0 (2 * ((blueHitRowComposite n p).card : ℝ) -
                (blueV n (p - 1) - blueV n p) / 2) := hsplit
    _ ≤ (∑ p ∈ blueBand n,
              max 0 (2 * ((blueRoughRowPrime n p).card : ℝ) -
                (blueV n (p - 1) - blueV n p) / 2)) +
            ∑ p ∈ blueBand n,
              max 0 (2 * ((blueHitRowComposite n p).card : ℝ) -
                (blueV n (p - 1) - blueV n p) / 2) :=
          by linarith [hprime]
    _ ≤ (∑ p ∈ blueBand n,
              max 0 (8 * RR.S n *
                  ((PEx.I n (fun d => blueQlo n d) (fun d => blueQhi n d) p).card : ℝ) /
                    Real.log (n : ℝ) -
                (blueV n (p - 1) - blueV n p) / 2)) +
            2 * (ε * (RR.S n * (n : ℝ) / Real.log (n : ℝ) ^ 2)) +
          ((∑ p ∈ blueBand n,
            max 0 ((9 / 4 : ℝ) *
                (∑ m ∈ BlueFareyComplement.candidates (blueI n) n p,
                  Recov.W m) -
              (blueV n (p - 1) - blueV n p) / 2)) +
          2 * (Nat.sqrt n : ℝ)) := by
          have hcomposite := blue_composite_excess_le_weighted n hn125 he
          linarith [hpex, hcomposite]
end
end Conjectures.Goldbach
