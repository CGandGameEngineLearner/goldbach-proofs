import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.Defs
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.PrimeRow

open Finset

namespace Conjectures.Goldbach
noncomputable section

private lemma blueI_symm {n u : ℕ} (he : Even n) (hu : u ∈ blueI n) :
    n - u ∈ blueI n := by
  rcases he with ⟨k, rfl⟩
  simp only [blueI, Finset.mem_Icc] at hu ⊢
  omega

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

private lemma blueExcess_le_sum_of_pointwise_bound {n : ℕ} (e : ℕ → ℝ)
    (he : ∀ p ∈ blueBand n, 0 ≤ e p)
    (h : ∀ p ∈ blueBand n,
      (blueHit n p : ℝ) ≤
        (blueV n (p - 1) - blueV n p) + e p) :
    blueExcess n ≤ ∑ p ∈ blueBand n, e p := by
  unfold blueExcess
  refine Finset.sum_le_sum ?_
  intro p hp
  have hle : (blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p) ≤ e p := by
    linarith [h p hp]
  calc
    max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p))
        ≤ max 0 (e p) := max_le_max le_rfl hle
    _ = e p := max_eq_right (he p hp)

private lemma blueConclusion_of_primeRowStageBounds {n : ℕ}
    (hn : 125 ≤ n) (he : Even n)
    (L : ℕ → List ℕ) (a : ℕ → ℕ → ℝ) (err : ℕ → ℕ → ℝ)
    (hnd : ∀ p ∈ blueBand n, (L p).Nodup)
    (hL : ∀ p ∈ blueBand n, ∀ q ∈ L p, q ∈ blueSievePrimes p)
    (hstage : ∀ p ∈ blueBand n, ∀ j, j ≤ (L p).length →
      (-1 : ℝ) ^ j *
          BlueFareyBjs.switchStageMass (bluePrimeRowBase n p)
            (fun _ => (1 : ℝ)) (blueSievePrimes p)
            (blueShiftBad n p) (L p) j ≤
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
        (blueV n (p - 1) - blueV n p) + e p := by
    intro p hp
    have hpP : p ∈ blueP (blueHz n) := (Finset.mem_filter.mp hp).1
    have hpPrime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hp_lo : blueZ1 n < p := (Finset.mem_filter.mp hp).2
    have hp_hi : p ≤ blueHz n :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
    have hnat := blue_hit_le_two_hitRow hn he hpPrime hp_lo hp_hi
    have hhit : (blueHit n p : ℝ) ≤
        2 * ((blueHitRow n p).card : ℝ) := by
      exact_mod_cast hnat
    have hrow := two_mul_bluePrimeRow_card_le_drop_add_of_bjsStageBounds
      hpPrime (L p) (hnd p hp) (hL p hp) (a p) (err p) (hstage p hp)
    exact hhit.trans (by simpa [e] using hrow)
  have he_nonneg : ∀ p ∈ blueBand n, 0 ≤ e p := by
    intro p hp
    dsimp [e]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj =>
      herr p hp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hex := blueExcess_le_sum_of_pointwise_bound (n := n) e he_nonneg hpoint
  unfold blueConclusion
  exact hex.trans hbudget

theorem blue_frozenStatement_of_primeRowStageBounds
    (h : ∃ N₀ : ℕ, 125 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n →
      ∃ (L : ℕ → List ℕ) (a err : ℕ → ℕ → ℝ),
        (∀ p ∈ blueBand n, (L p).Nodup) ∧
        (∀ p ∈ blueBand n, ∀ q ∈ L p, q ∈ blueSievePrimes p) ∧
        (∀ p ∈ blueBand n, ∀ j, j ≤ (L p).length →
          (-1 : ℝ) ^ j *
              BlueFareyBjs.switchStageMass (bluePrimeRowBase n p)
                (fun _ => (1 : ℝ)) (blueSievePrimes p)
                (blueShiftBad n p) (L p) j ≤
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
  exact blueConclusion_of_primeRowStageBounds (by omega) he
    L a err hnd hL hst herr hbud

end
end Conjectures.Goldbach
