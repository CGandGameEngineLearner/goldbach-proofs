import Mathlib

namespace RoughTiltSieve26


theorem tiltFirst : (∀ (y α : ℝ), (1 / 3 : ℝ) < y → y < (1 / 2 : ℝ) →
      0 ≤ α → α ≤ 1 / (3 * y - 1) →
      let w : ℝ → ℝ := fun t => if t ≤ y then 1 / 2 + α * ((1 - y) / 2 - t) else 0
      (∀ t : ℝ, 0 ≤ w t) ∧
      (∀ (k : ℕ) (t : Fin k → ℝ), Odd k → 3 ≤ k →
        (∀ i, 0 < t i) → (∑ i, t i = 1) →
        ((Finset.univ.filter (fun i => y < t i)).card ≤ 1) →
        1 ≤ ∑ i, w (t i))) := by
  intro y α hy hy' ha ha' w
  have bound := (le_div_iff₀ (show 0 < 3*y-1 by linarith)).mp ha'
  have pos : 0 ≤ 1/2 + α * ((1-y)/2) := by
    exact add_nonneg (by norm_num) (mul_nonneg ha (by linarith))
  constructor
  · intro t
    dsimp [w]
    split
    · rename_i ht
      linarith [mul_nonneg ha (sub_nonneg.mpr ht)]
    · exact le_rfl
  intro k t _ hk _ hs hcard
  have calcSum (S : Finset (Fin k)) (hS : ∀ i ∈ S, t i ≤ y) :
      ∑ i ∈ S, w (t i) = S.card * (1/2 + α * ((1-y)/2)) - α * ∑ i ∈ S, t i := by
    calc
      _ = ∑ i ∈ S, (1/2 + α * ((1-y)/2) - α * t i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        dsimp [w]
        rw [ite_eq_left (hS i hi)]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  by_cases he : ∃ i, y < t i
  · obtain ⟨a, hay⟩ := he
    have hS : ∀ i ∈ Finset.univ.erase a, t i ≤ y := by
      intro i hi
      by_contra! hi'
      have hia := Finset.card_le_one.mp hcard i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩) a
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hay⟩)
      exact (Finset.mem_erase.mp hi).1 hia
    have hwa : w (t a) = 0 := ite_eq_right (not_le.mpr hay)
    have hst := Finset.sum_erase_add Finset.univ t (Finset.mem_univ a)
    rw [hs] at hst
    rw [← Finset.sum_erase_add Finset.univ (fun i => w (t i)) (Finset.mem_univ a),
      hwa, add_zero, calcSum _ hS]
    have hc : 2 ≤ (↑(Finset.univ.erase a).card : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (show 2 ≤ k - 1 by omega)
    linarith [mul_le_mul_of_nonneg_right hc pos, mul_le_mul_of_nonneg_left
      (show ∑ i ∈ Finset.univ.erase a, t i ≤ 1-y by linarith) ha]
  · push Not at he
    rw [calcSum _ (fun i _ => he i), hs, Finset.card_univ, Fintype.card_fin]
    linarith [mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ k by exact_mod_cast hk) pos]


set_option maxHeartbeats 1500000 in
theorem tiltMiddle :
  (∀ (N z y : ℕ) (w : ℕ → ℝ) (lamMinus : ℕ → ℝ) (lamPlus : ℕ → ℕ → ℝ)
      (D : ℕ) (MainSieve Ebgc : ℝ) (R3 : Finset ℕ),
      3 ≤ N → 2 ≤ z → z ≤ y →
      (∀ q : ℕ, 0 ≤ w q) →
      (∀ m : ℕ, 1 ≤ m →
        (∑ d ∈ Finset.Icc 1 D, if d ∣ m then lamMinus d else 0) ≤
          if z < m.minFac then (1 : ℝ) else 0) →
      (∀ q m : ℕ, q.Prime → z < q → q ≤ y → 1 ≤ m →
        (if z < m.minFac then (1 : ℝ) else 0) ≤
          ∑ d ∈ Finset.Icc 1 D, if d ∣ m then lamPlus q d else 0) →
      let P := (Finset.Ico 1 (2 * N)).filter (fun p => p.Prime ∧ p < 2 * N - 1)
      let Q := (Finset.Icc (z + 1) y).filter Nat.Prime
      let oddInd : ℕ → ℝ := fun m => (1 - ((ArithmeticFunction.moebius m : ℤ) : ℝ)) / 2
      let W : ℕ → ℝ := fun m => 1 - ∑ q ∈ Q.filter (fun q => q ∣ m), w q
      (∀ p ∈ P, ¬ (2 * N - p).Prime → z < (2 * N - p).minFac →
        oddInd (2 * N - p) * W (2 * N - p) ≤ (if p ∈ R3 then (1 : ℝ) else 0)) →
      MainSieve ≤
        (∑ p ∈ P, ∑ d ∈ Finset.Icc 1 D, if d ∣ (2 * N - p) then lamMinus d else 0) -
        (∑ q ∈ Q, w q * ∑ p ∈ P.filter (fun p => q ∣ (2 * N - p)),
          ∑ d ∈ Finset.Icc 1 D, if d ∣ (2 * N - p) then lamPlus q d else 0) →
      |(∑ p ∈ P, ((ArithmeticFunction.moebius (2 * N - p) : ℤ) : ℝ) *
          (∑ d ∈ Finset.Icc 1 D, if d ∣ (2 * N - p) then lamMinus d else 0)) -
        (∑ q ∈ Q, w q * ∑ p ∈ P.filter (fun p => q ∣ (2 * N - p)),
          ((ArithmeticFunction.moebius (2 * N - p) : ℤ) : ℝ) *
            ∑ d ∈ Finset.Icc 1 D, if d ∣ (2 * N - p) then lamPlus q d else 0)| ≤ Ebgc →
      (0 < (1 / 2 : ℝ) * (MainSieve - Ebgc) - (R3.card : ℝ) →
        ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 + p2 = 2 * N)) := by
  classical
  intro N z y w lm lp D Main E R hN hz hy hw hlo hhi P Q oddInd W hb hs he hpos
  by_contra hno
  let m (p : ℕ) := 2 * N - p
  let μ (p : ℕ) : ℝ := (ArithmeticFunction.moebius (m p) : ℤ)
  let A (p : ℕ) := ∑ d ∈ Finset.Icc 1 D, if d ∣ m p then lm d else 0
  let B (q p : ℕ) := ∑ d ∈ Finset.Icc 1 D, if d ∣ m p then lp q d else 0
  let F (p : ℕ) := Q.filter fun q => q ∣ m p
  let T (p : ℕ) := ∑ q ∈ F p, w q * B q p
  have switch (f : ℕ → ℝ) :
      (∑ q ∈ Q, w q * ∑ p ∈ P.filter (fun p => q ∣ m p), f p * B q p) =
        ∑ p ∈ P, f p * T p := by
    simp only [T, F, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [mul_left_comm]
  have s1 := switch (fun _ => 1)
  simp only [one_mul] at s1
  change Main ≤ (∑ p ∈ P, A p) -
      (∑ q ∈ Q, w q * ∑ p ∈ P.filter (fun p => q ∣ m p), B q p) at hs
  change |(∑ p ∈ P, μ p * A p) -
      (∑ q ∈ Q, w q * ∑ p ∈ P.filter (fun p => q ∣ m p), μ p * B q p)| ≤ E at he
  rw [s1, ← Finset.sum_sub_distrib] at hs
  rw [switch μ, ← Finset.sum_sub_distrib] at he
  have htop : (∑ p ∈ P, oddInd (m p) * (A p - T p)) ≤ (R.card : ℝ) := by
    refine le_trans (b := ∑ p ∈ P, if p ∈ R then (1 : ℝ) else 0) ?_ ?_
    · refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, hpr, hlt⟩ := Finset.mem_filter.mp hp
      have hm : 1 ≤ m p := by dsimp [m]; omega
      have ho : 0 ≤ oddInd (m p) := by
        have hu : (ArithmeticFunction.moebius (m p) : ℤ) ≤ 1 :=
          (le_abs_self _).trans ArithmeticFunction.abs_moebius_le_one
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hu)) (by norm_num)
      let I : ℝ := if z < (m p).minFac then 1 else 0
      have ht : (∑ q ∈ F p, w q) * I ≤ T p := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (hw q)
        obtain ⟨hq', hprime⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
        obtain ⟨hzq,hqy⟩ := Finset.mem_Icc.mp hq'
        exact hhi q (m p) hprime hzq hqy hm
      have ha : A p - T p ≤ W (m p) * I := by
        change A p - T p ≤ (1 - ∑ q ∈ F p, w q) * I
        rw [sub_mul, one_mul]
        exact sub_le_sub (hlo _ hm) ht
      apply (mul_le_mul_of_nonneg_left ha ho).trans
      unfold I
      split
      · rw [mul_one]
        exact hb p hp (fun h => hno ⟨p,m p,hpr,h,by dsimp [m]; omega⟩) ‹_›
      · simp only [mul_zero]
        split <;> norm_num
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card (show P.filter (· ∈ R) ⊆ R from
        fun _ h => (Finset.mem_filter.mp h).2)
  have hid : (∑ p ∈ P, oddInd (m p) * (A p - T p)) =
      (1 / 2 : ℝ) * ((∑ p ∈ P, (A p - T p)) - ∑ p ∈ P, (μ p * A p - μ p * T p)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (1 - μ p) / 2 * _ = _
    ring
  rw [hid] at htop
  linarith only [hpos, hs, (abs_le.mp he).2, htop]


set_option maxHeartbeats 600000 in
theorem tiltLast :
  (∀ (J K : ℕ) (R c1 c2 αgrp L Lam : ℝ),
      1 ≤ J → 1 ≤ K → 0 < R → 0 < c1 → 0 < c2 → 0 < αgrp → 0 < L → 0 < Lam →
      c1 * (J : ℝ) * Lam ≤ R * c2 * Real.log ((J : ℝ) + 1) →
      2 * R * (K : ℝ) * Lam ≤ αgrp * L →
      Lam ^ 2 ≤ (αgrp * c2 * Real.log 2) / (2 * c1 * (K : ℝ)) * L) ∧
    (∀ (K : ℕ) (R c1 L Lam C : ℝ),
      1 ≤ K → 0 < R → 0 < c1 → 3 ≤ L → 0 < Lam → 0 < C →
      R ≤ Real.log L →
      2 * C * (Real.log L) ^ 2 / (c1 * (K : ℝ)) ≤ Lam →
      L ^ C ≤ Real.exp (c1 * (K : ℝ) * Lam / (2 * R))) := by
  constructor
  · intro J K R c1 c2 αgrp L Lam hJ hK hR hc1 hc2 hα hL hLam h1 h2
    have hJ' : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hp : (J : ℝ) + 1 ≤ (2 : ℝ)^J := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self : J < 2^J)
    have hj := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hj
    have h3 : c1 * Lam ≤ R * c2 * Real.log 2 := by
      apply (mul_le_mul_iff_right₀ hJ').mp
      exact (show (J : ℝ) * (c1 * Lam) = c1 * (J : ℝ) * Lam by ring).le.trans
        (h1.trans ((mul_le_mul_of_nonneg_left hj (mul_nonneg hR.le hc2.le)).trans
          (by apply le_of_eq; ring)))
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (c1 * Lam) * (2 * (K : ℝ) * Lam) := by ring
      _ ≤ (R * c2 * Real.log 2) * (2 * (K : ℝ) * Lam) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (2 * R * (K : ℝ) * Lam) * (c2 * Real.log 2) := by ring
      _ ≤ (αgrp * L) * (c2 * Real.log 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  · intro K R c1 L Lam C hK hR hc1 hL hLam hC h1 h2
    have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hlog : 0 < Real.log L := hR.trans_le h1
    rw [Real.rpow_def_of_pos (by linarith : 0 < L), Real.exp_le_exp]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 2 * C * Real.log L * R := by ring
      _ ≤ 2 * C * Real.log L * Real.log L := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * C * (Real.log L)^2 := by ring
      _ ≤ Lam * (c1 * (K : ℝ)) := (div_le_iff₀ (by positivity)).mp h2
      _ = _ := by ring

end RoughTiltSieve26

open RoughTiltSieve26

theorem Conjectures.Goldbach.RoughS0TiltedParitySieveAndWall22eCore : (by
  classical
  exact
    (∀ (y α : ℝ), (1 / 3 : ℝ) < y → y < (1 / 2 : ℝ) →
      0 ≤ α → α ≤ 1 / (3 * y - 1) →
      let w : ℝ → ℝ := fun t => if t ≤ y then 1 / 2 + α * ((1 - y) / 2 - t) else 0
      (∀ t : ℝ, 0 ≤ w t) ∧
      (∀ (k : ℕ) (t : Fin k → ℝ), Odd k → 3 ≤ k →
        (∀ i, 0 < t i) → (∑ i, t i = 1) →
        ((Finset.univ.filter (fun i => y < t i)).card ≤ 1) →
        1 ≤ ∑ i, w (t i))) ∧
    (∀ (N z y : ℕ) (w : ℕ → ℝ) (lamMinus : ℕ → ℝ) (lamPlus : ℕ → ℕ → ℝ)
      (D : ℕ) (MainSieve Ebgc : ℝ) (R3 : Finset ℕ),
      3 ≤ N → 2 ≤ z → z ≤ y →
      (∀ q : ℕ, 0 ≤ w q) →
      (∀ m : ℕ, 1 ≤ m →
        (∑ d ∈ Finset.Icc 1 D, if d ∣ m then lamMinus d else 0) ≤
          if z < m.minFac then (1 : ℝ) else 0) →
      (∀ q m : ℕ, q.Prime → z < q → q ≤ y → 1 ≤ m →
        (if z < m.minFac then (1 : ℝ) else 0) ≤
          ∑ d ∈ Finset.Icc 1 D, if d ∣ m then lamPlus q d else 0) →
      let P := (Finset.Ico 1 (2 * N)).filter (fun p => p.Prime ∧ p < 2 * N - 1)
      let Q := (Finset.Icc (z + 1) y).filter Nat.Prime
      let oddInd : ℕ → ℝ := fun m => (1 - ((ArithmeticFunction.moebius m : ℤ) : ℝ)) / 2
      let W : ℕ → ℝ := fun m => 1 - ∑ q ∈ Q.filter (fun q => q ∣ m), w q
      (∀ p ∈ P, ¬ (2 * N - p).Prime → z < (2 * N - p).minFac →
        oddInd (2 * N - p) * W (2 * N - p) ≤ (if p ∈ R3 then (1 : ℝ) else 0)) →
      MainSieve ≤
        (∑ p ∈ P, ∑ d ∈ Finset.Icc 1 D, if d ∣ (2 * N - p) then lamMinus d else 0) -
        (∑ q ∈ Q, w q * ∑ p ∈ P.filter (fun p => q ∣ (2 * N - p)),
          ∑ d ∈ Finset.Icc 1 D, if d ∣ (2 * N - p) then lamPlus q d else 0) →
      |(∑ p ∈ P, ((ArithmeticFunction.moebius (2 * N - p) : ℤ) : ℝ) *
          (∑ d ∈ Finset.Icc 1 D, if d ∣ (2 * N - p) then lamMinus d else 0)) -
        (∑ q ∈ Q, w q * ∑ p ∈ P.filter (fun p => q ∣ (2 * N - p)),
          ((ArithmeticFunction.moebius (2 * N - p) : ℤ) : ℝ) *
            ∑ d ∈ Finset.Icc 1 D, if d ∣ (2 * N - p) then lamPlus q d else 0)| ≤ Ebgc →
      (0 < (1 / 2 : ℝ) * (MainSieve - Ebgc) - (R3.card : ℝ) →
        ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 + p2 = 2 * N)) ∧
    (∀ (J K : ℕ) (R c1 c2 αgrp L Lam : ℝ),
      1 ≤ J → 1 ≤ K → 0 < R → 0 < c1 → 0 < c2 → 0 < αgrp → 0 < L → 0 < Lam →
      c1 * (J : ℝ) * Lam ≤ R * c2 * Real.log ((J : ℝ) + 1) →
      2 * R * (K : ℝ) * Lam ≤ αgrp * L →
      Lam ^ 2 ≤ (αgrp * c2 * Real.log 2) / (2 * c1 * (K : ℝ)) * L) ∧
    (∀ (K : ℕ) (R c1 L Lam C : ℝ),
      1 ≤ K → 0 < R → 0 < c1 → 3 ≤ L → 0 < Lam → 0 < C →
      R ≤ Real.log L →
      2 * C * (Real.log L) ^ 2 / (c1 * (K : ℝ)) ≤ Lam →
      L ^ C ≤ Real.exp (c1 * (K : ℝ) * Lam / (2 * R)))) := by
  exact ⟨tiltFirst, tiltMiddle, tiltLast⟩
