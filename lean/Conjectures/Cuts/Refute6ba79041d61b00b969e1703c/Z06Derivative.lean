import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z05Shifts

section PartDerivative
/- SPDX-License-Identifier: Apache-2.0
Selected lemmas adapted from the public goldbach-proofs library,
Conjectures.Legendre.RichertWeightFloor.BilinearBlock. Only the sections used below are included.
The namespace and dependencies have been changed. -/

namespace Endpoint
open Finset

namespace LegendreFloor.Bilinear

noncomputable section

def inversePhaseDeriv (c α : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  c * (j.factorial : ℝ) / (α - t) ^ (j + 1)

theorem hasDerivAt_inversePhaseDeriv (c α t : ℝ) (j : ℕ) (ht : t < α) :
    HasDerivAt (inversePhaseDeriv c α j) (inversePhaseDeriv c α (j + 1) t) t := by
  have hsub : HasDerivAt (fun x : ℝ => α - x) (-1) t := by
    simpa only [zero_sub] using (hasDerivAt_const t α).fun_sub (hasDerivAt_id' t)
  have hn : α - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hpow := hsub.fun_pow (j + 1)
  have hc := hasDerivAt_const t (c * (j.factorial : ℝ))
  have hd := hc.fun_div hpow (pow_ne_zero (j + 1) hn)
  have he :
      (0 * (α - t) ^ (j + 1) -
        c * (j.factorial : ℝ) * ((j + 1 : ℕ) * (α - t) ^ (j + 1 - 1) * -1)) /
          ((α - t) ^ (j + 1)) ^ 2 = inversePhaseDeriv c α (j + 1) t := by
    unfold inversePhaseDeriv
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, zero_mul, zero_sub,
      mul_neg, neg_neg]
    apply (div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero (j + 1) hn))
      (pow_ne_zero (j + 1 + 1) hn)).mpr
    rw [pow_succ (α - t) (j + 1), pow_succ (α - t) j]
    ring
  exact he ▸ hd

end
end LegendreFloor.Bilinear
section BilinearInvHigherPart

open Finset
open RivatSargos2001
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
  (eK eK_norm eK_neg backwardDifferences vdC_second_derivative)

namespace LegendreFloor.Bilinear

noncomputable section

private theorem phaseSize_le_one (f : ℝ → ℝ) (p q : ℤ) {U : ℝ} (hU : 0 < U)
    (hsize : ((Icc p q).card : ℝ) ≤ U) : phaseSize U f p q ≤ 1 := by
  apply (div_le_one hU).mpr
  calc
    _ ≤ ∑ n ∈ Icc p q, ‖eK (f (n : ℝ))‖ := norm_sum_le _ _
    _ = ((Icc p q).card : ℝ) := by simp
    _ ≤ U := hsize

private theorem phaseSize_neg (f : ℝ → ℝ) (p q : ℤ) (U : ℝ) :
    phaseSize U (fun t => -f t) p q = phaseSize U f p q := by
  unfold phaseSize
  rw [← Complex.norm_conj (∑ n ∈ Icc p q, eK (f n)), map_sum]
  simp only [← eK_neg]

private theorem nat_interval_translate (F : ℝ → ℝ) (p q : ℤ) :
    (∑ n ∈ Icc p q, eK (F (n : ℝ))) =
      ∑ n ∈ Ioc 0 (q - p + 1).toNat, eK (F ((p : ℝ) - 1 + (n : ℝ))) := by
  apply sum_bij (fun n _ => (n - p + 1).toNat)
  · intro n hn
    have hh := mem_Icc.mp hn
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn m hm he
    have h1 := mem_Icc.mp hn
    have h2 := mem_Icc.mp hm
    omega
  · intro n hn
    have hh := mem_Ioc.mp hn
    refine ⟨p - 1 + (n : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    have hh := mem_Icc.mp hn
    have hZ : ((n - p + 1).toNat : ℤ) = n - p + 1 := Int.toNat_of_nonneg (by omega)
    have hR : ((n - p + 1).toNat : ℝ) = (n : ℝ) - p + 1 := by exact_mod_cast hZ
    rw [hR]
    congr 2
    ring

private theorem second_phaseSize (f : ℕ → ℝ → ℝ) (p q : ℤ) {U lam A : ℝ} (hU : 0 < U)
    (hlam : 0 < lam) (hA : 1 ≤ A) (hsize : ((Icc p q).card : ℝ) ≤ U)
    (hd : ∀ j < 2, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), HasDerivAt (f j) (f (j + 1) t) t)
    (h2 : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), lam ≤ f 2 t ∧ f 2 t ≤ A * lam) :
    phaseSize U (f 0) p q ≤ 8 * (A * Real.sqrt lam + 1 / (U * Real.sqrt lam)) := by
  by_cases hpq : p ≤ q
  · let T := (q - p + 1).toNat
    have htInt : (T : ℤ) = q - p + 1 := Int.toNat_of_nonneg (by omega)
    have htReal : (T : ℝ) = (q : ℝ) - p + 1 := by exact_mod_cast htInt
    have htU : (T : ℝ) ≤ U := by
      have hcard : (Icc p q).card = T := by rw [Int.card_Icc]; congr 1; omega
      rwa [hcard] at hsize
    let G := fun n : ℕ => f 0 ((p : ℝ) - 1 + n)
    have hdisc (n : ℕ) (hn0 : 0 < n) (hnT : n < T) :
        lam ≤ (G (n + 1 + 1) - G (n + 1)) - (G (n + 1) - G n) ∧
        (G (n + 1 + 1) - G (n + 1)) - (G (n + 1) - G n) ≤ A * lam := by
      let x := (p : ℝ) - 1 + n
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have hn2 : (n : ℝ) + 1 ≤ T := by exact_mod_cast hnT
      have hdom : Set.Icc x (x + ([1, 1] : List ℝ).sum) ⊆ Set.Icc (p : ℝ) ((q : ℝ) + 1) := by
        intro y hy
        norm_num only [List.sum_cons, List.sum_nil, add_zero] at hy
        dsimp [x] at hy
        exact ⟨by linarith only [hy.1, hn1], by linarith only [hy.2, hn2, htReal]⟩
      obtain ⟨y, hy, he⟩ := differences_mean_value [1, 1] (by simp) f x (by
        intro j hj t ht
        exact hd j (by simpa using hj) t (hdom ht))
      norm_num only [backwardDifferences, List.length_cons, List.length_nil, List.prod_cons,
        List.prod_nil, Nat.reduceAdd, mul_one, one_mul, neg_one_sq] at he
      have hval : (G (n + 1 + 1) - G (n + 1)) - (G (n + 1) - G n) = f 2 y := by
        simp only [G, Nat.cast_add, Nat.cast_one]
        rw [show (p : ℝ) - 1 + (n + 1 + 1) = x + 1 + 1 by dsimp [x]; ring,
          show (p : ℝ) - 1 + (n + 1) = x + 1 by dsimp [x]; ring]
        change _ - _ - (_ - f 0 x) = _
        linarith only [he]
      exact hval ▸ h2 y (hdom hy)
    have hs := vdC_second_derivative (f := G) (a := 0) (b := T)
      (Nat.zero_le T) hlam hA (fun n hn ht => (hdisc n hn ht).1) (fun n hn ht => (hdisc n hn ht).2)
    unfold phaseSize
    rw [nat_interval_translate]
    apply (div_le_div_of_nonneg_right hs hU.le).trans
    rw [Nat.cast_zero, sub_zero]
    have hm : A * (T : ℝ) * Real.sqrt lam ≤ A * U * Real.sqrt lam :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htU (by linarith only [hA]))
        (Real.sqrt_nonneg _)
    calc
      _ ≤ 8 * (A * U * Real.sqrt lam + 1 / Real.sqrt lam) / U := by gcongr
      _ = _ := by field_simp [(Real.sqrt_pos.mpr hlam).ne']
  · unfold phaseSize
    rw [Icc_eq_empty_of_lt (lt_of_not_ge hpq), sum_empty, norm_zero, zero_div]
    have hA0 : 0 ≤ A := by linarith only [hA]
    positivity

private theorem shiftMean_pow_two_pow (L : ℕ) (F : ℤ → ℝ) (r : ℕ) :
    shiftMean L F ^ (2 ^ r) ≤ shiftMean L (fun h => F h ^ (2 ^ r)) := by
  induction r generalizing F with
  | zero => simp
  | succ r ih =>
    simp only [pow_succ' 2 r, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (shiftMean_square L F) _).trans (ih _)

private theorem vdc_power_step (f : ℝ → ℝ) (p q : ℤ) (L r : ℕ) {U : ℝ}
    (hL : 1 ≤ L) (hLU : (L : ℝ) ≤ U) (hsize : ((Icc p q).card : ℝ) ≤ U) :
    phaseSize U f p q ^ (2 ^ (r + 1)) ≤
      8 ^ (2 ^ r) * ((1 / (L : ℝ)) ^ (2 ^ r) +
        shiftMean L (fun h => phaseSize U (phaseShift h f) p (q - h) ^ (2 ^ r))) := by
  let F := fun h => phaseSize U (phaseShift h f) p (q - h)
  let X : ℝ := 1 / (L : ℝ)
  let M := shiftMean L F
  have hU : 0 < U := (show 0 < (L : ℝ) by exact_mod_cast hL).trans_le hLU
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hM : 0 ≤ M := shiftMean_nonneg L F fun _ _ => div_nonneg (norm_nonneg _) hU.le
  have hs : phaseSize U f p q ^ 2 ≤ 4 * (X + M) := by
    have h := normalized_vdc_mean f p q L hL hLU hsize
    change _ ≤ 2 * X + 4 * M at h
    linarith only [h, hX]
  have hmax : X + M ≤ 2 * max X M := by
    linarith only [le_max_left X M, le_max_right X M]
  have hm : (max X M) ^ (2 ^ r) ≤ X ^ (2 ^ r) + M ^ (2 ^ r) := by
    rcases le_total X M with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg hX _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hM _)
  rw [pow_succ' 2 r, pow_mul]
  calc
    _ ≤ (4 * (X + M)) ^ (2 ^ r) := pow_le_pow_left₀ (sq_nonneg _) hs _
    _ ≤ (8 * max X M) ^ (2 ^ r) :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hmax]) _
    _ = 8 ^ (2 ^ r) * (max X M) ^ (2 ^ r) := mul_pow _ _ _
    _ ≤ 8 ^ (2 ^ r) * (X ^ (2 ^ r) + M ^ (2 ^ r)) := by gcongr
    _ ≤ _ := by gcongr; exact shiftMean_pow_two_pow L F r

private theorem forward_derivative_chain (f : ℕ → ℝ → ℝ) (r : ℕ) (p q h : ℤ)
    (hh : 1 ≤ h) {lam A : ℝ}
    (hd : ∀ j < r + 1, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1),
      HasDerivAt (f j) (f (j + 1) t) t)
    (hr : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), lam ≤ f (r + 1) t ∧ f (r + 1) t ≤ A * lam) :
    let g := fun j t => f j (t + (h : ℝ)) - f j t
    (∀ j < r, ∀ t ∈ Set.Icc (p : ℝ) ((q - h : ℤ) + 1),
      HasDerivAt (g j) (g (j + 1) t) t) ∧
    (∀ t ∈ Set.Icc (p : ℝ) ((q - h : ℤ) + 1),
      lam * (h : ℝ) ≤ g r t ∧ g r t ≤ A * (lam * (h : ℝ))) := by
  intro g
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hspan (t : ℝ) (ht : t ∈ Set.Icc (p : ℝ) ((q - h : ℤ) + 1)) :
      Set.Icc t (t + (h : ℝ)) ⊆ Set.Icc (p : ℝ) ((q : ℝ) + 1) := by
    intro x hx
    have hu := ht.2
    push_cast at hu
    exact ⟨ht.1.trans hx.1, by linarith only [hx.2, hu]⟩
  constructor
  · intro j hj t ht
    have h0 := hd j (by omega) t (hspan t ht ⟨le_rfl, by linarith only [hh0]⟩)
    have h1 := hd j (by omega) (t + (h : ℝ))
      (hspan t ht ⟨by linarith only [hh0], le_rfl⟩)
    simpa only [g, Function.comp_def, id, mul_one, Pi.sub_def] using
      (h1.comp t ((hasDerivAt_id t).add_const (h : ℝ))).fun_sub h0
  · intro t ht
    have d x (hx : x ∈ Set.Icc t (t + (h : ℝ))) :=
      hd r (by omega) x (hspan t ht hx)
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (f r) (f (r + 1))
      (show t < t + (h : ℝ) by linarith only [hh0])
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => d x ⟨hx.1.le, hx.2.le⟩)
    rw [show t + (h : ℝ) - t = h by ring, eq_div_iff hh0.ne'] at he
    change f (r + 1) x * (h : ℝ) = g r t at he
    rw [← he]
    exact ⟨mul_le_mul_of_nonneg_right (hr x (hspan t ht ⟨hx.1.le, hx.2.le⟩)).1 hh0.le,
      by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (hr x (hspan t ht ⟨hx.1.le, hx.2.le⟩)).2 hh0.le⟩

private def inverseMomentConst : ℕ → ℝ
  | 0 => 8
  | r + 1 => 8 ^ (2 ^ r) * (1 + 2 * inverseMomentConst r)

private theorem one_le_inverseMomentConst (r : ℕ) : 1 ≤ inverseMomentConst r := by
  induction r with
  | zero => norm_num [inverseMomentConst]
  | succ r ih =>
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith only [ih])

set_option maxHeartbeats 1600000 in
private theorem higher_moment (r : ℕ) (f : ℕ → ℝ → ℝ) (p q : ℤ) {U lam A : ℝ} {k : ℕ}
    (hU : 0 < U) (hlam : 0 < lam) (hA : 1 ≤ A) (hk : 1 ≤ k)
    (hcap : (k : ℝ) ^ (2 ^ r) ≤ U) (hsize : ((Icc p q).card : ℝ) ≤ U)
    (hd : ∀ j < r + 2, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), HasDerivAt (f j) (f (j + 1) t) t)
    (hr : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), lam ≤ f (r + 2) t ∧ f (r + 2) t ≤ A * lam) :
    phaseSize U (f 0) p q ^ (2 ^ r) ≤ inverseMomentConst r *
      (1 / (k : ℝ) ^ (2 ^ r) +
        A * Real.sqrt lam * (k : ℝ) ^ (2 ^ r - 1) +
        (1 / (U * Real.sqrt lam)) / (k : ℝ) ^ (2 ^ r - 1)) := by
  induction r generalizing f q k lam with
  | zero =>
    have h := second_phaseSize f p q hU hlam hA hsize hd hr
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hh : 0 ≤ 1 / (k : ℝ) := by positivity
    simpa only [pow_zero, pow_one, Nat.sub_self, div_one, mul_one, inverseMomentConst] using
      h.trans (mul_le_mul_of_nonneg_left
        (by linarith only [hh] : A * Real.sqrt lam + 1 / (U * Real.sqrt lam) ≤
          1 / (k : ℝ) + A * Real.sqrt lam + 1 / (U * Real.sqrt lam)) (by norm_num : (0 : ℝ) ≤ 8))
  | succ r ih =>
    let K : ℝ := k
    let L := k ^ 2
    let m : ℕ := 2 ^ r
    let C := inverseMomentConst r
    let X : ℝ := 1 / K ^ (2 * m)
    let P := A * Real.sqrt lam * (K ^ 2) ^ (m - 1)
    let Q := (1 / (U * Real.sqrt lam)) / (K ^ 2) ^ (m - 1)
    let B := A * Real.sqrt lam * K ^ (2 * m - 1)
    let J := (1 / (U * Real.sqrt lam)) / K ^ (2 * m - 1)
    let F := fun h => phaseSize U (phaseShift h (f 0)) p (q - h) ^ m
    have hK1 : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
    have hK : 0 < K := zero_lt_one.trans_le hK1
    have hm : 1 ≤ m := Nat.one_le_two_pow
    have hExp : 2 ^ (r + 1) = 2 * m := pow_succ' _ _
    have hExp' : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    have hL : 1 ≤ L := one_le_pow₀ hk
    have hUcap : (L : ℝ) ^ m ≤ U := by
      change ((k ^ 2 : ℕ) : ℝ) ^ m ≤ U
      rw [Nat.cast_pow, ← pow_mul, ← hExp]
      exact hcap
    have hLU : (L : ℝ) ≤ U := by
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have hLm : (L : ℝ) ≤ (L : ℝ) ^ m := by
        simpa only [pow_one] using pow_le_pow_right₀ hL1 hm
      exact hLm.trans hUcap
    have hA0 : 0 ≤ A := by linarith only [hA]
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    have hC : 0 ≤ C := zero_le_one.trans (one_le_inverseMomentConst r)
    have hpoint (h : ℤ) (hh : h ∈ Ico (1 : ℤ) L) :
        F h ≤ C * (X + P * shiftRoot h + Q * shiftInvRoot h) := by
      have hh0 := (mem_Ico.mp hh).1
      have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
      let g := fun j t => f j (t + (h : ℝ)) - f j t
      have hchain := forward_derivative_chain f (r + 2) p q h hh0
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 2] using hd)
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 2] using hr)
      change (∀ j < r + 2, ∀ t ∈ Set.Icc (p : ℝ) ((q - h : ℤ) + 1),
        HasDerivAt (g j) (g (j + 1) t) t) ∧
        (∀ t ∈ Set.Icc (p : ℝ) ((q - h : ℤ) + 1),
          lam * (h : ℝ) ≤ g (r + 2) t ∧ g (r + 2) t ≤ A * (lam * (h : ℝ))) at hchain
      have hs' : ((Icc p (q - h)).card : ℝ) ≤ U :=
        (Nat.cast_le.mpr (card_le_card (Icc_subset_Icc le_rfl (by omega)))).trans hsize
      have hshift : phaseShift h (f 0) = fun t => -g 0 t := by
        funext t
        dsimp [phaseShift, g]
        ring
      change phaseSize U (phaseShift h (f 0)) p (q - h) ^ m ≤ _
      rw [hshift, phaseSize_neg]
      have hi := ih g (q - h) (mul_pos hlam hhR) hL hUcap hs' hchain.1 hchain.2
      change _ ≤ C * (1 / (L : ℝ) ^ m + A * Real.sqrt (lam * (h : ℝ)) * (L : ℝ) ^ (m - 1) +
        (1 / (U * Real.sqrt (lam * (h : ℝ)))) / (L : ℝ) ^ (m - 1)) at hi
      apply hi.trans_eq
      have hLK : (L : ℝ) = K ^ 2 := by dsimp only [L, K]; exact Nat.cast_pow _ _
      rw [hLK, Real.sqrt_mul hlam.le]
      dsimp only [X, P, Q, shiftRoot, shiftInvRoot]
      rw [pow_mul K 2 m]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have havg : shiftMean L F ≤ C * (X + P * Real.sqrt L + Q * (2 / Real.sqrt L)) := by
      apply (shiftMean_mono L hpoint).trans
      rw [shiftMean_mul, shiftMean_add, shiftMean_add, shiftMean_mul, shiftMean_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (shiftMean_const L hX)
          (mul_le_mul_of_nonneg_left (shiftMean_root L) hP))
          (mul_le_mul_of_nonneg_left (shiftMean_invRoot L hL) hQ)) hC
    have hrootL : Real.sqrt (L : ℝ) = K := by
      change Real.sqrt ((k ^ 2 : ℕ) : ℝ) = _
      rw [Nat.cast_pow, Real.sqrt_sq hK.le]
    have hPX : P * K = B := by
      dsimp only [P, B]
      rw [mul_assoc (A * Real.sqrt lam), ← pow_mul, ← pow_succ, hExp']
    have hQX : Q * (2 / K) = 2 * J := by
      dsimp only [Q, J]
      rw [← pow_mul, show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hrootL, hPX, hQX] at havg
    have hdiag : (1 / (L : ℝ)) ^ m = X := by
      simp only [L, Nat.cast_pow, div_pow, one_pow, X, ← pow_mul, K]
    have hv := vdc_power_step (f 0) p q L r hL hLU hsize
    change _ ≤ 8 ^ m * ((1 / (L : ℝ)) ^ m + shiftMean L F) at hv
    rw [hdiag, hExp] at hv
    rw [hExp]
    change _ ≤ (8 : ℝ) ^ m * (1 + 2 * C) * (X + B + J)
    calc
      _ ≤ (8 : ℝ) ^ m * (X + C * (X + B + 2 * J)) :=
        hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl havg) (by positivity))
      _ ≤ (8 : ℝ) ^ m * (1 + 2 * C) * (X + B + J) := by
        rw [mul_assoc (8 ^ m)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [hB, hJ, mul_nonneg hC hX, mul_nonneg hC hB]

def higherDerivativeConstant (r : ℕ) : ℝ :=
  2 + 2 * inverseMomentConst r * (1 + 2 ^ (2 ^ r))

theorem two_le_higherDerivativeConstant (r : ℕ) : 2 ≤ higherDerivativeConstant r := by
  have h := (zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_inverseMomentConst r)
  unfold higherDerivativeConstant
  exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 1600000 in
private theorem higher_derivative_size (r : ℕ) (f : ℕ → ℝ → ℝ) (p q : ℤ) {U lam A : ℝ}
    (hU : 0 < U) (hlam : 0 < lam) (hA : 1 ≤ A) (hsize : ((Icc p q).card : ℝ) ≤ U)
    (hd : ∀ j < r + 2, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), HasDerivAt (f j) (f (j + 1) t) t)
    (hr : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), lam ≤ f (r + 2) t ∧ f (r + 2) t ≤ A * lam) :
    let m : ℕ := 2 ^ r
    let d : ℕ := 2 * m - 1
    let R := lam ^ (-(1 / (2 * (d : ℝ)) : ℝ))
    let W := U ^ (1 / (m : ℝ) : ℝ)
    phaseSize U (f 0) p q ≤ higherDerivativeConstant r * A * (1 / R + R / W) := by
  intro m d R W
  let C := inverseMomentConst r
  let D := higherDerivativeConstant r
  let T := D * A
  let Z := phaseSize U (f 0) p q
  let x := 1 / R
  let y := R / W
  have hm : 1 ≤ m := Nat.one_le_two_pow
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hD := two_le_higherDerivativeConstant r
  have hT : 2 ≤ T := hD.trans (le_mul_of_one_le_right (by linarith only [hD]) hA)
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hR : 0 < R := Real.rpow_pos_of_pos hlam _
  have hW : 0 < W := Real.rpow_pos_of_pos hU _
  have hZ : 0 ≤ Z := div_nonneg (norm_nonneg _) hU.le
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hWpow : W ^ m = U := by
    dsimp only [W]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le, one_div_mul_cancel hmR.ne', Real.rpow_one]
  change Z ≤ T * (x + y)
  by_cases hsmall : 1 ≤ R
  · let k := ⌈R⌉₊
    let K : ℝ := k
    have hKlo : R ≤ K := Nat.le_ceil _
    have hKhi : K ≤ 2 * R := by
      have h := Nat.ceil_lt_add_one hR.le
      change K < R + 1 at h
      linarith only [h, hsmall]
    have hK : 0 < K := hR.trans_le hKlo
    have hk : 1 ≤ k := by
      have hkR : (1 : ℝ) ≤ (k : ℝ) := hsmall.trans hKlo
      exact_mod_cast hkR
    by_cases hcap : K ^ m ≤ U
    · have hmoment := higher_moment r f p q hU hlam hA hk hcap hsize hd hr
      change Z ^ m ≤ C * (1 / K ^ m + A * Real.sqrt lam * K ^ (m - 1) +
        (1 / (U * Real.sqrt lam)) / K ^ (m - 1)) at hmoment
      have hC : 0 ≤ C := zero_le_one.trans (one_le_inverseMomentConst r)
      have hA0 : 0 ≤ A := zero_le_one.trans hA
      have hRp : R ^ d = (Real.sqrt lam)⁻¹ := by
        dsimp only [R]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le,
          show -(1 / (2 * (d : ℝ)) : ℝ) * (d : ℝ) = -(1 / 2 : ℝ) by field_simp,
          Real.rpow_neg hlam.le, Real.sqrt_eq_rpow]
      have hS : Real.sqrt lam * R ^ (m - 1) = x ^ m := by
        have hcast : d = m + (m - 1) := by dsimp [d]; omega
        have hs : R ^ d * Real.sqrt lam = 1 := by
          rw [hRp, inv_mul_cancel₀ (Real.sqrt_pos.mpr hlam).ne']
        rw [hcast, pow_add] at hs
        dsimp only [x]
        rw [div_pow, one_pow, eq_div_iff (pow_ne_zero _ hR.ne')]
        linear_combination hs
      have hYpow : y ^ m = R ^ m / U := by dsimp [y]; rw [div_pow, hWpow]
      have hdiag : 1 / K ^ m ≤ x ^ m := by
        dsimp only [x]
        rw [div_pow, one_pow]
        exact div_le_div_of_nonneg_left zero_le_one (pow_pos hR _) (pow_le_pow_left₀ hR.le hKlo _)
      have hpos : Real.sqrt lam * K ^ (m - 1) ≤ 2 ^ (m - 1) * x ^ m := by
        calc
          _ ≤ Real.sqrt lam * (2 * R) ^ (m - 1) := by gcongr
          _ = _ := by rw [mul_pow, ← hS]; ring
      have hneg : (1 / (U * Real.sqrt lam)) / K ^ (m - 1) ≤ y ^ m := by
        calc
          _ ≤ (1 / (U * Real.sqrt lam)) / R ^ (m - 1) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hR _) (pow_le_pow_left₀ hR.le hKlo _)
          _ = _ := by rw [div_div, mul_assoc, hS, hYpow]; dsimp [x]; rw [div_pow, one_pow]; field_simp
      have hx' := pow_le_pow_left₀ hx (le_add_of_nonneg_right hy : x ≤ x + y) m
      have hy' := pow_le_pow_left₀ hy (le_add_of_nonneg_left hx : y ≤ x + y) m
      have ha₁ := le_mul_of_one_le_left (by positivity : 0 ≤ x ^ m) hA
      have ha₂ := le_mul_of_one_le_left (by positivity : 0 ≤ y ^ m) hA
      have hp₂ : (2 : ℝ) ^ (m - 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos' : A * Real.sqrt lam * K ^ (m - 1) ≤ A * (2 ^ m * x ^ m) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hpos.trans (mul_le_mul_of_nonneg_right hp₂ (pow_nonneg hx _))) hA0
      have hnumeric :
          1 / K ^ m + A * Real.sqrt lam * K ^ (m - 1) +
              (1 / (U * Real.sqrt lam)) / K ^ (m - 1) ≤
            2 * (1 + 2 ^ m) * A * (x + y) ^ m := by
        have hM := mul_le_mul_of_nonneg_left hx' (show 0 ≤ (2 : ℝ) ^ m * A by positivity)
        have hMX := mul_le_mul_of_nonneg_left hx' hA0
        have hMY := mul_le_mul_of_nonneg_left hy' hA0
        have hrem : 0 ≤ 2 ^ m * A * (x + y) ^ m := by positivity
        nlinarith only [hdiag, hpos', hneg, ha₁, ha₂, hM, hMX, hMY, hrem]
      apply (pow_le_pow_iff_left₀ hZ (by positivity : 0 ≤ T * (x + y)) (by omega : m ≠ 0)).mp
      have hTpow : T ≤ T ^ m := by simpa only [pow_one] using pow_le_pow_right₀ hT1 hm
      calc
        _ ≤ C * (2 * (1 + 2 ^ m) * A * (x + y) ^ m) :=
          hmoment.trans (mul_le_mul_of_nonneg_left hnumeric hC)
        _ ≤ T * (x + y) ^ m := by
          have hT' : T = (2 + 2 * C * (1 + 2 ^ m)) * A := rfl
          rw [hT']
          nlinarith only [show 0 ≤ A * (x + y) ^ m by positivity]
        _ ≤ T ^ m * (x + y) ^ m := mul_le_mul_of_nonneg_right hTpow (by positivity)
        _ = _ := (mul_pow _ _ _).symm
    · have hWK : W ≤ K := by
        apply (pow_le_pow_iff_left₀ hW.le hK.le (by omega : m ≠ 0)).mp
        rw [hWpow]
        exact (lt_of_not_ge hcap).le
      have hy1 : 1 ≤ 2 * y := by
        change 1 ≤ 2 * (R / W)
        rw [← mul_div_assoc, one_le_div hW]
        exact hWK.trans hKhi
      exact (phaseSize_le_one (f 0) p q hU hsize).trans (calc
        1 ≤ 2 * y := hy1
        _ ≤ T * (x + y) := mul_le_mul hT (le_add_of_nonneg_left hx) hy (by linarith only [hT]))
  · have hx1 : 1 ≤ x := (one_le_div hR).mpr (lt_of_not_ge hsmall).le
    exact (phaseSize_le_one (f 0) p q hU hsize).trans (calc
      1 ≤ x + y := hx1.trans (le_add_of_nonneg_right hy)
      _ ≤ T * (x + y) := le_mul_of_one_le_left (by positivity) hT1)

theorem higher_derivative_signed (r : ℕ) (f : ℕ → ℝ → ℝ) (p q : ℤ) {U lam A : ℝ}
    (hU : 0 < U) (hlam : 0 < lam) (hA : 1 ≤ A) (hsize : ((Icc p q).card : ℝ) ≤ U)
    (hd : ∀ j < r + 2, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), HasDerivAt (f j) (f (j + 1) t) t)
    (hr : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1), lam ≤ f (r + 2) t ∧ f (r + 2) t ≤ A * lam) :
    let m : ℕ := 2 ^ r
    let d : ℕ := 2 * m - 1
    let σ : ℝ := 1 / (2 * (d : ℝ))
    let β : ℝ := 1 - 1 / (m : ℝ)
    ‖∑ j ∈ Icc p q, eK (f 0 j)‖ ≤
      higherDerivativeConstant r * A * (U * lam ^ σ + U ^ β * lam ^ (-σ)) := by
  intro m d σ β
  have h := higher_derivative_size r f p q hU hlam hA hsize hd hr
  change _ / U ≤
    higherDerivativeConstant r * A * (1 / lam ^ (-σ) + lam ^ (-σ) / U ^ (1 / (m : ℝ) : ℝ)) at h
  have he : U / U ^ (1 / (m : ℝ) : ℝ) = U ^ β := by
    dsimp only [β]
    rw [Real.rpow_sub hU, Real.rpow_one]
  apply ((div_le_iff₀ hU).mp h).trans_eq
  have hrec : 1 / lam ^ (-σ) = lam ^ σ := by
    rw [Real.rpow_neg hlam.le, one_div, inv_inv]
  rw [hrec, ← he]
  ring

end
end LegendreFloor.Bilinear
end BilinearInvHigherPart

end Endpoint
end PartDerivative
