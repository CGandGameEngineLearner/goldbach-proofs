import Mathlib

/-!
The following two sources are from CGandGameEngineLearner/goldbach-proofs.
The square divisor argument below adapts
ChowlaLiouvilleTypeI.liouville_eq_moebius_sq_sum from
Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation, Apache-2.0.
The orthogonality calculation follows the method in
Conjectures.Goldbach.ChowlaReflectedTypeICancellation, Apache-2.0.
-/

namespace TriangleDensity

open Finset ArithmeticFunction
open scoped Classical

noncomputable section

/-- Only the square divisor leaving a squarefree quotient contributes.
We use a common outer interval so the two finite sums can be interchanged. -/
private lemma liouville_squares {X n : ℕ} (hn : n ∈ Icc 1 X) :
    (((-1 : ℝ) ^ n.primeFactorsList.length : ℝ) : ℂ) =
      ∑ d ∈ (Icc 1 X).filter (fun d => d ^ 2 ∣ n), (moebius (n / d ^ 2) : ℂ) := by
  obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn1
  have hliouville : (-1 : ℝ) ^ n.primeFactorsList.length = (liouville n : ℝ) := by
    simp only [liouville_apply hn0, cardFactors_apply, Int.cast_pow, Int.cast_neg, Int.cast_one]
  obtain ⟨b, a, hab, ha⟩ := exists_sq_mul_squarefree n
  have hb : b ≠ 0 := by
    intro h
    apply hn0
    rw [← hab, h]
    simp
  have hb2 : b ^ 2 ∣ n := ⟨a, hab.symm⟩
  have hbn := (dvd_pow_self b two_ne_zero).trans hb2
  have hmem : b ∈ (Icc 1 X).filter (fun d => d ^ 2 ∣ n) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb, (Nat.le_of_dvd hn1 hbn).trans hnX⟩, hb2⟩
  rw [hliouville, Complex.ofReal_intCast, sum_eq_single_of_mem b hmem]
  · have hsq : liouville (b ^ 2) = 1 := by
      rw [sq, liouville_apply_mul, liouville_apply hb,
        ← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [← hab, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero hb) 2),
      liouville_apply_mul, hsq, one_mul, moebius_apply_of_squarefree ha, liouville_apply ha.ne_zero]
  · intro d hd hdb
    suffices hzero : moebius (n / d ^ 2) = 0 by rw [hzero, Int.cast_zero]
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    obtain ⟨hdX, hd2⟩ := mem_filter.mp hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hdX).1
    apply hdb
    apply Nat.eq_of_factorization_eq hd0 hb
    intro p
    have heq := congrArg (fun k : ℕ => k.factorization p)
      ((Nat.mul_div_cancel' hd2).trans hab.symm)
    simp only [Nat.factorization_mul (pow_ne_zero 2 hd0) hs.ne_zero,
      Nat.factorization_mul (pow_ne_zero 2 hb) ha.ne_zero, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at heq
    have h1 := ha.natFactorization_le_one p
    have h2 := hs.natFactorization_le_one p
    omega

private lemma sum_multiples_eq {k : ℕ} (hk : 0 < k) (X : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ (Icc 1 X).filter (fun n => k ∣ n), f n) =
      ∑ m ∈ Icc 1 (X / k), f (k * m) := by
  symm
  refine sum_bij (fun m _ => k * m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
    have hkm : k * m ≤ X := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hk).mp hmX
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk hm1, hkm⟩, dvd_mul_right k m⟩
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hk h
  · intro n hn
    obtain ⟨hnX, hdiv⟩ := mem_filter.mp hn
    obtain ⟨m, rfl⟩ := hdiv
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hnX
    refine ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · apply Nat.pos_of_ne_zero
      intro hm
      simp [hm] at hpos
    · rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm]
      exact hle

private lemma liouville_twist_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (∑ n ∈ Icc 1 X, χ (n : ZMod q) * (((-1 : ℝ) ^ n.primeFactorsList.length : ℝ) : ℂ)) =
      ∑ d ∈ Icc 1 X, χ ((d ^ 2 : ℕ) : ZMod q) *
        ∑ m ∈ Icc 1 (X / d ^ 2), χ (m : ZMod q) * (moebius m : ℂ) := by
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ d ∈ Icc 1 X,
        if d ^ 2 ∣ n then χ (n : ZMod q) * (moebius (n / d ^ 2) : ℂ) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [liouville_squares hn, mul_sum, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hd2 : 0 < d ^ 2 := pow_pos (show 0 < d from (mem_Icc.mp hd).1) 2
      rw [← sum_filter, sum_multiples_eq hd2, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [Nat.mul_div_cancel_left m hd2, Nat.cast_mul, map_mul, mul_assoc]

/-- Dividing the length of a sum by a square gives a summable weight. -/
private lemma length_rpow_le (X d : ℕ) (hd : 0 < d) :
    ((X / d ^ 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤
      (X : ℝ) ^ (4 / 5 : ℝ) * ((d : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by
  have hdiv : ((X / d ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self X (d ^ 2)
  calc
    _ ≤ ((X : ℝ) / (d : ℝ) ^ 2) ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv, ← Real.rpow_two,
        ← Real.rpow_mul (Nat.cast_nonneg d)]
      norm_num

private lemma liouville_twist_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ Y : ℕ, 1 ≤ Y →
      ‖∑ m ∈ Icc 1 Y, χ (m : ZMod q) * (moebius m : ℂ)‖ ≤ B * (Y : ℝ) ^ (4 / 5 : ℝ))
    (X : ℕ) :
    ‖∑ n ∈ Icc 1 X, χ (n : ZMod q) * (((-1 : ℝ) ^ n.primeFactorsList.length : ℝ) : ℂ)‖ ≤
      B * (X : ℝ) ^ (4 / 5 : ℝ) * ∑' d : ℕ, ((d : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by
  have hsum : Summable (fun d : ℕ => ((d : ℝ) ^ (8 / 5 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hM' (Y : ℕ) :
      ‖∑ m ∈ Icc 1 Y, χ (m : ZMod q) * (moebius m : ℂ)‖ ≤ B * (Y : ℝ) ^ (4 / 5 : ℝ) := by
    by_cases hY : 1 ≤ Y
    · exact hM Y hY
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hY), sum_empty, norm_zero]
      positivity
  rw [liouville_twist_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 X, B * (X : ℝ) ^ (4 / 5 : ℝ) * ((d : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul, mul_assoc B]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        ((hM' _).trans (mul_le_mul_of_nonneg_left (length_rpow_le X d (mem_Icc.mp hd).1) hB))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun _ _ => by positivity))
        (by positivity)

/-- Orthogonality at a unit gives the full strength of a uniform twist bound. -/
private lemma progression_of_twists {q b : ℕ} [NeZero q] (hb : b.Coprime q)
    (T : Finset ℕ) (a : ℕ → ℝ) (B : ℝ)
    (hB : ∀ χ : DirichletCharacter ℂ q, ‖∑ n ∈ T, χ (n : ZMod q) * (a n : ℂ)‖ ≤ B) :
    |∑ n ∈ T.filter (fun n => n ≡ b [MOD q]), a n| ≤ B := by
  have hu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have horth :
      (q.totient : ℂ) * ((∑ n ∈ T.filter (fun n => n ≡ b [MOD q]), a n : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ q, χ ((b : ZMod q)⁻¹) *
          ∑ n ∈ T, χ (n : ZMod q) * (a n : ℂ) := by
    simp only [Complex.ofReal_sum, mul_sum]
    rw [sum_filter, sum_comm]
    refine sum_congr rfl fun n _ => ?_
    have he : (b : ZMod q) = (n : ZMod q) ↔ n ≡ b [MOD q] := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
    simp only [← mul_assoc, ← sum_mul]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod q)]
    simp only [he, ite_mul, zero_mul]
  apply le_of_mul_le_mul_left _ hφ
  calc
    _ = ‖(q.totient : ℂ) * ((∑ n ∈ T.filter (fun n => n ≡ b [MOD q]), a n : ℝ) : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := by
      rw [horth]
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hB χ)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, hcard]

private lemma interval_of_initial_sums (q b l r : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r)
    (a : ℕ → ℝ) (B : ℝ)
    (hB : ∀ X : ℕ, X ≤ r →
      |∑ n ∈ (Icc 1 X).filter (fun n => n ≡ b [MOD q]), a n| ≤ B) :
    |∑ n ∈ (Icc l r).filter (fun n => n ≡ b [MOD q]), a n| ≤ 2 * B := by
  let A := fun X => (Icc 1 X).filter (fun n => n ≡ b [MOD q])
  have hsub : A (l - 1) ⊆ A r := by
    intro n hn
    obtain ⟨hnX, hmod⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnl⟩ := mem_Icc.mp hnX
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, by omega⟩, hmod⟩
  have hdiff : (Icc l r).filter (fun n => n ≡ b [MOD q]) = A r \ A (l - 1) := by
    ext n
    by_cases hn : n ≡ b [MOD q]
    · simp only [A, mem_filter, mem_Icc, mem_sdiff, hn, and_true]
      omega
    · simp [A, hn]
  rw [hdiff, sum_sdiff_eq_sub hsub, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hB r le_rfl) (hB (l - 1) (by omega)))

/-- A twisted Moebius estimate at exponent four fifths implies the required
uniform Liouville bound on reduced residue classes. -/
theorem liouville_progression_of_moebius (C : ℝ) (hC : 1 ≤ C)
    (hM : ∀ (q X : ℕ) [NeZero q], 1 ≤ X → ∀ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ Icc 1 X, χ (n : ZMod q) * (moebius n : ℂ)‖ ≤
        C * ((q : ℝ) * 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ)) :
    ∃ D : ℝ, 0 < D ∧
      ∀ q b l r : ℕ, 1 ≤ q → b.Coprime q → 1 ≤ l → l ≤ r →
      |∑ n ∈ (Finset.Icc l r).filter (fun n => n ≡ b [MOD q]),
        (-1 : ℝ) ^ n.primeFactorsList.length| ≤ D * (q : ℝ) ^ (2 : ℕ) * (r : ℝ) ^ (9 / 10 : ℝ) := by
  let S := ∑' d : ℕ, ((d : ℝ) ^ (8 / 5 : ℝ))⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨4 * C * (S + 1), by positivity, ?_⟩
  intro q b l r hq hb hl hlr
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hl.trans hlr
  let B := C * ((q : ℝ) * 2) ^ (1 / 20 : ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hinit (X : ℕ) (hX : X ≤ r) :
      |∑ n ∈ (Icc 1 X).filter (fun n => n ≡ b [MOD q]), (-1 : ℝ) ^ n.primeFactorsList.length| ≤
        B * (r : ℝ) ^ (9 / 10 : ℝ) * S := by
    apply progression_of_twists hb
    intro χ
    have hpow : (X : ℝ) ^ (4 / 5 : ℝ) ≤ (r : ℝ) ^ (9 / 10 : ℝ) := by
      calc
        _ ≤ (r : ℝ) ^ (4 / 5 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hX) (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    exact (liouville_twist_le χ hB (fun Y hY => hM q Y hY χ) X).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB) hS)
  have hmod : ((q : ℝ) * 2) ^ (1 / 20 : ℝ) ≤ (q : ℝ) ^ 2 * 2 := by
    calc
      _ ≤ ((q : ℝ) * 2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by norm_num)
  refine (interval_of_initial_sums q b l r hl hlr
    (fun n => (-1 : ℝ) ^ n.primeFactorsList.length) _ hinit).trans ?_
  calc
    _ ≤ 2 * (C * ((q : ℝ) ^ 2 * 2) * (r : ℝ) ^ (9 / 10 : ℝ) * (S + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul _ (le_add_of_nonneg_right zero_le_one) hS (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod hC0.le) (by positivity)
    _ = _ := by ring

end
end TriangleDensity
