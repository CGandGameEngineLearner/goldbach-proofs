import Mathlib

namespace LiLiuParityPrimeGapAux

open Finset

theorem conj_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {a : ZMod N} (ha : IsUnit a) :
    (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
  have h1 : ‖χ a‖ = 1 := by
    obtain ⟨u, rfl⟩ := ha
    exact χ.unit_norm_eq_one u
  have h2 : χ a * χ a⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
  rw [← Complex.inv_eq_conj h1]
  exact (eq_inv_of_mul_eq_one_right h2).symm

theorem ortho {N : ℕ} [NeZero N] (x m : ZMod N) :
    ∑ χ : DirichletCharacter ℂ N, χ x * (starRingEnd ℂ) (χ m) =
      if IsUnit m ∧ m = x then (N.totient : ℂ) else 0 := by
  by_cases hm : IsUnit m
  · have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm x
    have e : ∑ χ : DirichletCharacter ℂ N, χ x * (starRingEnd ℂ) (χ m) =
        ∑ χ : DirichletCharacter ℂ N, χ m⁻¹ * χ x :=
      Finset.sum_congr rfl (fun χ _ => by rw [conj_char χ hm, mul_comm])
    rw [e, h]
    by_cases hx : m = x
    · rw [if_pos hx, if_pos ⟨hm, hx⟩]
    · rw [if_neg hx, if_neg (fun h => hx h.2)]
  · have e : ∀ χ : DirichletCharacter ℂ N, χ x * (starRingEnd ℂ) (χ m) = 0 := by
      intro χ
      rw [MulChar.map_nonunit χ hm, map_zero, mul_zero]
    rw [Finset.sum_congr rfl (fun χ _ => e χ), Finset.sum_const_zero, if_neg (fun h => hm h.1)]

theorem sum_single_of {I : Finset ℕ} {f : ℕ → ℂ} {P : ℕ → Prop} [DecidablePred P] {m₀ : ℕ}
    (h0 : m₀ ∈ I) (huniq : ∀ m ∈ I, f m ≠ 0 → P m → m = m₀) :
    ∑ m ∈ I, (if P m then f m else 0) = if P m₀ then f m₀ else 0 := by
  rw [Finset.sum_eq_single m₀]
  · intro m hm hne
    by_cases hP : P m
    · rw [if_pos hP]
      by_contra hf
      exact hne (huniq m hm hf hP)
    · rw [if_neg hP]
  · intro h
    exact absurd h0 h

theorem eq_sub_of_cast_eq_neg {N m n : ℕ} (hN : 0 < N) (hm : 3 * m ≥ N ∧ 3 * m ≤ 2 * N)
    (hn : 3 * n ≥ N ∧ 3 * n ≤ 2 * N) (h : (m : ZMod N) = -(n : ZMod N)) : m = N - n := by
  have h0 : ((m + n : ℕ) : ZMod N) = 0 := by
    push_cast
    rw [h]
    ring
  rw [ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k
      · omega
      · rfl
    · have h3 := Nat.mul_le_mul_left N h2
      omega
  subst hk1
  omega

theorem inner_reflect {N : ℕ} [NeZero N] (b : ℕ → ℝ)
    (hb : ∀ n : ℕ, b n ≠ 0 → 3 * n ≥ N ∧ 3 * n ≤ 2 * N) {n : ℕ} (hn : n ∈ Icc 1 N) :
    ∑ m ∈ Icc 1 N, (b n : ℂ) * (b m : ℂ) *
        (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N) then (N.totient : ℂ) else 0) =
      (N.totient : ℂ) * ((if Nat.Coprime n N then b n * b (N - n) else 0 : ℝ) : ℂ) := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases hbn : b n = 0
  · simp [hbn]
  · have hnr := hb n hbn
    have hmem : N - n ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum : ∑ m ∈ Icc 1 N, (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N)
        then (b m : ℂ) else 0) =
        if IsUnit ((N - n : ℕ) : ZMod N) ∧ ((N - n : ℕ) : ZMod N) = -(n : ZMod N)
          then (b (N - n) : ℂ) else 0 := by
      apply sum_single_of hmem
      intro m _ hfm hP
      have hbm : b m ≠ 0 := by exact_mod_cast hfm
      exact eq_sub_of_cast_eq_neg hNpos (hb m hbm) hnr hP.2
    have hcastsub : ((N - n : ℕ) : ZMod N) = -(n : ZMod N) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    have hcop : Nat.Coprime (N - n) N ↔ Nat.Coprime n N := Nat.coprime_self_sub_left (by omega)
    have hu2 : (IsUnit ((N - n : ℕ) : ZMod N) ∧ ((N - n : ℕ) : ZMod N) = -(n : ZMod N)) ↔
        Nat.Coprime n N := by
      rw [ZMod.isUnit_iff_coprime, hcop]
      exact and_iff_left hcastsub
    have hL : ∑ m ∈ Icc 1 N, (b n : ℂ) * (b m : ℂ) *
        (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N) then (N.totient : ℂ) else 0) =
        (b n : ℂ) * (N.totient : ℂ) *
          ∑ m ∈ Icc 1 N, (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N)
              then (b m : ℂ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> ring
    rw [hL, hsum]
    simp only [hu2]
    split_ifs <;> push_cast <;> ring

theorem parity_gap_eq_count (N : ℕ) [NeZero N] :
    let w : ℕ → ℝ := fun n => if n.Prime ∧ N ≤ 3 * n ∧ 3 * n ≤ 2 * N then 1 else 0
    let P := fun s : ℂ => (2 / (N.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ N, if χ (-1 : ZMod N) = s then
        ‖∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * χ (n : ZMod N)‖ ^ 2 else 0
    P 1 - P (-1) = 2 * ∑ n ∈ Finset.Icc 1 N,
      if Nat.Coprime n N then w n * w (N - n) else 0 := by
  classical
  let w : ℕ → ℝ := fun n => if n.Prime ∧ N ≤ 3 * n ∧ 3 * n ≤ 2 * N then 1 else 0
  let P : ℂ → ℝ := fun s => (2 / (N.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ N, if χ (-1 : ZMod N) = s then
        ‖∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * χ (n : ZMod N)‖ ^ 2 else 0
  change P 1 - P (-1) = 2 * ∑ n ∈ Finset.Icc 1 N,
      if Nat.Coprime n N then w n * w (N - n) else 0
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hφpos : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have hchar : ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = 1 ∨ χ (-1 : ZMod N) = -1 := by
    intro χ
    have hsq : (χ (-1 : ZMod N)) ^ 2 = 1 := by
      rw [sq, ← map_mul]
      have hone : (-1 : ZMod N) * (-1 : ZMod N) = 1 := by ring
      rw [hone, map_one]
    exact sq_eq_one_iff.mp hsq
  have hw_support : ∀ n : ℕ, w n ≠ 0 → 3 * n ≥ N ∧ 3 * n ≤ 2 * N := by
    intro n hn
    dsimp [w] at hn
    split_ifs at hn with h
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd rfl hn
  have hinner : ∀ χ : DirichletCharacter ℂ N,
      χ (-1 : ZMod N) * ((∑ n ∈ Icc 1 N, (w n : ℂ) * χ (n : ZMod N)) *
        (starRingEnd ℂ) (∑ n ∈ Icc 1 N, (w n : ℂ) * χ (n : ZMod N))) =
      ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
        (w n : ℂ) * (w m : ℂ) *
          (χ (-(n : ZMod N)) * (starRingEnd ℂ) (χ (m : ZMod N))) := by
    intro χ
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hneg : χ (-(n : ZMod N)) = χ (-1) * χ (n : ZMod N) := by
      rw [← map_mul]
      simp
    rw [hneg]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have hPterm : ∀ χ : DirichletCharacter ℂ N,
      (((if χ (-1 : ZMod N) = 1 then
          ‖∑ n ∈ Icc 1 N, (w n : ℂ) * χ (n : ZMod N)‖ ^ 2 else 0 : ℝ) -
        (if χ (-1 : ZMod N) = -1 then
          ‖∑ n ∈ Icc 1 N, (w n : ℂ) * χ (n : ZMod N)‖ ^ 2 else 0 : ℝ)) : ℂ) =
      χ (-1 : ZMod N) * ((∑ n ∈ Icc 1 N, (w n : ℂ) * χ (n : ZMod N)) *
        (starRingEnd ℂ) (∑ n ∈ Icc 1 N, (w n : ℂ) * χ (n : ZMod N))) := by
    intro χ
    rcases hchar χ with h1 | hm1
    · rw [h1]
      have hne : ¬ ((1 : ℂ) = -1) := by norm_num
      rw [if_pos rfl, if_neg hne, Complex.ofReal_zero, sub_zero, one_mul]
      rw [Complex.mul_conj']
      simp [Complex.ofReal_pow]
    · rw [hm1]
      have hne : ¬ ((-1 : ℂ) = 1) := by norm_num
      rw [if_neg hne, if_pos rfl, Complex.ofReal_zero, zero_sub]
      rw [Complex.mul_conj']
      simp [Complex.ofReal_pow]
  have hsumχ : ∀ n ∈ Icc 1 N,
      ∑ m ∈ Icc 1 N, ∑ χ : DirichletCharacter ℂ N,
        (w n : ℂ) * (w m : ℂ) *
          (χ (-(n : ZMod N)) * (starRingEnd ℂ) (χ (m : ZMod N))) =
      ∑ m ∈ Icc 1 N, (w n : ℂ) * (w m : ℂ) *
        (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N) then (N.totient : ℂ) else 0) := by
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.mul_sum, ortho]
  have hφc : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.totient_pos.mpr hNpos)
  have hcoef : (2 / (N.totient : ℂ)) * (N.totient : ℂ) = 2 := by
    field_simp
  have hPexpr : P 1 - P (-1) = (2 / (N.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ N,
        ((if χ (-1 : ZMod N) = 1 then
            ‖∑ n ∈ Icc 1 N, (w n : ℂ) * χ (n : ZMod N)‖ ^ 2 else 0 : ℝ) -
          (if χ (-1 : ZMod N) = -1 then
            ‖∑ n ∈ Icc 1 N, (w n : ℂ) * χ (n : ZMod N)‖ ^ 2 else 0 : ℝ)) := by
    dsimp [P]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hcast : (((P 1 - P (-1)) : ℝ) : ℂ) =
      2 * ((∑ n ∈ Icc 1 N,
        (if Nat.Coprime n N then w n * w (N - n) else 0 : ℝ)) : ℂ) := by
    rw [hPexpr]
    push_cast
    rw [Finset.sum_congr rfl (fun χ _ => hPterm χ)]
    rw [Finset.sum_congr rfl (fun χ _ => hinner χ)]
    have hReorder :
        (∑ χ : DirichletCharacter ℂ N, ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
          (w n : ℂ) * (w m : ℂ) *
            (χ (-(n : ZMod N)) * (starRingEnd ℂ) (χ (m : ZMod N)))) =
        ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N, ∑ χ : DirichletCharacter ℂ N,
          (w n : ℂ) * (w m : ℂ) *
            (χ (-(n : ZMod N)) * (starRingEnd ℂ) (χ (m : ZMod N))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_comm]
    rw [hReorder]
    rw [Finset.sum_congr rfl hsumχ]
    rw [Finset.sum_congr rfl (fun n hn => inner_reflect w hw_support hn)]
    have hfac : (∑ n ∈ Icc 1 N, ((N.totient : ℂ) *
          ((if Nat.Coprime n N then w n * w (N - n) else 0 : ℝ) : ℂ))) =
        (N.totient : ℂ) * ∑ n ∈ Icc 1 N,
          ((if Nat.Coprime n N then w n * w (N - n) else 0 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
    rw [hfac]
    rw [← mul_assoc, hcoef]
  apply Complex.ofReal_injective
  rw [hcast]
  push_cast
  ring

end LiLiuParityPrimeGapAux
