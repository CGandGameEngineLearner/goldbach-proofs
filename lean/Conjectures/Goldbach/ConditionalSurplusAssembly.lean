import Mathlib

/-!
# Conditional surplus assembly for the frozen 5-power statement

Tool module derived from verified work on the movan.tech Goldbach desk
(derivation session 2026-11-30). All contents depend only on `Mathlib`.

This module isolates the assembly layer of the frozen desk statement
L-goldbach-cut-238e3d427d5f922101a320bb: it proves that a single analytic
coverage premise implies the full frozen surplus statement.

The premise: the core set of `t` representable as `p + 2^(e0+1) + 2^(e1+1)`
with `p ≡ 3 (mod 4)` prime and both exponents at least one (so both powers are
at least `4`) covers more than half of the class `t ≡ 3 (mod 4)` below `N`,
for all large `N` divisible by `8`. The premise is a hypothesis parameter of
the root theorem and is NOT proved here; every implication piece is proved.

Reusable items in `Conjectures.Goldbach.ConditionalSurplusAssembly_aux`:

* `ShiftRep` / `FrozenPred`: the plain and the `Fin`-bounded representation
  predicates, with bridges `shiftRep_of_frozen` / `frozen_of_shiftRep`.
* `CoreRep`: prime `≡ 3 (mod 4)` plus two powers at least `4`, `Fin`-bounded
  for decidability; `coreRep_mod_four`, and the power-splitting memberships
  `coreRep_shiftRep_two` / `coreRep_shiftRep_three` (using
  `2^(k+1) = 2^k + 2^k`), which give the factor-two headroom of the assembly.
* `card_T`: the target class has exactly `N / 4` elements when `4 ∣ N`.
* `coverage_card_le`: the Cauchy–Schwarz coverage bound.
* `frozen_from_core`: the full assembly, premise implies frozen statement.

中文说明：本模块把桌面冻结命题的「装配层」整理为可引用工具：把解析覆盖前提
（核心集覆盖目标类的一半以上）显式参数化后，完整证明其蕴含冻结 surplus 命题
（常数换算为 2(1/2 + c) = 1 + 2c）。前提本身不在此模块内证明，其余推论均已核验。

## Main results
- `Conjectures.Goldbach.ConditionalSurplusAssembly`
-/

namespace Conjectures.Goldbach.ConditionalSurplusAssembly_aux

open Finset

/-- Plain representation of `t` as a prime plus `m` powers of two (exponent form `2^(e+1)`). -/
abbrev ShiftRep (m t : ℕ) : Prop :=
  ∃ (p : ℕ) (e : Fin m → ℕ), Nat.Prime p ∧ t = p + ∑ i : Fin m, (2 : ℕ) ^ (e i + 1)

/-- The frozen statement's inner predicate, with explicit `Fin` bounds. -/
abbrev FrozenPred (m t : ℕ) : Prop :=
  ∃ (x3 : Fin (t + 1)) (x4 : Fin m → Fin (t + 1)),
    Nat.Prime (x3 : ℕ) ∧ t = (x3 : ℕ) + ∑ i : Fin m, (2 : ℕ) ^ ((x4 i : ℕ) + 1)

/-- The representation we actually count: prime `≡ 3 (mod 4)` plus two powers `≥ 4`,
with `Fin`-bounded witnesses so that the predicate is decidable. -/
abbrev CoreRep (t : ℕ) : Prop :=
  ∃ (p e0 e1 : Fin (t + 1)), Nat.Prime (p : ℕ) ∧ (p : ℕ) % 4 = 3 ∧
    1 ≤ (e0 : ℕ) ∧ 1 ≤ (e1 : ℕ) ∧
    t = (p : ℕ) + (2 : ℕ) ^ ((e0 : ℕ) + 1) + (2 : ℕ) ^ ((e1 : ℕ) + 1)

theorem shiftRep_of_frozen {m t : ℕ} (h : FrozenPred m t) : ShiftRep m t := by
  obtain ⟨x3, x4, hp, he⟩ := h
  exact ⟨(x3 : ℕ), fun i => (x4 i : ℕ), hp, he⟩

theorem frozen_of_shiftRep {m t : ℕ} (h : ShiftRep m t) : FrozenPred m t := by
  obtain ⟨p, e, hp, he⟩ := h
  have hterm : ∀ i : Fin m, (2 : ℕ) ^ (e i + 1) ≤ t := by
    intro i
    have h1 : (2 : ℕ) ^ (e i + 1) ≤ ∑ j : Fin m, (2 : ℕ) ^ (e j + 1) :=
      Finset.single_le_sum (f := fun j : Fin m => (2 : ℕ) ^ (e j + 1))
        (fun j _ => by positivity) (Finset.mem_univ i)
    calc (2 : ℕ) ^ (e i + 1) ≤ ∑ j : Fin m, (2 : ℕ) ^ (e j + 1) := h1
      _ ≤ p + ∑ j : Fin m, (2 : ℕ) ^ (e j + 1) := Nat.le_add_left _ _
      _ = t := he.symm
  have hp_lt : p < t + 1 := by omega
  have he_lt : ∀ i : Fin m, e i < t + 1 := by
    intro i
    have h2 : e i + 1 < 2 ^ (e i + 1) := Nat.lt_two_pow_self
    have h3 : e i + 1 < t := lt_of_lt_of_le h2 (hterm i)
    omega
  exact ⟨⟨p, hp_lt⟩, fun i => ⟨e i, he_lt i⟩, hp, by simpa using he⟩

theorem odd_of_mod_four_eq_three {t : ℕ} (h : t % 4 = 3) : Odd t := by
  have hd := Nat.div_add_mod t 4
  rw [h] at hd
  exact ⟨2 * (t / 4) + 1, by omega⟩

theorem coreRep_mod_four {t : ℕ} (h : CoreRep t) : t % 4 = 3 := by
  obtain ⟨p, e0, e1, hp, hp4, h0, h1, he⟩ := h
  rw [he]
  have hA : (2 : ℕ) ^ ((e0 : ℕ) + 1) ≡ 0 [MOD 4] := by
    rw [Nat.modEq_zero_iff_dvd]
    exact dvd_trans (by norm_num : (4 : ℕ) ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 (by omega))
  have hB : (2 : ℕ) ^ ((e1 : ℕ) + 1) ≡ 0 [MOD 4] := by
    rw [Nat.modEq_zero_iff_dvd]
    exact dvd_trans (by norm_num : (4 : ℕ) ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 (by omega))
  have hp' : (p : ℕ) ≡ 3 [MOD 4] := by
    have h := (Nat.mod_modEq (p : ℕ) 4).symm
    rwa [hp4] at h
  have hsum : (p : ℕ) + 2 ^ ((e0 : ℕ) + 1) + 2 ^ ((e1 : ℕ) + 1) ≡ 3 [MOD 4] :=
    (hp'.add hA).add hB
  have h3 : (3 : ℕ) % 4 = 3 := by norm_num
  rw [Nat.ModEq, h3] at hsum
  exact hsum

theorem coreRep_shiftRep_two {t : ℕ} (h : CoreRep t) : ShiftRep 2 t := by
  obtain ⟨p, e0, e1, hp, hp4, h0, h1, he⟩ := h
  refine ⟨(p : ℕ), ![(e0 : ℕ), (e1 : ℕ)], hp, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

theorem coreRep_shiftRep_three {t : ℕ} (h : CoreRep t) : ShiftRep 3 t := by
  obtain ⟨p, e0, e1, hp, hp4, h0, h1, he⟩ := h
  have hsplit : (2 : ℕ) ^ ((e1 : ℕ) + 1) = 2 ^ ((e1 : ℕ) - 1 + 1) + 2 ^ ((e1 : ℕ) - 1 + 1) := by
    have hh : (e1 : ℕ) - 1 + 1 = (e1 : ℕ) := by omega
    rw [hh, Nat.pow_succ]
    ring
  refine ⟨(p : ℕ), ![(e0 : ℕ), (e1 : ℕ) - 1, (e1 : ℕ) - 1], hp, ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

theorem card_mod4_three {N : ℕ} (h4 : 4 ∣ N) :
    ((Finset.Ioo (0 : ℕ) N).filter (fun t => t % 4 = 3)).card = N / 4 := by
  have himg : (Finset.Ioo (0 : ℕ) N).filter (fun t => t % 4 = 3)
      = (Finset.range (N / 4)).image (fun k => 4 * k + 3) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h0, hN⟩, hmod⟩
      have hd : 4 * (t / 4) + 3 = t := by
        have h := Nat.div_add_mod t 4
        rw [hmod] at h
        exact h
      have eN : 4 * (N / 4) = N := Nat.mul_div_cancel' h4
      refine ⟨t / 4, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      have eN : 4 * (N / 4) = N := Nat.mul_div_cancel' h4
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hc : 4 * k + 3 = 3 + 4 * k := by omega
      rw [hc, Nat.add_mul_mod_self_left]
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simp only at hab
    omega

theorem card_T {N : ℕ} (h4 : 4 ∣ N) :
    ((Finset.filter Odd (Finset.Ioo (0 : ℕ) N)).filter (fun t => t % 4 = 3)).card
      = N / 4 := by
  have hEq : (Finset.filter Odd (Finset.Ioo (0 : ℕ) N)).filter (fun t => t % 4 = 3)
      = (Finset.Ioo (0 : ℕ) N).filter (fun t => t % 4 = 3) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, odd_of_mod_four_eq_three h2⟩, h2⟩
  rw [hEq, card_mod4_three h4]

/-- Cauchy–Schwarz coverage bound for a nonnegative multiplicity function. -/
theorem coverage_card_le {α : Type*} (s : Finset α) (r : α → ℕ) :
    ((s.filter (fun x => 0 < r x)).card : ℕ) * ∑ x ∈ s, (r x) ^ 2
      ≥ (∑ x ∈ s, r x) ^ 2 := by
  classical
  have h1 : ∑ x ∈ s.filter (fun x => 0 < r x), r x = ∑ x ∈ s, r x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro x _
    split_ifs with h
    · rfl
    · omega
  have h2 : (∑ x ∈ s.filter (fun x => 0 < r x), r x) ^ 2
      ≤ (s.filter (fun x => 0 < r x)).card * ∑ x ∈ s.filter (fun x => 0 < r x), (r x) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ x ∈ s.filter (fun x => 0 < r x), (r x) ^ 2 ≤ ∑ x ∈ s, (r x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => by positivity)
  have h4 : (s.filter (fun x => 0 < r x)).card * ∑ x ∈ s.filter (fun x => 0 < r x), (r x) ^ 2
      ≤ (s.filter (fun x => 0 < r x)).card * ∑ x ∈ s, (r x) ^ 2 :=
    Nat.mul_le_mul_left _ h3
  rw [← h1]
  exact le_trans h2 h4


/-- Assembly: the analytic core implies the frozen statement. -/
theorem frozen_from_core
    (hcore : ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ N ≥ X, 8 ∣ N →
      ((1 : ℝ) / 2 + c) * (((N / 4 : ℕ)) : ℝ)
        ≤ ((((Finset.Ioo (0 : ℕ) N).filter CoreRep).card) : ℝ)) :
    (let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime ↑x3 ∧ x2 = ↑x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           x4 % (4 : ℕ) = (0 : ℕ) →             x4 % (8 : ℕ) = (0 : ℕ) →               have x9 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);               ((1 : ℝ) + x2) * ↑{x10 ∈ x9 | x10 % (4 : ℕ) = (3 : ℕ)}.card ≤ ↑{x10 ∈ Finset.filter (x1 (2 : ℕ)) x9 | x10 % (4 : ℕ) = (3 : ℕ)}.card + ↑{x10 ∈ Finset.filter (x1 (3 : ℕ)) x9 | x10 % (4 : ℕ) = (3 : ℕ)}.card) := by
  obtain ⟨c, hc, X, hX⟩ := hcore
  change ∃ x2 : ℝ, (0 : ℝ) < x2 ∧ ∃ x3 : ℕ, ∀ x4 ≥ x3, Even x4 →
    x4 % (4 : ℕ) = (0 : ℕ) → x4 % (8 : ℕ) = (0 : ℕ) →
    ((1 : ℝ) + x2) *
      (((Finset.filter (fun t => t % (4 : ℕ) = (3 : ℕ))
        (Finset.filter Odd (Finset.Ioo (0 : ℕ) x4))).card : ℕ) : ℝ)
      ≤ (((Finset.filter (fun t => t % (4 : ℕ) = (3 : ℕ))
          (Finset.filter (FrozenPred 2) (Finset.filter Odd (Finset.Ioo (0 : ℕ) x4)))).card : ℕ) : ℝ)
        + (((Finset.filter (fun t => t % (4 : ℕ) = (3 : ℕ))
          (Finset.filter (FrozenPred 3) (Finset.filter Odd (Finset.Ioo (0 : ℕ) x4)))).card : ℕ) : ℝ)
  refine ⟨2 * c, by linarith, X, ?_⟩
  intro x4 hx4 _hEven _h4 h8
  have h8dvd : 8 ∣ x4 := Nat.dvd_of_mod_eq_zero h8
  have h4dvd : 4 ∣ x4 := dvd_trans (by norm_num : (4 : ℕ) ∣ 8) h8dvd
  have hB := hX x4 hx4 h8dvd
  have hT : ((Finset.filter (fun t => t % (4 : ℕ) = (3 : ℕ))
      (Finset.filter Odd (Finset.Ioo (0 : ℕ) x4))).card) = x4 / 4 := card_T h4dvd
  have hsub2 : ((Finset.Ioo (0 : ℕ) x4).filter CoreRep).card
      ≤ ((Finset.filter (fun t => t % (4 : ℕ) = (3 : ℕ))
        (Finset.filter (FrozenPred 2) (Finset.filter Odd (Finset.Ioo (0 : ℕ) x4)))).card) := by
    apply Finset.card_le_card
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ioo] at ht ⊢
    obtain ⟨⟨ht0, htx⟩, hCore⟩ := ht
    have hmod : t % 4 = 3 := coreRep_mod_four hCore
    exact ⟨⟨⟨⟨ht0, htx⟩, odd_of_mod_four_eq_three hmod⟩, frozen_of_shiftRep (coreRep_shiftRep_two hCore)⟩, hmod⟩
  have hsub3 : ((Finset.Ioo (0 : ℕ) x4).filter CoreRep).card
      ≤ ((Finset.filter (fun t => t % (4 : ℕ) = (3 : ℕ))
        (Finset.filter (FrozenPred 3) (Finset.filter Odd (Finset.Ioo (0 : ℕ) x4)))).card) := by
    apply Finset.card_le_card
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ioo] at ht ⊢
    obtain ⟨⟨ht0, htx⟩, hCore⟩ := ht
    have hmod : t % 4 = 3 := coreRep_mod_four hCore
    exact ⟨⟨⟨⟨ht0, htx⟩, odd_of_mod_four_eq_three hmod⟩, frozen_of_shiftRep (coreRep_shiftRep_three hCore)⟩, hmod⟩
  rw [hT]
  have hB' : ((1 : ℝ) / 2 + c) * ((x4 / 4 : ℕ) : ℝ)
      ≤ (((Finset.Ioo (0 : ℕ) x4).filter CoreRep).card : ℝ) := hB
  have hs2' : (((Finset.Ioo (0 : ℕ) x4).filter CoreRep).card : ℝ)
      ≤ ((Finset.filter (fun t => t % (4 : ℕ) = (3 : ℕ))
          (Finset.filter (FrozenPred 2) (Finset.filter Odd (Finset.Ioo (0 : ℕ) x4)))).card : ℝ) := by
    exact_mod_cast hsub2
  have hs3' : (((Finset.Ioo (0 : ℕ) x4).filter CoreRep).card : ℝ)
      ≤ ((Finset.filter (fun t => t % (4 : ℕ) = (3 : ℕ))
          (Finset.filter (FrozenPred 3) (Finset.filter Odd (Finset.Ioo (0 : ℕ) x4)))).card : ℝ) := by
    exact_mod_cast hsub3
  have hY : ((1 : ℝ) + 2 * c) * ((x4 / 4 : ℕ) : ℝ)
      = 2 * (((1 : ℝ) / 2 + c) * ((x4 / 4 : ℕ) : ℝ)) := by ring
  rw [hY]
  linarith

end Conjectures.Goldbach.ConditionalSurplusAssembly_aux

namespace Conjectures.Goldbach

open Finset

/-- Conditional assembly of the frozen surplus statement: if the core coverage
premise holds (the prime `≡ 3 (mod 4)` plus two powers at least `4` set covers
more than half of the class `t ≡ 3 (mod 4)`, eventually along multiples of
`8`), then the frozen statement holds with the doubled margin. -/
theorem ConditionalSurplusAssembly
    (hcore : ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ N ≥ X, 8 ∣ N →
      ((1 : ℝ) / 2 + c) * (((N / 4 : ℕ)) : ℝ)
        ≤ ((((Finset.Ioo (0 : ℕ) N).filter
            ConditionalSurplusAssembly_aux.CoreRep).card) : ℝ)) :
    (let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime ↑x3 ∧ x2 = ↑x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           x4 % (4 : ℕ) = (0 : ℕ) →             x4 % (8 : ℕ) = (0 : ℕ) →               have x9 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);               ((1 : ℝ) + x2) * ↑{x10 ∈ x9 | x10 % (4 : ℕ) = (3 : ℕ)}.card ≤ ↑{x10 ∈ Finset.filter (x1 (2 : ℕ)) x9 | x10 % (4 : ℕ) = (3 : ℕ)}.card + ↑{x10 ∈ Finset.filter (x1 (3 : ℕ)) x9 | x10 % (4 : ℕ) = (3 : ℕ)}.card) :=
  ConditionalSurplusAssembly_aux.frozen_from_core hcore

end Conjectures.Goldbach
