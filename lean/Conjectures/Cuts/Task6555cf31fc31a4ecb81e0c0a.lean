import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-
The local finite-approximation argument adapts the pigeonhole method in
Mathlib/NumberTheory/DiophantineApproximation/Basic.lean, lines 97-160,
at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Copyright (c) 2022 Michael Stoll. Apache 2.0.
Original authors: Michael Geißer, Michael Stoll.
Here natural interval finsets give the sufficient strict bound 1 / R.
-/

namespace Task6555Support

open Finset

private theorem approximate_integer (ξ : ℝ) {R : ℕ} (hR : 0 < R) :
    ∃ (j : ℤ) (k : ℕ), 0 < k ∧ k ≤ R ∧
      |(k : ℝ) * ξ - (j : ℝ)| < 1 / (R : ℝ) := by
  classical
  let f : ℕ → ℕ := fun m => ⌊Int.fract (ξ * (m : ℝ)) * (R : ℝ)⌋₊
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  have hnon (m : ℕ) : 0 ≤ Int.fract (ξ * (m : ℝ)) * (R : ℝ) :=
    mul_nonneg (Int.fract_nonneg _) hRp.le
  have hmap : ∀ m ∈ range (R + 1), f m ∈ range R := by
    intro m _
    apply mem_range.mpr
    change ⌊Int.fract (ξ * (m : ℝ)) * (R : ℝ)⌋₊ < R
    apply (Nat.floor_lt (hnon m)).2
    exact mul_lt_of_lt_one_left hRp (Int.fract_lt_one _)
  have hcard : (range R).card < (range (R + 1)).card := by simp
  obtain ⟨x, hx, y, hy, hlt, hxy⟩ :
      ∃ x ∈ range (R + 1), ∃ y ∈ range (R + 1), x < y ∧ f x = f y := by
    obtain ⟨x, hx, y, hy, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
    rcases lt_trichotomy x y with h | h | h
    · exact ⟨x, hx, y, hy, h, heq⟩
    · exact False.elim (hne h)
    · exact ⟨y, hy, x, hx, h, heq.symm⟩
  have hyR : y ≤ R := by
    have := mem_range.mp hy
    omega
  refine ⟨⌊ξ * (y : ℝ)⌋ - ⌊ξ * (x : ℝ)⌋, y - x,
    Nat.sub_pos_of_lt hlt, (Nat.sub_le y x).trans hyR, ?_⟩
  apply (lt_div_iff₀ hRp).2
  have heq :
      (((y - x : ℕ) : ℝ) * ξ -
        ((⌊ξ * (y : ℝ)⌋ - ⌊ξ * (x : ℝ)⌋ : ℤ) : ℝ)) * (R : ℝ) =
      Int.fract (ξ * (y : ℝ)) * (R : ℝ) -
        Int.fract (ξ * (x : ℝ)) * (R : ℝ) := by
    rw [Nat.cast_sub hlt.le, Int.cast_sub]
    simp only [Int.fract]
    ring
  have hxlo : (f x : ℝ) ≤ Int.fract (ξ * (x : ℝ)) * (R : ℝ) :=
    Nat.floor_le (hnon x)
  have hylo : (f y : ℝ) ≤ Int.fract (ξ * (y : ℝ)) * (R : ℝ) :=
    Nat.floor_le (hnon y)
  have hxhi : Int.fract (ξ * (x : ℝ)) * (R : ℝ) < (f x : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hyhi : Int.fract (ξ * (y : ℝ)) * (R : ℝ) < (f y : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hxyR : (f x : ℝ) = (f y : ℝ) := by exact_mod_cast hxy
  calc
    |((y - x : ℕ) : ℝ) * ξ -
        ((⌊ξ * (y : ℝ)⌋ - ⌊ξ * (x : ℝ)⌋ : ℤ) : ℝ)| * (R : ℝ) =
        |((((y - x : ℕ) : ℝ) * ξ -
          ((⌊ξ * (y : ℝ)⌋ - ⌊ξ * (x : ℝ)⌋ : ℤ) : ℝ)) * (R : ℝ))| := by
      rw [abs_mul, abs_of_pos hRp]
    _ = |Int.fract (ξ * (y : ℝ)) * (R : ℝ) -
        Int.fract (ξ * (x : ℝ)) * (R : ℝ)| := by rw [heq]
    _ < 1 := by
      rw [abs_lt]
      constructor <;> linarith

private theorem approximate_rational (ξ : ℝ) {R : ℕ} (hR : 0 < R) :
    ∃ q : ℚ, |ξ - (q : ℝ)| < 1 / ((R : ℝ) * (q.den : ℝ)) ∧ q.den ≤ R := by
  obtain ⟨j, k, hk0, hkR, h⟩ := approximate_integer ξ hR
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk0
  have hden : (j / (k : ℚ) : ℚ).den ≤ k := by
    apply Nat.le_of_dvd hk0
    apply Int.natCast_dvd_natCast.mp
    have heq : (j / (k : ℚ) : ℚ) = Rat.divInt j (k : ℤ) := by
      simpa only [Int.cast_natCast] using Rat.intCast_div_eq_divInt j (k : ℤ)
    rw [heq]
    exact Rat.den_dvd j (k : ℤ)
  refine ⟨j / (k : ℚ), ?_, hden.trans hkR⟩
  rw [← div_div, lt_div_iff₀ (Nat.cast_pos.mpr (Rat.pos _) : (0 : ℝ) < _)]
  refine (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hden : _ ≤ (k : ℝ)) (abs_nonneg _)).trans_lt ?_
  rwa [← abs_of_pos hkp, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    ← abs_mul, sub_mul, div_mul_cancel₀ _ hkp.ne', mul_comm]

private theorem unit_interval_cover {R n : ℕ} (hR : 0 < R) (hn : 0 < n)
    (hnR : n ≤ R ^ 2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ R ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (R : ℝ) / ((q : ℝ) * (n : ℝ)) := by
  obtain ⟨u, hu, hud⟩ := approximate_rational t hR
  have hd : (0 : ℝ) < u.den := by exact_mod_cast u.pos
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hRone : (1 : ℝ) ≤ R := by exact_mod_cast (Nat.succ_le_of_lt hR)
  have hsmall : (1 : ℝ) / (R : ℝ) ≤ 1 :=
    (div_le_iff₀ hRp).2 (by simpa using hRone)
  have hscaled : |t - (u : ℝ)| * (u.den : ℝ) < 1 / (R : ℝ) :=
    (lt_div_iff₀ hd).1 (by simpa only [div_div] using hu)
  have heq : (u.den : ℝ) * t - (u.num : ℝ) =
      (t - (u : ℝ)) * (u.den : ℝ) := by
    rw [Rat.cast_def, sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have herror : |(u.den : ℝ) * t - (u.num : ℝ)| < 1 := by
    rw [heq, abs_mul, abs_of_pos hd]
    exact hscaled.trans_le hsmall
  have hlower : (-1 : ℝ) < (u.num : ℝ) := by
    have hnon := mul_nonneg hd.le ht.1
    have hh := (abs_lt.mp herror).2
    linarith
  have hnum0 : 0 ≤ u.num := by
    have hh : (-1 : ℤ) < u.num := by exact_mod_cast hlower
    omega
  have hupper : (u.num : ℝ) < (u.den : ℝ) + 1 := by
    have ht' := mul_le_mul_of_nonneg_left ht.2 hd.le
    simp only [mul_one] at ht'
    have hh := (abs_lt.mp herror).1
    linarith
  have hnumd : u.num ≤ (u.den : ℤ) := by
    have hh : u.num < (u.den : ℤ) + 1 := by exact_mod_cast hupper
    omega
  have hnum : (u.num.toNat : ℤ) = u.num := Int.toNat_of_nonneg hnum0
  have had : u.num.toNat ≤ u.den := by
    have hh : (u.num.toNat : ℤ) ≤ (u.den : ℤ) := by
      rw [hnum]
      exact hnumd
    exact_mod_cast hh
  have hcop : u.num.toNat.Coprime u.den := by
    have hh : u.num.toNat = u.num.natAbs := congrArg Int.natAbs hnum
    rw [hh]
    exact u.reduced
  have hvalue : (u : ℝ) = (u.num.toNat : ℝ) / (u.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast hnum.symm
  have hbound : (1 : ℝ) / ((R : ℝ) * (u.den : ℝ)) ≤
      (R : ℝ) / ((u.den : ℝ) * (n : ℝ)) := by
    apply (div_le_div_iff₀ (mul_pos hRp hd) (mul_pos hd hnp)).2
    have hh : (n : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hnR
    have hmul := mul_le_mul_of_nonneg_left hh hd.le
    nlinarith
  refine ⟨u.den, u.num.toNat, u.pos, hud, had, hcop, ?_⟩
  rw [← hvalue]
  exact hu.le.trans hbound

private theorem logarithmic_scale {n : ℕ} (hn : n ≤ 10 ^ 12) :
    n ≤ ((Nat.log 2 (n + 2) ^ 2) ^ 2) ^ 2 := by
  let k := Nat.log 2 (n + 2)
  have hk : k < 40 := by
    dsimp [k]
    apply (Nat.log_lt_iff_lt_pow (by decide) (by omega : n + 2 ≠ 0)).2
    norm_num at hn ⊢
    omega
  have htable : ∀ i : Fin 40, 2 ^ (i.val + 1) ≤ i.val ^ 8 + 3 := by decide
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  have hp' : n + 2 < 2 ^ (k + 1) := by
    simpa only [Nat.succ_eq_add_one] using hp
  have htab : 2 ^ (k + 1) ≤ k ^ 8 + 3 := htable ⟨k, hk⟩
  have hnk : n ≤ k ^ 8 := by omega
  change n ≤ ((k ^ 2) ^ 2) ^ 2
  simpa only [← pow_mul] using hnk

private theorem cover_interval {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 10 ^ 12)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ (Nat.log 2 (n + 2) ^ 2) ^ 2 ∧
      a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤
        ((Nat.log 2 (n + 2) ^ 2 : ℕ) : ℝ) ^ 2 / ((q : ℝ) * (n : ℝ)) := by
  have hk : 1 ≤ Nat.log 2 (n + 2) :=
    calc
      1 = Nat.log 2 2 := by decide
      _ ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have hk0 : 0 < Nat.log 2 (n + 2) := by omega
  have hR : 0 < (Nat.log 2 (n + 2) ^ 2) ^ 2 := by positivity
  obtain ⟨q, a, hq0, hqR, ha, hcop, herr⟩ :=
    unit_interval_cover hR hn0 (logarithmic_scale hn) ht
  refine ⟨q, a, hq0, hqR, ha, hcop, ?_⟩
  simpa only [Nat.cast_pow] using herr

private theorem removed_integral (A B C : Set ℝ) (f : ℝ → ℝ)
    (hB : Set.Icc (0 : ℝ) 1 ⊆ B) :
    (∫ t in (0 : ℝ)..1, ((A \ B) ∩ C).indicator f t) = 0 := by
  calc
    (∫ t in (0 : ℝ)..1, ((A \ B) ∩ C).indicator f t) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        simpa only [Set.uIcc_of_le zero_le_one] using ht
      have hnot : t ∉ (A \ B) ∩ C := fun hh => hh.1.2 (hB ht')
      exact Set.indicator_of_notMem hnot f
    _ = 0 := by simp

end Task6555Support

theorem Conjectures.Cuts.Task6555cf31fc31a4ecb81e0c0a :
have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → ℕ := fun (x8 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x8 / (2 : ℕ)); have x9 : ℕ → ℝ → ℝ := fun (x9 : ℕ) (x10 : ℝ) => (∑ x11 ∈ Finset.range (x8 x9), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x11 + (1 : ℕ)) * x10)) / ↑(x8 x9); have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | x11 ∉ x5 x10 ∧ (1 / 2 : ℝ) < x9 x10 x11}; have x11 : ℕ → (ℕ → Prop) → Set ℝ := fun (x11 : ℕ) (x12 : ℕ → Prop) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x4 x11 ^ (2 : ℕ) ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ x12 x14 ∧ |x13 - ↑x15 / ↑x14| ≤ ↑(x4 x11) ^ (2 : ℕ) / (↑x14 * ↑x11)}; have x12 : ℕ → ℝ → ℝ := fun (x12 : ℕ) (x13 : ℝ) => ‖x3 x12 (x7 x12) x13‖ ^ (2 : ℕ); have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑x13 * ((1 : ℝ) + Real.log ↑x13) ^ (4 : ℕ); have x14 : Set ℝ → (ℝ → ℝ) → ℝ := fun (x14 : Set ℝ) (x15 : ℝ → ℝ) => intervalIntegral (x14.indicator x15) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; ∀ x15 ≤ (10 : ℕ) ^ (12 : ℕ), Even x15 → x14 ((x10 x15 \ x11 x15 fun (x18 : ℕ) => True) ∩ {x18 : ℝ | x13 x15 < x12 x15 x18}) (x12 x15) ≤ ↑x15 / (2304 : ℝ) := by
  classical
  dsimp only
  intro n hn hEven
  by_cases hz : n = 0
  · subst n
    simp
  have hn0 : 0 < n := Nat.pos_of_ne_zero hz
  calc
    _ = 0 := by
      apply Task6555Support.removed_integral
      intro t ht
      obtain ⟨q, a, hq0, hqR, ha, hcop, herr⟩ :=
        Task6555Support.cover_interval hn0 hn ht
      exact ⟨q, a, hq0, hqR, ha, hcop, True.intro, herr⟩
    _ ≤ (n : ℝ) / 2304 := by positivity
