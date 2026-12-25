import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarErrorSum : ((∀ {Y : Type} [Fintype Y] {b' m q : ℕ}, Fintype.card Y ≤ 2 ^ q → ∀ (f : Y → ℚ) (e : Y → ℚ), (∀ y, |f y| ≤ (2 : ℚ) ^ m) → (∀ y, ∃ a : ℤ, f y * (2 : ℚ) ^ m = a) → (∀ y, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error (b' + m + q) (e y)) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b' (∑ y, f y * e y)) ∧ (∀ {X Y : Type} [Fintype Y] {b' m q : ℕ}, Fintype.card Y ≤ 2 ^ q → ∀ (f : X × Y → ℚ) (u v : Y → ℚ) (x : X), (∀ y, |f (x, y)| ≤ (2 : ℚ) ^ m) → (∀ y, ∃ a : ℤ, f (x, y) * (2 : ℚ) ^ m = a) → (∀ y, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error (b' + m + q) (u y - v y)) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b' (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.applyK f u x - Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.applyK f v x)) ∧ (∀ {b' m : ℕ} (c e : ℚ), |c| ≤ (2 : ℚ) ^ m → (∃ a : ℤ, c * (2 : ℚ) ^ m = a) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error (b' + m) e → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b' (c * e)) ∧ (∀ {I : Type} [Fintype I] {b' q : ℕ}, Fintype.card I ≤ 2 ^ q → ∀ (e : I → ℚ), (∀ i, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error (b' + q) (e i)) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b' (∑ i, e i))) := by
  have herror_sum : ∀ {Y : Type} [Fintype Y] {b' m q : ℕ},
      Fintype.card Y ≤ 2 ^ q → ∀ (f : Y → ℚ) (e : Y → ℚ),
      (∀ y, |f y| ≤ (2 : ℚ) ^ m) →
      (∀ y, ∃ a : ℤ, f y * (2 : ℚ) ^ m = a) →
      (∀ y, Error (b' + m + q) (e y)) →
      Error b' (∑ y, f y * e y) := by
    intro Y _ b' m q hcard f e hfbound hfdenom herr
    choose a ha using hfdenom
    choose z hz using herr
    refine ⟨∑ y, a y * z y * 2 ^ q, ?_⟩
    have hdecomp : (∑ y, f y * e y) -
        (2 : ℚ) ^ b' * ((∑ y, a y * z y * 2 ^ q : ℤ) : ℚ) =
        ∑ y, f y * (e y - (2 : ℚ) ^ (b' + m + q) * (z y : ℚ)) := by
      have hterm : ∀ y : Y, f y * (e y - (2 : ℚ) ^ (b' + m + q) *
          (z y : ℚ)) = f y * e y -
          (2 : ℚ) ^ b' * ((a y * z y * 2 ^ q : ℤ) : ℚ) := by
        intro y
        have h1 : f y * (2 : ℚ) ^ (b' + m + q) * (z y : ℚ) =
            (f y * (2 : ℚ) ^ m) *
              ((2 : ℚ) ^ b' * (2 : ℚ) ^ q * (z y : ℚ)) := by
          rw [pow_add, pow_add]
          ring
        calc f y * (e y - (2 : ℚ) ^ (b' + m + q) * (z y : ℚ))
            = f y * e y - f y * (2 : ℚ) ^ (b' + m + q) * (z y : ℚ) := by
              ring
          _ = f y * e y - (2 : ℚ) ^ b' *
              ((a y * z y * 2 ^ q : ℤ) : ℚ) := by
              rw [h1, ha y]
              push_cast
              ring
      rw [Finset.sum_congr rfl (fun y _ => hterm y),
        Finset.sum_sub_distrib, ← Finset.mul_sum, Int.cast_sum]
    rw [hdecomp]
    calc |∑ y, f y * (e y - (2 : ℚ) ^ (b' + m + q) * (z y : ℚ))|
        ≤ ∑ y, |f y * (e y - (2 : ℚ) ^ (b' + m + q) * (z y : ℚ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y : Y, (2 : ℚ) ^ m * ((2 : ℚ) ^ (b' + m + q))⁻¹ :=
          Finset.sum_le_sum fun y _ => by
            rw [abs_mul]
            exact mul_le_mul (hfbound y) (hz y) (abs_nonneg _)
              (by positivity)
      _ = (Fintype.card Y : ℚ) *
          ((2 : ℚ) ^ m * ((2 : ℚ) ^ (b' + m + q))⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℚ) ^ q * ((2 : ℚ) ^ m * ((2 : ℚ) ^ (b' + m + q))⁻¹) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (by positivity)
      _ = ((2 : ℚ) ^ b')⁻¹ := by
          have hb : (2 : ℚ) ^ b' ≠ 0 := pow_ne_zero _ (by norm_num)
          have hm : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
          have hq : (2 : ℚ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [pow_add]
          ring
  have happ_perturb : ∀ {X Y : Type} [Fintype Y] {b' m q : ℕ},
      Fintype.card Y ≤ 2 ^ q → ∀ (f : X × Y → ℚ) (u v : Y → ℚ) (x : X),
      (∀ y, |f (x, y)| ≤ (2 : ℚ) ^ m) →
      (∀ y, ∃ a : ℤ, f (x, y) * (2 : ℚ) ^ m = a) →
      (∀ y, Error (b' + m + q) (u y - v y)) →
      Error b' (applyK f u x - applyK f v x) := by
    intro X Y _ b' m q hcard f u v x hfbound hfdenom herr
    have hsum : applyK f u x - applyK f v x =
        ∑ y, f (x, y) * (u y - v y) := by
      unfold applyK
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsum]
    exact herror_sum hcard (fun y => f (x, y)) (fun y => u y - v y)
      hfbound hfdenom herr
  have herror_mul : ∀ {b' m : ℕ} (c e : ℚ), |c| ≤ (2 : ℚ) ^ m →
      (∃ a : ℤ, c * (2 : ℚ) ^ m = a) → Error (b' + m) e →
      Error b' (c * e) := by
    intro b' m c e hcbound hcdenom herr
    have h := herror_sum (Y := PUnit) (b' := b') (m := m) (q := 0)
      (by simp) (fun _ => c) (fun _ => e) (fun _ => hcbound)
      (fun _ => hcdenom) (fun _ => by simpa using herr)
    simpa using h
  have herror_many : ∀ {I : Type} [Fintype I] {b' q : ℕ},
      Fintype.card I ≤ 2 ^ q → ∀ (e : I → ℚ),
      (∀ i, Error (b' + q) (e i)) → Error b' (∑ i, e i) := by
    intro I _ b' q hcard e herr
    have h := herror_sum (b' := b') (m := 0) (q := q) hcard
      (fun _ => 1) e (fun _ => by simp)
      (fun _ => ⟨1, by simp⟩) (fun i => by simpa using herr i)
    simpa using h
  exact ⟨herror_sum, happ_perturb, herror_mul, herror_many⟩
