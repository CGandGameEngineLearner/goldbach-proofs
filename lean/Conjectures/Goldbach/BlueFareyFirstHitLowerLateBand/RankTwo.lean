import Mathlib
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.RecoveryFramework
open Finset
noncomputable section
namespace Conjectures.Goldbach
namespace BlueFareyRankTwo
theorem prime_coprime_of_ne {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) : r.Coprime s := by
  apply hr.coprime_iff_not_dvd.mpr
  intro hd
  rcases (Nat.dvd_prime hs).mp hd with rfl | hrs
  · exact hr.ne_one rfl
  · exact hne hrs
private lemma W_two_eq
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) :
    Recov.W (r * s) =
      max (1 -
        (max (1 - 2 * Real.log (r : ℝ) /
          Real.log ((r * s : ℕ) : ℝ)) 0) ^ 2 -
        (max (1 - 2 * Real.log (s : ℝ) /
          Real.log ((r * s : ℕ) : ℝ)) 0) ^ 2) 0 := by
  classical
  have hcop : r.Coprime s := prime_coprime_of_ne hr hs hne
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs.pos
  have hlogpos : 0 < Real.log ((r * s : ℕ) : ℝ) := by
    apply Real.log_pos
    rw [Nat.cast_mul]
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.two_le
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.two_le
    nlinarith
  have hmurs : ArithmeticFunction.moebius (r * s) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hr,
      ArithmeticFunction.moebius_apply_prime hs]
    norm_num
  let g : ℕ × ℕ → ℝ := fun t =>
    (ArithmeticFunction.moebius (t.1 * t.2) : ℝ) *
      (max (1 - 2 * Real.log ((t.1 * t.2 : ℕ) : ℝ) /
        Real.log ((r * s : ℕ) : ℝ)) 0) ^ 2
  have hsum :
      (∑ d ∈ (r * s).divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          (max (1 - 2 * Real.log (d : ℝ) /
            Real.log ((r * s : ℕ) : ℝ)) 0) ^ 2) =
        1 -
          (max (1 - 2 * Real.log (r : ℝ) /
            Real.log ((r * s : ℕ) : ℝ)) 0) ^ 2 -
          (max (1 - 2 * Real.log (s : ℝ) /
            Real.log ((r * s : ℕ) : ℝ)) 0) ^ 2 := by
    rw [hcop.divisors_mul, Finset.sum_map]
    change (∑ x ∈ (r.divisors ×ˢ s.divisors).attach, g x) = _
    rw [Finset.sum_attach, Finset.sum_product,
      hr.divisors, hs.divisors]
    rw [Finset.sum_pair (f := fun x : ℕ =>
      ∑ y ∈ ({1, s} : Finset ℕ), g (x, y))
      (show (1 : ℕ) ≠ r from hr.ne_one.symm)]
    rw [Finset.sum_pair (f := fun y : ℕ => g (1, y))
      (show (1 : ℕ) ≠ s from hs.ne_one.symm)]
    rw [Finset.sum_pair (f := fun y : ℕ => g (r, y))
      (show (1 : ℕ) ≠ s from hs.ne_one.symm)]
    have h11 : g (1, 1) = 1 := by
      dsimp [g]
      norm_num [ArithmeticFunction.moebius_apply_one, Real.log_one]
    have h1s : g (1, s) =
        - (max (1 - 2 * Real.log (s : ℝ) /
          Real.log ((r * s : ℕ) : ℝ)) 0) ^ 2 := by
      dsimp [g]
      rw [one_mul, ArithmeticFunction.moebius_apply_prime hs]
      norm_num
    have hr1 : g (r, 1) =
        - (max (1 - 2 * Real.log (r : ℝ) /
          Real.log ((r * s : ℕ) : ℝ)) 0) ^ 2 := by
      dsimp [g]
      rw [mul_one, ArithmeticFunction.moebius_apply_prime hr]
      norm_num
    have hrs0 : g (r, s) = 0 := by
      dsimp [g]
      rw [hmurs]
      have hlogdiv : (2 * Real.log ((r * s : ℕ) : ℝ)) /
          Real.log ((r * s : ℕ) : ℝ) = 2 := by
        field_simp [hlogpos.ne']
      rw [hlogdiv]
      norm_num
    rw [h11, h1s, hr1, hrs0]
    ring
  unfold Recov.W
  rw [hsum]
theorem W_two_ge
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (hrm : (1 / 3 : ℝ) * Real.log ((r * s : ℕ) : ℝ) <
      Real.log (r : ℝ))
    (hsm : (1 / 3 : ℝ) * Real.log ((r * s : ℕ) : ℝ) <
      Real.log (s : ℝ)) :
    (8 / 9 : ℝ) ≤ Recov.W (r * s) := by
  classical
  have hne : r ≠ s := ne_of_lt hrs
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs.pos
  have hlogm : Real.log ((r * s : ℕ) : ℝ) =
      Real.log (r : ℝ) + Real.log (s : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hrpos.ne' hspos.ne']
  have hlogpos : 0 < Real.log ((r * s : ℕ) : ℝ) := by
    apply Real.log_pos
    rw [Nat.cast_mul]
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.two_le
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.two_le
    nlinarith
  let a : ℝ := Real.log (r : ℝ) / Real.log ((r * s : ℕ) : ℝ)
  let b : ℝ := Real.log (s : ℝ) / Real.log ((r * s : ℕ) : ℝ)
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, ← hlogm, div_self hlogpos.ne']
  have ha_gt : (1 / 3 : ℝ) < a := by
    dsimp [a]
    exact (lt_div_iff₀ hlogpos).2 hrm
  have hb_gt : (1 / 3 : ℝ) < b := by
    dsimp [b]
    exact (lt_div_iff₀ hlogpos).2 hsm
  have ha_lt_half : a < 1 / 2 := by
    have hloga : Real.log (r : ℝ) < Real.log (s : ℝ) := by
      apply Real.log_lt_log hrpos
      exact_mod_cast hrs
    have hab' : a < b := by
      dsimp [a, b]
      exact div_lt_div_of_pos_right hloga hlogpos
    linarith
  have hb_gt_half : 1 / 2 < b := by linarith
  have hmaxa : max (1 - 2 * a) 0 = 1 - 2 * a :=
    max_eq_left (by linarith)
  have hmaxb : max (1 - 2 * b) 0 = 0 :=
    max_eq_right (by linarith)
  rw [W_two_eq hr hs hne]
  have hrawa : 2 * Real.log (r : ℝ) / Real.log ((r * s : ℕ) : ℝ) = 2 * a := by
    dsimp [a]
    ring
  have hrawb : 2 * Real.log (s : ℝ) / Real.log ((r * s : ℕ) : ℝ) = 2 * b := by
    dsimp [b]
    ring
  rw [hrawa, hrawb, hmaxa, hmaxb]
  norm_num
  have ha_lt_two_thirds : a < 2 / 3 := by linarith
  have hquad : (a - 1 / 3) * (a - 2 / 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

theorem W_two_eq_logs
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (hrm : (1 / 3 : ℝ) * Real.log ((r * s : ℕ) : ℝ) <
      Real.log (r : ℝ))
    (hsm : (1 / 3 : ℝ) * Real.log ((r * s : ℕ) : ℝ) <
      Real.log (s : ℝ)) :
    Recov.W (r * s) =
      4 * Real.log (r : ℝ) * Real.log (s : ℝ) /
        (Real.log ((r * s : ℕ) : ℝ)) ^ 2 := by
  classical
  have hne : r ≠ s := ne_of_lt hrs
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs.pos
  have hlogm : Real.log ((r * s : ℕ) : ℝ) =
      Real.log (r : ℝ) + Real.log (s : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hrpos.ne' hspos.ne']
  have hlogpos : 0 < Real.log ((r * s : ℕ) : ℝ) := by
    apply Real.log_pos
    rw [Nat.cast_mul]
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.two_le
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.two_le
    nlinarith
  let a : ℝ := Real.log (r : ℝ) / Real.log ((r * s : ℕ) : ℝ)
  let b : ℝ := Real.log (s : ℝ) / Real.log ((r * s : ℕ) : ℝ)
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, ← hlogm, div_self hlogpos.ne']
  have ha_gt : (1 / 3 : ℝ) < a := by
    dsimp [a]
    exact (lt_div_iff₀ hlogpos).2 hrm
  have hloga : Real.log (r : ℝ) < Real.log (s : ℝ) := by
    apply Real.log_lt_log hrpos
    exact_mod_cast hrs
  have hablt : a < b := by
    dsimp [a, b]
    exact div_lt_div_of_pos_right hloga hlogpos
  have ha_lt_half : a < 1 / 2 := by linarith
  have hb_gt_half : 1 / 2 < b := by linarith
  have hmaxa : max (1 - 2 * a) 0 = 1 - 2 * a :=
    max_eq_left (by linarith)
  have hmaxb : max (1 - 2 * b) 0 = 0 :=
    max_eq_right (by linarith)
  have hnonneg : 0 ≤ 1 - (1 - 2 * a) ^ 2 := by
    nlinarith [sq_nonneg (1 - 2 * a), ha_gt, ha_lt_half]
  rw [W_two_eq hr hs hne]
  have hrawa : 2 * Real.log (r : ℝ) / Real.log ((r * s : ℕ) : ℝ) = 2 * a := by
    dsimp [a]
    ring
  have hrawb : 2 * Real.log (s : ℝ) / Real.log ((r * s : ℕ) : ℝ) = 2 * b := by
    dsimp [b]
    ring
  rw [hrawa, hrawb, hmaxa, hmaxb]
  norm_num
  rw [max_eq_left hnonneg]
  rw [← Nat.cast_mul]
  dsimp [a, b]
  field_simp [hlogpos.ne']
  rw [hlogm]
  ring

theorem W_two_le_one
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) :
    Recov.W (r * s) ≤ 1 := by
  classical
  rw [W_two_eq hr hs hne]
  apply max_le
  · nlinarith [sq_nonneg (max (1 - 2 * Real.log (r : ℝ) /
        Real.log ((r * s : ℕ) : ℝ)) 0),
      sq_nonneg (max (1 - 2 * Real.log (s : ℝ) /
        Real.log ((r * s : ℕ) : ℝ)) 0)]
  · norm_num

theorem W_two_le_of_log_ratio_le
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (hrm : (1 / 3 : ℝ) * Real.log ((r * s : ℕ) : ℝ) <
      Real.log (r : ℝ))
    (hsm : (1 / 3 : ℝ) * Real.log ((r * s : ℕ) : ℝ) <
      Real.log (s : ℝ))
    {α : ℝ} (hα0 : 0 ≤ α) (hαhalf : α ≤ 1 / 2)
    (ha : Real.log (r : ℝ) / Real.log ((r * s : ℕ) : ℝ) ≤ α) :
    Recov.W (r * s) ≤ 4 * α * (1 - α) := by
  classical
  have hne : r ≠ s := ne_of_lt hrs
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs.pos
  have hlogm : Real.log ((r * s : ℕ) : ℝ) =
      Real.log (r : ℝ) + Real.log (s : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hrpos.ne' hspos.ne']
  have hlogpos : 0 < Real.log ((r * s : ℕ) : ℝ) := by
    apply Real.log_pos
    rw [Nat.cast_mul]
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.two_le
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.two_le
    nlinarith
  let a : ℝ := Real.log (r : ℝ) / Real.log ((r * s : ℕ) : ℝ)
  let b : ℝ := Real.log (s : ℝ) / Real.log ((r * s : ℕ) : ℝ)
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, ← hlogm, div_self hlogpos.ne']
  have hapos : 0 < a := by
    dsimp [a]
    exact div_pos (Real.log_pos (by exact_mod_cast hr.one_lt)) hlogpos
  have hale : a ≤ α := by
    simpa [a] using ha
  have haα : a + α ≤ 1 := by
    have hαpos : 0 ≤ α := hα0
    linarith only [hale, hαhalf, hαpos]
  have hmono : a * (1 - a) ≤ α * (1 - α) := by
    have hdiff : α * (1 - α) - a * (1 - a) = (α - a) * (1 - α - a) := by
      ring
    have hprod : 0 ≤ (α - a) * (1 - α - a) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  calc
    Recov.W (r * s) =
        4 * Real.log (r : ℝ) * Real.log (s : ℝ) /
          (Real.log ((r * s : ℕ) : ℝ)) ^ 2 :=
      W_two_eq_logs hr hs hrs hrm hsm
    _ = 4 * a * b := by
      dsimp [a, b]
      ring
    _ = 4 * a * (1 - a) := by
      have hb : b = 1 - a := by linarith
      rw [hb]
    _ ≤ 4 * α * (1 - α) := by
      nlinarith only [hmono]

theorem sum_W_two_le_of_log_ratio_le
    {ι : Type*} (S : Finset ι) (r s : ι → ℕ) {α : ℝ}
    (hr : ∀ i ∈ S, (r i).Prime)
    (hs : ∀ i ∈ S, (s i).Prime)
    (hrs : ∀ i ∈ S, r i < s i)
    (hrm : ∀ i ∈ S,
      (1 / 3 : ℝ) * Real.log (((r i * s i : ℕ) : ℝ)) <
        Real.log (r i : ℝ))
    (hα0 : 0 ≤ α) (hαhalf : α ≤ 1 / 2)
    (ha : ∀ i ∈ S,
      Real.log (r i : ℝ) / Real.log (((r i * s i : ℕ) : ℝ)) ≤ α) :
    (∑ i ∈ S, Recov.W (r i * s i)) ≤
      (S.card : ℝ) * (4 * α * (1 - α)) := by
  have hpoint : ∀ i ∈ S,
      Recov.W (r i * s i) ≤ 4 * α * (1 - α) := by
    intro i hi
    have hrpos : 0 < (r i : ℝ) := by exact_mod_cast (hr i hi).pos
    have hspos : 0 < (s i : ℝ) := by exact_mod_cast (hs i hi).pos
    have hlogm : Real.log (((r i * s i : ℕ) : ℝ)) =
        Real.log (r i : ℝ) + Real.log (s i : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul hrpos.ne' hspos.ne']
    have hloglt : Real.log (r i : ℝ) < Real.log (s i : ℝ) :=
      Real.log_lt_log hrpos (by exact_mod_cast hrs i hi)
    have hslogpos : 0 < Real.log (s i : ℝ) := (hs i hi).log_pos
    have hsm : (1 / 3 : ℝ) * Real.log (((r i * s i : ℕ) : ℝ)) <
        Real.log (s i : ℝ) := by
      rw [hlogm]
      linarith only [hloglt, hslogpos]
    exact W_two_le_of_log_ratio_le (hr i hi) (hs i hi) (hrs i hi)
      (hrm i hi) hsm hα0 hαhalf (ha i hi)
  calc
    (∑ i ∈ S, Recov.W (r i * s i)) ≤
        ∑ _i ∈ S, (4 * α * (1 - α)) :=
      Finset.sum_le_sum hpoint
    _ = (S.card : ℝ) * (4 * α * (1 - α)) := by
      rw [Finset.sum_const, nsmul_eq_mul]

theorem sum_W_two_le_of_cube_dominant
    {ι : Type*} (S : Finset ι) (r s : ι → ℕ) {α : ℝ}
    (hr : ∀ i ∈ S, (r i).Prime)
    (hs : ∀ i ∈ S, (s i).Prime)
    (hrs : ∀ i ∈ S, r i < s i)
    (hcube : ∀ i ∈ S, r i * s i < (r i) ^ 3)
    (hα0 : 0 ≤ α) (hαhalf : α ≤ 1 / 2)
    (ha : ∀ i ∈ S,
      Real.log (r i : ℝ) / Real.log (((r i * s i : ℕ) : ℝ)) ≤ α) :
    (∑ i ∈ S, Recov.W (r i * s i)) ≤
      (S.card : ℝ) * (4 * α * (1 - α)) := by
  have hrm : ∀ i ∈ S,
      (1 / 3 : ℝ) * Real.log (((r i * s i : ℕ) : ℝ)) <
        Real.log (r i : ℝ) := by
    intro i hi
    have hprodpos : 0 < (((r i * s i : ℕ) : ℝ)) := by
      have h1 : 0 < r i := (hr i hi).pos
      have h2 : 0 < s i := (hs i hi).pos
      positivity
    have hlt : (((r i * s i : ℕ) : ℝ)) < (r i : ℝ) ^ 3 := by
      exact_mod_cast hcube i hi
    have hlog : Real.log (((r i * s i : ℕ) : ℝ)) <
        Real.log ((r i : ℝ) ^ 3) :=
      Real.log_lt_log hprodpos hlt
    rw [Real.log_pow] at hlog
    norm_num at hlog
    rw [Nat.cast_mul]
    linarith only [hlog]
  exact sum_W_two_le_of_log_ratio_le S r s hr hs hrs hrm hα0 hαhalf ha

theorem sum_W_two_le_of_cube_dominant_bounds
    {ι : Type*} (S : Finset ι) (r s : ι → ℕ) (α : ι → ℝ)
    (hr : ∀ i ∈ S, (r i).Prime)
    (hs : ∀ i ∈ S, (s i).Prime)
    (hrs : ∀ i ∈ S, r i < s i)
    (hcube : ∀ i ∈ S, r i * s i < (r i) ^ 3)
    (hα0 : ∀ i ∈ S, 0 ≤ α i)
    (hαhalf : ∀ i ∈ S, α i ≤ 1 / 2)
    (ha : ∀ i ∈ S,
      Real.log (r i : ℝ) / Real.log (((r i * s i : ℕ) : ℝ)) ≤ α i) :
    (∑ i ∈ S, Recov.W (r i * s i)) ≤
      ∑ i ∈ S, 4 * α i * (1 - α i) := by
  apply Finset.sum_le_sum
  intro i hi
  have hrpos : 0 < (r i : ℝ) := by exact_mod_cast (hr i hi).pos
  have hspos : 0 < (s i : ℝ) := by exact_mod_cast (hs i hi).pos
  have hlogm : Real.log (((r i * s i : ℕ) : ℝ)) =
      Real.log (r i : ℝ) + Real.log (s i : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hrpos.ne' hspos.ne']
  have hprodpos : 0 < (((r i * s i : ℕ) : ℝ)) := by
    exact_mod_cast Nat.mul_pos (hr i hi).pos (hs i hi).pos
  have hlt : (((r i * s i : ℕ) : ℝ)) < (r i : ℝ) ^ 3 := by
    exact_mod_cast hcube i hi
  have hlogcube : Real.log (((r i * s i : ℕ) : ℝ)) <
      Real.log ((r i : ℝ) ^ 3) :=
    Real.log_lt_log hprodpos hlt
  rw [Real.log_pow] at hlogcube
  norm_num at hlogcube
  have hrm : (1 / 3 : ℝ) * Real.log (((r i * s i : ℕ) : ℝ)) <
      Real.log (r i : ℝ) := by
    rw [Nat.cast_mul]
    linarith only [hlogcube]
  have hloglt : Real.log (r i : ℝ) < Real.log (s i : ℝ) :=
    Real.log_lt_log hrpos (by exact_mod_cast hrs i hi)
  have hsm : (1 / 3 : ℝ) * Real.log (((r i * s i : ℕ) : ℝ)) <
      Real.log (s i : ℝ) := by
    nlinarith
  exact W_two_le_of_log_ratio_le (hr i hi) (hs i hi) (hrs i hi)
    hrm hsm (hα0 i hi) (hαhalf i hi) (ha i hi)

theorem sum_W_two_le_of_cube_dominant_layers
    {ι : Type*} (S : Finset ι) (r s : ι → ℕ)
    (layer : ι → ℕ) (β : ℕ → ℝ)
    (hr : ∀ i ∈ S, (r i).Prime)
    (hs : ∀ i ∈ S, (s i).Prime)
    (hrs : ∀ i ∈ S, r i < s i)
    (hcube : ∀ i ∈ S, r i * s i < (r i) ^ 3)
    (hβ0 : ∀ i ∈ S, 0 ≤ β (layer i))
    (hβhalf : ∀ i ∈ S, β (layer i) ≤ 1 / 2)
    (ha : ∀ i ∈ S,
      Real.log (r i : ℝ) / Real.log (((r i * s i : ℕ) : ℝ)) ≤
        β (layer i)) :
    (∑ i ∈ S, Recov.W (r i * s i)) ≤
      ∑ j ∈ S.image layer,
        ((S.filter (fun i => layer i = j)).card : ℝ) *
          (4 * β j * (1 - β j)) := by
  have hsum := sum_W_two_le_of_cube_dominant_bounds S r s
    (fun i => β (layer i)) hr hs hrs hcube hβ0 hβhalf ha
  calc
    (∑ i ∈ S, Recov.W (r i * s i)) ≤
        ∑ i ∈ S, 4 * β (layer i) * (1 - β (layer i)) := hsum
    _ = ∑ j ∈ S.image layer,
          ∑ i ∈ S.filter (fun i => layer i = j),
            4 * β (layer i) * (1 - β (layer i)) := by
      exact (Finset.sum_fiberwise_of_maps_to
        (fun i hi => Finset.mem_image_of_mem layer hi)
        (fun i => 4 * β (layer i) * (1 - β (layer i)))).symm
    _ = ∑ j ∈ S.image layer,
          ∑ i ∈ S.filter (fun i => layer i = j),
            4 * β j * (1 - β j) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ j ∈ S.image layer,
        ((S.filter (fun i => layer i = j)).card : ℝ) *
          (4 * β j * (1 - β j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_const, nsmul_eq_mul]

theorem sum_W_two_le_of_cube_dominant_layer_bounds
    {ι : Type*} (S : Finset ι) (r s : ι → ℕ)
    (layer : ι → ℕ) (β C : ℕ → ℝ)
    (hr : ∀ i ∈ S, (r i).Prime)
    (hs : ∀ i ∈ S, (s i).Prime)
    (hrs : ∀ i ∈ S, r i < s i)
    (hcube : ∀ i ∈ S, r i * s i < (r i) ^ 3)
    (hβ0 : ∀ i ∈ S, 0 ≤ β (layer i))
    (hβhalf : ∀ i ∈ S, β (layer i) ≤ 1 / 2)
    (ha : ∀ i ∈ S,
      Real.log (r i : ℝ) / Real.log (((r i * s i : ℕ) : ℝ)) ≤
        β (layer i))
    (hcard : ∀ j ∈ S.image layer,
      ((S.filter (fun i => layer i = j)).card : ℝ) ≤ C j) :
    (∑ i ∈ S, Recov.W (r i * s i)) ≤
      ∑ j ∈ S.image layer, C j * (4 * β j * (1 - β j)) := by
  have hbase := sum_W_two_le_of_cube_dominant_layers
    S r s layer β hr hs hrs hcube hβ0 hβhalf ha
  refine hbase.trans ?_
  apply Finset.sum_le_sum
  intro j hj
  have hpos : 0 ≤ 4 * β j * (1 - β j) := by
    rcases Finset.mem_image.mp hj with ⟨i, hi, hij⟩
    have hb0 : 0 ≤ β j := by simpa [hij] using hβ0 i hi
    have hbh : β j ≤ 1 / 2 := by simpa [hij] using hβhalf i hi
    nlinarith
  exact mul_le_mul_of_nonneg_right (hcard j hj) hpos

theorem sum_W_two_le_of_sigma_cube_dominant_layer_bounds
    {ι κ : Type*} (S : Finset ι) (Q : ι → Finset κ)
    (r s : (Σ _ : ι, κ) → ℕ) (layer : (Σ _ : ι, κ) → ℕ)
    (β C : ℕ → ℝ)
    (hr : ∀ x ∈ S.sigma Q, (r x).Prime)
    (hs : ∀ x ∈ S.sigma Q, (s x).Prime)
    (hrs : ∀ x ∈ S.sigma Q, r x < s x)
    (hcube : ∀ x ∈ S.sigma Q, r x * s x < (r x) ^ 3)
    (hβ0 : ∀ x ∈ S.sigma Q, 0 ≤ β (layer x))
    (hβhalf : ∀ x ∈ S.sigma Q, β (layer x) ≤ 1 / 2)
    (ha : ∀ x ∈ S.sigma Q,
      Real.log (r x : ℝ) / Real.log (((r x * s x : ℕ) : ℝ)) ≤
        β (layer x))
    (hcard : ∀ j ∈ (S.sigma Q).image layer,
      (((S.sigma Q).filter (fun x => layer x = j)).card : ℝ) ≤ C j) :
    (∑ i ∈ S, ∑ k ∈ Q i,
        Recov.W (r ⟨i, k⟩ * s ⟨i, k⟩)) ≤
      ∑ j ∈ (S.sigma Q).image layer, C j * (4 * β j * (1 - β j)) := by
  let T := S.sigma Q
  have hsum :
      (∑ x ∈ T, Recov.W (r x * s x)) =
        ∑ i ∈ S, ∑ k ∈ Q i,
          Recov.W (r ⟨i, k⟩ * s ⟨i, k⟩) :=
    Finset.sum_sigma S Q (fun x => Recov.W (r x * s x))
  have hbase := sum_W_two_le_of_cube_dominant_layer_bounds
    T r s layer β C hr hs hrs hcube hβ0 hβhalf ha hcard
  change (∑ x ∈ T, Recov.W (r x * s x)) ≤
    ∑ j ∈ T.image layer, C j * (4 * β j * (1 - β j)) at hbase
  rw [← hsum]
  exact hbase

theorem w_two_eq_one
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (hquarter :
      (1 / 4 : ℝ) * Real.log (((r * s : ℕ) : ℝ)) <
        Real.log (r : ℝ)) :
    Recov.w (r * s) = 1 := by
  classical
  have hne : r ≠ s := ne_of_lt hrs
  have hcop : r.Coprime s := prime_coprime_of_ne hr hs hne
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs.pos
  have hlogpos : 0 < Real.log (((r * s : ℕ) : ℝ)) := by
    apply Real.log_pos
    rw [Nat.cast_mul]
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.two_le
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.two_le
    nlinarith
  have hquarter_r :
      (0.249 : ℝ) * Real.log (((r * s : ℕ) : ℝ)) <
        Real.log (r : ℝ) := by
    nlinarith [hquarter]
  have hrlog_le : Real.log (r : ℝ) ≤ Real.log (s : ℝ) := by
    apply Real.log_le_log hrpos
    exact_mod_cast hrs.le
  have hquarter_s :
      (0.249 : ℝ) * Real.log (((r * s : ℕ) : ℝ)) <
        Real.log (s : ℝ) :=
    lt_of_lt_of_le hquarter_r hrlog_le
  have hdenpos :
      0 < (0.249 : ℝ) * Real.log (((r * s : ℕ) : ℝ)) :=
    mul_pos (by norm_num) hlogpos
  have hrzero :
      max (1 - Real.log (r : ℝ) /
        ((0.249 : ℝ) * Real.log (((r * s : ℕ) : ℝ)))) 0 = 0 := by
    rw [max_eq_right]
    have hone : 1 ≤ Real.log (r : ℝ) /
        ((0.249 : ℝ) * Real.log (((r * s : ℕ) : ℝ))) :=
      (one_le_div hdenpos).mpr hquarter_r.le
    linarith
  have hszero :
      max (1 - Real.log (s : ℝ) /
        ((0.249 : ℝ) * Real.log (((r * s : ℕ) : ℝ)))) 0 = 0 := by
    rw [max_eq_right]
    have hone : 1 ≤ Real.log (s : ℝ) /
        ((0.249 : ℝ) * Real.log (((r * s : ℕ) : ℝ))) :=
      (one_le_div hdenpos).mpr hquarter_s.le
    linarith
  have hprodzero :
      max (1 - Real.log (((r * s : ℕ) : ℝ)) /
        ((0.249 : ℝ) * Real.log (((r * s : ℕ) : ℝ)))) 0 = 0 := by
    rw [max_eq_right]
    have hratio :
        Real.log (((r * s : ℕ) : ℝ)) /
          ((0.249 : ℝ) * Real.log (((r * s : ℕ) : ℝ))) =
          1 / 0.249 := by
      field_simp [hlogpos.ne']
    rw [hratio]
    norm_num
  have hmurs :
      ArithmeticFunction.moebius (r * s) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hr,
      ArithmeticFunction.moebius_apply_prime hs]
    norm_num
  let g : ℕ × ℕ → ℝ := fun t =>
    (ArithmeticFunction.moebius (t.1 * t.2) : ℝ) *
      max (1 - Real.log ((t.1 * t.2 : ℕ) : ℝ) /
        ((0.249 : ℝ) *
          Real.log (((r * s : ℕ) : ℝ)))) 0
  have hsum :
      (∑ d ∈ (r * s).divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          max (1 - Real.log (d : ℝ) /
            ((0.249 : ℝ) *
              Real.log (((r * s : ℕ) : ℝ)))) 0) = 1 := by
    rw [hcop.divisors_mul, Finset.sum_map]
    change (∑ x ∈ (r.divisors ×ˢ s.divisors).attach, g x) = 1
    rw [Finset.sum_attach, Finset.sum_product,
      hr.divisors, hs.divisors]
    rw [Finset.sum_pair (f := fun x : ℕ =>
      ∑ y ∈ ({1, s} : Finset ℕ), g (x, y))
      (show (1 : ℕ) ≠ r from hr.ne_one.symm)]
    rw [Finset.sum_pair (f := fun y : ℕ => g (1, y))
      (show (1 : ℕ) ≠ s from hs.ne_one.symm)]
    rw [Finset.sum_pair (f := fun y : ℕ => g (r, y))
      (show (1 : ℕ) ≠ s from hs.ne_one.symm)]
    have h11 : g (1, 1) = 1 := by
      dsimp [g]
      norm_num [ArithmeticFunction.moebius_apply_one, Real.log_one]
    have h1s : g (1, s) = 0 := by
      dsimp [g]
      rw [one_mul, ArithmeticFunction.moebius_apply_prime hs]
      rw [hszero]
      ring
    have hr1 : g (r, 1) = 0 := by
      dsimp [g]
      rw [mul_one, ArithmeticFunction.moebius_apply_prime hr]
      rw [hrzero]
      ring
    have hrs0 : g (r, s) = 0 := by
      dsimp [g]
      rw [hmurs]
      simpa only [Int.cast_one, one_mul] using hprodzero
    rw [h11, h1s, hr1, hrs0]
    ring
  unfold Recov.w
  rw [hsum]
  norm_num
end BlueFareyRankTwo
end Conjectures.Goldbach
