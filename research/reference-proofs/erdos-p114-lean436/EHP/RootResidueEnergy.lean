module

public import EHP.FiniteRootParseval
public import EHP.SquareSummableSeries

@[expose] public section

noncomputable section

open Finset Complex
open scoped BigOperators

namespace EHP

variable (m : ℕ) [NeZero m]

theorem finite_root_weighted_energy (s : Finset ℕ) (u a : ℕ → ℂ) (B : ℝ)
    (hclass : ∀ r : ZMod m, (∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖a j‖ ^ 2) ≤ B) :
    (∑ ν : ZMod m, ‖∑ j ∈ s, u j * a j * ZMod.stdAddChar ((j : ZMod m) * ν)‖ ^ 2) ≤
      (m : ℝ) * B * ∑ j ∈ s, ‖u j‖ ^ 2 := by
  classical
  let b : ZMod m → ℂ := fun r => ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), u j * a j
  have hgroup (ν : ZMod m) : (∑ r : ZMod m, b r * ZMod.stdAddChar (r * ν)) =
      ∑ j ∈ s, u j * a j * ZMod.stdAddChar ((j : ZMod m) * ν) := by
    simp only [b, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp
  have hp := finite_root_parseval m b
  simp_rw [hgroup] at hp
  have hbound (r : ZMod m) : ‖b r‖ ^ 2 ≤
      B * ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2 := by
    have H := norm_sum_smul_sq_le u a (s.filter (fun j : ℕ => (j : ZMod m) = r))
    have H' : ‖b r‖ ^ 2 ≤
        (∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2) *
          ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖a j‖ ^ 2 := by
      simpa only [b, smul_eq_mul, mul_comm] using H
    exact H'.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hclass r)
        (Finset.sum_nonneg (fun j hj => sq_nonneg ‖u j‖)))
  have hsum : (∑ r : ZMod m, ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2) =
      ∑ j ∈ s, ‖u j‖ ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  rw [hp]
  calc
    (m : ℝ) * ∑ r : ZMod m, ‖b r‖ ^ 2 ≤
        (m : ℝ) * ∑ r : ZMod m, B * ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => hbound r)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, hsum]; ring

/-- In a single residue class, consecutive possible exponents differ
by m. Keeping this spacing avoids the much larger bound obtained by
discarding all angular cancellation. -/
theorem geometric_residue_weight_bound (s : Finset ℕ) (r : ZMod m)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ k ∈ s.filter (fun k : ℕ => (k : ZMod m) = r), q ^ (2 * (k + 2))) ≤
      q ^ 4 / (1 - q ^ (2 * m)) := by
  classical
  let S := s.filter (fun k : ℕ => (k : ZMod m) = r)
  have hinj : Set.InjOn (fun k => k / m) S := by
    intro j hj k hk he
    change j / m = k / m at he
    have hcast : (j : ZMod m) = k := (Finset.mem_filter.mp hj).2.trans
      (Finset.mem_filter.mp hk).2.symm
    have hmod : j % m = k % m := (ZMod.natCast_eq_natCast_iff' j k m).mp hcast
    calc
      j = j % m + m * (j / m) := (Nat.mod_add_div j m).symm
      _ = k % m + m * (k / m) := by rw [hmod, he]
      _ = k := Nat.mod_add_div k m
  have hpoint (k : ℕ) : q ^ (2 * (k + 2)) ≤ q ^ 4 * (q ^ (2 * m)) ^ (k / m) := by
    have hexp : 4 + 2 * m * (k / m) ≤ 2 * (k + 2) := by
      have H := Nat.mul_div_le k m
      rw [Nat.mul_assoc]
      omega
    calc
      q ^ (2 * (k + 2)) ≤ q ^ (4 + 2 * m * (k / m)) :=
        pow_le_pow_of_le_one hq0 hq1.le hexp
      _ = _ := by rw [pow_add, pow_mul]
  have hqm : q ^ (2 * m) < 1 := pow_lt_one₀ hq0 hq1 (by have := NeZero.pos m; omega)
  have hg := hasSum_geometric_of_lt_one (pow_nonneg hq0 (2 * m)) hqm
  calc
    (∑ k ∈ S, q ^ (2 * (k + 2))) ≤ ∑ k ∈ S, q ^ 4 * (q ^ (2 * m)) ^ (k / m) :=
      Finset.sum_le_sum (fun k hk => hpoint k)
    _ = q ^ 4 * ∑ k ∈ S.image (fun k => k / m), (q ^ (2 * m)) ^ k := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ q ^ 4 * (1 - q ^ (2 * m))⁻¹ :=
      mul_le_mul_of_nonneg_left (by
        rw [← hg.tsum_eq]
        exact hg.summable.sum_le_tsum _ (fun k _ => pow_nonneg (pow_nonneg hq0 _) _))
        (pow_nonneg hq0 4)
    _ = _ := by rw [div_eq_mul_inv]

end EHP
