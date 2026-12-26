import Conjectures.Collatz.DriftWeightedBoundary.Shell
import Conjectures.Collatz.DriftWeightedBoundary.Phase

noncomputable section
open Finset
namespace DWB
open CollatzDriftPairs

variable {S : Finset ℕ} {f : ℕ → ℝ}

private theorem decompose (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) (h : ℕ) :
    mainTerm S f h = ∑ j ∈ range (S.sup (Nat.log 2) + 1), pair S f j h := by
  unfold mainTerm pair shell delta
  simp_rw [sum_filter]
  rw [sum_comm (s:=range (S.sup (Nat.log 2) + 1)) (t:=S)]
  refine sum_congr rfl fun x hx => ?_
  have hx0 := (hf x hx).1
  have hl : Nat.log 2 x ∈ range (S.sup (Nat.log 2) + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=Nat.log 2) hx))
  have hs (j : ℕ) : 2^j ≤ x ∧ x < 2^(j+1) ↔ Nat.log 2 x = j :=
    (Nat.log_eq_iff (Or.inr ⟨by decide,hx0.ne'⟩)).symm
  simp_rw [hs]
  by_cases he : x % 2 = 1
  · simp [he,hl]
  · simp [he]

private theorem norm_eq (I : Finset ℕ) (g : ℕ → ℂ) :
    ‖(EuclideanSpace.equiv I ℂ).symm (fun h : I => g h)‖^2 = ∑ h ∈ I, ‖g h‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.attach_eq_univ]
  exact Finset.sum_attach I (fun h => ‖g h‖^2)

theorem main_energy (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    {H : ℕ} (hH : 0 < H) :
    (∑ h ∈ Icc 1 (2*H), ‖mainTerm S f h‖^2) ≤
      (scale * Real.sqrt H * (R * (3 * (r^(Nat.log 2 H))^19 + boundary S f)))^2 := by
  let I := Icc 1 (2*H)
  let n := S.sup (Nat.log 2) + 1
  have hd : (fun h : I => mainTerm S f h) =
      ∑ j ∈ range n, (fun h : I => pair S f j h) := by
    funext h
    exact (decompose hf h).trans
      (Finset.sum_apply h (range n) (fun j (i : I) => pair S f j i)).symm
  rw [← norm_eq I, hd, map_sum]
  have hb := boundary_nonneg S f
  have hp := scale_nonneg
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
  calc
    _ ≤ ∑ j ∈ range n, scale * Real.sqrt H * budget H (boundary S f) j := by
      refine sum_le_sum fun j _ => ?_
      have hh := shell_energy hf hH j
      rw [← norm_eq I] at hh
      exact le_of_sq_le_sq hh (mul_nonneg (by positivity) (budget_nonneg H hb j))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_budget _ H hb) (by positivity)

private theorem main_energy' (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    {H : ℕ} (hH : 0 < H) :
    (∑ h ∈ Icc 1 (2*H), ‖mainTerm S f h‖^2) ≤
      (18 * (scale * R)^2) * ((H:ℝ)^(39/20:ℝ) + H * boundary S f ^ 2) := by
  refine (main_energy hf hH).trans ?_
  let A := (r^(Nat.log 2 H))^19
  let B := boundary S f
  calc
    _ = (scale * R)^2 * ((H:ℝ) * (3 * A + B)^2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      unfold A B
      ring
    _ ≤ (scale * R)^2 * ((H:ℝ) * (18 * (A^2 + B^2))) := by
      gcongr
      nlinarith only [sq_nonneg (3*A - B), sq_nonneg B]
    _ = (18 * (scale * R)^2) * ((H:ℝ) * A^2 + H * B^2) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (add_le_add_left (last_scale hH) _) (by positivity)

theorem final_bound (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    {H : ℕ} (hH : 0 < H) :
    (∑ h ∈ Icc 1 (2*H), ‖1 - atom 3 ^ h‖^2 *
      ‖∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * atom x ^ h‖^2) ≤
      (16 + 36 * (scale * R)^2) * ((H:ℝ)^(39/20:ℝ) + H * boundary S f ^ 2) := by
  calc
    _ ≤ ∑ h ∈ Icc 1 (2*H), (8 * boundary S f ^ 2 + 2 * ‖mainTerm S f h‖^2) := by
      refine sum_le_sum fun h _ => ?_
      rw [← mul_pow]
      refine (pow_le_pow_left₀ (by positivity) (phase_bound hf h) 2).trans ?_
      nlinarith only [sq_nonneg (2 * boundary S f - ‖mainTerm S f h‖)]
    _ = 16 * (H:ℝ) * boundary S f ^ 2 +
        2 * ∑ h ∈ Icc 1 (2*H), ‖mainTerm S f h‖^2 := by
      rw [sum_add_distrib, sum_const, ← mul_sum, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    _ ≤ _ := by
      have hp : 0 ≤ (H:ℝ)^(39/20:ℝ) := by positivity
      linarith only [main_energy' hf hH,hp]

end DWB
end
