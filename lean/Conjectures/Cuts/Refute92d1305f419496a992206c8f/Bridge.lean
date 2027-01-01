import Conjectures.Cuts.Refute92d1305f419496a992206c8f.BridgeBase
import Conjectures.TriangleLogSaving.Dc04.Fourier

-- Uses our verified GR05 wave and DC04 Parseval. The translation of signed
-- indices into a single period follows our GL06 Bridge.
open Finset
noncomputable section
namespace AsymG
open Crown DR

private theorem corrFT {n : ℕ} (X Y : Finset ℕ) (hX : ∀ x ∈ X, x ≤ n)
    (hY : ∀ y ∈ Y, y ≤ n) (f g : ℕ → ℝ) (a : ℝ) :
    FT (2*n+1) (fun i => corr X Y f g ((i:ℤ)-n)) a =
      (∑ x ∈ X, (f x:ℂ) * wave (-a) x) * (∑ y ∈ Y, (g y:ℂ) * wave a y) *
        e (a*n) := by
  simp only [FT, corr, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, mul_sum, sum_mul]
  refine sum_congr rfl fun y hy => ?_
  have hx' := hX x hx
  have hy' := hY y hy
  rw [sum_eq_single_of_mem (y+n-x) (mem_range.mpr (by omega))]
  · rw [ite_eq_left (by omega), Complex.ofReal_mul]
    change _ = (f x:ℂ) * e (-a*x) * ((g y:ℂ) * e (a*y)) * e (a*n)
    have ph : e (a*((y+n-x:ℕ):ℝ)) = e (-a*x)*e (a*y)*e (a*n) := by
      rw [← e_add, ← e_add, Nat.cast_sub (by omega), Nat.cast_add]
      congr 1
      ring
    rw [ph]
    ring
  · intro i _ hi
    rw [ite_eq_right (by omega), Complex.ofReal_zero, zero_mul]

private theorem parseY {n : ℕ} (Y : Finset ℕ) (hY : ∀ y ∈ Y, y ≤ n) (g : ℕ → ℝ) :
    let M := 2*n+1
    (∑ j ∈ range M, ‖∑ y ∈ Y, (g y:ℂ) * wave ((j:ℝ)/M) y‖^2) =
      (M:ℝ) * ∑ y ∈ Y, (g y)^2 := by
  intro M
  let G (i : ℕ) := if i ∈ Y then g i else 0
  have sub : Y ⊆ range M := fun y hy => mem_range.mpr (by
    have := hY y hy
    unfold M
    omega)
  have eq (a : ℝ) : FT M G a = ∑ y ∈ Y, (g y:ℂ) * wave a y := by
    unfold FT
    rw [← sum_subset sub (by intro i _ hi; simp [G, hi])]
    exact sum_congr rfl fun y hy => by rw [show G y = g y from ite_eq_left hy]; rfl
  have h := parseval (show 0 < M by unfold M; omega) G
  simp_rw [eq] at h
  rw [h]
  congr 1
  rw [← sum_subset sub (by intro i _ hi; simp [G, hi])]
  exact sum_congr rfl fun y hy => by simp [G, hy]

theorem bridge {n : ℕ} (X Y : Finset ℕ) (hX : ∀ x ∈ X, x ≤ n) (hY : ∀ y ∈ Y, y ≤ n)
    (f g : ℕ → ℝ) (D : ℝ) (h : ∀ α : ℝ, ‖∑ z ∈ X, (f z:ℂ)*wave α z‖ ≤ D) :
    ∑ d ∈ W n, (corr X Y f g d)^2 ≤ D^2 * ∑ y ∈ Y, (g y)^2 := by
  let M := 2*n+1
  have hm : 0 < M := by unfold M; omega
  let F (i : ℕ) := corr X Y f g ((i:ℤ)-n)
  have eq : (∑ d ∈ W n, (corr X Y f g d)^2) = ∑ i ∈ range M, (F i)^2 := by
    refine sum_nbij' (fun d : ℤ => (d+n).toNat) (fun i : ℕ => (i:ℤ)-n) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [W, mem_Icc, M, mem_range, F]
    all_goals intros; first | omega | (congr 2; omega)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M by positivity)
  rw [eq, ← parseval hm F, mul_left_comm (M:ℝ), ← parseY Y hY g, mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold F M
  rw [corrFT X Y hX hY, norm_mul, norm_e, mul_one, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h _) 2) (sq_nonneg _)

end AsymG
