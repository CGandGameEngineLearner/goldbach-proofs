import Conjectures.TriangleLogSaving.Gi02.Base

-- Complex adaptation of our verified DC04 Fourier orthogonality and modular translation.
open Finset Filter Real DR
open scoped Topology Classical ComplexConjugate
noncomputable section
namespace PhaseWin

private theorem epow (x : ℝ) (n : ℕ) : e (x*n) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring1

private theorem orth {M x y : ℕ} (hm : 0 < M) (hx : x < M) (hy : y < M) :
    (∑ j ∈ range M, e ((j:ℝ)/M*x) * conj (e ((j:ℝ)/M*y))) =
      if x = y then (M:ℂ) else 0 := by
  let a := (1:ℝ)/M
  have ha : a*M = 1 := one_div_mul_cancel (by positivity)
  have root : IsPrimitiveRoot (e a) M := by
    convert Complex.isPrimitiveRoot_exp M hm.ne' using 1
    unfold e a
    push_cast
    congr 1
    ring1
  have sub (b c : ℝ) : e (b-c) = e b * conj (e c) := by
    rw [sub_eq_add_neg, e_add, e_neg, Complex.star_def]
  rw [sum_congr (s₂ := range M) (g := fun j : ℕ => e (a*x-a*y)^j) rfl (by
    intro j _
    rw [← epow, ← sub]
    unfold a
    congr 1
    ring1)]
  split
  next h => simp [h, e]
  next h =>
    have ne : e (a*x-a*y) ≠ 1 := by
      intro he
      apply h
      apply root.pow_inj hx hy
      rw [← epow, ← epow]
      calc
        _ = e (a*x-a*y + a*y) := by rw [sub_add_cancel]
        _ = _ := by rw [e_add, he, one_mul]
    rw [geom_sum_eq ne, ← epow, mul_comm, mul_sub, ← mul_assoc, ← mul_assoc,
      mul_comm (M:ℝ), ha, one_mul, one_mul, sub, e_nat, e_nat, map_one]
    simp

private theorem parsevalC {M : ℕ} (hm : 0 < M) (f : ℕ → ℂ) :
    (∑ j ∈ range M, ‖tr M f ((j:ℝ)/M)‖^2) = (M:ℝ) * ∑ n ∈ range M, ‖f n‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_mul,
    Complex.ofReal_natCast, tr, map_sum, map_mul]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  rw [sum_eq_single_of_mem x hx]
  · simp_rw [show ∀ j : ℕ, (f x : ℂ) * e ((j:ℝ)/M*x) *
        (conj (f x) * conj (e ((j:ℝ)/M*x))) =
        (f x * conj (f x)) * (e ((j:ℝ)/M*x) * conj (e ((j:ℝ)/M*x))) from by intro; ring1]
    rw [← mul_sum, orth hm (mem_range.mp hx) (mem_range.mp hx), ite_eq_left rfl, mul_comm]
  · intro y hy hne
    simp_rw [show ∀ j : ℕ, (f y : ℂ) * e ((j:ℝ)/M*y) *
        (conj (f x) * conj (e ((j:ℝ)/M*x))) =
        (f y * conj (f x)) * (e ((j:ℝ)/M*y) * conj (e ((j:ℝ)/M*x))) from by intro; ring1]
    rw [← mul_sum, orth hm (mem_range.mp hy) (mem_range.mp hx), ite_eq_right hne, mul_zero]

private theorem rot {M d n : ℕ} (hd : d ≤ M) (hn : n < M) :
    ((n+M-d) % M + d) % M = n := by
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hn]

private theorem phase {M : ℕ} (hm : 0 < M) (j n : ℕ) :
    e ((j:ℝ)/M*(n % M:ℕ)) = e ((j:ℝ)/M*n) := by
  have h : (j:ℝ)/M*n = (j:ℝ)/M*(n % M:ℕ) + (↑(j*(n/M)) : ℝ) := by
    have ht : (n:ℝ) = (n % M:ℕ) + (M:ℝ)*(n/M:ℕ) := by exact_mod_cast (Nat.mod_add_div n M).symm
    rw [ht, Nat.cast_mul]
    field_simp
  rw [h, e_add, e_nat, mul_one]

private theorem transform {M : ℕ} (hm : 0 < M) (f g : ℕ → ℂ) (j : ℕ) :
    tr M (corr M f g) ((j:ℝ)/M) = tr M f ((j:ℝ)/M) * tr M g ((j:ℝ)/M) := by
  unfold tr corr
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hd := (mem_range.mp hq).le
  rw [mul_sum]
  refine sum_nbij' (fun n => (n+M-q) % M) (fun n => (n+q) % M)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
    (fun _ hn => rot hd (mem_range.mp hn)) ?_ ?_
  · intro n hn
    rw [Nat.add_sub_assoc hd, Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hd,
      Nat.add_mod_right, Nat.mod_eq_of_lt (mem_range.mp hn)]
  · intro n hn
    have he : e ((j:ℝ)/M*n) =
        e ((j:ℝ)/M*((n+M-q) % M:ℕ)) * e ((j:ℝ)/M*q) := by
      have hh := phase hm j ((n+M-q) % M + q)
      rw [rot hd (mem_range.mp hn)] at hh
      rw [hh, ← e_add]
      push_cast
      congr 1
      ring1
    rw [he]
    ring1

theorem bound {M : ℕ} (hM : 0 < M) (f g : ℕ → ℂ) (B : ℝ) (hf : ∀ a, ‖tr M f a‖ ≤ B) :
    (∑ n ∈ range M, ‖corr M f g n‖^2) ≤ B^2 * ∑ k ∈ range M, ‖g k‖^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M by positivity)
  rw [← parsevalC hM, mul_left_comm (M:ℝ), ← parsevalC hM, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [transform hM, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf _) _) (sq_nonneg _)

end PhaseWin
