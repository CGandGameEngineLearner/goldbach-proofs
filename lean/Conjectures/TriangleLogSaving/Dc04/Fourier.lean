import Conjectures.TriangleLogSaving.Dc04.Defs

open Finset
open scoped ComplexConjugate
noncomputable section
namespace DR

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp [e, mul_add, add_mul, Complex.exp_add]

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem e_nat (n : ℕ) : e n = 1 := by
  unfold e
  convert Complex.exp_nat_mul_two_pi_mul_I n using 2
  push_cast
  ring1

theorem e_neg (x : ℝ) : e (-x) = star (e x) := by
  simp [e, map_ofNat, ← Complex.exp_conj]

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

theorem parseval {M : ℕ} (hm : 0 < M) (f : ℕ → ℝ) :
    (∑ j ∈ range M, ‖FT M f ((j:ℝ)/M)‖^2) = (M:ℝ) * ∑ n ∈ range M, (f n)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow, FT, map_sum, map_mul, Complex.conj_ofReal]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  rw [sum_eq_single_of_mem x hx]
  · simp_rw [show ∀ j : ℕ, (f x : ℂ) * e ((j:ℝ)/M*x) *
        (f x * conj (e ((j:ℝ)/M*x))) =
        (f x : ℂ)^2 * (e ((j:ℝ)/M*x) * conj (e ((j:ℝ)/M*x))) from by intro; ring1]
    rw [← mul_sum, orth hm (mem_range.mp hx) (mem_range.mp hx), ite_eq_left rfl, mul_comm]
  · intro y hy hne
    simp_rw [show ∀ j : ℕ, (f y : ℂ) * e ((j:ℝ)/M*y) *
        (f x * conj (e ((j:ℝ)/M*x))) =
        ((f y : ℂ)*f x) * (e ((j:ℝ)/M*y) * conj (e ((j:ℝ)/M*x))) from by intro; ring1]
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

private theorem transform {M p l u : ℕ} (K j : ℕ) (hm : 0 < M) (hp : p*u ≤ M) :
    FT M (conv M K p l u) ((j:ℝ)/M) =
      FT M (res K) ((j:ℝ)/M) * block l u (((j:ℝ)/M)*p) := by
  unfold FT conv block
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [← sum_mul, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hd : p*q ≤ M := le_trans (Nat.mul_le_mul_left _ (mem_Ico.mp hq).2.le) hp
  rw [sum_mul]
  refine sum_nbij' (fun n => (n+M-p*q) % M) (fun n => (n+p*q) % M)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
    (fun _ hn => rot hd (mem_range.mp hn)) ?_ ?_
  · intro n hn
    rw [Nat.add_sub_assoc hd, Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hd,
      Nat.add_mod_right, Nat.mod_eq_of_lt (mem_range.mp hn)]
  · intro n hn
    have he : e ((j:ℝ)/M*n) =
        e ((j:ℝ)/M*((n+M-p*q) % M:ℕ)) * e ((j:ℝ)/M*p*q) := by
      have hh := phase hm j ((n+M-p*q) % M + p*q)
      rw [rot hd (mem_range.mp hn)] at hh
      rw [hh, ← e_add]
      push_cast
      congr 1
      ring1
    rw [he]
    ring1

theorem energy {M p l u : ℕ} (K : ℕ) (hm : 0 < M) (hp : p*u ≤ M) :
    (M:ℝ) * (∑ n ∈ range M, (conv M K p l u n)^2) =
    ∑ j ∈ range M, ‖FT M (res K) ((j:ℝ)/M)‖^2 * ‖block l u (((j:ℝ)/M)*p)‖^2 := by
  rw [← parseval hm]
  exact sum_congr rfl fun j _ => by rw [transform K j hm hp, norm_mul, mul_pow]

end DR
