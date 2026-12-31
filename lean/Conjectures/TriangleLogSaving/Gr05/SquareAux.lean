import Conjectures.TriangleLogSaving.Gr05.Defs
import Conjectures.TriangleLogSaving.Dc04.Fourier

-- Orthogonality adapted from our DC04 Fourier, which also supplies Parseval.
open Finset Filter Real DR
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace Crown.SqAux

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

private def coeff (M : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  ∑ x ∈ s, (f x : ℂ) * e ((j:ℝ)/M*x)

private theorem bound {M : ℕ} {s : Finset ℕ} (hm : 0 < M) (hs : s ⊆ range M)
    {f : ℕ → ℝ} {B : ℝ} (hf : ∀ x ∈ s, |f x| ≤ B) :
    (∑ j ∈ range M, ‖coeff M s f j‖^2) ≤ (M:ℝ) * (M*B^2) := by
  let g : ℕ → ℝ := fun x => if x ∈ s then f x else 0
  have h (j : ℕ) : coeff M s f j = FT M g ((j:ℝ)/M) := by
    unfold coeff FT
    rw [← sum_subset hs (f := fun x => (g x : ℂ) * e ((j:ℝ)/M*x))
      (by intro x _ hx; simp [g,hx])]
    exact sum_congr rfl fun x hx => by simp [g,hx]
  simp_rw [h]
  rw [parseval hm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _x ∈ range M, B^2 := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ s
      · simpa [g,hx] using pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2
      · simpa [g,hx] using sq_nonneg B
    _ = _ := by simp

private theorem expansion {M z : ℕ} {s : Finset ℕ} (hm : 0 < M)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x+y < M) (hz : 2*z < M) (f g : ℕ → ℝ) :
    (∑ j ∈ range M, coeff M s f j * coeff M s g j * wave (-2*((j:ℝ)/M)) z) =
    (M:ℂ) * ↑(∑ x ∈ s, ∑ y ∈ s, if x+y=2*z then f x*g y else 0) := by
  conv_rhs => rw [sum_comm]
  simp only [coeff, sum_mul, mul_sum, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have eq (j : ℕ) :
      (f x : ℂ)*e ((j:ℝ)/M*x)*((g y : ℂ)*e ((j:ℝ)/M*y))*wave (-2*((j:ℝ)/M)) z =
      ((f x : ℂ)*g y)*(e ((j:ℝ)/M*↑(x+y))*conj (e ((j:ℝ)/M*↑(2*z)))) := by
    have hw : wave (-2*((j:ℝ)/M)) z = e (-((j:ℝ)/M*↑(2*z))) := by
      unfold wave e
      push_cast
      congr 1
      ring1
    rw [hw, e_neg, Complex.star_def, Nat.cast_add, mul_add, e_add]
    ring1
  simp_rw [eq]
  rw [← mul_sum, orth hm (hs x hx y hy) hz]
  split <;> push_cast <;> ring

theorem twist {M : ℕ} {s t : Finset ℕ} {f g a b : ℕ → ℝ} {B D : ℝ}
    (hm : 0 < M) (hs : ∀ x ∈ s, ∀ y ∈ s, x+y < M) (ht : ∀ z ∈ t, 2*z < M)
    (hf : ∀ x ∈ s, |f x| ≤ B) (hg : ∀ x ∈ s, |g x| ≤ B)
    (hb : ∀ z ∈ t, b z = ∑ x ∈ s, ∑ y ∈ s, if x+y=2*z then f x*g y else 0)
    (hd : 0 ≤ D) (ha : ∀ α : ℝ, ‖∑ z ∈ t, (a z : ℂ)*wave α z‖ ≤ D) (α : ℝ) :
    ‖∑ z ∈ t, ((a z*b z : ℝ) : ℂ)*wave α z‖ ≤ M*B^2*D := by
  have sub : s ⊆ range M := fun x hx => mem_range.mpr (by have := hs x hx x hx; omega)
  let c := fun j => coeff M s f j * coeff M s g j
  have hc : (∑ j ∈ range M, ‖c j‖) ≤ (M:ℝ)*(M*B^2) := by
    have hle : (∑ j ∈ range M, ‖c j‖) ≤ ∑ j ∈ range M,
        (‖coeff M s f j‖^2 + ‖coeff M s g j‖^2)/2 := by
      refine sum_le_sum fun j _ => ?_
      unfold c
      rw [norm_mul]
      nlinarith [sq_nonneg (‖coeff M s f j‖ - ‖coeff M s g j‖)]
    rw [← sum_div, sum_add_distrib] at hle
    linarith [bound hm sub hf, bound hm sub hg]
  have he : (M:ℂ) * (∑ z ∈ t, ((a z*b z : ℝ) : ℂ)*wave α z) =
      ∑ j ∈ range M, c j * ∑ z ∈ t, (a z : ℂ)*wave (α + -2*((j:ℝ)/M)) z := by
    simp only [mul_sum]
    rw [sum_comm (s := range M)]
    refine sum_congr rfl fun z hz => ?_
    rw [Complex.ofReal_mul, show (M:ℂ)*(a z*b z*wave α z) =
      (a z:ℂ)*wave α z*((M:ℂ)*b z) by ring, hb z hz, ← expansion hm hs (ht z hz), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hw (u : ℝ) : wave (α+u) z = wave α z * wave u z := by
      simp [wave, add_mul, mul_add, Complex.exp_add]
    rw [hw]
    unfold c
    ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<M by positivity)
  conv_lhs => lhs; rw [← Complex.norm_natCast M]
  rw [← norm_mul, he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range M, ‖c j‖*D := sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      convert mul_le_mul_of_nonneg_right hc hd using 1
      ring

end Crown.SqAux
