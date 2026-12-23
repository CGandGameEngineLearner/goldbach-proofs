import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book038
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book054
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Valuation.Basic
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Real

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

def height (g : X → ℕ) (x : I → X) : ℝ := ∑ i, (g (x i) : ℝ)

def Focus (g : X → ℕ) (K : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (t : ℝ), 0 < t →
    ∃ S : Finset (I → X), (S.card : ℝ) ≤ C * Fintype.card (I → X) * exp (-t ^ 2 * Fintype.card I) ∧
      ∀ x ∉ S, ∀ y ∉ S, height g y - height g x ≤ K * t * Fintype.card I

private theorem moment (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (hz : ∑ x, f x = 0) (t : ℝ) :
    ∑ x, exp (t * f x) ≤ Fintype.card X * exp (t ^ 2) := by
  have h (x) : exp (t * f x) ≤ cosh t + f x * ((exp t - exp (-t)) / 2) := by
    obtain ⟨hl, hr⟩ := abs_le.mp (hf x)
    have he := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
      (show 0 ≤ (1 + f x) / 2 by linarith) (show 0 ≤ (1 - f x) / 2 by linarith)
      (by ring : (1 + f x) / 2 + (1 - f x) / 2 = 1)
    simp only [smul_eq_mul, show (1 + f x) / 2 * t + (1 - f x) / 2 * (-t) = t * f x by ring] at he
    rw [cosh_eq]
    linarith only [he]
  have he := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_add_distrib, ← sum_mul, hz, zero_mul, add_zero, sum_const, nsmul_eq_mul, card_univ] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    ((cosh_le_exp_half_sq t).trans (exp_le_exp.mpr (by nlinarith [sq_nonneg t]))) (by positivity))

open Classical in
private theorem tail (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (hz : ∑ x, f x = 0) {t : ℝ} (ht : 0 < t) :
    (#{x : I → X | 2 * t * Fintype.card I < ∑ i, f (x i)} : ℝ) ≤
      Fintype.card (I → X) * exp (-t ^ 2 * Fintype.card I) := by
  let n := Fintype.card I
  let S : Finset (I → X) := {x | 2 * t * n < ∑ i, f (x i)}
  apply le_of_mul_le_mul_right _ (exp_pos (t * (2 * t * n)))
  calc
    _ = ∑ _ ∈ S, exp (t * (2 * t * n)) := by simp [S, n]
    _ ≤ ∑ x ∈ S, exp (t * ∑ i, f (x i)) := sum_le_sum fun x hx =>
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le ht.le)
    _ ≤ ∑ x : I → X, exp (t * ∑ i, f (x i)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = (∑ x, exp (t * f x)) ^ n := by
      simp_rw [mul_sum, exp_sum]
      rw [← Fintype.prod_sum (fun (_ : I) (x : X) => exp (t * f x)), prod_const, card_univ]
    _ ≤ (Fintype.card X * exp (t ^ 2)) ^ n :=
      pow_le_pow_left₀ (by positivity) (moment f hf hz t) _
    _ = _ := by
      rw [Fintype.card_fun, Nat.cast_pow, mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
      unfold n
      ring_nf

theorem binary_focus [Nonempty X] (g : X → ℕ) (hg : ∀ x, g x ≤ 1) : Focus g 4 := by
  classical
  let a := (∑ x, (g x : ℝ)) / Fintype.card X
  have hc : 0 < (Fintype.card X : ℝ) := by positivity
  have he : a * Fintype.card X = ∑ x, (g x : ℝ) := div_mul_cancel₀ _ hc.ne'
  have ha : 0 ≤ a := by unfold a; positivity
  have hle (x) : (g x : ℝ) ≤ 1 := by exact_mod_cast hg x
  have ha' : a ≤ 1 := (div_le_one hc).mpr (by simpa using sum_le_sum (s := univ) fun x _ => hle x)
  let f x := (g x : ℝ) - a
  have hz : ∑ x, f x = 0 := by simp [f, sum_sub_distrib, ← he, mul_comm]
  have hf (x) : |f x| ≤ 1 := by unfold f; rw [abs_le]; constructor <;> linarith [hle x]
  refine ⟨2, by norm_num, ?_⟩
  intro I _ _ t ht
  let S (h : X → ℝ) : Finset (I → X) := {x | 2 * t * Fintype.card I < ∑ i, h (x i)}
  have h₁ := tail (I := I) f hf hz ht
  have h₂ := tail (I := I) (-f) (by simpa using hf) (by simp [hz]) ht
  refine ⟨S f ∪ S (-f), ?_, ?_⟩
  · have he : ((S f ∪ S (-f)).card : ℝ) ≤ (S f).card + (S (-f)).card := by
      exact_mod_cast card_union_le (S f) (S (-f))
    unfold S at he ⊢
    linarith only [he, h₁, h₂]
  · intro x hx y hy
    have hx' := (notMem_union.mp hx).2
    have hy' := (notMem_union.mp hy).1
    simp only [S, mem_filter, mem_univ, true_and, not_lt, Pi.neg_apply, sum_neg_distrib,
      f, sum_sub_distrib] at hx' hy'
    unfold height
    linarith only [hx', hy']

abbrev Block (X : Type) := Fin 100 → X

def blockGrade (g : X → ℕ) (x : Block X) := ∑ i, g (x i)

theorem Focus.block {g : X → ℕ} {K : ℝ} (h : Focus g K) : Focus (blockGrade g) (10 * K) := by
  classical
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro I _ _ t ht
  let e := Equiv.curry I (Fin 100) X
  have hc : (Fintype.card (I × Fin 100) : ℝ) = Fintype.card I * 100 := by simp
  have he (x : I → Block X) : height (blockGrade g) x = height g (e.symm x) := by
    simp only [height, blockGrade, Nat.cast_sum, Fintype.sum_prod_type]
    rfl
  obtain ⟨S, hS, hd⟩ := h (I × Fin 100) (t / 10) (by positivity)
  refine ⟨S.map e.toEmbedding, ?_, ?_⟩
  · rw [card_map]
    rw [Fintype.card_congr e, hc, show -(t / 10) ^ 2 * (Fintype.card I * 100) = -t ^ 2 * Fintype.card I by ring] at hS
    exact hS
  · intro x hx y hy
    rw [he, he]
    rw [mem_map_equiv] at hx hy
    have hh := hd _ hx _ hy
    rw [hc] at hh
    linarith only [hh]

theorem Focus.half [Nonempty X] {g : X → ℕ} {K : ℝ} (h : Focus g K) :
    Focus (fun x => g x / 2) ((K + 4) / 2) := by
  classical
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := binary_focus (fun x => g x % 2) (fun _ => by omega)
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro I _ _ t ht
  obtain ⟨S, hS, hs⟩ := h I t ht
  obtain ⟨T, hT, ht'⟩ := h' I t ht
  refine ⟨S ∪ T, ?_, ?_⟩
  · have hh : ((S ∪ T).card : ℝ) ≤ S.card + T.card := by exact_mod_cast card_union_le S T
    linarith only [hh, hS, hT]
  · intro x hx y hy
    have he (v : I → X) : 2 * height (fun u => g u / 2) v + height (fun u => g u % 2) v = height g v := by
      simp only [height, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      exact_mod_cast (show 2 * (g (v i) / 2) + g (v i) % 2 = g (v i) by omega)
    obtain ⟨hx, hx'⟩ := notMem_union.mp hx
    obtain ⟨hy, hy'⟩ := notMem_union.mp hy
    linarith only [he x, he y, hs x hx y hy, ht' y hy' x hx']

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Prices.Motion
open scoped Classical

def swapMatrix (F W : Type) [Field F] : Matrix (W × W) (W × W) F :=
  fun x y => if x = (y.2, y.1) then 1 else 0

def SwapBound (F W : Type) [Field F] [Fintype W] (dist : W → W → ℝ) (B : ℕ) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ N : Matrix (W × W) (W × W) F,
    Low (swapMatrix F W - N) (C * (Fintype.card W : ℝ) ^ 2 * Real.exp (-t ^ 2 * B)) ∧
      ∀ x y, N x y ≠ 0 → dist x.1 y.1 ≤ 48 * t * B

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Prices.Motion
open scoped Classical Kronecker

variable {X Y F : Type} [Field F] {D : X → X → ℝ} {M N : Matrix X X F}
    {a b r s : ℝ}

theorem low_pull (h : Low M r) (f : Y → X) : Low (M.submatrix f f) r := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  exact ⟨I, inferInstance, hi, P.submatrix f id, Q.submatrix id f, rfl⟩

theorem low_kron {N : Matrix Y Y F} (h : Low M r) (h' : Low N s) : Low (M ⊗ₖ N) (r * s) := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  obtain ⟨J, _, hj, S, T, rfl⟩ := h'
  refine ⟨I × J, inferInstance, ?_, P ⊗ₖ S, Q ⊗ₖ T, Matrix.mul_kronecker_mul _ _ _ _⟩
  rw [Fintype.card_prod, Nat.cast_mul]
  exact mul_le_mul hi hj (by positivity) ((by positivity : 0 ≤ (Fintype.card I : ℝ)).trans hi)

def Bounded (D : X → X → ℝ) (M : Matrix X X F) (p : ℝ) : Prop :=
  ∀ x y, M x y ≠ 0 → D x y ≤ p

def Within (D : X → X → ℝ) (M : Matrix X X F) (r p : ℝ) : Prop :=
  ∃ N, Low (M - N) r ∧ Bounded D N p

theorem Bounded.mono (h : Bounded D M a) (hab : a ≤ b) : Bounded D M b :=
  fun x y hxy => (h x y hxy).trans hab

theorem Bounded.sub (h : Bounded D M a) (h' : Bounded D N a) : Bounded D (M - N) a := by
  intro x y he
  by_cases hx : M x y = 0
  · exact h' _ _ (by simpa [hx] using he)
  · exact h _ _ hx

theorem Within.exact (h : Bounded D M a) : Within D M 0 a :=
  ⟨M, by rw [sub_self]; exact Low.zero, h⟩

theorem Within.low (h : Low M r) (a : ℝ) : Within D M r a := ⟨0, by simpa, by simp [Bounded]⟩

theorem Within.mono (h : Within D M r a) (hr : r ≤ s) (ha : a ≤ b) : Within D M s b := by
  obtain ⟨P, hp, hp'⟩ := h
  exact ⟨P, hp.mono hr, hp'.mono ha⟩

theorem Within.pull (h : Within D M r a) (f : Y → X) :
    Within (fun x y => D (f x) (f y)) (M.submatrix f f) r a := by
  obtain ⟨P, hp, hp'⟩ := h
  exact ⟨P.submatrix f f, low_pull hp f, fun x y => hp' (f x) (f y)⟩

theorem Within.add (h : Within D M r a) (h' : Within D N s a) : Within D (M + N) (r + s) a := by
  obtain ⟨P, hp, hp'⟩ := h
  obtain ⟨Q, hq, hq'⟩ := h'
  refine ⟨P + Q, by rw [add_sub_add_comm]; exact hp.add hq, fun x y he => ?_⟩
  by_cases hx : P x y = 0
  · exact hq' _ _ (by simpa [hx] using he)
  · exact hp' _ _ hx

theorem Within.mul [Fintype X] (h : Within D M r a) (h' : Within D N s b)
    (ht : ∀ x y z, D x z ≤ D x y + D y z) : Within D (M * N) (r + s) (a + b) := by
  obtain ⟨P, hp, hp'⟩ := h
  obtain ⟨Q, hq, hq'⟩ := h'
  refine ⟨P * Q, ?_, fun x y hxy => ?_⟩
  · exact approx_mul hp hq
  · obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ z, P x z * Q z y) ≠ 0 from hxy)
    exact (ht _ _ _).trans (add_le_add (hp' _ _ (left_ne_zero_of_mul hz))
      (hq' _ _ (right_ne_zero_of_mul hz)))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Prices.Motion
open scoped Classical Kronecker

variable {W T F : Type} [Field F] {d : W → W → ℝ} {D : T → T → ℝ}

abbrev Pair (W T : Type) := (W × T) × (W × T)

def cost (d : W → W → ℝ) (D : T → T → ℝ) (x y : Pair W T) : ℝ :=
  D x.1.2 y.1.2 + d x.2.1 y.2.1 + D x.2.2 y.2.2

private def sw (x : Pair W T) : Pair W T := ((x.2.1, x.1.2), (x.1.1, x.2.2))

@[simp] private theorem sw_sw (x : Pair W T) : sw (sw x) = x := rfl

private def exch (F W T : Type) [Field F] : Matrix (Pair W T) (Pair W T) F :=
  fun x y => if x = sw y then 1 else 0

variable [Fintype W] [Fintype T] {C t : ℝ} {B : ℕ}

private theorem conjugate (M : Matrix (Pair W T) (Pair W T) F) :
    exch F W T * M.submatrix sw sw * exch F W T = M := by
  ext x y
  have h (z) : x = sw z ↔ z = sw x := by constructor <;> rintro rfl <;> simp
  simp [Matrix.mul_apply, exch, h, ite_mul, mul_ite]

private theorem exchange_cost (hD : ∀ x, D x x = 0) (h : SwapBound F W d B C) (ht : 0 < t) :
    Within (cost d D) (exch F W T)
      (C * (Fintype.card (W × T) : ℝ) ^ 2 * Real.exp (-t ^ 2 * B)) (48 * t * B) := by
  obtain ⟨N, hr, hn⟩ := h t ht
  let π (x : Pair W T) := ((x.2.1, x.1.1), (x.1.2, x.2.2))
  let I : Matrix (T × T) (T × T) F := 1
  refine ⟨(N ⊗ₖ I).submatrix π π, ?_, ?_⟩
  · have he : exch F W T - (N ⊗ₖ I).submatrix π π =
        ((swapMatrix F W - N) ⊗ₖ I).submatrix π π := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, sub_mul]
      congr 1
      simp only [I, π, exch, sw, swapMatrix, Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul,
        ← ite_and]
      congr 1
      exact propext (by tauto)
    rw [he]
    apply (low_pull (low_kron hr (Low.full I)) π).mono
    simp only [Fintype.card_prod, Nat.cast_mul]
    exact le_of_eq (by ring)
  · intro x y hxy
    change N (x.2.1, x.1.1) (y.2.1, y.1.1) * I (x.1.2, x.2.2) (y.1.2, y.2.2) ≠ 0 at hxy
    have he : x.1.2 = y.1.2 ∧ x.2.2 = y.2.2 := by
      simpa [I, Matrix.one_apply] using right_ne_zero_of_mul hxy
    simpa [cost, he.1, he.2, hD] using hn _ _ (left_ne_zero_of_mul hxy)

theorem free_register (hd : ∀ x, d x x = 0) (hd' : ∀ x y z, d x z ≤ d x y + d y z)
    (hD : ∀ x, D x x = 0) (hD' : ∀ x y z, D x z ≤ D x y + D y z)
    (h : SwapBound F W d B C) (ht : 0 < t) {P Q : Matrix (W × T) (W × T) F} {a b : ℝ}
    (hP : Bounded (fun x y => D x.2 y.2) P a) (hQ : Bounded (fun x y => D x.2 y.2) Q b) :
    Within (cost d D) (P ⊗ₖ Q) (2 * C * (Fintype.card (W × T) : ℝ) ^ 2 * Real.exp (-t ^ 2 * B)) (a + b + 96 * t * B) := by
  have tri (x y z : Pair W T) : cost d D x z ≤ cost d D x y + cost d D y z := by
    unfold cost
    linarith only [hD' x.1.2 y.1.2 z.1.2, hd' x.2.1 y.2.1 z.2.1, hD' x.2.2 y.2.2 z.2.2]
  let I : Matrix (W × T) (W × T) F := 1
  have hl : Within (cost d D) (P ⊗ₖ I) 0 a := by
    apply Within.exact
    intro x y hh
    change P x.1 y.1 * I x.2 y.2 ≠ 0 at hh
    have he : x.2 = y.2 := by simpa [I, Matrix.one_apply] using right_ne_zero_of_mul hh
    simpa [cost, he, hD, hd] using hP _ _ (left_ne_zero_of_mul hh)
  have hr : Within (cost d D) ((I ⊗ₖ Q).submatrix sw sw) 0 b := by
    apply Within.exact
    intro x y hh
    change I (x.2.1, x.1.2) (y.2.1, y.1.2) * Q (x.1.1, x.2.2) (y.1.1, y.2.2) ≠ 0 at hh
    have he : x.2.1 = y.2.1 ∧ x.1.2 = y.1.2 := by
      simpa [I, Matrix.one_apply] using left_ne_zero_of_mul hh
    simpa [cost, he.1, he.2, hD, hd] using hQ _ _ (right_ne_zero_of_mul hh)
  have he := exchange_cost hD h ht
  have hh := hl.mul ((he.mul hr tri).mul he tri) tri
  rw [conjugate, ← Matrix.mul_kronecker_mul, show I = 1 from rfl, mul_one, one_mul] at hh
  exact hh.mono (by linarith) (by linarith)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Prices.Motion
open scoped Classical Kronecker

variable {X F : Type} [Field F] [Fintype X] {D : X → X → ℝ}
  {E : X × X → X × X → ℝ} {M : Matrix X X F} {b : ℕ → ℝ} {q : ℕ} {R H u L : ℝ}

theorem interpolate (hu : 0 ≤ u) (hu' : u ≤ 1) (hR : (Fintype.card X : ℝ) ≤ R) (hb : Monotone b)
    (h : ∀ j : ℕ, 0 < j → Within D M (R * u ^ j) (b j))
    (hh : ∀ j < q, ∀ P Q : Matrix X X F, Bounded D P (b (j + 1)) → Bounded D Q (b (q - j)) →
      Within E (P ⊗ₖ Q) (H * u ^ q) L) :
    Within E (M ⊗ₖ M) (((q : ℝ) * (2 * R ^ 2 + H) + R ^ 2) * u ^ q) L := by
  have hM := (Low.full M).mono hR
  have hR' : 0 ≤ R := (by positivity : 0 ≤ (Fintype.card X : ℝ)).trans hR
  have he (j : ℕ) : ∃ N, (j = 0 → N = 0) ∧ Low (M - N) (R * u ^ j) ∧ Bounded D N (b j) := by
    by_cases hj : j = 0
    · exact ⟨0, fun _ => rfl, by simpa [hj] using hM, by simp [Bounded]⟩
    · obtain ⟨N, hN, hN'⟩ := h j (by omega)
      exact ⟨N, by omega, hN, hN'⟩
  choose A hz hr hp using he
  have step (j : ℕ) (hj : j < q) :
      Within E ((A (j + 1) - A j) ⊗ₖ M) ((2 * R ^ 2 + H) * u ^ q) L := by
    let P := A (j + 1) - A j
    have hs : Low P (2 * R * u ^ j) := by
      rw [show P = (M - A j) - (M - A (j + 1)) by unfold P; abel]
      refine ((hr j).sub (hr (j + 1))).mono ?_
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ R * u ^ j by positivity)]
    have hf := hh j hj P (A (q - j)) ((hp (j + 1)).sub ((hp j).mono (hb (Nat.le_succ _)))) (hp _)
    have hl := low_kron hs (hr (q - j))
    have heq : u ^ j * u ^ (q - j) = u ^ q := by rw [← pow_add, Nat.add_sub_of_le hj.le]
    change Within E (P ⊗ₖ M) _ _
    rw [show P ⊗ₖ M = (P ⊗ₖ (M - A (q - j))) + (P ⊗ₖ A (q - j)) by
      rw [← Matrix.kronecker_add, sub_add_cancel]]
    refine ((Within.low hl L).add hf).mono ?_ le_rfl
    apply le_of_eq
    rw [← heq]
    ring
  have go (i : ℕ) (hi : i ≤ q) : Within E (A i ⊗ₖ M) (i * ((2 * R ^ 2 + H) * u ^ q)) L := by
    induction i with
    | zero =>
      rw [hz _ rfl, Matrix.zero_kronecker, Nat.cast_zero, zero_mul]
      exact Within.low Low.zero L
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have hh := (ih (by omega)).add (step i (by omega))
      rwa [← Matrix.add_kronecker, add_sub_cancel] at hh
  have ht := (go q le_rfl).add (Within.low (low_kron (hr q) hM) L)
  rw [← Matrix.add_kronecker, add_sub_cancel] at ht
  exact ht.mono (le_of_eq (by ring)) le_rfl

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding

def radius (k : ℕ) := 500 * Real.sqrt ((2 : ℝ) ^ k) - 400

theorem radius_pos (k : ℕ) : 0 < radius k := by
  have hh : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ k) :=
    Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
  unfold radius
  linarith

private theorem sqrt_tangent {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt a * Real.sqrt 2 ≤ a + 1 / 2 := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    sq_nonneg (Real.sqrt a - Real.sqrt 2 / 2)]

theorem grid_choice (k : ℕ) : ∃ q : ℕ, 0 < q ∧ ∀ j < q,
    radius k * (Real.sqrt (((j : ℝ) + 1) / q) + Real.sqrt (((q : ℝ) - j) / q)) + 96 ≤ radius (k + 1) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (radius k)
  have hq' := (radius_pos k).trans hq
  have hs : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt] <;> norm_num
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨q, Nat.cast_pos.mp hq', fun j hj => ?_⟩
  have hj' : (j : ℝ) ≤ q := Nat.cast_le.mpr hj.le
  let a := ((j : ℝ) + 1) / q
  let b := ((q : ℝ) - j) / q
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a + b = 1 + 1 / q := by unfold a b; field_simp; ring
  have hm : Real.sqrt a + Real.sqrt b ≤ Real.sqrt 2 + 1 / q := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt 2 by positivity)
    have h := le_mul_of_one_le_right (show (0 : ℝ) ≤ 1 / q by positivity) (show 1 ≤ Real.sqrt 2 by linarith)
    linarith [sqrt_tangent ha, sqrt_tangent hb]
  calc
    _ ≤ radius k * (Real.sqrt 2 + 1 / q) + 96 := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hm (radius_pos k).le) _
    _ ≤ radius k * Real.sqrt 2 + 97 := by
      have h := (div_le_one hq').mpr hq.le
      rw [mul_add, mul_one_div]
      linarith
    _ ≤ _ := by
      unfold radius
      rw [pow_succ, Real.sqrt_mul (by positivity)]
      linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Prices.Motion
open scoped Classical Kronecker

theorem double (k : ℕ) {C K : ℝ} (hC : 0 ≤ C) (hK : 1 ≤ K) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (F W T : Type) [Field F] [Fintype W] [Fintype T]
      (d : W → W → ℝ) (D : T → T → ℝ) (B : ℕ),
      (∀ x, d x x = 0) → (∀ x y z, d x z ≤ d x y + d y z) →
      (∀ x, D x x = 0) → (∀ x y z, D x z ≤ D x y + D y z) →
      SwapBound F W d B C → ∀ M : Matrix (W × T) (W × T) F,
      (∀ t : ℝ, 0 < t → Within (fun x y => D x.2 y.2) M
        (K * (Fintype.card (W × T) : ℝ) * Real.exp (-t ^ 2 * B)) (radius k * t * B)) →
      ∀ t : ℝ, 0 < t → Within (cost d D) (M ⊗ₖ M)
        (H * (Fintype.card (W × T) : ℝ) ^ 2 * Real.exp (-t ^ 2 * B)) (radius (k + 1) * t * B) := by
  obtain ⟨q, hq, hr⟩ := grid_choice k
  have hq' : 0 < (q : ℝ) := by positivity
  refine ⟨q * (2 * K ^ 2 + 2 * C) + K ^ 2, ?_, ?_⟩
  · exact (one_le_pow₀ hK).trans (le_add_of_nonneg_left (by positivity))
  intro F W T _ _ _ d D B hd hd' hD hD' hs M hm t ht
  let u := Real.exp (-t ^ 2 * B / q)
  let s (j : ℕ) := t * Real.sqrt ((j : ℝ) / q)
  let b (j : ℕ) := radius k * s j * B
  let N : ℝ := Fintype.card (W × T)
  have hb : Monotone b := by
    intro i j hij
    have hk := radius_pos k
    unfold b s
    gcongr
  have he (j : ℕ) : u ^ j = Real.exp (-(s j) ^ 2 * B) := by
    simp only [u, s, ← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (show 0 ≤ (j : ℝ) / q by positivity)]
    congr 1
    ring
  have heq : u ^ q = Real.exp (-t ^ 2 * B) := by simp [he, s, hq'.ne']
  have hp (j : ℕ) (hj : 0 < j) : Within (fun x y => D x.2 y.2) M (K * N * u ^ j) (b j) := by
    rw [he]
    exact hm (s j) (by unfold s; positivity)
  have hpq (j : ℕ) (hj : j < q) (P Q : Matrix (W × T) (W × T) F)
      (hP : Bounded (fun x y => D x.2 y.2) P (b (j + 1)))
      (hQ : Bounded (fun x y => D x.2 y.2) Q (b (q - j))) :
      Within (cost d D) (P ⊗ₖ Q) (2 * C * N ^ 2 * u ^ q) (radius (k + 1) * t * B) := by
    rw [heq]
    refine (free_register hd hd' hD hD' hs ht hP hQ).mono le_rfl ?_
    simp only [b, s, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le]
    linarith only [mul_le_mul_of_nonneg_right (hr j hj) (show 0 ≤ t * B by positivity)]
  have hu : u ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)) hq'.le)
  have hi := interpolate (Real.exp_pos _).le hu
    (le_mul_of_one_le_left (show 0 ≤ N by unfold N; positivity) hK) hb hp hpq
  rw [heq] at hi
  exact hi.mono (le_of_eq (by unfold N; ring)) le_rfl

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Prices.Motion
open scoped Classical Kronecker

variable {W F : Type} [Field F] [Fintype W]

private def inactive (d : W → W → ℝ) {n : ℕ} (x y : Fin n → W) :=
  ∑ i, if i.val = 0 then 0 else d (x i) (y i)

private def Works (k n : ℕ) (K C : ℝ) : Prop :=
  ∀ (F W : Type) [Field F] [Fintype W] (d : W → W → ℝ) (B : ℕ),
    (∀ x, d x x = 0) → (∀ x y z, d x z ≤ d x y + d y z) → SwapBound F W d B C →
    ∀ (M : Matrix W W F) (t : ℝ), 0 < t →
      Within (inactive d) (matPower (fun _ : Fin n => M))
        (K * (Fintype.card W : ℝ) ^ n * Real.exp (-t ^ 2 * B)) (radius k * t * B)

private theorem works_double {k n : ℕ} {K C : ℝ} (hn : 0 < n) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (h : Works k n K C) : ∃ H : ℝ, 1 ≤ H ∧ Works (k + 1) (n + n) H C := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨H, hH, hh⟩ := double k hC hK
    refine ⟨H, hH, ?_⟩
    intro F W _ _ d B hd hd' hs M t ht
    let T := Fin n → W
    let D (x y : T) := ∑ i, d (x i) (y i)
    have hD x : D x x = 0 := by simp [D, hd]
    have hD' x y z : D x z ≤ D x y + D y z := by
      unfold D
      rw [← sum_add_distrib]
      exact sum_le_sum (fun i _ => hd' _ _ _)
    let join (x : W × T) : Fin (n + 1) → W := Fin.cons x.1 x.2
    let split (x : Fin (n + 1) → W) : W × T := (x 0, Fin.tail x)
    let A := (matPower (fun _ : Fin (n + 1) => M)).submatrix join join
    have card : (Fintype.card (W × T) : ℝ) = (Fintype.card W : ℝ) ^ (n + 1) := by
      simp [T, pow_succ']
    have hj : (fun x y => inactive d (join x) (join y)) = (fun x y => D x.2 y.2) := by
      funext x y
      simp [inactive, Fin.sum_univ_succ, join, D]
    have hA (u : ℝ) (hu : 0 < u) := (h F W d B hd hd' hs M u hu).pull join
    rw [hj, ← card] at hA
    have he := hh F W T d D B hd hd' hD hD' hs A hA t ht
    let left (x : Fin ((n + 1) + (n + 1)) → W) := x ∘ Fin.castAdd (n + 1)
    let right (x : Fin ((n + 1) + (n + 1)) → W) := x ∘ Fin.natAdd (n + 1)
    let pair x := (split (left x), split (right x))
    have hw := he.pull pair
    have hM : (A ⊗ₖ A).submatrix pair pair = matPower (fun _ : Fin ((n + 1) + (n + 1)) => M) := by
      ext x y
      simp only [A, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pair, join, split, Fin.cons_self_tail,
        matPower]
      exact (Fin.prod_univ_add (fun i => M (x i) (y i))).symm
    have hdist : (fun x y => cost d D (pair x) (pair y)) = inactive d := by
      funext x y
      unfold inactive
      rw [Fin.sum_univ_add]
      simp [Fin.sum_univ_succ, cost, D, pair, split, left, right, Fin.tail, add_assoc]
    rw [hM, hdist, card, pow_two, ← pow_add] at hw
    exact hw

private theorem works (k : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ Works k (2 ^ k) K C := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro F W _ _ d B hd hd' hs M t ht
    have hp : Bounded (inactive d) (matPower (fun _ : Fin 1 => M)) 0 := by simp [Bounded, inactive]
    have hk := radius_pos 0
    exact (Within.exact hp).mono (by positivity) (by positivity)
  | succ k ih =>
    obtain ⟨K, hK, hw⟩ := ih
    rw [pow_succ, mul_two]
    exact works_double (by positivity) hK hC hw

theorem fold (k : ℕ) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F W : Type) [Field F] [Fintype W] (dist : W → W → ℝ) (B : ℕ),
      (∀ x, dist x x = 0) → (∀ x y z, dist x z ≤ dist x y + dist y z) → SwapBound F W dist B C →
      ∀ M : Matrix W W F, ∃ N, Low (matPower (fun _ : Fin (2 ^ k) => M) - N)
        (H * (Fintype.card W : ℝ) ^ (2 ^ k : ℕ) * Real.exp (-t ^ 2 * B)) ∧
      ∀ x y, N x y ≠ 0 → ∑ i ∈ univ.erase 0, dist (x i) (y i) ≤ 500 * t * Real.sqrt ((2 : ℝ) ^ k) * B := by
  obtain ⟨H, hH, h⟩ := works k hC
  refine ⟨H, by linarith, ?_⟩
  intro F W _ _ d B hd hd' hs M
  obtain ⟨N, he, hb⟩ := h F W d B hd hd' hs M t ht
  refine ⟨N, he, fun x y hh => ?_⟩
  have eqn : inactive d x y = ∑ i ∈ univ.erase 0, d (x i) (y i) := by
    unfold inactive
    rw [← sum_erase_add _ _ (mem_univ 0)]
    simp only [Fin.val_zero, ↓reduceIte, add_zero]
    exact sum_congr rfl (fun i hi => ite_eq_right (fun h => (mem_erase.mp hi).1 (Fin.ext h)))
  rw [← eqn]
  refine (hb x y hh).trans ?_
  unfold radius
  linarith only [show 0 ≤ t * B by positivity]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Filter Prices.Motion Interior

def Folds (K : ℝ) : Prop :=
  ∀ (F : Type) [Field F] (k : ℕ) (η : ℝ), 0 < η → η ^ 2 < (2 : ℝ) ^ k / 2 →
    ∀ᶠ N : ℕ in atTop, ∀ B : Matrix (Fin N) (Fin N) F, ∃ A,
      Low (matPower (fun _ : Fin (2 ^ k) => B) - A) ((N : ℝ) ^ ((2 : ℝ) ^ k - η ^ 2)) ∧
      Rows A ((N : ℝ) ^ (3 + K * η * Real.sqrt ((2 : ℝ) ^ k)))

variable {K : ℝ} {F : Type} [Field F]

theorem Folds.grid (h : Folds K) (hK : 1 ≤ K) (k : ℕ) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 1 ≤ r * (2 : ℝ) ^ k) :
    ∀ᶠ d : ℕ in atTop, ∀ M : Matrix (Fin d) (Fin d) F, ∃ A,
      Low (matPower (fun _ : Fin (2 ^ k) => M) - A) (((d : ℝ) ^ (2 ^ k : ℕ)) ^ (1 - r)) ∧
      Rows A (((d : ℝ) ^ (2 ^ k : ℕ)) ^ ((K + 4) * Real.sqrt r)) := by
  let m := (2 : ℝ) ^ k
  have hm : 0 < m := by unfold m; positivity
  have hs : r ≤ Real.sqrt r := (Real.le_sqrt hr.le hr.le).mpr (by nlinarith)
  by_cases hlarge : 1 / 2 ≤ r
  · filter_upwards [eventually_ge_atTop 1] with d hd M
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    let P := matPower (fun _ : Fin (2 ^ k) => M)
    refine ⟨P, by unfold P; rw [sub_self]; exact Low.zero.mono (by positivity), (Rows.bound P).mono ?_⟩
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact Real.self_le_rpow_of_one_le (one_le_pow₀ hd') (by nlinarith)
  let η := Real.sqrt (r * m)
  have ht : η ^ 2 = r * m := Real.sq_sqrt (by positivity)
  have he : η * Real.sqrt m = Real.sqrt r * m := by
    rw [show η = Real.sqrt r * Real.sqrt m from Real.sqrt_mul hr.le _, mul_assoc,
      Real.mul_self_sqrt hm.le]
  have hsmall : η ^ 2 < m / 2 := by rw [ht]; nlinarith
  filter_upwards [eventually_ge_atTop 1, h F k η (by unfold η; positivity) hsmall] with d hd hh M
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨A, hA, hB⟩ := hh M
  have hc (z : ℝ) : ((d : ℝ) ^ (2 ^ k : ℕ)) ^ z = (d : ℝ) ^ (m * z) := by
    rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨A, ?_, hB.mono ?_⟩
  · rw [hc, show m * (1 - r) = m - η ^ 2 by rw [ht]; ring]
    exact hA
  · rw [hc]
    apply Real.rpow_le_rpow_of_exponent_le hd'
    change 3 + K * η * Real.sqrt m ≤ m * ((K + 4) * Real.sqrt r)
    rw [mul_assoc, he]
    have hb : 1 ≤ Real.sqrt r * m := hk.trans (mul_le_mul_of_nonneg_right hs hm.le)
    linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
open Finset Prices.Motion
open scoped Classical

structure Order (X : Type) where
  rel : X → X → Prop
  grade : X → ℕ
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  inc : ∀ {x y}, rel x y → x ≠ y → grade x < grade y

namespace Order
variable {X F : Type} [Field F] (o : Order X)

def Unitriangular (A : Matrix X X F) : Prop :=
  (∀ x, A x x = 1) ∧ ∀ x y, A x y ≠ 0 → o.rel x y

def block : Order (Block X) where
  rel x y := ∀ i, o.rel (x i) (y i)
  grade := blockGrade o.grade
  refl _ _ := o.refl _
  trans h k i := o.trans (h i) (k i)
  inc {x y} h h' := by
    apply sum_lt_sum
    · intro i _
      by_cases he : x i = y i
      · rw [he]
      · exact (o.inc (h i) he).le
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h'
      exact ⟨i, mem_univ _, o.inc (h i) hi⟩

theorem block_unit {A : Matrix X X F} (h : o.Unitriangular A) :
    o.block.Unitriangular (matPower (fun _ : Fin 100 => A)) := by
  refine ⟨fun x => prod_eq_one (fun _ _ => h.1 _), fun x y hxy i => ?_⟩
  exact h.2 _ _ (prod_ne_zero_iff.mp hxy i (mem_univ _))

def parity (x : X) := o.grade x % 2

def middle : Order X where
  rel x y := o.rel x y ∧ o.parity x = o.parity y
  grade x := o.grade x / 2
  refl x := ⟨o.refl x, rfl⟩
  trans h k := ⟨o.trans h.1 k.1, h.2.trans k.2⟩
  inc h he := by have := o.inc h.1 he; unfold parity at h; omega

def outer (a : ℕ) : Order X where
  rel x y := o.rel x y ∧ (x = y ∨ o.parity x = a ∧ o.parity y ≠ a)
  grade x := if o.parity x = a then 0 else 1
  refl x := ⟨o.refl x, Or.inl rfl⟩
  trans h k := ⟨o.trans h.1 k.1, by grind⟩
  inc h he := by obtain ⟨h₁, h₂⟩ := h.2.resolve_left he; simp [h₁, h₂]

private def Piece (a b : ℕ) (P : Matrix X X F) : Prop :=
  ∀ x y, P x y ≠ 0 → o.rel x y ∧ o.grade x < o.grade y ∧ o.parity x = a ∧ o.parity y = b

variable {o} {a b c e : ℕ} {P Q : Matrix X X F}

private theorem Piece.zero : o.Piece a b (0 : Matrix X X F) := by simp [Piece]

private theorem Piece.sub (h : o.Piece a b P) (k : o.Piece a b Q) : o.Piece a b (P - Q) := by
  intro x y hn
  by_cases he : P x y = 0
  · exact k x y (by simpa [he] using hn)
  · exact h x y he

private theorem Piece.diag (h : o.Piece a b P) (x : X) : P x x = 0 := by
  by_contra he; exact (h x x he).2.1.false

private theorem Piece.out (h : o.Piece a b P) (hab : b ≠ a) :
    (o.outer a).Unitriangular (1 + P) := by
  refine ⟨fun x => by simp [h.diag], ?_⟩
  intro x y hh
  by_cases he : x = y
  · subst y; exact (o.outer a).refl _
  obtain ⟨hr, _, ha, hb⟩ := h x y (by simpa [he] using hh)
  exact ⟨hr, Or.inr ⟨ha, hb.trans_ne hab⟩⟩

variable [Fintype X]

private theorem Piece.mul (h : o.Piece a b P) (k : o.Piece b c Q) : o.Piece a c (P * Q) := by
  intro x y hn
  obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨h₁, h₂, h₃, _⟩ := h x z (left_ne_zero_of_mul hz)
  obtain ⟨k₁, k₂, _, k₃⟩ := k z y (right_ne_zero_of_mul hz)
  exact ⟨o.trans h₁ k₁, h₂.trans k₂, h₃, k₃⟩

private theorem Piece.mul_mismatch (h : o.Piece a b P) (k : o.Piece c e Q) (hne : b ≠ c) :
    P * Q = 0 := by
  ext x y
  by_contra hn
  obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact hne ((h x z (left_ne_zero_of_mul hz)).2.2.2.symm.trans (k z y (right_ne_zero_of_mul hz)).2.2.1)

private theorem Piece.nil (h : o.Piece a a P) : ∃ n : ℕ, P ^ n = 0 := by
  have hh (n : ℕ) (x y : X) (hn : (P ^ n) x y ≠ 0) : o.grade x + n ≤ o.grade y := by
    induction n generalizing y with
    | zero =>
      have : x = y := by simpa [Matrix.one_apply] using hn
      simp [this]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply] at hn
      obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero hn
      exact Nat.succ_le_of_lt ((ih z (left_ne_zero_of_mul hz)).trans_lt (h z y (right_ne_zero_of_mul hz)).2.1)
  refine ⟨univ.sup o.grade + 1, ?_⟩
  ext x y
  by_contra he
  have := hh _ x y he
  have := Finset.le_sup (f := o.grade) (mem_univ y)
  omega

private theorem Piece.solve_right (h : o.Piece a a P) (k : o.Piece b a Q) :
    ∃ T, o.Piece b a T ∧ T + T * P = Q := by
  obtain ⟨n, hn⟩ := h.nil
  have he : Q * P ^ n = 0 := by rw [hn, mul_zero]
  clear hn
  induction n generalizing Q with
  | zero =>
    rw [pow_zero, mul_one] at he
    exact ⟨0, Piece.zero, by simp [he]⟩
  | succ n ih =>
    rw [pow_succ', ← mul_assoc] at he
    obtain ⟨T, hT, ht⟩ := ih (k.mul h) he
    exact ⟨Q - T, k.sub hT, by rw [sub_mul, ← ht]; abel⟩

private theorem Piece.solve_left (h : o.Piece a a P) (k : o.Piece a b Q) :
    ∃ T, o.Piece a b T ∧ T + P * T = Q := by
  obtain ⟨n, hn⟩ := h.nil
  have he : P ^ n * Q = 0 := by rw [hn, zero_mul]
  clear hn
  induction n generalizing Q with
  | zero =>
    rw [pow_zero, one_mul] at he
    exact ⟨0, Piece.zero, by simp [he]⟩
  | succ n ih =>
    rw [pow_succ, mul_assoc] at he
    obtain ⟨T, hT, ht⟩ := ih (h.mul k) he
    exact ⟨Q - T, k.sub hT, by rw [mul_sub, ← ht]; abel⟩

theorem factor {A : Matrix X X F} (h : o.Unitriangular A) :
    ∃ L M R : Matrix X X F, (o.outer 1).Unitriangular L ∧ o.middle.Unitriangular M ∧
      (o.outer 0).Unitriangular R ∧ A = L * M * R := by
  let B (a b : ℕ) : Matrix X X F := fun x y =>
    if x ≠ y ∧ o.parity x = a ∧ o.parity y = b then A x y else 0
  have hp a b : o.Piece a b (B a b) := by
    intro x y hn
    unfold B at hn
    split at hn
    · rename_i he
      have hr := h.2 x y hn
      exact ⟨hr, o.inc hr he.1, he.2⟩
    · contradiction
  have he : A = 1 + B 0 0 + B 1 1 + B 1 0 + B 0 1 := by
    have par (x : X) : o.parity x = 0 ∨ o.parity x = 1 := by unfold parity; omega
    ext x y
    simp only [Matrix.add_apply, Matrix.one_apply]
    by_cases hh : x = y
    · subst y; simp [B, h.1]
    rcases par x with hx|hx <;> rcases par y with hy|hy <;> simp [B, hx, hy, hh]
  obtain ⟨L, hL, hL'⟩ := (hp 0 0).solve_right (hp 1 0)
  obtain ⟨R, hR, hR'⟩ := (hp 0 0).solve_left (hp 0 1)
  let Z := B 1 1 - L * B 0 1
  have hZ : o.Piece 1 1 Z := (hp 1 1).sub (hL.mul (hp 0 1))
  refine ⟨1 + L, 1 + B 0 0 + Z, 1 + R, hL.out (by decide), ?_, hR.out (by decide), ?_⟩
  · refine ⟨fun x => by simp [(hp 0 0).diag, hZ.diag], ?_⟩
    intro x y hn
    by_cases hh : x = y
    · subst y; exact o.middle.refl _
    by_cases hz : Z x y = 0
    · obtain ⟨hr, _, ha, hb⟩ := hp 0 0 x y (by simpa [hh, hz] using hn)
      exact ⟨hr, ha.trans hb.symm⟩
    · obtain ⟨hr, _, ha, hb⟩ := hZ x y hz
      exact ⟨hr, ha.trans hb.symm⟩
  · have h₁ := hL.mul_mismatch hZ (by decide)
    have h₂ := hZ.mul_mismatch hR (by decide)
    calc
      A = 1 + B 0 0 + Z + (L + L * B 0 0) + (R + B 0 0 * R) + L * (R + B 0 0 * R) := by
        rw [hL', hR', he]; unfold Z; abel
      _ = (1 + L) * (1 + B 0 0 + Z) * (1 + R) := by
        simp only [add_mul, mul_add, mul_one, one_mul, h₁, h₂, add_zero, mul_assoc]
        abel

end Order
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Folding
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral

variable {K S : Type} [Field K] [Fintype S] (O : Subring K)

def forget : ITensor O S →+* Tensor K S where
  toFun := Quotient.map id fun _ _ h => ⟨h.1.forget, h.2.forget⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' A B := Quotient.inductionOn₂ A B fun _ _ => rfl
  map_mul' A B := Quotient.inductionOn₂ A B fun _ _ => rfl

theorem forget_mono : Monotone (forget (S := S) O) :=
  fun x y => Quotient.inductionOn₂ x y fun _ _ h => h.forget

variable [Nonempty S] (X Y : S → Type) [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)]

theorem table_mul (A : (∀ s, X s) → K) (B : (∀ s, Y s) → K) :
    table O (fun s => X s × Y s) (fun x => A (fun s => (x s).1) * B (fun s => (x s).2)) =
      table O X A * table O Y B := by
  apply ofRaw_eq
  refine equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [Raw.coeff_mul, Raw.coeff_ofTable, Raw.coeff_ofTable, Raw.coeff_ofTable]
  rfl

theorem scalar_table (c : K) (A : (∀ s, X s) → K) :
    table O X (c • A) = scalar O S c * table O X A := by
  apply ofRaw_eq
  refine equiv_coeff (fun s => (Equiv.punitProd (X s)).symm) fun x => ?_
  erw [Raw.coeff_mul, Raw.coeff_ofTable, Raw.coeff_ofTable, Raw.coeff_ofTable]
  rfl

theorem scalar_le_one (c : K) (hc : c ∈ O) : scalar O S c ≤ 1 := by
  classical
  refine ⟨fun s _ _ => Raw.weight c s, ?_, fun x => ?_⟩
  · intro s _ _
    dsimp only [Raw.weight]
    split_ifs <;> simp [hc]
  · erw [Raw.coeff_ofTable]
    change c = ∑ _ : Unit, ∏ s : S, ∑ _ : Unit, Raw.weight c s * 1
    simp [Raw.weight]

variable {O}

theorem table_nonneg (f : ITensor O S →+* ℝ) (hf : Monotone f)
    (A : (∀ s, X s) → K) : 0 ≤ f (table O X A) := by
  rw [← map_zero f]
  exact hf (zero_le _)

theorem table_sum {I : Type*} (f : ITensor O S →+* ℝ) (hf : Monotone f)
    (s : Finset I) (A : I → (∀ s, X s) → K) :
    f (table O X (∑ i ∈ s, A i)) ≤ ∑ i ∈ s, f (table O X (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [table_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (hf (table_add _ _ _ _)).trans ?_
    rw [map_add]
    exact add_le_add le_rfl ih

theorem table_span {I : Type*} (f : ITensor O S →+* ℝ) (hf : Monotone f)
    (s : Finset I) (A : I → (∀ s, X s) → K) (r : I → K) (hr : ∀ i ∈ s, f (scalar O S (r i)) ≤ 1) :
    f (table O X (∑ i ∈ s, r i • A i)) ≤ ∑ i ∈ s, f (table O X (A i)) := by
  refine (table_sum X f hf _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [scalar_table, map_mul]
  exact mul_le_of_le_one_left (table_nonneg X f hf _) (hr i hi)

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral

variable {K S : Type} [Field K] [Fintype S] [Nonempty S] {O : Subring K}

def Family (A : K → ITensor O S) (d : ℕ) : Prop :=
  ∃ (X : S → Type) (_ : ∀ s, Fintype (X s)) (P : (∀ s, X s) → Polynomial K),
    (∀ b, (P b).natDegree ≤ d) ∧ ∀ x, A x = table O X (fun b => (P b).eval x)

variable {A B : K → ITensor O S} {d e : ℕ}

theorem Family.mul (ha : Family A d) (hb : Family B e) :
    Family (fun x => A x * B x) (d + e) := by
  obtain ⟨X, _, P, hp, he⟩ := ha
  obtain ⟨Y, _, Q, hq, hf⟩ := hb
  refine ⟨fun s => X s × Y s, inferInstance, fun b => P (fun s => (b s).1) * Q (fun s => (b s).2),
    fun b => Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp _) (hq _)), fun x => ?_⟩
  simp only [Polynomial.eval_mul, he, hf, ← table_mul]

theorem Family.pow (h : Family A d) (n : ℕ) :
    Family (fun x => A x ^ n) (n * d) := by
  induction n with
  | zero =>
    refine ⟨fun _ => Unit, inferInstance, fun _ => 1, by simp, fun x => ?_⟩
    simp only [pow_zero, Polynomial.eval_one]
    exact scalar_one.symm
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

theorem table_sum_le {I : Type*} (X : S → Type) [∀ s, Fintype (X s)]
    (t : Finset I) (A : I → (∀ s, X s) → K) :
    table O X (∑ i ∈ t, A i) ≤ ∑ i ∈ t, table O X (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [table_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (table_add O X _ _).trans ?_
    rw [add_comm (table O X (A i)), add_comm (table O X (A i))]
    exact add_le_add_right _ _ _ ih

theorem Family.weighted {I : Type*} [Fintype I] [DecidableEq I]
    (h : Family A d) (hn : d < Fintype.card I) (v : I → K) (hv : Function.Injective v)
    (x : K) : A x ≤ ∑ i, scalar O S ((Lagrange.basis Finset.univ v i).eval x) * A (v i) := by
  obtain ⟨X, _, P, hp, he⟩ := h
  let L (i : I) := (Lagrange.basis Finset.univ v i).eval x
  have E : (fun b => (P b).eval x) = ∑ i, L i • (fun b => (P b).eval (v i)) := by
    funext b
    have hd : (P b).degree < (Finset.univ : Finset I).card := by
      rw [Finset.card_univ]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ((hp b).trans_lt hn))
    have hz := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hv.injOn hd)
    simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L, mul_comm] using hz
  rw [he, E]
  simp only [he]
  simpa only [scalar_table] using
    table_sum_le (O := O) X Finset.univ (fun i => L i • (fun b => (P b).eval (v i)))

theorem Family.interpolate (h : Family A d) (f : ITensor O S →+* ℝ) (hf : Monotone f)
    {V : Subring K} (hV : ∀ c ∈ V, f (scalar O S c) ≤ 1)
    {n : ℕ} (hn : d < n) (v : Fin n → K) (hv : Function.Injective v)
    (hi : ∀ i, v i ∈ V) (hu : ∀ i j, (v i - v j)⁻¹ ∈ V) (x : K) (hx : x ∈ V) :
    f (A x) ≤ ∑ i, f (A (v i)) := by
  let L (i : Fin n) := (Lagrange.basis Finset.univ v i).eval x
  have hL (i : Fin n) : L i ∈ V := by
    simp only [L, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact V.prod_mem fun j _ => V.mul_mem (hu i j) (V.sub_mem hx (hi j))
  have e := hf (h.weighted (by simpa using hn) v hv x)
  rw [map_sum] at e
  refine e.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [f.map_mul]
  have hp : 0 ≤ f (A (v i)) := by simpa using hf (zero_le (A (v i)))
  exact mul_le_of_le_one_left hp (hV _ (hL i))

theorem Family.bound_scalar (h : Family A d) (f : ITensor O S →+* ℝ) (hf : Monotone f)
    {V : Subring K} (hV : ∀ c ∈ V, f (scalar O S c) ≤ 1)
    {J : Type*} [Infinite J] (v : J → K) (hv : Function.Injective v)
    (hi : ∀ i, v i ∈ V) (hu : ∀ i j, (v i - v j)⁻¹ ∈ V)
    {r : ℝ} (hr : ∀ j, f (A (v j)) ≤ r) (x : K) (hx : x ∈ V) : f (A x) ≤ r := by
  have hz (B : ITensor O S) : 0 ≤ f B := by simpa using hf (zero_le B)
  have hr0 := (hz _).trans (hr (Classical.arbitrary J))
  refine TensorSpectrum.le_of_pow_le_polynomial_mul_pow r (f (A x)) (d + 1) 1 hr0 (hz _)
    (by positivity) zero_le_one fun n _ => ?_
  let w : Fin (n * d + 1) ↪ J := Fin.valEmbedding.trans (Infinite.natEmbedding J)
  have he := (h.pow n).interpolate f hf hV (Nat.lt_succ_self (n * d)) (v ∘ w)
    (hv.comp w.injective) (fun i => hi (w i)) (fun i j => hu (w i) (w j)) x hx
  rw [Real.rpow_one]
  calc
    _ ≤ ∑ i, f (A (v (w i))) ^ n := by simpa only [map_pow, Function.comp_apply] using he
    _ ≤ ∑ _i : Fin (n * d + 1), r ^ n :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hz _) (hr _) _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 n)
      push_cast
      linarith

theorem Family.bound (h : Family A d) (f : ITensor O S →+* ℝ) (hf : Monotone f)
    {J : Type*} [Infinite J] (v : J → K) (hv : Function.Injective v)
    (hi : ∀ i, v i ∈ O) (hu : ∀ i j, (v i - v j)⁻¹ ∈ O)
    {r : ℝ} (hr : ∀ j, f (A (v j)) ≤ r) (x : K) (hx : x ∈ O) : f (A x) ≤ r :=
  h.bound_scalar f hf (fun c hc => by simpa using hf (scalar_le_one O c hc)) v hv hi hu hr x hx

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral

variable (E K : Type) [Field E] [Field K] [Algebra E K]

def constants : Subring K := (algebraMap E K).range

variable {E K} {S : Type} [Fintype S] [Nonempty S] (l : K →ₗ[E] E)

def sampleRaw (A : Raw K S) : Raw E S := Raw.ofTable A.leg (fun x => l (A.coeff x))

theorem sample_coeff (A : Raw K S) (x : ∀ s, A.leg s) :
    (sampleRaw l A).coeff x = l (A.coeff x) := Raw.coeff_ofTable _ _ _

theorem Restricts.sample {A B : Raw K S} (h : Restricts (constants E K) A B) :
    (sampleRaw l A).Restricts (sampleRaw l B) := by
  classical
  obtain ⟨L, hl, h⟩ := h
  choose M he using hl
  refine (Raw.restricts_iff _ _).mpr ⟨M, fun x => ?_⟩
  change (∀ s, B.leg s) at x
  erw [sample_coeff, h, A.expand, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∀ s, A.leg s) at y
  erw [sample_coeff]
  rw [show (∏ s, L s (x s) (y s)) = algebraMap E K (∏ s, M s (x s) (y s)) by
    rw [map_prod]
    exact Finset.prod_congr rfl fun s _ => (he s _ _).symm]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

omit [Nonempty S] in
private theorem side {X Y : S → Type}
    {I J : Type} [Fintype I] [Fintype J]
    (a : I → (s : S) → X s → K) (b : J → (s : S) → X s → E)
    (h : ∀ x : ∀ s, X s, l (∑ i, ∏ s, a i s (x s)) = ∑ j, ∏ s, b j s (x s))
    (x : ∀ s, X s ⊕ Y s) :
    l (∑ i, ∏ s, Sum.elim (a i s) (fun _ => 0) (x s)) =
      ∑ j, ∏ s, Sum.elim (b j s) (fun _ => 0) (x s) := by
  classical
  by_cases hx : ∀ s, ∃ u, x s = .inl u
  · choose u hu using hx
    simpa only [hu, Sum.elim_inl] using h u
  push Not at hx
  obtain ⟨s, hs⟩ := hx
  cases he : x s with
  | inl v => exact (hs _ he).elim
  | inr v =>
    rw [Finset.sum_eq_zero, map_zero, Finset.sum_eq_zero]
    all_goals exact fun _ _ => Finset.prod_eq_zero (Finset.mem_univ s) (by rw [he]; rfl)

private theorem sample_add (A B : Raw K S) :
    sampleRaw l (A + B) ≈ sampleRaw l A + sampleRaw l B := by
  let X := sampleRaw l A
  let Y := sampleRaw l B
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  change (∀ s, A.leg s ⊕ B.leg s) at x
  erw [sample_coeff]
  change l (∑ i : A.term ⊕ B.term, ∏ s, (A + B).factor i s (x s)) =
    ∑ j : X.term ⊕ Y.term, ∏ s, (X + Y).factor j s (x s)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, map_add]
  refine congrArg₂ (· + ·) (side l A.factor X.factor (fun u => (sample_coeff l A u).symm) x) ?_
  have he := side l B.factor Y.factor (fun u => (sample_coeff l B u).symm) (fun s => (x s).swap)
  convert he using 1
  · refine congrArg l (Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_)
    cases x s <;> rfl
  · refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_
    cases x s <;> rfl

def sample : ITensor (constants E K) S →+ Tensor E S where
  toFun := Quotient.map (sampleRaw l) fun _ _ h => ⟨h.1.sample l, h.2.sample l⟩
  map_zero' := Tensor.ofRaw_eq (Raw.equiv_coeff (fun _ => Equiv.refl _) fun x =>
    (x (Classical.arbitrary S)).elim)
  map_add' x y := Quotient.inductionOn₂ x y fun a b => Tensor.ofRaw_eq (sample_add l a b)

theorem sample_mono : Monotone (sample (S := S) l) :=
  fun x y => Quotient.inductionOn₂ x y fun _ _ h => Restricts.sample l h

theorem sample_table (X : S → Type) [∀ s, Fintype (X s)] (f : (∀ s, X s) → K) :
    sample l (ITensor.table (constants E K) X f) =
      Tensor.ofRaw (Raw.ofTable X fun x => l (f x)) := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [sample_coeff, Raw.coeff_ofTable, Raw.coeff_ofTable]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued

open Spectral
variable {E K S : Type} [Field E] [Field K] [Fintype S]
variable {R : Subring E} {O : Subring K}

theorem Restricts.map {A B : Raw E S} (h : Restricts R A B) (f : E →+* K)
    (hf : ∀ x ∈ R, f x ∈ O) : Restricts O (A.map f) (B.map f) := by
  obtain ⟨P, hp, he⟩ := h
  refine ⟨fun s x y => f (P s x y), fun s x y => hf _ (hp s x y), fun x => ?_⟩
  change ∀ s, B.leg s at x
  change (B.map f).coeff x = ∑ i : A.term, ∏ s, ∑ y, f (P s (x s) y) * f (A.factor i s y)
  rw [Raw.coeff_map, he]
  simp only [map_sum, map_prod, map_mul]

namespace ITensor

def map (f : E →+* K) (hf : ∀ x ∈ R, f x ∈ O) : ITensor R S →+* ITensor O S where
  toFun := Quotient.map (fun A => A.map f) fun _ _ h => ⟨h.1.map f hf, h.2.map f hf⟩
  map_zero' := ofRaw_eq (relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i => Empty.elim i)
  map_one' := ofRaw_eq (relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun _ _ _ => map_one f)
  map_mul' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    exact ofRaw_eq (relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun _ _ _ => map_mul f _ _)
  map_add' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    refine ofRaw_eq (relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    rintro (i | i) s (x | x)
    · rfl
    · exact map_zero f
    · exact map_zero f
    · rfl

theorem map_mono (f : E →+* K) (hf : ∀ x ∈ R, f x ∈ O) : Monotone (map (S := S) f hf) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ h => Restricts.map h f hf

def top : Tensor K S →+* ITensor (⊤ : Subring K) S where
  toFun := Quotient.map id fun _ _ h => ⟨top_restricts h.1, top_restricts h.2⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := Quotient.inductionOn₂ x y fun _ _ => rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ => rfl

theorem top_mono : Monotone (top (K := K) (S := S)) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ h => top_restricts h

variable [Algebra E K]

def fromBase (hO : constants E K ≤ O) : Tensor E S →+* ITensor O S :=
  (map (algebraMap E K) (fun x _ => hO ⟨x, rfl⟩)).comp top

theorem fromBase_mono (hO : constants E K ≤ O) : Monotone (fromBase (S := S) hO) :=
  (map_mono (algebraMap E K) (fun x _ => hO ⟨x, rfl⟩)).comp top_mono

variable [Nonempty S] (l : K →ₗ[E] E)

theorem sample_mul (a : Tensor E S) (b : ITensor (constants E K) S) :
    sample l (fromBase le_rfl a * b) = a * sample l b := by
  refine Quotient.inductionOn₂ a b fun A B => ?_
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [sample_coeff, Raw.coeff_mul, Raw.coeff_mul, sample_coeff, Raw.coeff_map,
    ← Algebra.smul_def, map_smul, smul_eq_mul]
  rfl

theorem sample_scalar (c : K) (m : K →ₗ[E] E) (h : ∀ x, l (c * x) = m x)
    (a : ITensor (constants E K) S) : sample l (scalar _ _ c * a) = sample m a := by
  refine Quotient.inductionOn a fun A => ?_
  change sample l (scalar _ _ c * ofRaw A) = sample m (ofRaw A)
  rw [← table_coeff (constants E K) A, ← scalar_table, sample_table, sample_table]
  simp only [Pi.smul_apply, smul_eq_mul, h]

end ITensor
end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral Filter

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Fintype S] [Nonempty S]
  (f : Tensor E S →+* ℝ) (hf : Monotone f)

private theorem generic_line (hf : Monotone f) (X : (ITensor (constants E K) S)) (l m : ((K →ₗ[E] E))) {r : ℝ} {c : E}
    (h : r < f (sample (l + c • m) X)) :
    ∀ᶠ a : E in cofinite, r < f (sample (l + a • m) X) := by
  classical
  revert h
  refine Quotient.inductionOn X fun A h => ?_
  let L (a : E) := ITensor.table ⊤ A.leg (fun x => (l + a • m) (A.coeff x))
  have hL : ITensor.Family L 1 := by
    refine ⟨A.leg, inferInstance, fun x => Polynomial.C (l (A.coeff x)) +
      Polynomial.X * Polynomial.C (m (A.coeff x)), ?_, ?_⟩
    · intro x
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    · intro t
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  let g := f.comp (ITensor.forget ⊤)
  have hg : Monotone g := hf.comp (ITensor.forget_mono _)
  change r < g (L c) at h
  change ∀ᶠ a : E in cofinite, r < g (L a)
  rw [eventually_cofinite]
  by_contra hn
  let _ : Infinite {a : E // ¬ r < g (L a)} := Set.Infinite.to_subtype hn
  exact h.not_ge (hL.bound g hg (fun a : {a : E // ¬ r < g (L a)} => a.val)
    Subtype.val_injective (fun _ => trivial) (fun _ _ => trivial)
    (fun a => le_of_not_gt a.property) c trivial)

theorem sample_bounded (hf : Monotone f) (A : (ITensor (constants E K) S)) : ∃ C : ℝ, ∀ l : ((K →ₗ[E] E)), f (sample l A) ≤ C := by
  refine Quotient.inductionOn A fun A => ?_
  refine ⟨(∏ s, Fintype.card (A.leg s) : ℕ), fun l => ?_⟩
  have h := hf (Tensor.le_dimension (sampleRaw l A))
  rw [map_natCast] at h
  exact h

variable (U : Submodule E (K →ₗ[E] E))

def best (A : (ITensor (constants E K) S)) : ℝ := sSup {r : ℝ | ∃ l : K →ₗ[E] E, l ∈ U ∧ f (sample l A) = r}

theorem best_le (A : (ITensor (constants E K) S)) {r : ℝ} (h : ∀ l ∈ U, f (sample l A) ≤ r) : best f U A ≤ r := by
  refine csSup_le ⟨_, 0, U.zero_mem, rfl⟩ ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

include hf

theorem le_best (A : (ITensor (constants E K) S)) (l : ((K →ₗ[E] E))) (hl : l ∈ U) : f (sample l A) ≤ best f U A := by
  obtain ⟨C, hC⟩ := sample_bounded f hf A
  refine le_csSup ⟨C, ?_⟩ ⟨l, hl, rfl⟩
  rintro _ ⟨m, _, rfl⟩
  exact hC m

theorem best_nonneg (A : (ITensor (constants E K) S)) : 0 ≤ best f U A := by
  refine le_trans ?_ (le_best f hf U A _ U.zero_mem)
  rw [← map_zero f]
  exact hf (Tensor.zero_le _)

theorem best_mono : Monotone (best f U) := fun _ _ h =>
  best_le f U _ fun l hl => (hf (sample_mono l h)).trans (le_best f hf U _ l hl)

theorem best_zero : best f U 0 = 0 :=
  le_antisymm (best_le f U _ fun _ _ => by simp) (best_nonneg f hf U _)

theorem best_mul (A : Tensor E S) (B : (ITensor (constants E K) S)) :
    best f U (ITensor.fromBase le_rfl A * B) = f A * best f U B := by
  have h : 0 ≤ f A := by simpa using hf (Tensor.zero_le A)
  apply le_antisymm
  · refine best_le f U _ fun l hl => ?_
    rw [ITensor.sample_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (le_best f hf U B l hl) h
  · rcases h.eq_or_lt with he | hp
    · rw [← he, zero_mul]
      exact best_nonneg f hf U _
    rw [mul_comm, ← le_div_iff₀ hp]
    refine best_le f U _ fun l hl => ?_
    rw [le_div_iff₀ hp, mul_comm, ← map_mul, ← ITensor.sample_mul]
    exact le_best f hf U _ l hl

theorem best_add [Infinite E] (A B : (ITensor (constants E K) S)) : best f U (A + B) = best f U A + best f U B := by
  apply le_antisymm
  · refine best_le f U _ fun l hl => ?_
    rw [map_add, map_add]
    exact add_le_add (le_best f hf U A l hl) (le_best f hf U B l hl)
  · apply le_sub_iff_add_le.mp
    refine best_le f U A fun l hl => ?_
    apply le_sub_comm.mp
    refine best_le f U B fun m hm => ?_
    rw [le_sub_iff_add_le']
    refine le_of_forall_pos_le_add fun ε he => ?_
    have ha := generic_line f hf A l (m - l) (c := 0) (r := f (sample l A) - ε / 2)
      (by simp only [zero_smul, add_zero]; linarith)
    have hb := generic_line f hf B l (m - l) (c := 1) (r := f (sample m B) - ε / 2)
      (by simp only [one_smul, add_sub_cancel]; linarith)
    obtain ⟨c, h₁, h₂⟩ := (ha.and hb).exists
    have h₃ := le_best f hf U (A + B) _ (U.add_mem hl (U.smul_mem c (U.sub_mem hm hl)))
    rw [map_add, map_add] at h₃
    linarith

end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Fintype S] [Nonempty S]
    (v : AddValuation K (WithTop ℚ))

def cutoff (E : Type) [Field E] [Algebra E K] (r : ℚ) : Submodule E (K →ₗ[E] E) where
  carrier := {l | ∀ x, (r : WithTop ℚ) < v x → l x = 0}
  zero_mem' := fun _ _ => rfl; add_mem' hl hm x h := by rw [LinearMap.add_apply, hl x h, hm x h, add_zero]
  smul_mem' a _ hl x h := by rw [LinearMap.smul_apply, hl x h, smul_zero]

def integralRing : Subring K where
  carrier := {x | 0 ≤ v x}
  zero_mem' := by simp
  one_mem' := (by simp); add_mem' := v.map_le_add
  neg_mem' h := by simpa only [Set.mem_ofPred_eq, v.map_neg] using h
  mul_mem' h g := by simpa only [Set.mem_ofPred_eq, v.map_mul] using add_nonneg h g

private theorem separates (hb : constants E K ≤ integralRing v) :
    ∃ l ∈ cutoff v E 0, l 1 ≠ 0 := by
  let V : Submodule E K :=
    { carrier := {x | 0 < v x}
      zero_mem' := (by simp), add_mem' := v.map_lt_add
      smul_mem' := by
        intro c x hx
        change 0 < v (c • x)
        rw [Algebra.smul_def, v.map_mul]
        exact lt_of_lt_of_le hx (le_add_of_nonneg_left (hb ⟨c, rfl⟩)) }
  have h : (1 : K) ∉ V := by simp [V]
  obtain ⟨l, hl, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨l, fun x hx => ?_, hl⟩
  have hv : l x ∈ V.map l := ⟨x, hx, rfl⟩
  simpa only [he, Submodule.mem_bot] using hv

variable (f : Tensor E S →+* ℝ) (hf : Monotone f)

include hf

theorem best_unit (hb : constants E K ≤ integralRing v) : 0 < best f (cutoff v E 0) 1 := by
  obtain ⟨l, hl, he⟩ := separates v hb
  have h : sample (S := S) l 1 ≠ 0 := by
    intro h
    have ht := (Tensor.ofRaw_eq_zero (sampleRaw l (1 : Raw K S))).mp h (fun _ => ())
    erw [sample_coeff] at ht
    change l (∑ _ : Unit, ∏ _ : S, (1 : K)) = 0 at ht
    simp only [Finset.prod_const_one, Fintype.sum_unique] at ht
    exact he ht
  have hh := hf (Tensor.one_le _ h)
  rw [map_one] at hh
  exact zero_lt_one.trans_le (hh.trans (le_best f hf _ _ _ hl))

theorem best_shift {r s : ℚ} (c : K) (hc : (r : WithTop ℚ) ≤ v c) (A : (ITensor (constants E K) S)) :
    best f (cutoff v E s) (ITensor.scalar _ _ c * A) ≤ best f (cutoff v E (s - r)) A := by
  refine best_le f _ _ fun l hl => ?_
  let m := l.comp (LinearMap.mulLeft E c)
  have hm : m ∈ cutoff v E (s - r) := by
    intro x hx
    apply hl
    have hh := WithTop.add_lt_add_left (WithTop.coe_ne_top (a := r)) hx
    rw [← WithTop.coe_add, add_sub_cancel] at hh
    change (s : WithTop ℚ) < v (c * x)
    rw [v.map_mul]
    exact hh.trans_le (add_le_add_left hc _)
  rw [ITensor.sample_scalar l c m (fun _ => rfl)]
  exact le_best f hf _ _ _ hm

omit hf in
theorem exists_floor (c : K) : ∃ n : ℕ, (↑(-(n : ℚ)) : WithTop ℚ) ≤ v c := by
  rcases eq_or_ne (v c) ⊤ with h | h
  · exact ⟨0, by rw [h]; exact le_top⟩
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp h
  obtain ⟨n, hn⟩ := exists_nat_ge (-q)
  exact ⟨n, hq ▸ WithTop.coe_le_coe.mpr (neg_le.mp hn)⟩

theorem best_floor (A : (ITensor (constants E K) S)) : ∃ n : ℕ, ∀ r : ℚ, r < -(n : ℚ) → best f (cutoff v E r) A = 0 := by
  classical
  refine Quotient.inductionOn A fun a => ?_
  choose n hn using fun x => exists_floor v (a.coeff x)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, fun r hr => le_antisymm (best_le _ _ _ fun l hl => ?_) (best_nonneg f hf _ _)⟩
  have ht : sample l (ITensor.ofRaw a) = 0 := by
    refine (Tensor.ofRaw_eq_zero _).mpr fun x => ?_
    change (∀ s, a.leg s) at x
    rw [sample_coeff]
    apply hl
    have he : (n x : ℚ) ≤ N := Nat.cast_le.mpr (hN ⟨x, rfl⟩)
    exact (WithTop.coe_lt_coe.mpr (hr.trans_le (neg_le_neg he))).trans_le (hn x)
  change f (sample l (ITensor.ofRaw a)) ≤ 0
  rw [ht, map_zero]

end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.ExtensionData

variable {S T : Type*} [CommSemiring S] [CommSemiring T] [PartialOrder S] [PartialOrder T]
  {pad : S → T} {f : S →+* ℝ} (H : ExtensionData pad f)

include H

theorem aided_nonneg (A : T) : 0 ≤ assisted pad f A := by
  obtain ⟨g, hg, _, he⟩ := (H.assisted_minimum A).1
  rw [← he, ← map_zero g]
  exact hg (H.zero _)

theorem test_iff (A : T) (r : ℝ) : assisted pad f A ≤ r ↔
    ∀ n : ℕ, ∀ s, pad s ≤ A ^ n → f s ≤ r ^ n := by
  obtain ⟨g, hg, he, e⟩ := (H.assisted_minimum A).1
  refine ⟨fun h n s hs => ?_, fun h => ?_⟩
  · rw [← he]
    refine (hg hs).trans ?_
    rw [map_pow, e]
    exact pow_le_pow_left₀ (H.aided_nonneg A) h _
  · obtain ⟨p, hp, ep, hr⟩ := (H.extension_iff (fun _ : Unit => A) (fun _ => r)).mpr
      (by intro w s hs; simpa [List.prod_replicate] using h w.length s (by simpa [List.prod_replicate] using hs))
    exact ((H.assisted_minimum _).2 ⟨p, hp, ep, rfl⟩).trans (hr ())

theorem test_with_loss (A : T) {r C : ℝ} (hr : 0 ≤ r) (hc : 0 < C)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ s, pad s ≤ A ^ n → f s ≤ C * ((n : ℝ) + 1) * r ^ n) :
    assisted pad f A ≤ r := by
  refine (H.test_iff A r).mpr fun n s hs => ?_
  by_cases hn : n = 0
  · subst n
    rw [pow_zero, ← H.padLaw.one] at hs
    simpa using H.mono ((H.padLaw.le_iff _ _).mp hs)
  have hg : 0 ≤ f s := by
    rw [← map_zero f]
    exact H.mono ((H.padLaw.le_iff _ _).mp (H.padLaw.zero.symm ▸ H.zero _))
  have he (m : ℕ) : pad (s ^ m) ≤ (A ^ n) ^ m := by
    induction m with
    | zero => rw [pow_zero, pow_zero, H.padLaw.one]
    | succ m ih =>
      rw [pow_succ, H.padLaw.mul, pow_succ']
      exact (H.mul _ _ _ hs).trans (by rw [mul_comm]; exact H.mul _ _ _ ih)
  refine TensorSpectrum.le_of_pow_le_polynomial_mul_pow (r ^ n) (f s) (C * (n + 1)) 1 (pow_nonneg hr _)
    hg (by positivity) zero_le_one fun m hm => ?_
  have e := h (n * m) (Nat.mul_pos (by omega) hm) _ (by rw [pow_mul]; exact he m)
  rw [map_pow, pow_mul, Nat.cast_mul] at e
  rw [Real.rpow_one, mul_assoc C]
  refine e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc.le) (by positivity))
  linarith

end OAI.LinearAlgebra.MatrixExponent.Prices.ExtensionData

namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Prices

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U] {O : Subring K}
  {A : K → ITensor O (S ⊕ U)} {d : ℕ} (h : Family A d)
  (f : ITensor O S →+* ℝ) (hf : Monotone f)

theorem Family.test_nodes (h : Family A d) (f : ITensor O S →+* ℝ) (hf : Monotone f)
    (n : ℕ) (x : K) {s : ITensor O S} (hs : pad U s ≤ A x ^ n)
    {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → K) (hi : Function.Injective v) (hd : n * d < Fintype.card I) :
    f s ≤ ∑ i, f (scalar O S ((Lagrange.basis Finset.univ v i).eval x)) *
      assisted (pad U) f (A (v i)) ^ n := by
  let H := extensionData (U := U) f hf
  obtain ⟨M, h1, hm, he, hc⟩ := H.padLaw.envelope H.add H.mul H.zero H.upper f hf
  have ep (s : ITensor O S) : f s = M (pad U s) := by
    simpa only [mul_one, h1] using (he s 1).symm
  have ht := hm ((h.pow n).weighted hd v hi x)
  rw [map_sum] at ht
  refine ((ep s).trans_le ((hm hs).trans ht)).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← pad_scalar, he]
  refine mul_le_mul_of_nonneg_left ((hc _ _).mpr ?_) (by rw [← map_zero f]; exact hf (zero_le _))
  exact (H.test_iff _ _).mp le_rfl n

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.Star

open Prices.Motion Prices.Motion.K0 Finset
open scoped Classical
variable {E : Type} [Field E] {n : ℕ}

abbrev Arm (n : ℕ) := Option (Fin n)

structure Data (E : Type) [Field E] (n : ℕ) where
  c : Fin n → K0 E
  hc : ∀ j, 0 ≤ val E (c j)
  hd : ∀ i j, i ≠ j → val E (c i - c j) = 0
  r : Arm n → ℚ
  hr : ∀ j, 0 < r j
  u : ℕ ↪ E
  hu : ∀ i, u i ≠ 0

variable (D : Data E n) {m : Arm n → ℕ}

abbrev Index (m : Arm n → ℕ) := Σ a, Fin (m a)

def node (i : Index m) := armEnd D.c D.r (C (D.u i.2.val)) i.1

def shift (d : Arm n) : ℚ := d.elim (-D.r none) (fun _ => 0)

def sep : Arm n → Arm n → ℚ
  | some i, some j => if i = j then D.r (some i) else 0
  | _, _ => -D.r none

private theorem scaled (s : ℚ) {a : E} (h : a ≠ 0) : val E (t s * C a) = ↑s := by
  rw [AddValuation.map_mul, val_C h, val_t, add_zero]

private theorem positive (j : Fin n) (k : ℕ) : 0 < val E (t (D.r (some j)) * C (D.u k)) := by
  rw [scaled _ (D.hu _)]
  exact WithTop.coe_pos.mpr (D.hr _)

private theorem integral (j : Fin n) (k : ℕ) :
    0 ≤ val E (D.c j + t (D.r (some j)) * C (D.u k)) :=
  (le_min (D.hc _) (positive D j k).le).trans ((val E).map_add _ _)

private theorem outer (k : ℕ) (x : K0 E) (hx : 0 ≤ val E x) :
    val E (t (-D.r none) * C (D.u k) - x) = ↑(-D.r none) := by
  have h : val E (t (-D.r none) * C (D.u k)) < val E (-x) := by
    rw [scaled _ (D.hu _), AddValuation.map_neg]
    exact (WithTop.coe_lt_coe.mpr (neg_neg_of_pos (D.hr none))).trans_le hx
  rw [sub_eq_add_neg, AddValuation.map_add_of_distinct_val _ h.ne, min_eq_left h.le, scaled _ (D.hu _)]

theorem distance (i j : Index m) (h : i ≠ j) :
    val E (node D i - node D j) = ↑(sep D i.1 j.1) := by
  have same (a : Arm n) (i j : Fin (m a)) (h : (⟨a, i⟩ : Index m) ≠ ⟨a, j⟩) (r : ℚ) :
      val E (t r * C (D.u i.val) - t r * C (D.u j.val)) = ↑r := by
    have hn : D.u i.val ≠ D.u j.val := fun e =>
      h (congrArg (Sigma.mk a) (Fin.ext (D.u.injective e)))
    rw [← mul_sub, ← map_sub, scaled r (sub_ne_zero.mpr hn)]
  obtain ⟨_ | a, i⟩ := i <;> obtain ⟨_ | b, j⟩ := j
  · exact same none i j h _
  · exact outer D _ _ (integral D _ _)
  · rw [AddValuation.map_sub_swap]
    exact outer D _ _ (integral D _ _)
  · simp only [node, armEnd, sep]
    by_cases he : a = b
    · subst b
      rw [ite_eq_left rfl, add_sub_add_left_eq_sub]
      exact same _ i j h _
    rw [ite_eq_right he]
    let x := t (D.r (some a)) * C (D.u i.val)
    let y := t (D.r (some b)) * C (D.u j.val)
    have hh : val E (D.c a - D.c b) < val E (x - y) := by
      rw [D.hd a b he]
      exact (lt_min (positive D _ _) (positive D _ _)).trans_le ((val E).map_sub _ _)
    change val E (D.c a + x - (D.c b + y)) = 0
    rw [show D.c a + x - (D.c b + y) = (D.c a - D.c b) + (x - y) by ring,
      AddValuation.map_add_of_distinct_val _ hh.ne, min_eq_left hh.le, D.hd a b he]

theorem injective : Function.Injective (node D (m := m)) := by
  intro i j e
  by_contra h
  have hb := distance D i j h
  simp [e] at hb

private theorem node_bound (i : Index m) {x : K0 E} (hx : 0 ≤ val E x) :
    ↑(shift D i.1) ≤ val E (x - node D i) := by
  obtain ⟨_ | a, i⟩ := i
  · rw [AddValuation.map_sub_swap]
    exact (outer D _ _ hx).ge
  · exact (le_min hx (integral D _ _)).trans ((val E).map_sub _ _)

theorem lagrange_bound (i : Index m) {x : K0 E} (hx : 0 ≤ val E x) :
    ↑(∑ j ∈ univ.erase i, (shift D j.1 - sep D i.1 j.1)) ≤
      val E ((Lagrange.basis univ (node D) i).eval x) := by
  let f (j : Index m) := (Lagrange.basisDivisor (node D i) (node D j)).eval x
  let g (j : Index m) := shift D j.1 - sep D i.1 j.1
  have h (j : Index m) (hj : j ≠ i) : ↑(g j) ≤ val E (f j) := by
    simp only [f, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, AddValuation.map_mul, AddValuation.map_inv, distance D i j hj.symm]
    rw [show g j = -sep D i.1 j.1 + shift D j.1 by unfold g; ring, WithTop.coe_add]
    exact add_le_add le_rfl (node_bound D j hx)
  have H (s : Finset (Index m)) (hs : i ∉ s) : ↑(∑ j ∈ s, g j) ≤ val E (∏ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [sum_insert hj, prod_insert hj, AddValuation.map_mul, WithTop.coe_add]
      exact add_le_add (h j (fun he => hs (he ▸ mem_insert_self _ _)))
        (ih (fun he => hs (mem_insert_of_mem he)))
  rw [Lagrange.basis, Polynomial.eval_prod]
  exact H _ (notMem_erase _ _)

end OAI.LinearAlgebra.MatrixExponent.Valued.Star
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.Star

open Finset
open scoped Classical
variable {E : Type} [Field E] {n : ℕ} (D : Data E n)

def credit {m : Arm n → ℕ} (i : Index m) := ∑ j ∈ univ.erase i, (shift D j.1 - sep D i.1 j.1)

private theorem credit_none (m : Arm n → ℕ) (i : Fin (m none)) :
    credit D ⟨none, i⟩ = (∑ j, (m (some j) : ℚ)) * D.r none := by
  unfold credit
  rw [sum_erase_eq_sub (mem_univ _), Fintype.sum_sigma, Fintype.sum_option]
  simp [shift, sep, sum_mul]

private theorem credit_some (m : Arm n → ℕ) (j : Fin n) (i : Fin (m (some j))) :
    credit D ⟨some j, i⟩ = (1 - (m (some j) : ℚ)) * D.r (some j) := by
  unfold credit
  rw [sum_erase_eq_sub (mem_univ _), Fintype.sum_sigma, Fintype.sum_option]
  simp [shift, sep]
  ring

variable (R : Arm n → ℝ) (μ : ℝ) (d N : ℕ)

def weight (j : Arm n) := (μ - R j) / (D.r j : ℝ)

def size : Arm n → ℕ
  | none => N * d + 1
  | some j => ⌈(N : ℝ) * weight D R μ (some j)⌉₊

theorem sufficient : N * d < Fintype.card (Index (size D R μ d N)) := by
  simp only [Index, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_option]
  rw [show size D R μ d N none = N * d + 1 from rfl]
  omega

theorem linear_size : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    (Fintype.card (Index (size D R μ d N)) : ℝ) ≤ C * (N + 1) := by
  let c (j : Fin n) := ⌈weight D R μ (some j)⌉₊
  refine ⟨(d + 1 + ∑ j, c j : ℕ), by positivity, fun N => ?_⟩
  have hs (j : Fin n) : size D R μ d N (some j) ≤ N * c j := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have h := sum_le_sum (s := univ) (fun j _ => hs j)
  rw [← mul_sum] at h
  have hh : Fintype.card (Index (size D R μ d N)) ≤ (d + 1+∑ j, c j) * (N + 1) := by
    simp only [Index, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_option]
    rw [show size D R μ d N none = N * d + 1 from rfl]
    nlinarith only [h, Nat.zero_le (∑ j, c j)]
  exact_mod_cast hh

theorem credit_bound (hμ : 0 ≤ ∑ j, weight D R μ j) (i : Index (size D R μ d N)) :
    (N : ℝ) * (R i.1 - μ) ≤ credit D i := by
  let m := size D R μ d N
  have hr (j) : (0 : ℝ) < D.r j := Rat.cast_pos.mpr (D.hr j)
  obtain ⟨_ | j, i⟩ := i
  · rw [credit_none]
    have hm (j : Fin n) : (N : ℝ) * weight D R μ (some j) ≤ m (some j) := Nat.le_ceil _
    have hsum := sum_le_sum (s := univ) (fun j _ => hm j)
    rw [← mul_sum] at hsum
    rw [Fintype.sum_option] at hμ
    have h : (N : ℝ) * (-weight D R μ none) ≤ ∑ j, (m (some j) : ℝ) :=
      (mul_le_mul_of_nonneg_left (by linarith only [hμ]) (Nat.cast_nonneg _)).trans hsum
    simp only [weight, ← neg_div, neg_sub, ← mul_div_assoc, div_le_iff₀ (hr _)] at h
    simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_natCast] using h
  · rw [credit_some]
    have hm : 0 < m (some j) := Nat.zero_lt_of_lt i.isLt
    have hx := Nat.ceil_lt_add_one (Nat.ceil_pos.mp hm).le
    change (m (some j) : ℝ) < (N : ℝ) * ((μ - R (some j)) / (D.r (some j) : ℝ)) + 1 at hx
    rw [← mul_div_assoc, ← sub_lt_iff_lt_add, lt_div_iff₀ (hr _)] at hx
    simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast]
    linarith only [hx]

end OAI.LinearAlgebra.MatrixExponent.Valued.Star
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior

variable {F : Type*} [Field F] {X Y Z E : Type} [Fintype E]

theorem private_of_span (M : Z → X → Y → F) (a : Z → Product F X Y) (b : E → Product F X Y)
    (h : ∀ z, M z - (a z).apply ∈ Submodule.span F (Set.range (fun l => (b l).apply))) :
    Private M (Fintype.card E) := by
  have hi (z) := (Submodule.mem_span_range_iff_exists_fun _).mp (h z)
  choose c hc using hi
  let e := (Fintype.equivFin E).symm
  refine ⟨a, b ∘ e, fun z l => c z (e l), fun z x y => ?_⟩
  have he := congrFun (congrFun (hc z) x) y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at he
  simp only [Function.comp_apply, e.sum_comp (fun t => c z t * (b t).apply x y)]
  rw [he, add_sub_cancel]

abbrev Port (G A H : Type) := G × A × H
abbrev Out (G A : Type) := G × A × A

open Classical in
def batch (F : Type*) [Field F] (G A H : Type) (z : Out G A) (x y : Port G A H) : F :=
  if x.1 = z.1 ∧ y.1 = z.1 ∧ x.2.1 = z.2.1 ∧ y.2.1 = z.2.2 ∧ x.2.2 = y.2.2 then 1 else 0

structure Seed (F : Type*) [Field F] (G A H E C : Type) [Fintype C] where
  main : Out G A → Product F (Port G A H) (Port G A H)
  extra : E → Product F (Port G A H) (Port G A H)
  code : Out G A → C → E
  eqn : ∀ z x y, batch F G A H z x y =
    (main z).apply x y - ∑ t, (extra (code z t)).apply x y
  aligned : ∀ t x y, x.1 = y.1 → x.2.2 = y.2.2 → (extra t).apply x y = 0

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open scoped Classical

abbrev Letter (K : Type) [Field K] := K ⊕ Kˣ

variable {K : Type} [Field K]

private def left : Letter K → K × K → Prop
  | .inl i, p => p.1 = i
  | .inr h, p => p.1 = h * p.2

private def right : Letter K → K × K → Prop
  | .inl j, p => p.2 = j
  | .inr h, p => p.1 = h * p.2 + 1

private theorem parallel (a : Kˣ) (p : K × K) : ¬ (left (.inr a) p ∧ right (.inr a) p) := by
  simp [left, right]
  grind

private theorem meet (x y : Letter K) (h : ¬ ∃ a, x = .inr a ∧ y = .inr a) :
    ∃! p, left x p ∧ right y p := by
  rcases x with i | a <;> rcases y with j | b
  · exact ⟨(i, j), ⟨rfl, rfl⟩, fun p hp => Prod.ext hp.1 hp.2⟩
  · refine ⟨(i, (i - 1) / b), ⟨rfl, ?_⟩, ?_⟩
    · change i = (b : K) * ((i - 1) / b) + 1
      rw [mul_div_cancel₀ _ b.ne_zero, sub_add_cancel]
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      change u = i at hu
      change u = (b : K) * v + 1 at hv
      subst u
      refine Prod.ext rfl ((eq_div_iff b.ne_zero).mpr ?_)
      rw [hv]
      ring
  · refine ⟨(a * j, j), ⟨rfl, rfl⟩, ?_⟩
    intro p hp
    exact Prod.ext (hp.1.trans (congrArg ((a : K) * ·) hp.2)) hp.2
  · have hab : (a : K) ≠ b := by
      intro he
      exact h ⟨a, rfl, by rw [Units.ext he]⟩
    let z := ((a : K) - b)⁻¹
    have he : ((a : K) - b) * z = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hab)
    refine ⟨(a * z, z), ⟨rfl, ?_⟩, ?_⟩
    · change (a : K) * z = b * z + 1
      rw [← he]; ring
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      change u = (a : K) * v at hu
      change u = (b : K) * v + 1 at hv
      have hh : ((a : K) - b) * v = 1 := by rw [sub_mul, ← hu, hv]; ring
      have hz : v = z := mul_left_cancel₀ (sub_ne_zero.mpr hab) (hh.trans he.symm)
      exact Prod.ext (hu.trans (congrArg ((a : K) * ·) hz)) hz

variable (F : Type*) [Field F]

def encoderL (p : K × K) (x : Letter K) : F := if left x p then 1 else 0
def encoderR (p : K × K) (x : Letter K) : F := if right x p then 1 else 0

theorem ordinary_entry (p : K × K) (i j : K) :
    encoderL F p (.inl i) * encoderR F p (.inl j) = if p = (i, j) then 1 else 0 := by
  by_cases h : p.1 = i <;> by_cases h' : p.2 = j <;>
    simp [encoderL, encoderR, left, right, Prod.ext_iff, h, h']

theorem equal_entry (p : K × K) (a : Kˣ) :
    encoderL F p (.inr a) * encoderR F p (.inr a) = 0 := by
  have h := parallel a p
  grind [encoderL, encoderR]

theorem dot_entry [Fintype K] (x y : Letter K) :
    1 - ∑ p, encoderL F p x * encoderR F p y =
      if ∃ a, x = .inr a ∧ y = .inr a then 1 else 0 := by
  split_ifs with h
  · obtain ⟨a, rfl, rfl⟩ := h
    simp [equal_entry]
  obtain ⟨p, hp, hu⟩ := meet x y h
  rw [Fintype.sum_eq_single p]
  · simp [encoderL, encoderR, hp.1, hp.2]
  · intro t ht
    have he : ¬ (left x t ∧ right y t) := fun he => ht (hu t he)
    grind [encoderL, encoderR]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open scoped Classical

variable (F : Type*) [Field F] {K : Type} [Field K] {n : ℕ}

private abbrev InFromBlock (K : Type) [Field K] (n : ℕ) := Port (Fin (n + 1)) (Fin n → K) Kˣ
private abbrev OutputFromBlock (K : Type) (n : ℕ) := Out (Fin (n + 1)) (Fin n → K)

private def encode (x : InFromBlock K n) : Fin (n + 1) → Letter K :=
  x.1.insertNth (.inr x.2.2) (fun l => .inl (x.2.1 l))

private theorem encode_slope (x : InFromBlock K n) (i : Fin (n + 1)) (a : Kˣ) :
    encode x i = .inr a ↔ x.1 = i ∧ x.2.2 = a := by
  by_cases h : x.1 = i
  · subst i; simp [encode]
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h)
  simp [encode, h]

private def point (z : OutputFromBlock K n) (l : Fin n) : K × K := (z.2.1 l, z.2.2 l)

private def primary (z : OutputFromBlock K n) : Product F (InFromBlock K n) (InFromBlock K n) :=
  ⟨fun x => ∏ l, encoderL F (point z l) (encode x (z.1.succAbove l)),
   fun y => ∏ l, encoderR F (point z l) (encode y (z.1.succAbove l))⟩

private def ordinaryBlock (q : Fin (n + 1) → K × K) : Product F (InFromBlock K n) (InFromBlock K n) :=
  ⟨fun x => ∏ l, encoderL F (q l) (encode x l), fun y => ∏ l, encoderR F (q l) (encode y l)⟩

private theorem expand (z : OutputFromBlock K n) (x y : InFromBlock K n) (a : K × K) :
    (ordinaryBlock F (z.1.insertNth a (point z))).apply x y =
      encoderL F a (encode x z.1) * encoderR F a (encode y z.1) * (primary F z).apply x y := by
  unfold Product.apply ordinaryBlock primary
  simp only [← Finset.prod_mul_distrib]
  rw [Fin.prod_univ_succAbove _ z.1]
  simp

private theorem primary_eq (g : Fin (n + 1)) (x y u v : Fin n → K) (a : Kˣ) :
    (primary F (g, u, v)).apply (g, x, a) (g, y, a) = if x = u ∧ y = v then 1 else 0 := by
  simp only [Product.apply, primary, point, encode, Fin.insertNth_apply_succAbove, ← Finset.prod_mul_distrib,
    ordinary_entry, Fintype.prod_ite_zero, Finset.prod_const_one, Prod.mk.injEq, forall_and, ← funext_iff]
  congr 1
  exact propext (and_congr eq_comm eq_comm)

def blockSeed (K : Type) [Field K] [Fintype K] (n : ℕ) :
    Seed F (Fin (n + 1)) (Fin n → K) Kˣ (Fin (n + 1) → K × K) (K × K) where
  main := primary F
  extra := ordinaryBlock F
  code z a := z.1.insertNth a (point z)
  eqn z x y := by
    simp only [expand, ← Finset.sum_mul, ← one_sub_mul, dot_entry]
    simp_rw [encode_slope]
    by_cases he : x.1 = z.1 ∧ y.1 = z.1 ∧ x.2.2 = y.2.2
    · rcases z with ⟨g, u, v⟩
      rcases x with ⟨g', x, a⟩
      rcases y with ⟨g'', y, b⟩
      change g' = g ∧ g'' = g ∧ a = b at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp [batch, primary_eq]
    · unfold batch
      grind
  aligned q x y hg ha := by
    simp only [ordinaryBlock, Product.apply, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_zero (Finset.mem_univ x.1)
    rw [(encode_slope x _ _).2 ⟨rfl, rfl⟩, (encode_slope y _ _).2 ⟨hg.symm, ha.symm⟩]
    exact equal_entry F _ _

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior

theorem parameters {x y z a : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hz : 0 ≤ z) (hz' : z < x * y) (ha : 1 ≤ a) :
    ∃ (q : ℕ) (l θ φ : ℝ), 1 ≤ l ∧ (q : ℝ) = l * l ∧ 0 < θ ∧ θ < φ ∧
      φ * (x * q + a * l) ≤ x ∧ φ * (y * q + a * l) ≤ y ∧ z ≤ θ * (x * y * q) ∧
      (1 / (16 * (4 * a + 1) ^ 2)) * (x * y - z) ^ 2 ≤ θ / 4 := by
  let g := x * y - z
  have hg : 0 < g := sub_pos.mpr hz'
  have hg' : g ≤ 1 := by unfold g; nlinarith
  let t := g / (x * y)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (sub_le_self _ hz)
  have ht₀ : t * (x * y) = g := div_mul_cancel₀ _ (by positivity)
  let m := ⌈4 * a / g⌉₊
  let l : ℝ := m
  have hl : 1 ≤ l := Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have hlo : 4 * a ≤ l * g := (div_le_iff₀ hg).mp (Nat.le_ceil _)
  have hhi : l * g ≤ 4 * a + 1 := by
    calc
      _ ≤ (4 * a / g + 1) * g := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hg.le
      _ = 4 * a + g := by rw [add_mul, div_mul_cancel₀ _ hg.ne', one_mul]
      _ ≤ _ := by linarith
  let q := m * m
  have hq : (q : ℝ) = l * l := Nat.cast_mul _ _
  have hq' : 0 < (q : ℝ) := by rw [hq]; positivity
  let θ := (1 - 3 * t / 4) / q
  let φ := (1 - t / 2) / q
  have he : θ * q = 1 - 3 * t / 4 := div_mul_cancel₀ _ hq'.ne'
  have hf : φ * q = 1 - t / 2 := div_mul_cancel₀ _ hq'.ne'
  have hθ : 0 < θ := div_pos (by linarith) hq'
  have hφ : θ < φ := div_lt_div_of_pos_right (by linarith) hq'
  have hcost : a * l ≤ q * g / 4 := by
    rw [hq]
    linarith [mul_le_mul_of_nonneg_right hlo (by linarith : 0 ≤ l)]
  have outer (b : ℝ) (hb : x * y ≤ b) : φ * (b * q + a * l) ≤ b := by
    calc
      _ ≤ φ * (b * q + q * g / 4) := by gcongr; linarith
      _ = (φ * q) * (b + g / 4) := by ring
      _ ≤ b := by
        rw [hf]
        linarith [mul_le_mul_of_nonneg_left hb ht.le, mul_nonneg ht.le hg.le]
  refine ⟨q, l, θ, φ, hl, hq, hθ, hφ, outer x (by nlinarith), outer y (by nlinarith), ?_, ?_⟩
  · rw [show θ * (x * y * q) = (θ * q) * (x * y) by ring, he]
    change t * (x * y) = x * y - z at ht₀
    linarith
  · have hsq : (q : ℝ) * g ^ 2 ≤ (4 * a + 1) ^ 2 := by
      rw [hq, show l * l * g ^ 2 = (l * g) ^ 2 by ring]
      gcongr
    change (1 / (16 * (4 * a + 1) ^ 2)) * g ^ 2 ≤ θ / 4
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    calc
      _ ≤ (4 * θ * q) * g ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
      _ = (4 * θ) * (q * g ^ 2) := by ring
      _ ≤ (4 * θ) * (4 * a + 1) ^ 2 := by gcongr
      _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Finset

variable {F : Type*} [Field F] {X Y Z X' Y' Z' U V : Type} {M : Z → X → Y → F} {r : ℕ}

theorem Private.pull (h : Private M r) (a : X' → X) (b : Y' → Y) (c : Z' → Z) :
    Private (fun z x y => M (c z) (a x) (b y)) r := by
  obtain ⟨p, q, d, he⟩ := h
  let map (t : Product F X Y) : Product F X' Y' := ⟨t.left ∘ a, t.right ∘ b⟩
  exact ⟨fun z => map (p (c z)), fun l => map (q l), d ∘ c, fun z x y => he _ _ _⟩

theorem Private.collect [Fintype U] [Fintype V] (h : Private M r)
    (a : X' → U → X) (b : Y' → V → Y) (c : Z' → Z) :
    Private (fun z x y => ∑ i, ∑ j, M (c z) (a x i) (b y j)) r := by
  obtain ⟨p, q, d, he⟩ := h
  let map (t : Product F X Y) : Product F X' Y' :=
    ⟨fun x => ∑ i, t.left (a x i), fun y => ∑ j, t.right (b y j)⟩
  have hv (t : Product F X Y) (x y) :
      (map t).apply x y = ∑ i, ∑ j, t.apply (a x i) (b y j) := by
    simp only [map, Product.apply, sum_mul, mul_sum]
    rw [sum_comm]
  refine ⟨fun z => map (p (c z)), fun l => map (q l), d ∘ c, ?_⟩
  intro z x y
  simp only [he, hv, Function.comp_apply, sum_add_distrib, mul_sum]
  congr 1
  simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Fin r)))]
  rw [sum_comm]

variable {i j k i' j' k' : ℕ}

theorem PrivateProducts.cut (h : PrivateProducts F i j k r) (hi : i' ≤ i) (hj : j' ≤ j)
    (hk : k' ≤ k) : PrivateProducts F i' j' k' r := by
  let lift {a b a' b'} (ha : a' ≤ a) (hb : b' ≤ b) (x : Pos a' b') : Pos a b :=
    (Fin.castLE ha x.1, Fin.castLE hb x.2)
  have he := Private.pull h (lift hi hk) (lift hk hj) (lift hi hj)
  simpa only [PrivateProducts, lift, Fin.castLE_inj] using he

theorem PrivateProducts.rank (h : PrivateProducts F i j k r) : RankLE F i j k (i * j + r) := by
  obtain ⟨p, q, d, he⟩ := h
  let e : (Pos i j ⊕ Fin r) ≃ Fin (i * j + r) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let s l := (e.symm l).elim p q
  refine ⟨fun l => (s l).left, fun l => (s l).right,
    fun l z => (e.symm l).elim (fun t => if t = z then 1 else 0) (d z), ?_⟩
  intro x y z
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [s, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_one, mul_zero,
    Fintype.sum_ite_eq']
  simpa only [Product.apply, mul_comm] using (he z x y).symm

theorem tile {G A H : Type} {s a k : ℕ} (g : Pos s s ≃ G) (u : Fin a ≃ A) (v : Fin k ≃ H)
    (h : Private (batch F G A H) r) : PrivateProducts F (s * a) (s * a) k r := by
  classical
  let e : Fin (s * a) ≃ Pos s a := finProdFinEquiv.symm
  let X (x : Pos (s * a) k) (j : Fin s) : Port G A H := (g ((e x.1).1, j), u (e x.1).2, v x.2)
  let Y (y : Pos k (s * a)) (i : Fin s) : Port G A H := (g (i, (e y.2).1), u (e y.2).2, v y.1)
  let Z (z : Pos (s * a) (s * a)) : Out G A :=
    (g ((e z.1).1, (e z.2).1), u (e z.1).2, u (e z.2).2)
  have hh := h.collect X Y Z
  unfold PrivateProducts
  convert hh using 1
  funext z x y
  have hx (j i) : batch F G A H (Z z) (X x j) (Y y i) =
      if j = (e z.2).1 ∧ i = (e z.1).1 then
        if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0 else 0 := by
    have he (x y : Fin (s * a)) : x = y ↔ (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 :=
      e.injective.eq_iff.symm.trans Prod.ext_iff
    simp only [batch, X, Y, Z, Equiv.apply_eq_iff_eq, Prod.mk.injEq, he x.1 z.1, he y.2 z.2,
      ← ite_and]
    congr 1
    exact propext (by tauto)
  simp [hx, ite_and]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Finset

variable {F : Type*} [Field F] {X Y Z O : Type} {m n r : ℕ}

def Slots (M : Z → X → Y → F) (r m : ℕ) : Prop :=
  ∃ (a : Z ⊕ Fin r → Fin m → Product F X Y) (c : Z → Fin r → F), ∀ z x y,
    M z x y = (∑ j, (a (.inl z) j).apply x y) + ∑ l, c z l * ∑ j, (a (.inr l) j).apply x y

def matrix (F : Type*) [Field F] (i j k : ℕ) (z : Pos i j) (x : Pos i k) (y : Pos k j) :=
  if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then (1 : F) else 0

def signal (a : Fin m → Product F X Y) (z : Pos n n) (x : Fin n × X) (y : Fin n × Y) : F :=
  if x.1 = z.1 ∧ y.1 = z.2 then ∑ j, (a j).apply x.2 y.2 else 0

private theorem signal_private (a : Fin m → Product F X Y) (h : PrivateProducts F n n m r) :
    Private (signal (n := n) a) r := by
  obtain ⟨p, q, c, he⟩ := h
  let lift (b : Product F (Pos n m) (Pos m n)) : Product F (Fin n × X) (Fin n × Y) :=
    ⟨fun x => ∑ i, (a i).left x.2 * b.left (x.1, i),
     fun y => ∑ j, (a j).right y.2 * b.right (j, y.1)⟩
  have eqn (b) (x y) : (lift b).apply x y =
      ∑ i, ∑ j, (a i).left x.2 * (a j).right y.2 * b.apply (x.1, i) (j, y.1) := by
    simp only [Product.apply, lift, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨lift ∘ p, lift ∘ q, c, fun z x y => ?_⟩
  have target : signal a z x y = ∑ i, ∑ j, (a i).left x.2 * (a j).right y.2 *
      matrix F n n m z (x.1, i) (j, y.1) := by
    by_cases h₁ : x.1 = z.1 <;> by_cases h₂ : y.1 = z.2 <;>
      simp [signal, matrix, h₁, h₂, mul_ite, Product.apply]
  change ∀ z x y, matrix F n n m z x y = _ at he
  rw [target]
  simp only [Function.comp_apply, eqn, he, mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm (s := (univ : Finset (Fin r)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset (Fin r)))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem shared [Fintype Z] [Fintype O]
    (T : Z ⊕ Fin r → O → X → Y → F) (c : Z → Fin r → F) (h : ∀ i, Private (T i) m) :
    Private (fun (p : Z × O) x y => T (.inl p.1) p.2 x y + ∑ j, c p.1 j * T (.inr j) p.2 x y)
      ((Fintype.card Z + r) * m + r * Fintype.card O) := by
  choose a b d he using h
  let E := ((Z ⊕ Fin r) × Fin m) ⊕ (Fin r × O)
  let B : E → Product F X Y := Sum.elim (fun p => b p.1 p.2) (fun p => a (.inr p.1) p.2)
  let W := Submodule.span F (Set.range fun l => (B l).apply)
  have hb i z : T i z - (a i z).apply ∈ W := by
    have h' : T i z - (a i z).apply = ∑ l, d i z l • (b i l).apply := by
      funext x y
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, he, add_sub_cancel_left]
    rw [h']
    exact W.sum_mem fun l _ => W.smul_mem _ (Submodule.subset_span ⟨.inl (i, l), rfl⟩)
  have ha i z : T (.inr i) z ∈ W := by
    have hh : (a (.inr i) z).apply ∈ W := Submodule.subset_span ⟨.inr (i, z), rfl⟩
    simpa using W.add_mem (hb (.inr i) z) hh
  rw [show (Fintype.card Z + r) * m + r * Fintype.card O = Fintype.card E by simp [E]]
  refine private_of_span _ (fun z => a (.inl z.1) z.2) B ?_
  intro z
  have hs : (∑ j, c z.1 j • T (.inr j) z.2) ∈ W := W.sum_mem fun j _ => W.smul_mem _ (ha j z.2)
  convert W.add_mem (hb (.inl z.1) z.2) hs using 1
  funext x y
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem Slots.enlarge {i j k p b e : ℕ} (h : Slots (matrix F i j k) e p)
    (hb : PrivateProducts F b b p r) :
    PrivateProducts F (i * b) (j * b) k ((i * j + e) * r + e * (b * b)) := by
  obtain ⟨a, c, he⟩ := h
  have hs := shared (fun t => signal (n := b) (a t)) c (fun t => signal_private (a t) hb)
  let I : Fin (i * b) ≃ Pos i b := finProdFinEquiv.symm
  let J : Fin (j * b) ≃ Pos j b := finProdFinEquiv.symm
  let x (p : Pos (i * b) k) := ((I p.1).2, (I p.1).1, p.2)
  let y (p : Pos k (j * b)) := ((J p.2).2, p.1, (J p.2).1)
  let z (p : Pos (i * b) (j * b)) := (((I p.1).1, (J p.2).1), ((I p.1).2, (J p.2).2))
  have hh := hs.pull x y z
  simp only [Pos, Fintype.card_prod, Fintype.card_fin] at hh
  unfold PrivateProducts
  convert hh using 1
  funext w u v
  have hi (p q : Fin (i * b)) := (I.injective.eq_iff (a := p) (b := q)).symm.trans Prod.ext_iff
  have hj (p q : Fin (j * b)) := (J.injective.eq_iff (a := p) (b := q)).symm.trans Prod.ext_iff
  simp only [signal, x, y, z, hi u.1 w.1, hj v.2 w.2]
  by_cases ht : (I u.1).2 = (I w.1).2 ∧ (J v.2).2 = (J w.2).2
  · simp only [ht.1, ht.2, and_true, ↓reduceIte]
    exact he ((I w.1).1, (J w.2).1) ((I u.1).1, u.2) (v.1, (J v.2).1)
  · simp only [ite_eq_right ht, mul_zero, sum_const_zero, add_zero]
    apply ite_eq_right
    tauto

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open scoped Classical

variable {F : Type*} [Field F] {i j k r : ℕ}

theorem PrivateProducts.repeat (h : PrivateProducts F i j k r) (a b : ℕ) :
    PrivateProducts F (a * i) (b * j) k (a * b * r) := by
  obtain ⟨p, q, c, he⟩ := h
  let I : Fin (a * i) ≃ Pos a i := finProdFinEquiv.symm
  let J : Fin (b * j) ≃ Pos b j := finProdFinEquiv.symm
  let z (p : Pos (a * i) (b * j)) := ((I p.1).2, (J p.2).2)
  let g (p : Pos (a * i) (b * j)) := ((I p.1).1, (J p.2).1)
  let x (p : Pos (a * i) k) := ((I p.1).2, p.2)
  let y (p : Pos k (b * j)) := (p.1, (J p.2).2)
  let lift (s : Pos a b) (t : Product F (Pos i k) (Pos k j)) : Product F (Pos (a * i) k) (Pos k (b * j)) :=
    ⟨fun u => if (I u.1).1 = s.1 then t.left (x u) else 0,
     fun v => if (J v.2).1 = s.2 then t.right (y v) else 0⟩
  let E := Pos a b × Fin r
  let e := (Equiv.prodCongr (finProdFinEquiv (m := a) (n := b)) (Equiv.refl (Fin r))).trans
    finProdFinEquiv
  refine ⟨fun w => lift (g w) (p (z w)), fun l => lift (e.symm l).1 (q (e.symm l).2),
    fun w l => if (e.symm l).1 = g w then c (z w) (e.symm l).2 else 0, ?_⟩
  intro w u v
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.symm_apply_apply, ite_mul, zero_mul, Fintype.sum_ite_eq']
  have hi (p q : Fin (a * i)) := (I.injective.eq_iff (a := p) (b := q)).symm.trans Prod.ext_iff
  have hj (p q : Fin (b * j)) := (J.injective.eq_iff (a := p) (b := q)).symm.trans Prod.ext_iff
  simp only [hi u.1 w.1, hj v.2 w.2]
  by_cases hu : (I u.1).1 = (I w.1).1
  · by_cases hv : (J v.2).1 = (J w.2).1
    · simpa only [lift, g, x, y, z, Product.apply, hu, hv, true_and, ↓reduceIte] using he (z w) (x u) (y v)
    · simp [lift, g, Product.apply, hv]
  · simp [lift, g, Product.apply, hu]

theorem PrivateProducts.cover (h : PrivateProducts F i j k r) {I J K : ℕ}
    (hi : 0 < i) (hi' : i ≤ I) (hj : 0 < j) (hj' : j ≤ J) (hk : K ≤ k) :
    ∃ R, PrivateProducts F I J K R ∧ R * (i * j) ≤ 4 * (I * J) * r := by
  have round (i I : ℕ) (hi : 0 < i) (hi' : i ≤ I) :
      ∃ m, I ≤ m * i ∧ m * i ≤ 2 * I := by
    refine ⟨I / i + 1, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      have := Nat.mod_lt I hi
      have := Nat.mod_add_div' I i
      omega
    · rw [Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self I i
      omega
  obtain ⟨a, ha, ha'⟩ := round i I hi hi'
  obtain ⟨b, hb, hb'⟩ := round j J hj hj'
  refine ⟨a * b * r, (h.repeat a b).cut ha hb hk, ?_⟩
  calc
    _ = (a * i) * (b * j) * r := by ring
    _ ≤ (2 * I) * (2 * J) * r := by gcongr
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Filter

variable {F : Type*} [Field F] {x y z b : ℝ}

theorem PrivateProducts.map {K : Type*} [Field K] (f : K →+* F) {i j k r : ℕ}
    (h : PrivateProducts K i j k r) : PrivateProducts F i j k r := by
  obtain ⟨p, q, c, he⟩ := h
  let lift (a : Product K (Pos i k) (Pos k j)) : Product F _ _ := ⟨f ∘ a.left, f ∘ a.right⟩
  refine ⟨lift ∘ p, lift ∘ q, fun t u => f (c t u), fun t u v => ?_⟩
  simpa only [Function.comp_apply, lift, Product.apply, apply_ite f, map_zero, map_one,
    map_add, map_mul, map_sum] using congrArg f (he t u v)

private theorem between {θ φ : ℝ} (hb : 1 < b) (hθ : 0 < θ) (hφ : θ < φ) (n₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ n ≥ n₀, (m : ℝ) ^ θ ≤ b ^ n ∧ b ^ n ≤ (m : ℝ) ^ φ := by
  have h₁ := (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have h₂ := (tendsto_rpow_atTop (sub_pos.mpr hφ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, h₁.eventually_ge_atTop (b ^ n₀),
    h₂.eventually_ge_atTop b] with m hm hmn hmg
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (Real.one_le_rpow hm' hθ.le) hb
  refine ⟨n + 1, ?_, hn'.le, ?_⟩
  · by_contra! hlt
    exact hn'.not_ge ((pow_le_pow_right₀ hb.le hlt.le).trans hmn)
  · rw [pow_succ, show φ = θ + (φ - θ) by ring, Real.rpow_add (by positivity)]
    exact mul_le_mul hn hmg (by positivity) (by positivity)

theorem fill {X Y Z θ φ δ : ℝ} (hb : 1 < b) (hθ : 0 < θ) (hφ : θ < φ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hx : φ * X ≤ x) (hy : φ * Y ≤ y) (hz : z ≤ θ * Z) (hδ : δ ≤ θ / 4)
    (h : ∀ᶠ n : ℕ in atTop, ∃ i j k r : ℕ, 0 < i ∧ 0 < j ∧ (i : ℝ) ≤ (b ^ n) ^ X ∧
      (j : ℝ) ≤ (b ^ n) ^ Y ∧ (b ^ n) ^ Z ≤ k ∧ (r : ℝ) * (b ^ n) ^ (1 / 4 : ℝ) ≤ 3 * i * j ∧ PrivateProducts F i j k r) :
    ∀ᶠ m : ℕ in atTop, ∃ r : ℕ, PrivateProducts F (side m x) (side m y) (side m z) r ∧
      (r : ℝ) ≤ 12 * side m x * side m y * (m : ℝ) ^ (-δ) := by
  obtain ⟨n₀, hn⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop 1, between hb hθ hφ n₀] with m hm hseq
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨n, h₀, hlo, hhi⟩ := hseq
  obtain ⟨i, j, k, r, hi, hj, hI, hJ, hK, hr, hp⟩ := hn n h₀
  have outer {i : ℕ} {a A : ℝ} (ha : 0 ≤ A) (ha' : φ * A ≤ a) (hs : (i : ℝ) ≤ (b ^ n) ^ A) :
      i ≤ side m a := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (i : ℝ) ≤ ((m : ℝ) ^ φ) ^ A := hs.trans (Real.rpow_le_rpow (by positivity) hhi ha)
      _ ≤ (m : ℝ) ^ a := by rw [← Real.rpow_mul (by positivity)]; gcongr
      _ ≤ _ := Nat.le_ceil _
  have inner {a A : ℝ} (ha : 0 ≤ A) (ha' : a ≤ θ * A) : (m : ℝ) ^ a ≤ (b ^ n) ^ A := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le hm' ha')
    rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hlo ha
  have hk : side m z ≤ k := Nat.ceil_le.mpr ((inner hZ hz).trans hK)
  obtain ⟨R, hR, he⟩ := hp.cover hi (outer hX hx hI) hj (outer hY hy hJ) hk
  refine ⟨R, hR, ?_⟩
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (i : ℝ) * j by positivity)
  have he' : (R : ℝ) * ((i : ℝ) * j) ≤ 4 * ((side m x : ℝ) * side m y) * r := by exact_mod_cast he
  have ht : (m : ℝ) ^ δ ≤ (b ^ n) ^ (1 / 4 : ℝ) := inner (by norm_num) (by linarith)
  calc
    _ = (R : ℝ) * ((i : ℝ) * j) * (m : ℝ) ^ δ := by ring
    _ ≤ (4 * ((side m x : ℝ) * side m y) * r) * (b ^ n) ^ (1 / 4 : ℝ) := by gcongr
    _ ≤ 4 * ((side m x : ℝ) * side m y) * (3 * i * j) := by rw [mul_assoc]; gcongr
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Finset
open scoped Classical

variable {O E : Type} {m n : ℕ}

def changes (p : Fin m → O ⊕ E) : ℕ := #{i | (p i).isRight}

abbrev Errors (O E : Type) (m n : ℕ) := {p : Fin m → O ⊕ E // n ≤ changes p}

variable [Fintype O] [Fintype E]

theorem error_count (b n : ℕ) (h : 2 ^ (b + 1) * Fintype.card E ≤ Fintype.card O) :
    2 ^ n * Fintype.card (Errors O E (b * n) n) ≤ Fintype.card O ^ (b * n) := by
  let q := 2 ^ (b + 1)
  let w (p : O ⊕ E) := if p.isRight then q else 1
  have hw (p : Fin (b * n) → O ⊕ E) : q ^ changes p = ∏ i, w (p i) := by
    simp [w, changes, prod_ite]
  have hs : ∑ p, w p ≤ 2 * Fintype.card O := by
    rw [Fintype.sum_sum_type]
    simp [w]
    change q * Fintype.card E ≤ Fintype.card O at h
    linarith
  have he : Fintype.card (Errors O E (b * n) n) * q ^ n ≤ (2 * Fintype.card O) ^ (b * n) := by
    rw [Fintype.card_subtype]
    calc
      _ = ∑ _ ∈ (univ : Finset (Fin (b * n) → O ⊕ E)).filter (fun p => n ≤ changes p), q ^ n := by simp
      _ ≤ ∑ p ∈ univ.filter (fun p : Fin (b * n) → O ⊕ E => n ≤ changes p), ∏ i, w (p i) := by
        apply sum_le_sum
        intro p hp
        rw [← hw]
        exact pow_le_pow_right₀ (one_le_pow₀ (by decide)) (mem_filter.mp hp).2
      _ ≤ ∑ p : Fin (b * n) → O ⊕ E, ∏ i, w (p i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = (∑ p, w p) ^ (b * n) := (Fintype.sum_pow _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left hs _
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ (b * n)) _ (by positivity)
  simp only [q, pow_succ, mul_pow, ← pow_mul] at he
  simpa only [mul_comm, mul_left_comm, mul_assoc] using he

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Finset
open scoped Classical

variable (F : Type*) [Field F] {V : Type*} [CommRing V] [Algebra F V]
    {O E C : Type} [Fintype C] {m n : ℕ}
    (f : Fin m → O ⊕ E → V) (o : Fin m → O) (e : Fin m → C → E)

def raw (p : Fin m → O ⊕ E) := ∏ i, f i (p i)

def errors (i : Fin m) := ∑ j, f i (.inr (e i j))

def layer (s : Finset (Fin m)) :=
  ∏ i, if i ∈ s then errors f e i else f i (.inl (o i)) - errors f e i

private theorem layer_high (s : Finset (Fin m)) (hs : n ≤ s.card) :
    layer f o e s ∈ Submodule.span F (Set.range fun p : Errors O E m n => raw f p.val) := by
  let W := Submodule.span F (Set.range fun p : Errors O E m n => raw f p.val)
  let t (i : Fin m) (c : Option C) : O ⊕ E := c.elim (.inl (o i)) (fun j => .inr (e i j))
  let a (i : Fin m) (c : Option C) : F :=
    if i ∈ s then if c.isSome then 1 else 0 else if c.isSome then -1 else 1
  have he (i) : (if i ∈ s then errors f e i else f i (.inl (o i)) - errors f e i) =
      ∑ c, a i c • f i (t i c) := by
    by_cases h : i ∈ s <;> simp [a, t, h, Fintype.sum_option, errors, sub_eq_add_neg]
  unfold layer
  simp_rw [he]
  rw [Fintype.prod_sum]
  apply Submodule.sum_mem
  intro p _
  have he : (∏ i, a i (p i) • f i (t i (p i))) =
      (∏ i, a i (p i)) • raw f (fun i => t i (p i)) := by
    simp only [Algebra.smul_def, prod_mul_distrib, map_prod, raw]
  rw [he]
  by_cases h : ∏ i, a i (p i) = 0
  · simp [h]
  have hp : n ≤ changes (fun i => t i (p i)) := by
    refine hs.trans (card_le_card ?_)
    intro i hi
    have hv := prod_ne_zero_iff.mp h i (mem_univ _)
    cases hh : p i
    · simp [a, hi, hh] at hv
    · simp [t, hh]
  exact W.smul_mem _ (Submodule.subset_span ⟨⟨_, hp⟩, rfl⟩)

theorem middle_layers (hz : ∀ s : Finset (Fin m), s.Nonempty → s.card < n → layer f o e s = 0) :
    layer f o e ∅ - raw f (fun i => .inl (o i)) ∈
      Submodule.span F (Set.range fun p : Errors O E m n => raw f p.val) := by
  let W := Submodule.span F (Set.range fun p : Errors O E m n => raw f p.val)
  have he : raw f (fun i => .inl (o i)) = ∑ s, layer f o e s := by
    rw [show raw f (fun i => .inl (o i)) =
        ∏ i, (errors f e i + (f i (.inl (o i)) - errors f e i)) by simp [raw]]
    rw [Fintype.prod_add]
    apply sum_congr rfl
    intro s _
    simp [layer, prod_ite, compl_eq_univ_sdiff, sdiff_eq_filter]
  rw [he, ← add_sum_erase _ _ (mem_univ ∅), sub_add_cancel_left]
  apply W.neg_mem
  apply W.sum_mem
  intro s hs
  rcases lt_or_ge s.card n with h | h
  · rw [hz s (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1) h]
    exact W.zero_mem
  · exact layer_high F f o e s h

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Finset
open scoped Classical

variable {G A H E C : Type} {F : Type*} [Field F] [Fintype C] {m n k : ℕ}

private abbrev InFromShell (G A : Type) (m k : ℕ) := Port (Fin m → G) (Fin m → A) (Fin k)
private abbrev OutputFromShell (G A : Type) (m : ℕ) := Out (Fin m → G) (Fin m → A)

private def out (z : OutputFromShell G A m) (i : Fin m) : Out G A := (z.1 i, z.2.1 i, z.2.2 i)

variable (c : (Fin m → G) → Fin k → Fin m → H)

private def read (x : InFromShell G A m k) (i : Fin m) : Port G A H :=
  (x.1 i, x.2.1 i, c x.1 x.2.2 i)

private def Separates := ∀ x a y d, (x, a) ≠ (y, d) →
  n ≤ hammingDist (fun i => (x i, c x a i)) (fun i => (y i, c y d i))

private theorem agreement (h : Separates (n := n) c) {x y : InFromShell G A m k} {s : Finset (Fin m)}
    (hs : s.card < n) (he : ∀ i ∉ s, (read c x i).1 = (read c y i).1 ∧
      (read c x i).2.2 = (read c y i).2.2) : x.1 = y.1 ∧ x.2.2 = y.2.2 := by
  apply Prod.mk.inj
  by_contra hne
  apply hs.not_ge
  refine (h _ _ _ _ hne).trans (card_le_card ?_)
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (Prod.ext (he i hn).1 (he i hn).2)

variable (S : Seed F G A H E C)

private def one (t : Out G A ⊕ E) := t.elim S.main S.extra

private def signalFromShell (i : Fin m) (t : Out G A ⊕ E) (x y : InFromShell G A m k) :=
  (one S t).apply (read c x i) (read c y i)

private def wordProduct (t : Fin m → Out G A ⊕ E) : Product F (InFromShell G A m k) (InFromShell G A m k) :=
  ⟨fun x => ∏ i, (one S (t i)).left (read c x i), fun y => ∏ i, (one S (t i)).right (read c y i)⟩

private theorem word_apply (t) : (wordProduct c S t).apply = raw (signalFromShell c S) t := by
  funext x y
  simp only [Product.apply, wordProduct, raw, Finset.prod_apply, signalFromShell, prod_mul_distrib]

private def fixups (z : OutputFromShell G A m) := fun i => S.code (out z i)

private theorem layer_eq (s : Finset (Fin m)) (z : OutputFromShell G A m) (x y : InFromShell G A m k) :
    layer (signalFromShell c S) (out z) (fixups S z) s x y =
    ∏ i, if i ∈ s then ∑ t, (S.extra (fixups S z i t)).apply (read c x i) (read c y i)
      else batch F G A H (out z i) (read c x i) (read c y i) := by
  simp only [layer, Finset.prod_apply]
  apply prod_congr rfl
  intro i _
  by_cases he : i ∈ s <;> simp [he, errors, Finset.sum_apply, signalFromShell, one, fixups, S.eqn]

private theorem middle_zero (h : Separates (n := n) c) (z : OutputFromShell G A m) (s : Finset (Fin m))
    (hs : s.Nonempty) (hs' : s.card < n) : layer (signalFromShell c S) (out z) (fixups S z) s = 0 := by
  funext x y
  simp only [Pi.zero_apply, layer_eq]
  by_contra hn
  have hv i := prod_ne_zero_iff.mp hn i (mem_univ _)
  obtain ⟨hg, hk⟩ := agreement c h (x := x) (y := y) hs' (by
    intro i hi
    have ht := hv i
    simp only [ite_eq_right hi, batch, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at ht
    exact ⟨ht.1.trans ht.2.1.symm, ht.2.2.2.2⟩)
  obtain ⟨i, hi⟩ := hs
  have he := hv i
  rw [ite_eq_left hi] at he
  apply he
  apply sum_eq_zero
  intro t _
  apply S.aligned
  · simp [read, hg]
  · simp [read, hg, hk]

private theorem empty_layer (hn : 0 < n) (h : Separates (n := n) c) (z : OutputFromShell G A m) :
    layer (signalFromShell c S) (out z) (fixups S z) ∅ = batch F (Fin m → G) (Fin m → A) (Fin k) z := by
  funext x y
  simp only [layer_eq, notMem_empty, ↓reduceIte, batch, Fintype.prod_ite_zero, prod_const_one]
  congr 1
  apply propext
  constructor
  · intro he
    have hg := agreement c h (x := x) (y := y) (s := ∅) hn (fun i _ =>
      ⟨(he i).1.trans (he i).2.1.symm, (he i).2.2.2.2⟩)
    exact ⟨funext fun i => (he i).1, funext fun i => (he i).2.1, funext fun i => (he i).2.2.1,
      funext fun i => (he i).2.2.2.1, hg.2⟩
  · rintro ⟨hg, hg', ha, ha', hk⟩ i
    simp [read, out, hg, hg', ha, ha', hk]

theorem Seed.amplify [Fintype G] [Fintype A] [Fintype E] [Fintype H] {b k n : ℕ}
    (S : Seed F G A H E C) (hb : 0 < b)
    (hgap : 2 ^ b * Fintype.card G * Fintype.card H * k < Fintype.card H ^ b)
    (herr : 2 ^ (b + 1) * Fintype.card E ≤ Fintype.card (Out G A)) (hn : 0 < n) :
    ∃ r, 2 ^ n * r ≤ Fintype.card (Out G A) ^ (b * n) ∧
      Private (batch F (Fin (b * n) → G) (Fin (b * n) → A) (Fin (k ^ n))) r := by
  obtain ⟨c, hc⟩ := Interior.code hb hgap hn
  refine ⟨_, error_count _ _ herr, ?_⟩
  refine private_of_span _ (fun z => wordProduct c S (fun i => .inl (out z i)))
    (fun t : Errors (Out G A) E (b * n) n => wordProduct c S t.val) ?_
  intro z
  simp_rw [word_apply, ← empty_layer c S hn hc z]
  exact middle_layers F _ _ _ (middle_zero c S hc z)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end
end
