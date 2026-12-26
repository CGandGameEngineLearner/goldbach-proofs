import Conjectures.TriangleLogSaving.Ra01.RowBound
import Conjectures.TriangleLogSaving.Ra01.Incidence

/-! The first two moments of the number of ordered edges directed
out of the center set. We sum over edges before evaluating the two
moments, so the certificates require only the degree sequence. -/

namespace RAOne
open Finset Ra05Graph
open scoped Classical

variable {n k : ℕ} (G : Fin n → Fin n → Bool)

def mass : ℤ := ∑ i, degZ G i
def energy : ℤ := ∑ i, degZ G i ^ 2
def edgeSum (F : Fin n → Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, gVal G i j * F i j

lemma edge_congr (hI : ∀ i, G i i = false)
    {F H : Fin n → Fin n → ℤ}
    (h : ∀ i j, i ≠ j → G i j = true → F i j = H i j) : edgeSum G F = edgeSum G H := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    rw [gVal_self G hI, zero_mul, zero_mul]
  cases e : G i j
  · simp [gVal, e]
  · rw [h i j hij e]

lemma edge_add (F H : Fin n → Fin n → ℤ) :
    edgeSum G (fun i j => F i j + H i j) = edgeSum G F + edgeSum G H := by
  simp only [edgeSum, mul_add, sum_add_distrib]

lemma edge_sub (F H : Fin n → Fin n → ℤ) :
    edgeSum G (fun i j => F i j - H i j) = edgeSum G F - edgeSum G H := by
  simp only [edgeSum, mul_sub, sum_sub_distrib]

lemma edge_mul (v : ℤ) (F : Fin n → Fin n → ℤ) :
    edgeSum G (fun i j => v * F i j) = v * edgeSum G F := by
  simp only [edgeSum, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma edge_const (v : ℤ) :
    edgeSum G (fun _ _ => v) = mass G * v := by
  simp only [edgeSum, mass, degZ, sum_mul]

lemma edge_comm (hS : ∀ i j, G i j = G j i) (F : Fin n → Fin n → ℤ) :
    edgeSum G (fun i j => F j i) = edgeSum G F := by
  unfold edgeSum
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [gVal_symm G hS j i]

lemma edge_sum {α : Type} (S : Finset α) (F : α → Fin n → Fin n → ℤ) :
    (∑ x ∈ S, edgeSum G (F x)) = edgeSum G (fun i j => ∑ x ∈ S, F x i j) := by
  unfold edgeSum
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_sum]

lemma edge_fst (i : Fin n) :
    edgeSum G (fun a _ => samePt i a) = degZ G i := by
  simp only [edgeSum, samePt, mul_ite, mul_one, mul_zero, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ite_true, degZ]

lemma edge_snd (hS : ∀ i j, G i j = G j i) (i : Fin n) :
    edgeSum G (fun _ b => samePt i b) = degZ G i :=
  (edge_comm G hS (fun a _ => samePt i a)).trans (edge_fst G i)

lemma edge_both (i j : Fin n) :
    edgeSum G (fun a b => samePt i a * samePt j b) = gVal G i j := by
  simp only [edgeSum, samePt, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

lemma edge_rev (hS : ∀ i j, G i j = G j i) (i j : Fin n) :
    edgeSum G (fun a b => samePt i b * samePt j a) = gVal G i j :=
  (edge_comm G hS (fun a b => samePt i a * samePt j b)).trans (edge_both G i j)

lemma edge_degree :
    edgeSum G (fun i _ => degZ G i) = energy G := by
  unfold edgeSum energy
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, sq]
  rfl

lemma edge_hit (C : Finset (Fin n)) :
    edgeSum G (hit C) = (crossCount G C : ℤ) := by
  unfold edgeSum crossCount
  rw [Nat.cast_sum]
  have h (i : Fin n) : (∑ j, gVal G i j * hit C i j) =
      if i ∈ C then (outDeg G C i : ℤ) else 0 := by
    by_cases hi : i ∈ C
    · rw [ite_eq_left hi, outDeg, dW_cast_eq]
      have hC : univ \ C = univ.filter (fun j => j ∉ C) := by ext; simp
      rw [hC, sum_filter]
      simp [hit, hi]
    · simp [hit, hi]
  simp_rw [h]
  rw [← sum_filter]
  simp

def moment1 (n k : ℕ) (M : ℤ) := M * w2 n k
def moment2 (n k : ℕ) (M V : ℤ) :=
  M * (M * w4 n k + w2 n k - wL n k - wR n k + 2 * w4 n k) +
    (wL n k + wR n k - 4 * w4 n k) * V

lemma first_moment (hI : ∀ i, G i i = false) (hk : 1 ≤ k) :
    ∑ C ∈ parts n k, (crossCount G C : ℤ) = moment1 n k (mass G) := by
  simp_rw [← edge_hit]
  rw [edge_sum, moment1, ← edge_const]
  exact edge_congr G hI fun i j h _ => sum_hit hk h

lemma mixed_moment (hI : ∀ i, G i i = false) (hS : ∀ i j, G i j = G j i)
    (hk : 2 ≤ k) {i j : Fin n} (hij : i ≠ j) (hg : G i j = true) :
    ∑ C ∈ parts n k, hit C i j * (crossCount G C : ℤ) =
      mass G * w4 n k + w2 n k - wL n k - wR n k + 2 * w4 n k +
      (wL n k - 2 * w4 n k) * degZ G i + (wR n k - 2 * w4 n k) * degZ G j := by
  simp_rw [← edge_hit, ← edge_mul]
  rw [edge_sum]
  let P := fun a b =>
    w4 n k + (wL n k - w4 n k) * samePt i a + (wR n k - w4 n k) * samePt j b -
    w4 n k * samePt i b - w4 n k * samePt j a +
    (w2 n k - wL n k - wR n k + w4 n k) * (samePt i a * samePt j b) +
    w4 n k * (samePt i b * samePt j a)
  refine (edge_congr G hI (H := P) ?_).trans ?_
  · intro a b hab _
    rw [sum_hit_pair hk hij hab]
    unfold P
    ring
  · unfold P
    rw [edge_add, edge_add, edge_sub, edge_sub, edge_add, edge_add,
      edge_const, edge_mul, edge_mul, edge_mul, edge_mul, edge_mul, edge_mul,
      edge_fst, edge_snd G hS, edge_snd G hS, edge_fst, edge_both, edge_rev G hS]
    have h1 : gVal G i j = 1 := by simp [gVal,hg]
    rw [h1]
    ring

lemma second_moment (hI : ∀ i, G i i = false) (hS : ∀ i j, G i j = G j i)
    (hk : 2 ≤ k) :
    ∑ C ∈ parts n k, (crossCount G C : ℤ)^2 = moment2 n k (mass G) (energy G) := by
  have he (C : Finset (Fin n)) : (crossCount G C : ℤ)^2 =
      edgeSum G (fun i j => hit C i j * (crossCount G C : ℤ)) := by
    rw [sq, ← edge_hit]
    symm
    simp_rw [mul_comm (hit C _ _)]
    exact edge_mul G _ _
  simp_rw [he]
  rw [edge_sum]
  refine (edge_congr G hI (fun i j hi hg => mixed_moment G hI hS hk hi hg)).trans ?_
  rw [edge_add, edge_add, edge_const, edge_mul, edge_mul, edge_degree,
    edge_comm G hS (fun i _ => degZ G i), edge_degree]
  unfold moment2
  ring

end RAOne
