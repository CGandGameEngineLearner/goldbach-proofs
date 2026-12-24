import Conjectures.CenterManuscripts.GoelMatrixDecision.M02Observation

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Matrix
open scoped Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem orbit_sum (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (v : ι → ℤ) (w : κ → ℤ) (n : ℕ) :
    orbit (fromBlocks A 0 0 B) (Sum.elim v w) n =
      Sum.elim (orbit A v n) (orbit B w n) := by
  simp [orbit, fromBlocks_diagonal_pow, fromBlocks_mulVec, Function.comp_def]

def tensor (v : ι → ℤ) (w : κ → ℤ) := fun i : ι × κ ↦ v i.1 * w i.2

omit [DecidableEq ι] [DecidableEq κ] in
theorem dot_tensor (v x : ι → ℤ) (w y : κ → ℤ) :
    tensor v w ⬝ᵥ tensor x y = (v ⬝ᵥ x) * (w ⬝ᵥ y) := by
  simp only [dotProduct, tensor, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem orbit_tensor (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (v : ι → ℤ) (w : κ → ℤ) (n : ℕ) :
    orbit (A ⊗ₖ B) (tensor v w) n = tensor (orbit A v n) (orbit B w n) := by
  induction n with
  | zero => simp only [orbit_zero]
  | succ n ih =>
    simp only [orbit_succ, ih]
    funext i
    exact dot_tensor (A i.1) (orbit A v n) (B i.2) (orbit B w n)

variable {d e H B : ℕ} {u f : ℕ → ℤ}

theorem Realized.neg (h : Realized d H u) : Realized d H (fun n ↦ -u n) := by
  obtain ⟨α, _, _, A, v, w, hd, ha, hv, hw, eq⟩ := h
  exact ⟨α, _, _, A, v, -w, hd, ha, hv, fun i ↦ by simpa using hw i,
    fun n ↦ by dsimp only; rw [eq, neg_dotProduct]⟩

theorem Realized.add (h : Realized d H u) (g : Realized e B f) :
    Realized (d+e) (H+B) (fun n ↦ u n + f n) := by
  obtain ⟨α, _, _, A, v, w, hd, ha, hv, hw, eq⟩ := h
  obtain ⟨β, _, _, C, x, y, he, hc, hx, hy, eq'⟩ := g
  refine ⟨α ⊕ β, inferInstance, inferInstance, fromBlocks A 0 0 C, Sum.elim v x, Sum.elim w y,
    by rw [Fintype.card_sum]; omega, ?_, ?_, ?_, ?_⟩
  · rintro (i|i) (j|j)
    · exact (ha i j).trans le_self_add
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (hc i j).trans le_add_self
  · rintro (i|i)
    · exact (hv i).trans le_self_add
    · exact (hx i).trans le_add_self
  · rintro (i|i)
    · exact (hw i).trans le_self_add
    · exact (hy i).trans le_add_self
  · intro n
    dsimp only
    rw [orbit_sum, eq, eq']
    simp [dotProduct, Fintype.sum_sum_type]

theorem Realized.sub (h : Realized d H u) (g : Realized e B f) :
    Realized (d+e) (H+B) (fun n ↦ u n - f n) :=
  (h.add g.neg).of_eq fun _ ↦ (sub_eq_add_neg ..).symm

theorem Realized.mul (h : Realized d H u) (g : Realized e B f) :
    Realized (d*e) (H*B) (fun n ↦ u n * f n) := by
  obtain ⟨α, _, _, A, v, w, hd, ha, hv, hw, eq⟩ := h
  obtain ⟨β, _, _, C, x, y, he, hc, hx, hy, eq'⟩ := g
  refine ⟨α × β, inferInstance, inferInstance, A ⊗ₖ C, tensor v x, tensor w y,
    by rw [Fintype.card_prod]; exact Nat.mul_le_mul hd he, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩
    rw [kronecker_apply, Int.natAbs_mul]
    exact Nat.mul_le_mul (ha i k) (hc j l)
  · intro i
    rw [tensor, Int.natAbs_mul]
    exact Nat.mul_le_mul (hv _) (hx _)
  · intro i
    rw [tensor, Int.natAbs_mul]
    exact Nat.mul_le_mul (hw _) (hy _)
  · intro n
    dsimp only
    rw [orbit_tensor, dot_tensor, eq, eq']
end OrbitMeet
