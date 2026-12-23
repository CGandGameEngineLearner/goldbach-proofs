import Conjectures.TriangleLogSaving.Mbr10.RowMove

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset
open scoped Classical
noncomputable section
namespace MBR

variable {δ : Type} [Fintype δ]

def Bounded (A : δ → δ → ℝ) (R : ℝ) := ∀ u, sumSq (mv A u) ≤ R * sumSq u

theorem weak_op {P : ℝ} (hp : 0 < P) (A : δ → δ → ℝ)
    (h : ∀ u v, |bilinear A u v| ≤ P*(sumSq u+sumSq v)) : Bounded A (4*P^2) := by
  intro v
  let u (i : δ) := mv A v i / (2*P)
  have hh := (le_abs_self _).trans (h u v)
  have h₁ : (2*P) * bilinear A u v = sumSq (mv A v) := by
    rw [bilinear,sumSq,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold u
    field_simp
  have h₂ : (4*P^2)*sumSq u = sumSq (mv A v) := by
    rw [sumSq,sumSq,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold u
    field_simp
    <;> ring
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,h₁,h₂]

def SymmetricForm (A : δ → δ → ℝ) := ∀ u v, bilinear A u v = bilinear A v u

namespace Kernel
open Clusters
variable {ι : Type} [DecidableEq ι] {K n : ℕ} {a B : ℝ} {z : ι → ℝ} {x : ι → Act → ℝ}
  {D U : Finset ι}

def power (B : ℝ) := 45 * Beta.bound * B^2
def op (B : ℝ) := 4 * power B ^ 2

theorem power_pos (hb : 0 < B) : 0 < power B := by
  have := Beta.bound_pos
  unfold power
  positivity

theorem op_pos (hb : 0 < B) : 0 < op B := by
  have := power_pos hb
  unfold op
  positivity

theorem symmetric (hK : 2 ≤ K) (g : Groups (ht K) B (width a) z D n) (hu : D ⊆ U)
    (x : ι → Act → ℝ) (b : Bool) :
    SymmetricForm (blockMatrix (matrix (ht K) x) b g.rows (scale K)) := by
  intro u v
  have hn := (scale_pos hK).ne'
  have hh (j : Fin n) := (g.sub j).trans hu
  apply mul_left_cancel₀ hn
  rw [←vary_pair hh b _ u v hn,←vary_pair hh b _ v u hn]
  exact value2_swap U (kernel_symm _ _) _ _

theorem operator (hK : 2 ≤ K) (hb : 0 < B)
    (g : Groups (ht K) B (width a) z D n) (hu : D ⊆ U)
    (hc : Controlled K B U x) (b : Bool) :
    Bounded (blockMatrix (matrix (ht K) x) b g.rows (scale K)) (op B) := by
  apply weak_op (power_pos hb)
  intro u v
  have hs := scale_pos hK
  have hL := log_pos (ht_gt hK)
  have hp := Beta.bound_pos
  have hh (j : Fin n) := (g.sub j).trans hu
  apply le_of_mul_le_mul_left _ hs
  rw [←abs_of_pos hs,←abs_mul,abs_of_pos hs,←vary_pair hh b _ u v hs.ne']
  apply (control_bound hK hb hc _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (vary_cost g hu b u) (vary_cost g hu b v))
    (show 0 ≤ Beta.bound*((K:ℝ)*(15*(B*log (ht K)))) by positivity)).trans_eq
  unfold power scale
  ring

end Kernel
end MBR
end
