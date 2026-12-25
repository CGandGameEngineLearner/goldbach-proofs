import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open Finset
theorem collatz_image_three_reads : (by
  classical
  exact (let K : ℝ → ℝ → Prop := fun δ M => ∃ r z G f ℓ : ℕ → ℝ, r 0 = M ∧ z 0 = M ∧ G 0 = 0 ∧ (∀ i : ℕ, 0 ≤ r i ∧ 0 ≤ z i ∧ 0 ≤ G i ∧ 0 ≤ f i ∧ 0 ≤ ℓ i) ∧ (let W : ℕ → ℝ := fun i => 1 - M + r i; let U : ℕ → ℝ := fun i => if i = 0 then δ else δ - 1.32 * M + 1.417 * r i + 0.268 * z i - 0.0019696 * G i; 0 ≤ U 2 ∧ ∀ i : ℕ, i < 2 → (W i - G i - f i) / 8 ≤ G (i + 1) ∧ G (i + 1) ≤ ℓ i + 0.128 * W i ∧ 0.0014 * f i + 0.000490 * ℓ i + 0.138 * r (i + 1) + 0.04135 * z (i + 1) ≤ U i ∧ ((G (i + 1) ≤ 0.21 ∧ 0.26 < 0.375 * W i - r i / 2 - ℓ i ∧ z i + 0.022 * W i + 0.585 * f i < 0.10) → 0.0014 * f i + 0.000490 * ℓ i + 0.2464 * r (i + 1) + 0.04135 * z (i + 1) ≤ U i)); ∀ δ M : ℝ, 0 ≤ M → M ≤ 1 / 20 → K δ M → 0.00003620 < δ)) := by
  classical
  dsimp only
  intro δ M hM hM' hk
  rcases hk with ⟨r,z,G,f,l,hr,hz,hG,hN,hU,hs⟩
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  norm_num [hr,hz,hG] at h0 h1 hU
  obtain ⟨a0,b0,c0,d0⟩ := h0
  obtain ⟨a1,b1,c1,d1⟩ := h1
  obtain ⟨nr0,nz0,nG0,nf0,nl0⟩ := hN 0
  obtain ⟨nr1,nz1,nG1,nf1,nl1⟩ := hN 1
  obtain ⟨nr2,nz2,nG2,nf2,nl2⟩ := hN 2
  by_contra! hd
  have hard0 := d0 (by linarith) (by linarith) (by linarith)
  have hard1 := d1 (by linarith) (by linarith) (by linarith)
  linarith
end

theorem Conjectures.Collatz.ImageThreeReads : (by
  classical
  exact (let K : ℝ → ℝ → Prop := fun δ M => ∃ r z G f ℓ : ℕ → ℝ, r 0 = M ∧ z 0 = M ∧ G 0 = 0 ∧ (∀ i : ℕ, 0 ≤ r i ∧ 0 ≤ z i ∧ 0 ≤ G i ∧ 0 ≤ f i ∧ 0 ≤ ℓ i) ∧ (let W : ℕ → ℝ := fun i => 1 - M + r i; let U : ℕ → ℝ := fun i => if i = 0 then δ else δ - 1.32 * M + 1.417 * r i + 0.268 * z i - 0.0019696 * G i; 0 ≤ U 2 ∧ ∀ i : ℕ, i < 2 → (W i - G i - f i) / 8 ≤ G (i + 1) ∧ G (i + 1) ≤ ℓ i + 0.128 * W i ∧ 0.0014 * f i + 0.000490 * ℓ i + 0.138 * r (i + 1) + 0.04135 * z (i + 1) ≤ U i ∧ ((G (i + 1) ≤ 0.21 ∧ 0.26 < 0.375 * W i - r i / 2 - ℓ i ∧ z i + 0.022 * W i + 0.585 * f i < 0.10) → 0.0014 * f i + 0.000490 * ℓ i + 0.2464 * r (i + 1) + 0.04135 * z (i + 1) ≤ U i)); ∀ δ M : ℝ, 0 ≤ M → M ≤ 1 / 20 → K δ M → 0.00003620 < δ)) := by
  exact collatz_image_three_reads
