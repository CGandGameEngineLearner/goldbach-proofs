import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring



theorem Conjectures.AiFoundations.ProbeReconstructionTransfer :
  (by
  classical
  exact ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K I J U V W M : Type) [Fintype I] [Fintype J]
    (T : K → E →ₗ[ℝ] F) (Q : (K → F) →ₗ[ℝ] E) (g L : ℝ),
    (∀ k x, ‖T k x‖ ≤ ‖x‖) →
    (∀ x, Q (fun k => T k x) = x) →
    (∀ (z : K → F) (r : ℝ), 0 ≤ r → (∀ k, ‖z k‖ ≤ r) → ‖Q z‖ ≤ g*r) →
    0 ≤ L →
    ∀ (A : M → U → I → ℝ) (D : M → V → I → ℝ)
      (B : M → W → I → ℝ) (C : M → W → J → ℝ)
      (c : M → U → ℝ) (t : M → W → ℝ), (∀ m i, 0 ≤ t m i) →
    ∀ (f : (V → F) → J → F),
    (∀ m (x : I → F) (r : ℝ), 0 ≤ r →
      (∀ u, ‖∑ i, A m u i • x i‖ ≤ c m u * r) →
      ∀ w, ‖(∑ i, B m w i • x i) -
        ∑ j, C m w j • f (fun v => ∑ i, D m v i • x i) j‖ ≤ L * t m w * r) →
    let h := fun (y : V → E) j => Q (fun k => f (fun v => T k (y v)) j)
    ∀ m (x : I → E) (r : ℝ), 0 ≤ r →
      (∀ u, ‖∑ i, A m u i • x i‖ ≤ c m u * r) →
      ∀ w, ‖(∑ i, B m w i • x i) -
        ∑ j, C m w j • h (fun v => ∑ i, D m v i • x i) j‖ ≤ g * L * t m w * r) := by
  classical
  intro E F _ _ _ _ K I J U V W M _ _ T Q g L ht hq hg hl A D B C c t hpos f hf h m x r hr hx w
  let y : V → E := fun v => ∑ i, D m v i • x i
  let z : J → K → F := fun j k => f (fun v => T k (y v)) j
  let b := ∑ i, B m w i • x i
  let e : K → F := (fun k => T k b) - ∑ j, C m w j • z j
  have coord (k : K) : ‖e k‖ ≤ L * t m w * r := by
    have hold (u : U) : ‖∑ i, A m u i • T k (x i)‖ ≤ c m u * r := by
      have h1 := (ht k _).trans (hx u)
      simpa only [map_sum, map_smul] using h1
    have h1 := hf m (fun i => T k (x i)) r hr hold w
    simpa only [e, b, z, y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul] using h1
  have he : Q e = b - ∑ j, C m w j • h y j := by
    dsimp only [e]
    rw [map_sub, hq, map_sum]
    simp only [map_smul, h, z]
  have est := hg e _ (mul_nonneg (mul_nonneg hl (hpos m w)) hr) coord
  rw [he, ← mul_assoc, ← mul_assoc] at est
  exact est
