import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Topology.Order.Compact
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/- AFSupport -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/Support.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

namespace AFEquality

open Set
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def support (K : ConvexBody E) (u : E →L[ℝ] ℝ) : ℝ :=
  sSup (u '' (K : Set E))

theorem le_support (K : ConvexBody E) (u : E →L[ℝ] ℝ) {x : E} (hx : x ∈ K) :
    u x ≤ support K u :=
  le_csSup (K.isCompact.bddAbove_image u.continuous.continuousOn) ⟨x, hx, rfl⟩

theorem support_le (K : ConvexBody E) (u : E →L[ℝ] ℝ) {b : ℝ} :
    support K u ≤ b ↔ ∀ x ∈ K, u x ≤ b := by
  refine ⟨fun h x hx => (le_support K u hx).trans h, fun h => ?_⟩
  apply csSup_le (K.nonempty.image u)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem support_attained (K : ConvexBody E) (u : E →L[ℝ] ℝ) :
    ∃ x ∈ K, u x = support K u := by
  obtain ⟨x, hx, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty u.continuous.continuousOn
  exact ⟨x, hx, le_antisymm (le_support K u hx) ((support_le K u).2 hmax)⟩

theorem support_add (K L : ConvexBody E) (u : E →L[ℝ] ℝ) :
    support (K + L) u = support K u + support L u := by
  apply le_antisymm
  · apply (support_le _ _).2
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    exact add_le_add (le_support K u hx) (le_support L u hy)
  · obtain ⟨x, hx, hK⟩ := support_attained K u
    obtain ⟨y, hy, hL⟩ := support_attained L u
    rw [← hK, ← hL, ← map_add]
    exact le_support _ u (Set.add_mem_add hx hy)

theorem mem_iff_le_support (K : ConvexBody E) (x : E) :
    x ∈ K ↔ ∀ u : E →L[ℝ] ℝ, u x ≤ support K u := by
  refine ⟨fun hx u => le_support K u hx, fun hall => ?_⟩
  by_contra hx
  obtain ⟨u, b, hK, hbx⟩ := geometric_hahn_banach_closed_point K.convex K.isCompact.isClosed hx
  exact hbx.not_ge <| (hall u).trans <| (support_le K u).2 fun y hy => (hK y hy).le

theorem support_injective : Function.Injective (support (E := E)) := by
  intro K L h
  apply SetLike.ext
  intro x
  rw [mem_iff_le_support, mem_iff_le_support, h]

end AFEquality
end

/- AFGeometry -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/Geometry.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open Set
open scoped RealInnerProductSpace Pointwise

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Body (n : ℕ) := ConvexBody (Space n)
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Space n) 1

variable {n : ℕ}

def pointBody (x : Space n) : Body n :=
  ⟨{x}, convex_singleton _, isCompact_singleton, singleton_nonempty _⟩

def ballBody (n : ℕ) : Body n :=
  ⟨Metric.closedBall 0 1, convex_closedBall _ _, isCompact_closedBall _ _,
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

def h (K : Body n) (u : Space n) : ℝ := support K (innerSL ℝ u)

theorem continuous_h (K : Body n) : Continuous (h K) :=
  K.isCompact.continuous_sSup (f := fun u x => ⟪u, x⟫) continuous_inner

def sphereSupport (K : Body n) : C(Sphere n, ℝ) :=
  ⟨fun u => h K u, (continuous_h K).comp continuous_subtype_val⟩

@[simp] theorem h_add (K L : Body n) (u : Space n) :
    h (K + L) u = h K u + h L u := support_add ..

@[simp] theorem h_point (x u : Space n) : h (pointBody x) u = ⟪u, x⟫ := by
  simp [h, support, pointBody, innerSL_apply_apply]

@[simp] theorem h_zero (u : Space n) : h (0 : Body n) u = 0 := by
  change h (pointBody 0) u = 0
  simp

theorem h_smul {a : ℝ} (ha : 0 ≤ a) (K : Body n) (u : Space n) :
    h (a • K) u = a * h K u := by
  let l := innerSL ℝ u
  apply le_antisymm
  · apply (support_le _ _).2
    rintro _ ⟨x, hx, rfl⟩
    simpa [h, l] using mul_le_mul_of_nonneg_left (le_support K l hx) ha
  · obtain ⟨x, hx, he⟩ := support_attained K l
    simpa [h, l, map_smul, ← he] using le_support (a • K) l (Set.smul_mem_smul_set hx)

@[simp] theorem h_unitBall (u : Sphere n) : h (ballBody n) u = 1 := by
  have hu : ‖(u : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  apply le_antisymm
  · apply (support_le _ _).2
    intro x hx
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    simpa [hu] using (real_inner_le_norm (u : Space n) x).trans
      (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))
  · simpa [h, innerSL_apply_apply, real_inner_self_eq_norm_sq, hu] using
      (le_support (ballBody n) (innerSL ℝ (u : Space n))
        (show (u : Space n) ∈ ballBody n from Metric.sphere_subset_closedBall u.property))

theorem sphereSupport_eqOn_closure {K L : Body n} {s : Set (Sphere n)} :
    EqOn (sphereSupport K) (sphereSupport L) (closure s) ↔
      EqOn (sphereSupport K) (sphereSupport L) s :=
  ⟨fun hKL => hKL.mono subset_closure,
    fun hKL => hKL.closure (sphereSupport K).continuous (sphereSupport L).continuous⟩

def exposedFace (K : Body n) (u : Space n) : Set (Space n) :=
  {x | x ∈ K ∧ ⟪u, x⟫ = h K u}

theorem exposedFace_nonempty (K : Body n) (u : Space n) : (exposedFace K u).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := support_attained K (innerSL ℝ u)
  exact ⟨x, hx, hmax⟩

def faceNormalCone (K : Body n) (u : Space n) : Set (Space n) :=
  {w | exposedFace K u ⊆ exposedFace K w}

def touchingCone (K : Body n) (u : Space n) : Set (Space n) :=
  ⋂₀ {F | Convex ℝ F ∧ IsExtreme ℝ (faceNormalCone K u) F ∧ u ∈ F}

theorem mem_touchingCone (K : Body n) (u : Space n) : u ∈ touchingCone K u :=
  fun _ hF => hF.2.2

def extremeDirections {m : ℕ} (C : Fin m → Body n) : Set (Sphere n) :=
  {u | ∀ I : Finset (Fin m), I.Nonempty →
    I.card ≤ Module.finrank ℝ (Submodule.span ℝ (touchingCone (∑ i ∈ I, C i) u))ᗮ}

end AFEquality
end
end

/- AFMixedVolume -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/MixedVolume.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open MeasureTheory
open scoped Pointwise NNReal

variable {n : ℕ}

def bodyVolume (K : Body n) : ℝ := volume.real (K : Set (Space n))

def volumeDifferences (Ks : List (Body n)) : Body n → ℝ :=
  Ks.foldr fwdDiff bodyVolume

def mixedVolume (Ks : Fin n → Body n) : ℝ :=
  volumeDifferences (List.ofFn Ks) 0 / n.factorial

theorem volumeDifferences_perm {Ks Ls : List (Body n)} (p : Ks.Perm Ls) :
    volumeDifferences Ks = volumeDifferences Ls := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (fwdDiff a) ih
  | swap a b l =>
    funext K
    simp [volumeDifferences, fwdDiff, add_right_comm]
    abel
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem mixedVolume_perm (Ks : Fin n → Body n) (σ : Equiv.Perm (Fin n)) :
    mixedVolume (Ks ∘ σ) = mixedVolume Ks := by
  unfold mixedVolume
  rw [volumeDifferences_perm (σ.ofFn_comp_perm Ks)]

theorem bodyVolume_nsmul (K : Body n) (j : ℕ) :
    bodyVolume (j • K) = (j : ℝ) ^ n * bodyVolume K := by
  have hh : j • K = (j : ℝ≥0) • K := (Nat.cast_smul_eq_nsmul ℝ≥0 j K).symm
  rw [hh]
  change (volume ((j : ℝ) • (K : Set (Space n)))).toReal = _
  rw [Measure.addHaar_smul_of_nonneg _ (Nat.cast_nonneg j), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [bodyVolume, measureReal_def, finrank_euclideanSpace]

private theorem volumeDifferences_repeated (K : Body n) (k j : ℕ) :
    volumeDifferences (List.replicate k K) (j • K) =
      (fwdDiff (1 : ℝ))^[k] (fun t : ℝ => (bodyVolume K) • t ^ n) (j : ℝ) := by
  induction k generalizing j with
  | zero => simp [volumeDifferences, bodyVolume_nsmul, mul_comm]
  | succ k ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply', fwdDiff]
    change volumeDifferences (List.replicate k K) (j • K + K) -
        volumeDifferences (List.replicate k K) (j • K) = _
    rw [← succ_nsmul, ih, ih, Nat.cast_succ]

theorem mixedVolume_self (K : Body n) : mixedVolume (fun _ => K) = bodyVolume K := by
  have h := volumeDifferences_repeated K n 0
  simp only [zero_nsmul, Nat.cast_zero] at h
  unfold mixedVolume
  rw [List.ofFn_const, h]
  change ((fwdDiff (1 : ℝ))^[n] (bodyVolume K • (fun t : ℝ => t ^ n))) 0 / _ = _
  rw [fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial]
  simp [Pi.smul_apply, smul_eq_mul, Nat.factorial_ne_zero]

theorem bodyVolume_add_point (K : Body n) (v : Space n) :
    bodyVolume (K + pointBody v) = bodyVolume K := by
  change (volume ((K : Set (Space n)) + {v})).toReal = _
  simp [Set.add_singleton, bodyVolume, measureReal_def, Set.image_add_right]

theorem volumeDifferences_add_point (Ks : List (Body n)) (K : Body n) (v : Space n) :
    volumeDifferences Ks (K + pointBody v) = volumeDifferences Ks K := by
  induction Ks generalizing K with
  | nil => exact bodyVolume_add_point K v
  | cons b bs ih =>
    change volumeDifferences bs (K + pointBody v + b) - volumeDifferences bs (K + pointBody v) = _
    rw [add_right_comm, ih, ih]
    rfl

theorem volumeDifferences_point {Ks : List (Body n)} {v : Space n} (hv : pointBody v ∈ Ks) :
    volumeDifferences Ks = 0 := by
  induction Ks with
  | nil => simp at hv
  | cons a as ih =>
    rcases List.mem_cons.mp hv with rfl | hmem
    · funext K
      exact sub_eq_zero.mpr (volumeDifferences_add_point as K v)
    · change fwdDiff a (volumeDifferences as) = _
      rw [ih hmem]
      ext x
      simp [fwdDiff]

theorem mixedVolume_point {Ks : Fin n → Body n} (i : Fin n) (v : Space n)
    (hv : Ks i = pointBody v) : mixedVolume Ks = 0 := by
  have hmem : pointBody v ∈ List.ofFn Ks := List.mem_ofFn.mpr ⟨i, hv⟩
  simp [mixedVolume, volumeDifferences_point hmem]

end AFEquality
end
end

/- AFStatements -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/Statements.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open MeasureTheory Set

def IsMixedAreaMeasure {m : ℕ} (C : Fin m → Body (m+1)) (μ : Measure (Sphere (m+1))) : Prop :=
  IsFiniteMeasure μ ∧ ∀ K : Body (m+1),
    ∫ u, sphereSupport K u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C)

variable {k : ℕ}

def afVolume (K L : Body (k+2)) (C : Fin k → Body (k+2)) : ℝ :=
  mixedVolume (Fin.cons K (Fin.cons L C))

def DegeneratePair (C : Fin k → Body (k+2)) (M N : Body (k+2)) : Prop :=
  (¬ ∃ v, M = N + pointBody v) ∧ afVolume M N C = 0 ∧
    afVolume M (ballBody _) C = afVolume N (ballBody _) C

def EqualityOn (C : Fin k → Body (k+2)) (K L : Body (k+2)) (s : Set (Sphere (k+2))) : Prop :=
  ∃ (a : ℝ) (_ : 0 < a) (v : Space (k+2)) (m : ℕ) (M N : Fin m → Body (k+2)),
    (∀ i, DegeneratePair C (M i) (N i)) ∧
      EqOn (sphereSupport (K + ∑ i, N i))
        (sphereSupport (a • L + pointBody v + ∑ i, M i)) s

theorem equalityOn_closure (C : Fin k → Body (k+2)) (K L : Body (k+2)) (s : Set (Sphere (k+2))) :
    EqualityOn C K L (closure s) ↔ EqualityOn C K L s := by
  simp only [EqualityOn, sphereSupport_eqOn_closure]

def AFEqualityCase (K L : Body (k+2)) (C : Fin k → Body (k+2)) : Prop :=
  afVolume K L C ^ 2 = afVolume K K C * afVolume L L C

def SupportedClassification : Prop :=
  ∀ (d : ℕ) (C : Fin (d+1) → Body (d+3)),
    ∃ μ : Measure (Sphere (d+3)), IsMixedAreaMeasure (Fin.cons (ballBody _) C) μ ∧
      ∀ K L : Body (d+3), 0 < afVolume K L C →
        (AFEqualityCase K L C ↔ EqualityOn C K L μ.support)

def SchneiderFor {m : ℕ} (C : Fin m → Body (m+1)) : Prop :=
  ∃ μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ ∧ μ.support = closure (extremeDirections C)

def SchneiderFour : Prop := ∀ C : Fin 3 → Body 4, SchneiderFor C

def BallSupportFive : Prop :=
  ∀ C : Fin 3 → Body 5, SchneiderFor (Fin.cons (ballBody 5) C)

def ExtremeClassificationThroughFive : Prop :=
  ∀ (d : ℕ), d ≤ 2 → ∀ (C : Fin (d+1) → Body (d+3)) (K L : Body (d+3)),
    0 < afVolume K L C →
      (AFEqualityCase K L C ↔ EqualityOn C K L (extremeDirections (Fin.cons (ballBody _) C)))

end AFEquality
end
end
