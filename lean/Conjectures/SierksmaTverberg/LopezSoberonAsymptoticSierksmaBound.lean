import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.UniformAffine

 /-!
The two estimates come from A. Lopez and P. Soberón, arXiv:2612.22686,
with companion files adapted from P. Soberón's formalization under
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0 .
See https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e.
Here we compare the successful kernels on the original labels with
the Goldbach convention of unordered nonempty finite blocks. The
comparison works for every real module and any finite color set.
-/
namespace LabelledTverberg

open AsymptoticSierksma

variable {I C E : Type*} [Fintype I] [Fintype C] [AddCommGroup E] [Module ℝ E]

/-- A label partition, with no choice of ordering of its blocks. -/
def Valid (r : ℕ) (P : I → E) (F : Finset (Finset I)) : Prop :=
  F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧ (∀ i : I, ∃! B, B ∈ F ∧ i ∈ B) ∧
  ∃ y : E, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set I))

noncomputable def fiber (w : I → C) (c : C) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => w i = c)

noncomputable def blocks (w : I → C) : Finset (Finset I) := by
  classical
  exact Finset.univ.image (fiber w)

omit [Fintype C] in
theorem in_fiber {w : I → C} {c : C} {i : I} : i ∈ fiber w c ↔ w i = c := by
  classical
  simp [fiber]

theorem in_blocks {w : I → C} {B : Finset I} : B ∈ blocks w ↔ ∃ c, fiber w c = B := by
  classical
  simp [blocks]

theorem sameBlock (w : I → C) (i j : I) :
    (coloringPartition w) i j ↔ ∃ B ∈ blocks w, i ∈ B ∧ j ∈ B := by
  change w i = w j ↔ _
  constructor
  · intro h
    exact ⟨fiber w (w j), in_blocks.mpr ⟨_, rfl⟩, in_fiber.mpr h, in_fiber.mpr rfl⟩
  · rintro ⟨B, hB, hi, hj⟩
    obtain ⟨c, rfl⟩ := in_blocks.mp hB
    exact (in_fiber.mp hi).trans (in_fiber.mp hj).symm

/-- Success makes each fiber carry total mass one, even if some labels have
identical positions. In particular no color is lost when passing to blocks. -/
theorem valid_blocks (c₀ : C) (P : I → E) {w : I → C}
    (h : SuccessfulColoring I C (affineSimplexMap P) w) :
    Valid (Fintype.card C) P (blocks w) := by
  classical
  obtain ⟨x, hs, he⟩ := h
  have hz (c : C) (i : I) (hi : i ∉ fiber w c) : (x c).val i = 0 :=
    hs c i (fun e => hi (in_fiber.mpr e))
  have hm (c : C) : ∑ i ∈ fiber w c, (x c).val i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz c i hi)]
    exact (x c).property.2
  have hn (c : C) : (fiber w c).Nonempty := by
    by_contra h
    have h0 := hm c
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at h0
    exact zero_ne_one h0
  refine ⟨?_, ?_, ?_, affineSimplexMap P (x c₀), ?_⟩
  · have inj : Function.Injective (fiber w) := by
      intro a b e
      obtain ⟨i, hi⟩ := hn a
      exact (in_fiber.mp hi).symm.trans (in_fiber.mp (e ▸ hi))
    unfold blocks
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
  · intro B hB
    obtain ⟨c, rfl⟩ := in_blocks.mp hB
    exact hn c
  · intro i
    refine ⟨fiber w (w i), ⟨in_blocks.mpr ⟨_, rfl⟩, in_fiber.mpr rfl⟩, ?_⟩
    rintro B ⟨hB, hi⟩
    obtain ⟨c, rfl⟩ := in_blocks.mp hB
    exact congrArg (fiber w) (in_fiber.mp hi).symm
  · intro B hB
    obtain ⟨c, rfl⟩ := in_blocks.mp hB
    rw [he c₀ c]
    unfold affineSimplexMap
    rw [← Finset.sum_subset (Finset.subset_univ (fiber w c))
      (fun i _ hi => show (x c).val i • P i = 0 by rw [hz c i hi, zero_smul])]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => (x c).property.1 i) (hm c)
      (fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩)

/-- Inject the distinct kernels, without dividing by a presumed orbit size. -/
theorem count_bound (i₀ : I) (c₀ : C) (P : I → E) :
    (successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C (affineSimplexMap P))).card ≤
      Nat.card {F // Valid (Fintype.card C) P F} := by
  classical
  let S := successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C (affineSimplexMap P))
  have hw (q : S) : ∃ w : I → C, SuccessfulColoring I C (affineSimplexMap P) w ∧
      coloringPartition w = q.val := by
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp q.property
    exact ⟨w, (Finset.mem_filter.mp hw).2.2, he⟩
  choose w hs hk using hw
  let f : S → {F // Valid (Fintype.card C) P F} :=
    fun q => ⟨blocks (w q), valid_blocks c₀ P (hs q)⟩
  have inj : Function.Injective f := by
    intro a b h
    have eq : blocks (w a) = blocks (w b) := congrArg Subtype.val h
    apply Subtype.ext
    rw [← hk a, ← hk b]
    apply Setoid.ext
    intro i j
    rw [sameBlock, sameBlock, eq]
  have H := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at H
  exact H

theorem critical_count (n r d : ℕ) [NeZero r] (P : Fin (n + 1) → Fin d → ℝ) :
    tverbergPartitionCount n r (affineSimplexMap P) ≤ Nat.card {F // Valid r P F} := by
  have h := count_bound (0 : Fin (n + 1)) (0 : Fin r) P
  rw [Fintype.card_fin] at h
  exact h

end LabelledTverberg

theorem Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  exact
    (∀ (r p d : ℕ), 1 ≤ d → Nat.Prime p → 2 < p → p ≤ r →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        p ^ ((p - 1) * (d + 1)) ≤
          4 ^ ((p - 1) * (d + 1)) * (p - 1).factorial *
          Nat.choose r p * Nat.choose ((r - 1) * (d + 1)) ((p - 1) * (d + 1)) *
          TverbergCount d r P) ∧
    (∃ A : ℕ, 1 ≤ A ∧
      ∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
        ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
          (r - 1).factorial ^ d ≤ A ^ ((r - 1) * (d + 1)) * TverbergCount d r P)) := by
  intro _ _
  constructor
  · intro r p d _ hp hp₂ hpr P
    letI : NeZero r := ⟨by omega⟩
    letI : Fact p.Prime := ⟨hp⟩
    exact (AsymptoticSierksma.affine_all_r_sierksma r p d hp₂ hpr P).trans
      (Nat.mul_le_mul_left _ (LabelledTverberg.critical_count _ r d P))
  · obtain ⟨A, hA, h⟩ := AsymptoticSierksma.uniform_affine_sierksma
    refine ⟨A, hA, ?_⟩
    intro d r hd hr P
    letI : NeZero r := ⟨by omega⟩
    exact (h d r hd hr P).trans
      (Nat.mul_le_mul_left _ (LabelledTverberg.critical_count _ r d P))
