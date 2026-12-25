import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorPrice
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B02

/-!
Coarse module `B03` for `Conjectures.Bsd.UpperFlatsBarrierOfEucV1`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI.NumberTheory.Transcendence.TensorRate.DiagonalLaw
  OAI.NumberTheory.Transcendence.TensorRate.Copy.Bundle
  OAI.NumberTheory.Transcendence.TensorRate.Copy.Basic
  OAI.NumberTheory.Transcendence.TensorRate.Copy.Bounds
  OAI.NumberTheory.Transcendence.TensorRate.GaussianLimit
  OAI.NumberTheory.Transcendence.TensorRate.NormalCone
  OAI.NumberTheory.Transcendence.TensorRate.Pullback
-/


/-! ### OAI.NumberTheory.Transcendence.TensorRate.DiagonalLaw -/
/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
Sources in OAI/LinearAlgebra/SpectralBooks:
Increment SpineConditioning PlacementConvexity PatchIncrement
TangentPrice PatchPrice EuclideanPrice

Citations in source comments (e.g. “manuscript”) as in those originals.
-/


namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-!
# Intersecting submodularity of diagonal prices
-/

namespace DiagonalPrice

open Finset

section Increments

variable {α : Type*} [DecidableEq α] (δ : Finset α → ℝ)

/-- The one-site inequality (equation `eq:width-increment`). -/
def DiminishingIncrements : Prop :=
  ∀ ⦃I A : Finset α⦄ ⦃z : α⦄, I.Nonempty → I ⊆ A → z ∉ A →
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I

/-- The price inequality for finite sets with nonempty intersection. -/
def IntersectingSubmodular : Prop :=
  ∀ ⦃A B : Finset α⦄, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B

variable {δ}

theorem inc_of_submodular :
    IntersectingSubmodular δ → DiminishingIncrements δ := by
  intro h I A z hI hIA hz
  have hinter : A ∩ insert z I = I := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    grind
  have hunion : A ∪ insert z I = insert z A := by
    rw [Finset.union_insert, Finset.union_eq_left.mpr hIA]
  have h' := h (A := A) (B := insert z I) (by simpa only [hinter] using hI)
  rw [hinter, hunion] at h'
  linarith

end Increments

end DiagonalPrice

/-!
# Conditioning a finite family of tips on a spine

These are the finite, deterministic inequalities used before taking
expectations in the proof of Theorem `thm:student`. Tips may coincide with each other or
with points of the spine.
-/

namespace DiagonalPrice

variable {α ι : Type*} [DecidableEq α] {δ : Finset α → ℝ}

/-- The price of adding all the tips to the spine is bounded by the
sum of their individual increments at the spine. -/
theorem conditioning_union_image_le_of_nonempty
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert hi]
    by_cases hx : tip i ∈ B ∪ s.image tip
    · rw [Finset.insert_eq_of_mem hx]
      have hinc : δ B ≤ δ (insert (tip i) B) := hmono hB (Finset.subset_insert _ _)
      linarith
    · have hinc := inc_of_submodular hsub
          (I := B) (A := B ∪ s.image tip) hB Finset.subset_union_left hx
      linarith

/-- Conditioning with monotonicity on all finite sets. -/
theorem conditioning_union_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  conditioning_union_image_le_of_nonempty (fun _ _ _ h => hmono h) hsub hB s tip

/-- The conditioning bound for the tips alone, including repeated tips. -/
theorem conditioning_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  (hmono Finset.subset_union_right).trans (conditioning_union_image_le hmono hsub hB s tip)

end DiagonalPrice

/-! # Consequences of convexity of placed diagonal prices

A finite list of synchronized straight-line interpolations is recorded by its
finite set of endpoint pairs. Duplicates at an occupied site have no effect
on the diagonal price. In a homogeneous flat, the midpoint inequality for
all pairs of vertices implies subadditivity for Minkowski addition.
-/

namespace DiagonalPrice

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Joint convexity of diagonal prices along synchronized straight lines. -/
def JointlyConvexPrice (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
      a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

/-- On a homogeneous flat, interpolating a list indexed by the full product of
two vertex sets gives the subadditive inequality for their Minkowski sum. -/
theorem price_add_le_of_jointConvex (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    δ (S + T) ≤ δ S + δ T := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have h := hjoint (S ×ˢ T) (hS.product hT) r r hr.le hr.le (by norm_num [r])
  have himage : (S ×ˢ T).image (fun p ↦ r • p.1 + r • p.2) = (S + T).image (r • ·) := by
    simp only [Finset.add_def, Finset.image_image, Function.comp_def, smul_add]
  rw [himage, hscale _ (hS.add hT) r hr, Finset.product_image_fst hT,
    Finset.product_image_snd hS] at h
  dsimp [r] at h
  linarith

omit [Module ℝ E] in
/-- Adding a singleton gives a translate, and adding its negative translates back. -/
theorem price_translate_of_add_le (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsingle : ∀ x : E, δ {x} = 0) (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {v}) = δ S := by
  apply le_antisymm
  · simpa [hsingle] using hsubadd S {v} hS (Finset.singleton_nonempty _)
  · have h := hsubadd (S + {v}) {-v} (hS.add (Finset.singleton_nonempty _))
        (Finset.singleton_nonempty _)
    simpa only [add_assoc, Finset.singleton_add_singleton, add_neg_cancel, hsingle, add_zero,
      show ({0} : Finset E) = 0 by rfl] using h

end DiagonalPrice

/-! # Bounding the price of an insertion by its price on an inner patch -/

namespace DiagonalPrice

open scoped Classical

/-- Monotonicity extends the one-site inequality to insertions already present in the
larger configuration. -/
theorem price_increment_le_of_subset {α : Type*} (δ : Finset α → ℝ)
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {I A : Finset α}
    (hI : I.Nonempty) (hIA : I ⊆ A) (z : α) :
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I := by
  by_cases hz : z ∈ A
  · rw [Finset.insert_eq_of_mem hz, sub_self, sub_nonneg]
    exact hmono hI (Finset.subset_insert z I)
  · exact inc_of_submodular hsub hI hIA hz

/-- If every point of the patch lies in the convex hull of the configuration,
its insertion cost bounds the insertion cost for the whole configuration. -/
theorem price_increment_le_of_hull_patch {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    {S P : Finset E}
    (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) → δ (S ∪ T) = δ S)
    (hP : P.Nonempty)
    (hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E)) (z : E) :
    δ (insert z S) - δ S ≤ δ (insert z P) - δ P := by
  have h := price_increment_le_of_subset δ hmono hsub hP (Finset.subset_union_right (s₁ := S)) z
  rw [hhull P hPS] at h
  exact (sub_le_sub_right (hmono (Finset.insert_nonempty z S)
    (Finset.insert_subset_insert z Finset.subset_union_left)) _).trans h

end DiagonalPrice

/-! # One-sided tangent prices of convex dilation profiles -/

namespace DiagonalPrice

open Filter Set
open scoped Topology

/-- At the center of a dilation the price vanishes. Nonnegativity then bounds
its increasing secant slopes from below, giving a finite tangent price. -/
theorem exists_tangentPrice {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Icc 0 R) f) (hzero : f 0 = 0)
    (hnonneg : ∀ h ∈ Icc 0 R, 0 ≤ f h) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D) := by
  have hm : MonotoneOn (slope f 0) (Ioo 0 R) :=
    (hconv.monotoneOn_slope_gt ⟨le_rfl, hR.le⟩).mono
      (fun _ hh ↦ ⟨Ioo_subset_Icc_self hh, hh.1⟩)
  have hl : 0 ∈ lowerBounds (slope f 0 '' Ioo 0 R) := by
    rintro _ ⟨h, hh, rfl⟩
    simpa only [slope_def_field, hzero, sub_zero] using
      div_nonneg (hnonneg _ (Ioo_subset_Icc_self hh)) hh.1.le
  have hne : (Ioo 0 R).Nonempty := nonempty_Ioo.mpr hR
  refine ⟨_, le_csInf (hne.image _) hl, ?_⟩
  simpa only [slope_fun_def_field, hzero, sub_zero] using
    hm.tendsto_nhdsWithin_Ioo_right hne ⟨0, hl⟩

/-- Dilating the configuration by a positive factor multiplies its tangent
price by the same factor. -/
theorem tangentPrice_rescale {f : ℝ → ℝ} {D t : ℝ}
    (hf : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D)) (ht : 0 < t) :
    Tendsto (fun h ↦ f (t * h) / h) (𝓝[>] 0) (𝓝 (t * D)) := by
  have hscale : Tendsto (fun h ↦ t * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ht).ge
  apply ((hf.comp hscale).const_mul t).congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  dsimp
  field_simp

end DiagonalPrice

/-! # Prices on a Euclidean patch and their infinitesimal limits

The synchronized convexity inequality can be used within a bounded patch.
At an interior point every fixed finite configuration lies in the patch
after a sufficiently small dilation.
-/

namespace DiagonalPrice

noncomputable section

open Filter Set
open scoped Classical Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint convexity of placed prices when all the endpoints belong to a patch. -/
def JointlyConvexPriceOn (C : Set E) (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → (∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
        a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

/-- All rescaled finite prices at the same point have the specified limits. -/
def IsTangentPriceAt (δ : Finset E → ℝ) (y : E) (D : Finset E → ℝ) : Prop :=
  ∀ S : Finset E, S.Nonempty → Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
    (𝓝[>] 0) (𝓝 (D S))

theorem eventually_patch_image_subset {C : Set E} {y : E} (hy : y ∈ interior C) (S : Finset E) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (S.image (fun w ↦ y + h • w) : Set E) ⊆ C := by
  have hx (x : E) : Tendsto (fun h : ℝ ↦ y + h • x) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hc : Continuous (fun h : ℝ ↦ y + h • x) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [(eventually_all_finset S).mpr fun x _ ↦ (hx x) (mem_interior_iff_mem_nhds.mp hy)]
    with h hh
  intro z hz
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hz
  exact hh x hx'

/-- Synchronized interpolation specializes to convexity in the dilation parameter
on any interval for which the dilated sites stay in the patch. -/
theorem JointlyConvexPriceOn.convexOn_dilation {C : Set E} {δ : Finset E → ℝ}
    (hc : JointlyConvexPriceOn C δ) (S : Finset E) (hS : S.Nonempty) (y : E) {I : Set ℝ}
    (hI : Convex ℝ I) (hloc : ∀ t ∈ I, ∀ x ∈ S, y + t • x ∈ C) :
    ConvexOn ℝ I (fun t ↦ δ (S.image (fun x ↦ y + t • x))) := by
  refine ⟨hI, ?_⟩
  intro t ht s hs a b ha hb hab
  let P := S.image (fun x ↦ (y + t • x, y + s • x))
  have hP : ∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hloc t ht x hx, hloc s hs x hx⟩
  have h := hc P (hS.image _) hP a b ha hb hab
  have haff (x : E) : a • (y + t • x) + b • (y + s • x) = y + (a * t + b * s) • x := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
      hab, one_smul, add_smul]
  simpa only [P, Finset.image_image, Function.comp_def, haff, smul_eq_mul] using h

/-- The tangent price exists simultaneously on all finite configurations at an
interior point. Nonnegativity bounds the convex secant slopes from below. -/
theorem exists_tangentPriceAt {C : Set E} {δ : Finset E → ℝ} (hc : JointlyConvexPriceOn C δ)
    {y : E} (hy : y ∈ interior C) (hy0 : δ {y} = 0)
    (hnonneg : ∀ (S : Finset E), S.Nonempty → (S : Set E) ⊆ C → 0 ≤ δ S) :
    ∃ D : Finset E → ℝ, IsTangentPriceAt δ y D := by
  have hex (S : Finset E) (hS : S.Nonempty) :
      ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
        (𝓝[>] 0) (𝓝 l) := by
    obtain ⟨R, hR, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_patch_image_subset hy S)
    have hI (t : ℝ) (ht : t ∈ Icc 0 R) : (S.image (fun x ↦ y + t • x) : Set E) ⊆ C := by
      rcases ht.1.eq_or_lt with h | h
      · subst t
        simpa [Finset.image_const hS] using interior_subset hy
      · exact hsub ⟨h, ht.2⟩
    apply exists_tangentPrice hR (hc.convexOn_dilation S hS y (convex_Icc _ _)
      (fun t ht x hx ↦ hI t ht (Finset.mem_image_of_mem _ hx)))
    · simpa [Finset.image_const hS] using hy0
    · exact fun t ht ↦ hnonneg _ (hS.image _) (hI t ht)
  refine ⟨fun S ↦ if hS : S.Nonempty then (hex S hS).choose else 0, ?_⟩
  intro S hS
  simpa [hS] using (hex S hS).choose_spec.2

end

end

end DiagonalPrice

/-! # Diagonal price inequalities on an embedded Euclidean patch

These properties are the inputs to the geometric part of the flat
diagonal law. Joint convexity and the metric bounds are only needed within
the embedded patch. Monotonicity and intersecting submodularity are properties
of the price on finite collections of sites.
-/

namespace DiagonalPrice

noncomputable section

open scoped Classical

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure DiagonalPriceLawsOn (C : Set E) (δ : Finset E → ℝ) : Prop where
  monotone : Monotone δ
  submodular : IntersectingSubmodular δ
  jointlyConvex : JointlyConvexPriceOn C δ
  wire : ∀ a ∈ C, ∀ b ∈ C, δ {a, b} = dist a b
  triangle_le : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, δ {a, b, c} ≤
    (dist a b + dist b c + dist c a) / 2

namespace DiagonalPriceLawsOn

variable {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)

include H

theorem singleton {a : E} (ha : a ∈ C) : δ {a} = 0 := by
  simpa using H.wire a ha a ha

theorem pair {a b : E} (ha : a ∈ C) (hb : b ∈ C) : δ {a,b} = dist a b := by
  exact H.wire a ha b hb

theorem nonneg (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) : 0 ≤ δ S := by
  obtain ⟨x, hx⟩ := hS
  exact (H.singleton (hSC hx)).symm.le.trans (H.monotone (Finset.singleton_subset_iff.mpr hx))

end DiagonalPriceLawsOn

end

end

end DiagonalPrice

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.Bundle -/
/-!
# Bundle formats

Families of shared labels. Adapted from `Tensor.Wires` and
`Tensor.Flat.Target`: arbitrary sites; flexible indexing/arity.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open scoped Classical

/--
A finite family of shared labels. Label `j` on alphabet `A j` has
one port for each `i : P j`, at site `loc j i`. This includes labels
given by finite nonempty site sets and positive-integer sizes
(take the subtype of the site set for the port type, `Fin` for the
alphabet). Even repeats (several ports at the same location) are allowed.
-/
structure Bundle (S : Type) where
  J : Type
  P : J → Type
  A : J → Type
  loc : ∀ j, P j → S
  [finJ : Fintype J]
  [finP : ∀ j, Fintype (P j)]
  [finA : ∀ j, Fintype (A j)]
  [neP : ∀ j, Nonempty (P j)]
  [neA : ∀ j, Nonempty (A j)]

namespace Bundle

instance {S : Type} (b : Bundle S) : Fintype b.J := b.finJ
instance {S : Type} (b : Bundle S) (j : b.J) : Fintype (b.P j) := b.finP j
instance {S : Type} (b : Bundle S) (j : b.J) : Fintype (b.A j) := b.finA j
instance {S : Type} (b : Bundle S) (j : b.J) : Nonempty (b.P j) := b.neP j
instance {S : Type} (b : Bundle S) (j : b.J) : Nonempty (b.A j) := b.neA j

variable {S : Type} (b : Bundle S)

/-- Indices: one letter at each port. -/
abbrev Index := ∀ j, b.P j → b.A j

def layout : Layout S b.Index :=
  Layout.pi fun j => Layout.shared (b.loc j) (b.A j)

/-- Ideal tensor: product of equality tensors. -/
def Y (K : Type) [CommSemiring K] : b.Index → K :=
  tpi fun j => shared (b.P j) (b.A j) K

/-- Site set of a label. -/
def ends (j : b.J) : Finset S := Finset.univ.image (b.loc j)

/-- Total label bits. -/
def load : ℝ := ∑ j, bits (b.A j)

/-- Total charge at the given width. -/
def charge (w : Finset S → ℝ) : ℝ :=
  ∑ j, w (b.ends j) * bits (b.A j)

/-- All endpoints within `s`. -/
def On (s : Finset S) : Prop := ∀ j i, b.loc j i ∈ s

/-- Equality tests pass. -/
def Agree (x : b.Index) : Prop := ∀ j i k, x j i = x j k

lemma rel (s : S) (x y : b.Index) :
    b.layout.rel s x y ↔ ∀ j i, s = b.loc j i → x j i = y j i := Iff.rfl

section
variable (K : Type) [CommSemiring K]

lemma Y_apply (x : b.Index) : b.Y K x = if b.Agree x then 1 else 0 := by
  split
  · rename_i h
    exact Finset.prod_eq_one fun j _ => ite_eq_left (h j)
  · rename_i h
    obtain ⟨j,h⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right h)

lemma unit : ∃ x, b.Y K x = 1 := by
  refine ⟨fun j _ => Classical.ofNonempty, ?_⟩
  rw [Y_apply, ite_eq_left]
  exact fun _ _ _ => rfl

lemma Y_ne [Nontrivial K] : b.Y K ≠ 0 := by
  obtain ⟨x,h⟩ := b.unit K
  intro e
  rw [e, Pi.zero_apply] at h
  exact zero_ne_one h

end

lemma coe_ends (j : b.J) : (b.ends j : Set S) = Set.range (b.loc j) := by
  ext
  simp [ends]

lemma mem_ends (j : b.J) (i : b.P j) : b.loc j i ∈ b.ends j :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma ends_nonempty (j : b.J) : (b.ends j).Nonempty :=
  ⟨_,b.mem_ends j Classical.ofNonempty⟩

variable {b} {s : Finset S}

lemma On.ends (h : b.On s) (j : b.J) : b.ends j ⊆ s := by
  intro _ hm
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hm
  exact h j i

lemma On.supp (h : b.On s) : b.layout.supp ⊆ s := by
  rintro a ⟨x,y,n⟩
  by_contra m
  apply n
  intro j i e
  exact (m <| e ▸ h j i).elim

end Bundle
end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.Basic -/
/-!
# Prices, discrepancies and precision

Logarithms of prices and widths are in base two. The price at zero uses the dummy value zero.
We use upper bounds on nonzero inputs and require nonvanishing for lower bounds.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

/-! ## Testing log-price bounds -/

section
variable {K E X : Type} [Field K]

/-- Tensor as priced object. -/
abbrev tensorObj [Finite X] (L : Layout E X) (x : X → K) : Obj K E := (Raw.of L x).obj

/-- Log price ≤ c. -/
def Fits (p : Price K E) (x : Obj K E) (c : ℝ) : Prop := x ≠ 0 → p x ≤ c

/-- Binary-selector width. -/
abbrev wid (p : Price K E) (s : Finset E) : ℝ := p.width ((↑) : s → E)

/-- Distortion wrt width on a set of terminals.
The maximum also includes ∅ and singletons (give ratio 0). -/
def distortion (w : Finset E → ℝ) (s : Finset E) (p : Price K E) : ℝ :=
  s.powerset.sup' (Finset.powerset_nonempty _) fun u => wid p u / w u

/-- Cost bound: test in distortion-one units. -/
def Cost (w : Finset E → ℝ) (s : Finset E) (x : Obj K E) (c : ℝ) : Prop :=
  ∀ p, distortion w s p = 1 → Fits p x c

variable [Dist E]

def ShortOn (s : Finset E) (p : Price K E) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ dist a b

/-- Uniform bound (for tensors placed at the terminals):
test with all nonexpansive priced images. -/
def Uniform (s : Finset E) (x : Obj K E) (c : ℝ) : Prop :=
  ∀ p, ShortOn s p → Fits p x c

end

/-! ## The supremum price -/

/-- Priced placements with Euclidean wires. -/
def Spatial (K E : Type) [Field K] [Dist E] := {p : Price K E // p.d = dist}

section
variable {K E : Type} [Field K] [Dist E]

instance : TopologicalSpace (Spatial K E) := by unfold Spatial; infer_instance

instance : MeasurableSpace (Spatial K E) := borel _

instance : BorelSpace (Spatial K E) := ⟨rfl⟩

/-- P_k from ErhDzBsd.NumberTheory.Transcendence.TensorRate. -/
def P (x : Obj K E) : ℝ := ⨆ p : Spatial K E, p.1 x

end

/-- A modular flat exists. -/
def AdmitsRationalPrice (E : Type) [Dist E] : Prop := ∃ p : Price ℚ E, p.d = dist

/-! ## Grids and errors -/

def Grid {K : Type} [Field K] (d : ℕ) (j : ℤ) (x : K) : Prop :=
  ∃ z : ℤ, x = (d : K)^j * z

/-- `none`: absolute error alone; `some d`:
also allow divisible error, using radix d. -/
abbrev Mode := Option ℕ

def Valid : Mode → Prop
  | none => True
  | some d => 2 ≤ d ∧ Even d

def precisionCost (m : Mode) (h : ℕ) : ℝ :=
  match m with
  | none => 0
  | some _ => Real.logb 2 (2+h)

variable {K X : Type} [RCLike K]

/-- Error with precision q and denominator exponent h. -/
def Noise (m : Mode) (q h : ℕ) (x : K) : Prop :=
  match m with
  | none => ‖x‖ ≤ ((2:ℝ)^q)⁻¹
  | some d => ∃ e : K, ‖e‖ ≤ ((2:ℝ)^q)⁻¹ ∧ Grid d (-(h:ℤ)) e ∧ Grid d q (x-e)

/-- Ideal tensor approximated by a perturbed version. -/
def Near (m : Mode) (q h : ℕ) (x x' : X → K) : Prop :=
  ∀ i, Noise m q h (x i - x' i)

/-! ## A single split and Frobenius accounting -/

def fro (x : X → K) : ℝ := Real.sqrt (∑ᶠ i, ‖x i‖^2)

open scoped ComplexConjugate

def cosine (x y : X → K) : ℝ :=
  ‖∑ᶠ i, conj (x i) * y i‖ / (fro x * fro y)

/-- ErhDzBsd.NumberTheory.Transcendence.TensorRate Theorem 8.1 split, both cases. `a` may be an upper
bound on the actual α. -/
structure Split (Y Z L G : X → K) (a b : ℝ) : Prop where
  add : Y = Z + L + G
  low : Real.logb 2 (1 + 3 * (fro L / fro Y)) ≤ a
  high : (G = 0 ∧ b = 0) ∨
    ∃ (d B Q : ℕ), Valid (some d) ∧ Q ≠ 0 ∧
      (∀ i, Grid d (-(B:ℤ)) (Z i)) ∧ (∀ i, Grid d Q (G i)) ∧
      b = B / (B + Q : ℝ)
  pos : 0 < 1 - a - b

def entr (x : ℝ) : ℝ := - x * Real.logb 2 x

def entropy (a b : ℝ) : ℝ := entr (1-a-b) + entr a + entr b

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.Bounds -/
/-!
# Bounds on prices for products of shared labels

All logarithms are in base two.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open MeasureTheory Filter Topology
open scoped Classical

variable (K E : Type) [RCLike K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E]

/-! ## Semantics, rules of calculation and testing -/

/-- Product of binary wires. -/
def Probes {S : Type} (b : Bundle S) : Prop :=
  ∀ j, Nat.card (b.A j) = 2 ∧ Nat.card (b.P j) = 2 ∧ Function.Injective (b.loc j)

structure Calculus : Prop where
  not_nf : ¬ NumberField K

  -- Spatial systems and supremum
  lift (p : Spatial ℚ E) : ∃ r : Spatial K E,
    ∀ x, r.1 (Obj.base (algebraMap ℚ K) x) = p.1 x
  exists_spatial : AdmitsRationalPrice E → Nonempty (Spatial K E)
  compact : CompactSpace (Spatial K E)
  le_P (r : Spatial K E) (x) : r.1 x ≤ P x
  attains (r : Nonempty (Spatial K E)) (x) : ∃ p : Spatial K E, p.1 x = P x
  ideal (p : Spatial K E) (b : Bundle E) :
    p.1 (tensorObj b.layout (b.Y K)) = b.charge W

  -- Testing prices on a finite set: `pull` is restriction, no loss
  extend (s : Finset E) (hs : s.Nonempty) (p : Price K s) :
    ∃ q : Price K E, q.pull ((↑) : s → E) = p

  -- Cost in distortion-one units ↔ width-one units
  units (s : Finset E) (x : Obj K E) (c) :
    Cost W s x c ↔ ∀ p, wid p s = 1 → Fits p x (distortion W s p * c)
  distortion_test (s : Finset E) (p : Price K E) (h : wid p s = 1) :
    0 < distortion W s p ∧
      (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ distortion W s p * dist a b) ∧
      (∃ u ⊆ s, 2 ≤ u.card ∧ distortion W s p = wid p u / W u)
  cost_mul (s : Finset E) (x y : Obj K E) (c d) :
    Cost W s x c → Cost W s y d → Cost W s (x*y) (c+d)
  cost_res (s : Finset E) (x y : Obj K E) (c) :
    Cost W s x c → x.Res y → Cost W s y c
  cost_sum (s u : Finset E) (hs : u ⊆ s)
      {I X : Type} [Fintype I] [Finite X]
      (L : Layout E X) (hL : L.supp ⊆ u) (x : I → X → K) (c) :
    (∀ i, Cost W s (tensorObj L (x i)) c) →
    Cost W s (tensorObj L (∑ i, x i)) (c + W u * bits I)

  -- Uniform = testing at nonexpansive placements in complete spaces
  uniform_iff (s : Finset E) (x : Obj K E) (c) :
    Uniform s x c ↔
      ∀ (T : Type) [MetricSpace T] [CompleteSpace T] (p : Spatial K T)
        (f : E → T), (∀ a ∈ s, ∀ b ∈ s, dist (f a) (f b) ≤ dist a b) →
        Fits p.1 (Obj.map f x) c
  lipschitz (s : Finset E) (x : Obj K E) (c r : ℝ) (hr : 0 < r)
      (h : Uniform s x c) (p : Price K E)
      (hLip : ∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ r * dist a b) :
    Fits p x (r*c)
  uniform_cost (s u : Finset E) (hs : s ⊆ u) (x : Obj K E) (c) :
    Uniform s x c → Cost W u x c
  contract (u : Finset E) {I : Type} [Fintype I]
      (s : I → Finset E) (x : I → Obj K E) (c : I → ℝ)
      (h : ∀ i, Uniform (s i) (x i) (c i)) (y : Obj K E)
      (hy : y.supp ⊆ u) (build : (∏ i, x i).Res y) :
    Uniform u y (∑ i, c i)

  -- Lemma 8.2, including simultaneous probes
  probes (s : Finset E) {I : Type} [Fintype I]
      (x : I → Obj K E) (c : I → ℝ)
      (h : ∀ i, x i ≠ 0 → ∀ p : Spatial K E, p.1 (x i) < c i) :
    ∃ u, s ⊆ u ∧ ∃ b : Bundle E, Probes b ∧ b.On u ∧
      ∀ p : Price K E, ShortOn u p → ∀ i, x i ≠ 0 →
        p (x i) + p (tensorObj b.layout (b.Y K)) ≤ c i + b.charge W

class Basics : Prop where
  all (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] : Calculus K E

/-! ## High precision -/

/-- 6.2 (modular preorder and its pricing form). The fixed per-slot selector
size is 2^k (k = 0 for absolute-only case of 6.2).
As in High, precision is policed by arbitrary integer multiples
of n. The upper-limsup bound on denominator precisionCost means eventually
at most (k + ε)n for each ε > 0. Here even frequent witnesses
(meeting the estimates together) suffice. -/
class Lifting : Prop where
  lift (K S X Y : Type) [RCLike K] [Fintype S] [Nontrivial S]
      [Fintype X] [Fintype Y]
      (L : Layout S X) (M : Layout S Y)
      (t : X → ℤ) (x : Y → ℤ) (ht : t ≠ 0) (hx : ∃ i, |x i| = 1)
      (m : Mode) (hm : Valid m) (k : ℕ)
      (h : ∀ (q : ℕ) (ε : ℝ), 0 < ε → ∀ n₀ : ℕ, ∃ n ≥ n₀, ∃ h : ℕ,
        precisionCost m h ≤ (k + ε) * n ∧
        ∃ a : (Fin n → X) → K, Near m (q*n) h (tpow (fun i => (t i : K)) n) a ∧
          ∀ p : Price K S, p.width id = 1 →
            p.ρ (tensorObj (L.pow n) a) ≤ p.ρ (tensorObj M (fun i => (x i : K))) ^ n) :
    let u := tensorObj L (fun i => (t i : ℚ))
    let v := tensorObj M (fun i => (x i : ℚ))
    AsymptoticOrder {u} {v * (Raw.label ℚ id (Fin (2^k))).obj} ∧
    (k = 0 → AsymptoticOrder {u} {v}) ∧
    ∀ p : Price ℚ S, p u ≤ p v + k * p.width id

/-- 6.1 with finite thresholds. -/
class High : Prop where
  bound (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E]
      (flat : AdmitsRationalPrice E) (m : Mode) (hm : Valid m)
      (s : Finset E) (R ε : ℝ) (hε : 0 < ε) :
    ∃ Q n₀ : ℕ, ∀ n ≥ n₀, ∀ (b : Bundle E), b.On s → b.load ≤ R * n →
      ∀ (x : b.Index → K) (h : ℕ), Near m (Q*n) h (b.Y K) x →
        ∀ (c : ℝ), 0 ≤ c → Cost W s (tensorObj b.layout x) c →
          b.charge W ≤ c + W s * precisionCost m h + ε * n

def depth (n : ℕ) := n^2 * (2^n - 1)

def ramp (d n : ℕ) (z : Fin (2^n) × Fin (2^n)) : K :=
  ((d : K)^(n^2)) ^ ((z.1.val : ℤ) - z.2.val)

/-- Line 1365. -/
class Example : Prop where
  matrix (K : Type) [RCLike K] (d : ℕ) (hd : Valid (some d)) (n : ℕ) :
    let J := Fin (2^n)
    let A := ramp K d n
    (∀ i : J, A (i,i) = 1) ∧
    (∀ i j : J, j < i → Grid d (↑(n^2 : ℕ)) (A (i,j))) ∧
    (∀ i j : J, i < j →
      ‖A (i,j)‖ ≤ ((d : ℝ)^(n^2))⁻¹ ∧ Grid d (-(depth n : ℤ)) (A (i,j))) ∧
    (∃ f g : J → K, A = tmul f g) ∧
    (∀ (S : Type) (p : Price K S) (a b), p (tensorObj (Layout.wire a b J) A) = 0) ∧
    IsLeast {h | Near (some d) (n^2) h (wire J K) A} (depth n)
  asymptotic (d : ℕ) :
    Tendsto (fun n : ℕ => precisionCost (some d) (depth n) / n) atTop (𝓝 1)

/-- Backing for equivalent precision normalizations. -/
class UnitsLaw : Prop where
  forward (K : Type) [RCLike K] (d : ℕ) (hd : Valid (some d))
      (q h : ℕ) (r : ℝ) (hqr : q ≤ r) (x e : K)
      (he : ‖e‖ ≤ (d:ℝ)^(-r))
      (hs : Grid d (-(h:ℤ)) e) (hl : Grid d (⌈r⌉₊ : ℤ) (x-e)) :
    Noise (some d) q h x
  back (K : Type) [RCLike K] (d : ℕ) (hd : Valid (some d))
      (q h : ℕ) (x : K) (hx : Noise (some d) (d*q) h x) :
    ∃ e : K, ‖e‖ ≤ ((d:ℝ)^q)⁻¹ ∧ Grid d (-(h:ℤ)) e ∧ Grid d q (x-e)

/-! ## Movements -/

abbrev legs {I S : Type} (D : I → Type) (a : I → S) :=
  Layout.pi fun i => Layout.atom (a i) (D i)

/-- Interpolation operator: combine inputs indexed by Ω. -/
def mix {K X Y Ω : Type} [Field K] (f : Y → Ω → X → ℤ)
    (x : Ω → X → K) (y : Y) : K :=
  ∑ᶠ e, ∑ᶠ i, (f y e i : K) * x e i

def mass {X Ω : Type} (v : Ω → X → ℤ) : ℝ :=
  ∑ᶠ e, ∑ᶠ i, ‖v e i‖

def Returned {S : Type} (s : Finset S) (r : ℝ) (b : Bundle S) : Prop :=
  b.On s ∧ (∀ j, Function.Injective (b.loc j)) ∧ b.load ≤ r

/-- Copying a label. -/
def copied {X J K : Type} [Zero K] (j : X → J) (x : X → K) (u : X × J) : K :=
  if u.2 = j u.1 then x u.1 else 0

/-- A zero-one operation extending copying with catalyst,
also defined on inconsistent inputs. -/
def masked {X J K B : Type} [Zero K] (m : (X × J) × B → Bool) (x : X → K) :
    (X × J) × B → K :=
  fun u => if m u then x u.1.1 else 0

structure Moves : Prop where
  -- Interpolate the marked legs; any unmarked legs may stand still (a i = b i).
  -- Take Ω indexing the choices in the support of the desired joint law.
  interpolate (s : Finset E) (I : Type) [Fintype I]
      (R ε : ℝ) (hε : 0 < ε) :
    ∃ C n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (D : I → Type) [∀ i, Fintype (D i)], (∑ i, bits (D i)) ≤ R * n →
    ∀ (Ω : Type) [Fintype Ω] (choice : Ω → I → Bool)
      (μ c : Ω → ℝ), (∀ e, 0 ≤ μ e) → (∑ e, μ e) = 1 →
    ∀ a b : I → E,
    let t i := ∑ e, if choice e i then μ e else 0
    let z i := (1 - t i) • a i + t i • b i
    let loc e i := if choice e i then b i else a i
    let X := ∀ i, D i
    (∀ i, a i ∈ s ∧ b i ∈ s ∧ z i ∈ s) →
    ∃ r : Bundle E, Returned s (C * n) r ∧
    ∃ f : X × r.Index → Ω → X → ℤ,
      (∀ y, mass (f y) ≤ 2 ^ (C*n)) ∧
      (∀ x, mix f (fun _ => x) = tmul x (r.Y K)) ∧
      -- means input cost bounds c give the averaged output net cost bound;
      -- we give per-price estimates and even allow a common offset
      ∀ (p : Price K E), distortion W s p = 1 →
      ∀ (x : Ω → X → K) (u : ℝ),
        (∀ e, Fits p (tensorObj (legs D (loc e)) (x e)) (c e + u)) →
        Fits p (tensorObj ((legs D z).prod r.layout) (mix f x))
          ((∑ e, μ e * c e) + u + ε * n + r.charge W)

  -- Copy to y. The reading property on the input support is pairwise.
  clone (s : Finset E) (R ε : ℝ) (hε : 0 < ε) :
    ∃ C n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (a : Finset E), a.Nonempty → a ⊆ s → ∀ y ∈ s,
    ∀ (X J : Type) [Fintype X] [Fintype J] [Nonempty J],
    bits X ≤ R * n →
    ∀ (L : Layout E X), L.supp ⊆ s → ∀ (x : X → K) (j : X → J),
    (∀ i ∈ a, ∀ u v, x u ≠ 0 → x v ≠ 0 → L.rel i u v → j u = j v) →
    ∃ r : Bundle E, Returned s (C * n) r ∧
    ∃ m : (X × J) × r.Index → Bool,
      masked m x = tmul (copied j x) (r.Y K) ∧
      (∀ u, m u = true → u.1.2 ∈ Set.range j) ∧
      ∀ (x' : X → K) (c : ℝ), Cost W s (tensorObj L x') c →
        Cost W s (tensorObj ((L.prod (Layout.atom y J)).prod r.layout) (masked m x'))
          (c + (W (insert y a) - W a) * bits J + ε * n + r.charge W)

class Tools : Prop where
  moves (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] : Moves K E
  near {K X Y Ω : Type} [RCLike K] [Fintype X] [Fintype Ω]
      (m : Mode) (hm : Valid m)
      (f : Y → Ω → X → ℤ) (cost : ℕ) (hc : ∀ y, mass (f y) ≤ 2^cost)
      (x x' : Ω → X → K) (q h : ℕ)
      (hx : ∀ e, Near m (q+cost) h (x e) (x' e)) :
    Near m q h (mix f x) (mix f x')

/-! ## Boundary estimate -/

open scoped RealInnerProductSpace

/-- Normalized angular measure (on vectors, carried by the unit sphere). -/
structure Angular (μ : Measure E) : Prop where
  finite : IsFiniteMeasure μ
  unit : ∀ᵐ g ∂μ, ‖g‖ = 1
  regular (i : E) : i ≠ 0 → ∀ᵐ g ∂μ, ⟪i, g⟫ ≠ 0
  invariant (f : E ≃ₗᵢ[ℝ] E) : μ.map f = μ
  width (s : Finset E) (h : s.Nonempty) :
    ∫ g, s.sup' h (fun x => ⟪x, g⟫) ∂μ = W s

class AngularLaw : Prop where
  exists_measure (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] :
    ∃ μ, Angular E μ

/-- Sphere directions away from a finite family of walls,
specified by nonzero normals. -/
def directions (walls : Finset E) : Set E :=
  {g | ‖g‖ = 1 ∧ ∀ w ∈ walls, ⟪w, g⟫ ≠ 0}

structure Boundary (μ : Measure E) : Prop where
  -- Bundle example; each projection onto chosen input words is bijective.
  pivot (b : Bundle E) :
    ∃ pivot : E → ∀ j, b.P j, ∀ g j i, ⟪b.loc j i, g⟫ ≤ ⟪b.loc j (pivot g j), g⟫
  demo (b : Bundle E) (pivot : E → ∀ j, b.P j)
      (h : ∀ g, ‖g‖ = 1 → ∀ j i, ⟪b.loc j i, g⟫ ≤ ⟪b.loc j (pivot g j), g⟫) :
    let f := fun g => ∑ j, bits (b.A j) * ⟪b.loc j (pivot g j), g⟫
    (∀ g, Function.Bijective (fun x : Function.support (b.Y K) =>
      fun j => x.1 j (pivot g j))) ∧ Integrable f μ ∧ (∫ g, f g ∂μ) = b.charge W

  -- Lemma 7.1: uniform thresholds; walls can vary too.
  bound (flat : AdmitsRationalPrice E) (s : Finset E) (m : Mode) (hm : Valid m)
      (R ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (_ : 0 < δ) (Q n₀ : ℕ), ∀ n ≥ n₀,
    ∀ (I : Type) [Fintype I] (D : I → Type)
      [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)],
      (∑ i, bits (D i)) ≤ R * n →
    ∀ (x : I → E), (∀ i, x i ∈ s) →
    ∀ (b b' : (∀ i, D i) → K),
      b ≠ 0 → (∀ j, b j = 0 ∨ b j = 1 ∨ b j = -1) →
    ∀ (walls : Finset E) (inc : E → Finset I),
      0 ∉ walls →
      (∀ g ∈ directions E walls, ∀ᶠ v in 𝓝[directions E walls] g, inc v = inc g) →
      (∀ g ∈ directions E walls, Function.Bijective
        (fun j : Function.support b => fun i : inc g => j.1 i)) →
    ∀ (h : ℕ), precisionCost m h ≤ δ * n → Near m (Q*n) h b b' →
    ∀ (c : ℝ), 0 ≤ c → Uniform s (tensorObj (legs D x) b') c →
      let f := fun g => ∑ i ∈ inc g, bits (D i) * ⟪x i, g⟫
      Integrable f μ ∧ (∫ g, f g ∂μ) ≤ c + ε * n

class Flux : Prop where
  boundary (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) (h : Angular E μ) : Boundary K E μ

/-! ## Fixed accuracy -/

variable {K E}

def gather (b : Bundle E) (o : E) : ℝ :=
  ∑ j, bits (b.A j) * ∑ i, dist (b.loc j i) o

def excess (b : Bundle E) (x : b.Index → K) : ℝ :=
  max 0 (P (tensorObj b.layout x) - b.charge W)

variable (K E)

/-- 8.1 and the trace estimate. -/
structure Sharp : Prop where
  bound (s : Finset E) (b : Bundle E) (hb : b.On s)
      (Z L G : b.Index → K) (α β : ℝ) (h : Split (b.Y K) Z L G α β) :
    Z ≠ 0 ∧ (1-α-β) * (b.charge W - P (tensorObj b.layout Z)) ≤
      α * excess b L + β * excess b G + W s * entropy α β

  geometry (s : Finset E) (b : Bundle E) (hb : b.On s) :
    (∀ (x : b.Index → K) (o : E), excess b x ≤ gather b o - b.charge W) ∧
    excess b (0 : b.Index → K) = 0 ∧
    ∃ o : E, (∀ y, gather b o ≤ gather b y) ∧
      gather b o - b.charge W ≤ Metric.diam (s : Set E) * bits b.Index

  parity (b : Bundle E) (Z : b.Index → K)
      (h : ∀ i, Grid 2 1 (b.Y K i - Z i)) :
    Z ≠ 0 ∧ b.charge W ≤ P (tensorObj b.layout Z)

  trace_bound (s : Finset E) (b : Bundle E) (hb : b.On s)
      (Z L G : b.Index → K) (α β : ℝ) (h : Split (b.Y K) Z L G α β) :
    (1-α-β) * (b.charge W - P (tensorObj b.layout Z)) ≤
      (α+β) * Metric.diam (s : Set E) * bits b.Index + W s * Real.logb 2 3

class Barrier : Prop where
  sharp (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E]
      (flat : AdmitsRationalPrice E) : Sharp K E
  entropy_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    entropy a b ≤ Real.logb 2 3

/-- Family of correlation tests. -/
def Accurate (h : Obj K E → ℝ) : Prop :=
  ∀ (s : Finset E) (b : Bundle E) (_ : b.On s) (x : b.Index → K),
    0 < cosine x (b.Y K) →
    b.charge W ≤ h (tensorObj b.layout x) + W s * Real.logb 2 ((cosine x (b.Y K)^2)⁻¹)

def oneLabel {S : Type} (s : Finset S) (hs : s.Nonempty)
    (A : Type) [Fintype A] [Nonempty A] : Bundle S where
  J := Unit
  P _ := s
  A _ := A
  loc _ := (↑)
  neP _ := hs.to_subtype

structure Agreement : Prop where
  -- 8.3
  accurate : Accurate K E P
  equality (s : Finset E) (hs : s.Nonempty)
      (A : Type) [Fintype A] [Nonempty A] (r : Finset A) (hr : r.Nonempty) :
    let b := oneLabel s hs A
    let x : b.Index → K := fun i => if ∀ a, i () a ∈ r then b.Y K i else 0
    let z := tensorObj b.layout x
    let g := cosine x (b.Y K)
    0 < g ∧ g^2 = r.card / (Fintype.card A : ℝ) ∧
      (∀ p : Spatial K E, p.1 z = W s * Real.logb 2 r.card) ∧
      b.charge W = P z + W s * Real.logb 2 ((g^2)⁻¹)

  -- 8.4
  simultaneous :
    ∃ μ : Measure (Spatial K E), IsProbabilityMeasure μ ∧
      (∀ x, Integrable (fun p => p.1 x) μ) ∧
      let h := fun x => ∫ p, p.1 x ∂μ
      Accurate K E h ∧ (∀ x y, x ≠ 0 → y ≠ 0 → h (x*y) = h x + h y)

class Correlation : Prop where
  agreement (K E : Type) [RCLike K] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E]
      (flat : AdmitsRationalPrice E) : Agreement K E

/-- Product of binary wires joining opposite unit vectors;
includes standard basis directions. -/
def Opposite (b : Bundle E) : Prop :=
  Probes b ∧ ∀ j, ∃ x : E, ‖x‖ = 1 ∧ b.ends j = {-x,x}

/-- 8.5. -/
class Coordinate : Prop where
  bound (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] (flat : AdmitsRationalPrice E) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
    ∀ (K : Type) [RCLike K] (b : Bundle E), Opposite E b →
      IsLeast (Set.range (fun o => gather b o - b.charge W)) 0 ∧
      ∀ (B n : ℕ), 1 ≤ n → n = Fintype.card b.J →
      ∀ (Z : b.Index → K), (∀ i, Grid 2 (-(B:ℤ)) (Z i)) →
      (∀ i, ∃ m, Grid 2 (4*n : ℕ) m ∧
        ‖b.Y K i - Z i - m‖ ≤ ((2:ℝ)^(4*n))⁻¹) →
      let u := P (tensorObj b.layout Z)
      Z ≠ 0 ∧ 2*n - u ≤ C * (1 + Real.logb 2 (1 + B / (n:ℝ))) ∧
      (n₀ ≤ n → B ≤ n^2 → 2*n - u < Real.sqrt n)

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Copy

/-! ### OAI.NumberTheory.Transcendence.TensorRate.GaussianLimit -/
/-
Includes material adapted from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
* OAI/LinearAlgebra/SpectralBooks/GaussianTies.lean (`regular`)
* OAI/LinearAlgebra/SpectralBooks/Width.lean via `MeanWidth` (pole limit)
-/

private theorem tendsto_max_sub_mul (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Filter.Tendsto (fun a : ℝ ↦ max (b - a * s) 0) Filter.atTop
      (nhds (if s = 0 then max b 0 else 0)) := by
  by_cases h : s = 0
  · simp [h]
  · simp only [h, ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop (b / s)] with a ha
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mp ha))).symm

/-!
# Two representations of W, and pole limits

Scaling and projecting the Gaussian gives the angular normalization
on the sphere in any positive dimension. Cf. existing more explicit density /
change-of-variables treatment in `OAI/LinearAlgebra/SpectralBooks/AngularWidth.lean`.

In both representations we give an asymptotic increment formula,
generalizing the existing mean width marginal (`MeanWidth`).
See also the existing pole method and DCT in
`ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Boundary.Geometry` (plane/circle).
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Pole

open DiagonalPrice
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Width represented as an integral of the support function. -/
structure Represents (μ : Measure E) (c : ℝ) : Prop where
  int : Integrable (fun g => g) μ
  eqn : ∀ S (h : Finset.Nonempty S), W S = c * ∫ g, support S h g ∂μ

variable [BorelSpace E]

theorem gaussian : Represents (stdGaussian E) (Real.sqrt (2 * Real.pi)) :=
  ⟨IsGaussian.integrable_fun_id, fun _ h => W_eq h⟩

theorem regular {x : E} (hx : x ≠ 0) : ∀ᵐ g ∂stdGaussian E, ⟪x, g⟫ ≠ 0 := by
  let L : StrongDual ℝ E := innerSL ℝ x
  have : NullSingletonClass ((stdGaussian E).map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    rw [variance_dual_stdGaussian, ne_eq, Real.toNNReal_eq_zero, not_le]
    simpa only [L, innerSL_apply_norm] using sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hzero := measure_singleton (μ := (stdGaussian E).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  simp only [ae_iff, not_not]
  exact hzero

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_support (s : Finset E) (h : s.Nonempty) : Continuous (support s h) := by
  unfold support; fun_prop

theorem assemblyStepAngular : Copy.AngularLaw := by
  constructor
  intro E _ _ _ _ _ _
  let c := Real.sqrt (2 * Real.pi)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  let w (g : E) := ENNReal.ofReal (c * ‖g‖)
  have hw : Measurable w := by unfold w; fun_prop
  let p : E → E := NormedSpace.normalize
  have hp : Measurable p := by unfold p NormedSpace.normalize; fun_prop
  let μ := stdGaussian E
  have hn : ∀ᵐ g ∂μ, g ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0:E)
    filter_upwards [regular hx] with g hg using by rintro rfl; simp at hg
  let σ := μ.withDensity w
  have lift {P : E → Prop} (hP : MeasurableSet {g | P g}) (h : ∀ᵐ g ∂μ, P (p g)) :
      ∀ᵐ g ∂σ.map p, P g :=
    (ae_map_iff hp.aemeasurable hP).2 (h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le)
  have : IsFiniteMeasure σ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (IsGaussian.integrable_fun_id.norm.const_mul c).lintegral_lt_top
  refine ⟨σ.map p, inferInstance, ?_, ?_, ?_, ?_⟩
  · apply lift (measurableSet_eq_fun (by fun_prop) measurable_const)
    filter_upwards [hn] with g hg using NormedSpace.norm_normalize hg
  · intro x hx
    apply lift (measurableSet_eq_fun (by fun_prop) measurable_const).compl
    filter_upwards [hn, regular hx] with g hg hn
    simpa [p, NormedSpace.normalize, real_inner_smul_right, hg] using hn
  · intro f
    have mf := f.continuous.measurable
    have hs : σ.map f = σ := by
      ext s ms
      rw [Measure.map_apply mf ms, withDensity_apply _ (mf ms), withDensity_apply _ ms]
      have e := setLIntegral_map (μ := stdGaussian E) ms hw mf
      simpa only [stdGaussian_map, w, f.norm_map] using e.symm
    have square : f ∘ p = p ∘ f := by funext g; simp [p, NormedSpace.normalize]
    rw [Measure.map_map mf hp, square, ← Measure.map_map hp mf, hs]
  · intro s h
    simp_rw [show (fun g => s.sup' h (fun x => ⟪x, g⟫)) = support s h from by
      funext g; simp only [support, real_inner_comm _ g]]
    rw [integral_map hp.aemeasurable (continuous_support ..).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw (.of_forall fun _ => ENNReal.ofReal_lt_top),
      gaussian.eqn s h, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    dsimp only [w, p]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hc (norm_nonneg g)), mul_assoc,
      ← support_smul_direction _ _ _ (norm_nonneg g), NormedSpace.norm_smul_normalize]

theorem angular {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (a : Copy.Angular E μ) : Represents μ 1 where
  int := by
    have := a.finite
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [a.unit] with _ h using h.le
  eqn s h := by
    rw [one_mul, ← a.width s h]
    congr 1
    funext g
    simp only [support, real_inner_comm _ g]

variable {μ : Measure E} {c : ℝ}

/-! ### Adding a batch of sites at one pole -/

omit [BorelSpace E] in
-- As in MeanWidth.integrable_support.
theorem Represents.int_support (h : Represents μ c) (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) μ := by
  rw [show support S hS = S.sup' hS (fun x u => ⟪u, x⟫) from by
    funext u; rw [Finset.sup'_apply]; rfl]
  exact Finset.sup'_induction hS _ (p := fun f : E → ℝ => Integrable f μ)
    (fun _ hf _ hg => hf.sup hg) fun x _ => h.int.inner_const x

variable {V Q : Finset E} {v : E}

/-- Limiting integrand for adding sites Q at pole v,
by the support formula. -/
def gain (hV : V.Nonempty) (hQ : Q.Nonempty) (p v g : E) : ℝ :=
  if support V hV g = ⟪g, v⟫ then max (⟪g, v⟫ - ⟪g, p⟫ + support Q hQ g) 0 else 0

set_option maxHeartbeats 800000 in
theorem Represents.int_gain (h : Represents μ c)
    (hV : V.Nonempty) (hQ : Q.Nonempty) (p v : E) :
    Integrable (gain hV hQ p v) μ := by
  have m := measurableSet_eq_fun (continuous_support V hV).measurable
    (show Measurable (fun g => ⟪g, v⟫) from by fun_prop)
  exact ((((h.int.inner_const v).sub (h.int.inner_const p)).add
    (h.int_support Q hQ)).sup (integrable_zero _ _ _)).indicator m

set_option maxHeartbeats 800000 in
omit [BorelSpace E] in
theorem Represents.limit [DecidableEq E] (h : Represents μ c)
    (hv : v ∈ V) (hQ : Q.Nonempty) (p : E) :
    Tendsto (fun t : ℝ =>
      W (V.image (fun x => p + t • x) ∪ Q.image (fun y => (t + 1) • v + y))
        - W (V.image (fun x => p + t • x))) atTop
      (𝓝 (c * ∫ g, gain ⟨v, hv⟩ hQ p v g ∂μ)) := by
  have ne := show V.Nonempty from ⟨v, hv⟩
  let s g := support V ne g - ⟪g, v⟫
  let b g := ⟪g, v⟫ - ⟪g, p⟫ + support Q hQ g
  have si := (h.int_support V ne).sub (h.int.inner_const v)
  have bi := ((h.int.inner_const v).sub (h.int.inner_const p)).add (h.int_support Q hQ)
  have hs (g) : 0 ≤ s g := sub_nonneg.mpr (Finset.le_sup' (fun x => ⟪g, x⟫) hv)
  have z : Integrable (fun _ => (0:ℝ)) μ := integrable_zero ..
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun g => max (b g) 0)
      (F := fun (t : ℝ) g => max (b g - t * s g) 0) ?_ ?_ (bi.sup z) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have l := ne.image (fun x => p + t • x)
    have r := hQ.image (fun y => (t + 1) • v + y)
    rw [h.eqn _ (l.mono Finset.subset_union_left), h.eqn _ l, ← mul_sub,
      ← integral_sub (h.int_support ..) (h.int_support ..)]
    congr 1
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [support, Finset.sup'_union l r, Finset.sup'_image, Function.comp_def,
      inner_add_right, real_inner_smul_right, ← Finset.add_sup', ← Finset.mul₀_sup' ht, b, s]
    rw [max_comm (_ + t * _), ← max_sub_sub_right, sub_self]
    congr 1
    ring
  · exact .of_forall fun t =>
      ((bi.sub (si.const_mul t)).sup z).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine .of_forall fun g => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (mul_nonneg ht (hs g))) le_rfl
  · refine .of_forall fun g => ?_
    simpa only [s, sub_eq_zero, b, gain] using tendsto_max_sub_mul (b g) (hs g)

/-! ### Flux cancellation

This calculation will be used in both directions, to gather and to
distribute the digits. Related: existing `ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Boundary.Geometry`.
-/

/-- Limiting fee. -/
def fee (μ : Measure E) (c : ℝ) (hV : V.Nonempty) (hQ : Q.Nonempty) (p v : E) : ℝ :=
  c * ∫ g, gain hV hQ p v g ∂μ

theorem Represents.flux (h : Represents μ c)
    {U J : Type*} [Fintype U] [Fintype J]
    (hV : V.Nonempty) (pole : U → E)
    (x : J → E) (q : U → J → Finset E) (hq : ∀ u j, (q u j).Nonempty)
    (weight : U → J → ℝ) (a : ℝ) (f : E → ℝ)
    (hs : ∀ᵐ g ∂μ, ∃ u,
      (∀ v, support V hV g = ⟪g, pole v⟫ ↔ v = u) ∧
      (∑ j, weight u j) = a ∧
      (∀ j, ⟪g, x j⟫ - support _ (hq u j) g ≤ support V hV g) ∧
      f g = ∑ j, weight u j * (⟪g, x j⟫ - support _ (hq u j) g)) :
    Integrable f μ ∧
    (∑ u, ∑ j, weight u j * fee μ c hV (hq u j) (x j) (pole u)) =
      a * W V - c * ∫ g, f g ∂μ := by
  let p u j g := weight u j * gain hV (hq u j) (x j) (pole u) g
  have pi u j : Integrable (p u j) μ := (h.int_gain ..).const_mul _
  have ae : ∀ᵐ g ∂μ, a * support V hV g - (∑ u, ∑ j, p u j g) = f g := by
    filter_upwards [hs] with g hg
    obtain ⟨u, uniq, ea, le, ef⟩ := hg
    rw [Finset.sum_eq_single u, ← ea, Finset.sum_mul, ← Finset.sum_sub_distrib, ef]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [p]
      have e := (uniq u).mpr rfl
      rw [gain, ite_eq_left e, ← e, max_eq_left (by linarith only [le j])]
      ring
    · intro v _ hv
      simp [p, gain, uniq, hv]
    · simp
  have si := (h.int_support V hV).const_mul a
  have pj (u) : Integrable (fun g => ∑ j, p u j g) μ :=
    integrable_finsetSum _ (fun j _ => pi u j)
  have pu := integrable_finsetSum Finset.univ (fun u _ => pj u)
  refine ⟨(si.sub pu).congr ae, ?_⟩
  rw [h.eqn V hV, ← integral_congr_ae ae, integral_sub si pu, integral_const_mul,
    mul_left_comm a c, mul_sub, sub_sub_cancel,
    integral_finsetSum _ (fun u _ => pj u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun j _ => pi u j), Finset.mul_sum]
  simp only [p, fee, integral_const_mul, mul_left_comm c]

/-! ### Zonotope pole family
Same idea as in `ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Boundary.Geometry`.
-/

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (s : Finset E)

/-- Pole tags (all sign vectors). -/
abbrev Tag := s → Bool

def tip (t : Tag s) : E :=
  ∑ i : s, if t i then i.1 else -i.1

def win (g : E) : Tag s := fun i => decide (0 < ⟪g, i.1⟫)

def tips : Finset E := Finset.univ.image (tip s)

omit [InnerProductSpace ℝ E] in
theorem tip_mem (t) : tip s t ∈ tips s := Finset.mem_image_of_mem _ (Finset.mem_univ _)

omit [InnerProductSpace ℝ E] in
theorem tips_ne : (tips s).Nonempty := ⟨_, tip_mem s default⟩

private theorem le_term (t : Tag s) (g : E) (i : s) :
    ⟪g, if t i then i.1 else -i.1⟫ ≤ |⟪g, i.1⟫| := by
  split
  · exact le_abs_self _
  · rw [inner_neg_right]
    exact neg_le_abs _

private theorem eq_total (g : E) :
    ⟪g, tip s (win s g)⟫ = ∑ i : s, |⟪g, i.1⟫| := by
  rw [tip, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_ge 0 ⟪g, i.1⟫ with h|h
  · simp [win, h, abs_of_pos h]
  · simp [win, h.not_gt, abs_of_nonpos h]

theorem support_tips (g : E) :
    support _ (tips_ne s) g = ∑ i : s, |⟪g, i.1⟫| := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x hx => ?_
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    rw [tip, inner_sum]
    exact Finset.sum_le_sum fun i _ => le_term s t g i
  · rw [← eq_total]
    exact Finset.le_sup' (fun x => ⟪g, x⟫) (tip_mem ..)

theorem abs_le_tips {x : E} (hx : x ≠ 0 → x ∈ s) (g : E) :
    |⟪g, x⟫| ≤ support _ (tips_ne s) g := by
  rw [support_tips]
  by_cases h : x = 0
  · simp only [h, inner_zero_right, abs_zero]
    positivity
  · exact Finset.single_le_sum (f := fun i : s => |⟪g, i.1⟫|)
      (by intros; positivity) (Finset.mem_univ ⟨x, hx h⟩)

theorem uniq_tips (g : E) (hg : ∀ i ∈ s, ⟪g, i⟫ ≠ 0) (t) :
    support _ (tips_ne s) g = ⟪g, tip s t⟫ ↔ t = win s g := by
  rw [support_tips]
  refine ⟨?_, by rintro rfl; rw [eq_total]⟩
  rw [tip, inner_sum]
  intro e
  funext i
  have k := (Finset.sum_eq_sum_iff_of_le (fun j _ => le_term s t g j)).mp e.symm i (Finset.mem_univ _)
  simp only [win]
  rcases (hg i i.2).lt_or_gt with h|h
  · rw [decide_eq_false h.not_gt]
    by_contra! ht
    rw [ite_eq_left (by simpa using ht), abs_of_neg h] at k
    linarith only [h, k]
  · rw [decide_eq_true h]
    by_contra ht
    rw [ite_eq_right ht, inner_neg_right, abs_of_pos h] at k
    linarith only [h, k]

end

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Pole

/-! ### OAI.NumberTheory.Transcendence.TensorRate.NormalCone -/
/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
Sources in OAI/LinearAlgebra/SpectralBooks:
GaussianTies WidthPartition ConvexPatch LocalPatch FlatPatch

Citations in source comments (e.g. “manuscript”) as in those originals.
-/


namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! # Uniqueness of projections of a finite set in a Gaussian direction -/

namespace DiagonalPrice

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Almost every Gaussian direction separates every pair in a finite point set. -/
theorem ae_no_ties (S : Finset E) :
    ∀ᵐ u ∂stdGaussian E, ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y := by
  apply (ae_ball_iff S.countable_toSet).2
  intro x _
  apply (ae_ball_iff S.countable_toSet).2
  intro y _
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ _ ↦ hxy
  have h : ∀ᵐ u ∂stdGaussian E, ⟪u, x⟫ ≠ ⟪u, y⟫ := by
    simpa only [← real_inner_comm (x - y), inner_sub_right, Ne, sub_eq_zero]
      using Pole.regular (sub_ne_zero.mpr hxy)
  filter_upwards [h] with u hu heq using False.elim (hu heq)

end

end DiagonalPrice

/-! # Splitting mean width over the maximizing sites

The normal cones cover all directions and have Gaussian-null pairwise overlaps.
This yields the sum of the marginal integrals at the end of the flat diagonal law.
-/

namespace DiagonalPrice

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translate the sites so that the specified vertex is the origin. -/
def centeredSites (S : Finset E) (v : E) : Finset E := S.image (· - v)

theorem mem_normalConeAtZero_centeredSites (S : Finset E) (v u : E) :
    u ∈ normalConeAtZero (centeredSites S v) ↔ ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  simp [normalConeAtZero, centeredSites, inner_sub_right]

theorem sum_normalCone_indicators {S : Finset E} (h0 : 0 ∈ S) (u : E)
    (htie : ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y) :
    ∑ v ∈ S, (normalConeAtZero (centeredSites S v)).indicator (fun g ↦ max ⟪g, v⟫ 0) u =
      support S ⟨0, h0⟩ u := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' (s := S) ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)
  change support S ⟨0, h0⟩ u = ⟪u, v⟫ at hmax
  have hu : ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := fun w hw ↦
    (S.le_sup' (fun x ↦ ⟪u, x⟫) hw).trans_eq hmax
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [Set.indicator_of_mem ((mem_normalConeAtZero_centeredSites S v u).mpr hu)]
    exact (max_eq_left ((support_nonneg_of_zero_mem h0 u).trans_eq hmax)).trans hmax.symm
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro h
    have hle := (mem_normalConeAtZero_centeredSites S w u).mp h v hv
    exact hne (htie w hw v hv (le_antisymm (hu w hw) hle))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Summing over all original sites gives the width exactly when the origin is
among the sites. The Gaussian hyperplanes on which the maximizer ties are null. -/
theorem sum_normalCone_marginals {S : Finset E} (h0 : 0 ∈ S) :
    ∑ v ∈ S, Real.sqrt (2 * Real.pi) *
      ∫ u in normalConeAtZero (centeredSites S v), max ⟪u, v⟫ 0 ∂stdGaussian E =
      meanWidth S ⟨0, h0⟩ := by
  rw [← Finset.mul_sum]
  unfold meanWidth
  congr 1
  simp_rw [← integral_indicator (measurableSet_normalConeAtZero _)]
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((ae_no_ties S).mono fun u hu ↦ sum_normalCone_indicators h0 u hu)
  · intro v _
    exact ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) v |>.sup
      (integrable_const 0)).indicator (measurableSet_normalConeAtZero _)

end

end

end DiagonalPrice

/-! # Recovering a convex dilation profile from its one-sided slopes -/

namespace DiagonalPrice

open Set Filter
open scoped Topology

private theorem convexPatch_tendsto_increment {f : ℝ → ℝ} {t : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 (derivWithin f (Ioi t) t)) := by
  have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
  have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hti
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact lt_add_of_pos_right t hh
  simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd).comp hshift

/-- The last real-variable step of the flat diagonal law. Here `f t` is the price
of the configuration dilated by `t` and `W` is its normalized mean width. -/
theorem convexPatch_price_eq_of_increment_limsup {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1,
      limsup (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) ≤ W) :
    f 1 = W := by
  have hderiv₀ : HasDerivWithinAt f W (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    change Tendsto (fun h ↦ slope f 0 h) _ _
    simpa only [slope_def_field, hzero, sub_zero] using htangent
  have hline : EqOn f (fun t ↦ W * t) (Ioo 0 1) := by
    intro t ht
    have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
    have hlim := convexPatch_tendsto_increment hconv ht
    have hupper := hinc t ht
    rw [hlim.limsup_eq] at hupper
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hlo := hconv.le_slope_of_hasDerivWithinAt_Ioi h₀ (interior_subset hti) ht.1 hderiv₀
    have hhi := (hconv.slope_le_leftDeriv_of_mem_interior h₀ hti ht.1).trans
      ((hconv.leftDeriv_le_rightDeriv_of_mem_interior hti).trans hupper)
    have heq := le_antisymm hhi hlo
    simp only [slope_def_field, hzero, sub_zero] at heq
    exact (div_eq_iff ht.1.ne').mp heq
  have hclosed := hline.of_subset_closure hcont (continuous_const.mul continuous_id).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  simpa using hclosed (right_mem_Icc.mpr zero_le_one)

/-- Version of the convex patch argument using an eventual epsilon bound for
each interior difference quotient. -/
theorem convexPatch_price_eq_of_eventually_increment_le {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1, ∀ ε > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (f (t + h) - f t) / h ≤ W + ε) :
    f 1 = W := by
  apply convexPatch_price_eq_of_increment_limsup hconv hcont hzero htangent
  intro t ht
  have hlim := convexPatch_tendsto_increment hconv ht
  rw [hlim.limsup_eq]
  exact le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto hlim (hinc t ht ε hε)

end DiagonalPrice

/-!
# Local comparison at a site of a convex Euclidean patch

To estimate the increment when a new site separates from an old one, shrink
the configuration about the old site. The contracted points lie in its convex
hull. On dividing by the step size, the prices of the contracted configurations
converge to the tangent mean widths. Taking the dilation to infinity isolates
the directions that support the original site.
-/

namespace DiagonalPrice

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized prices of translated and contracted finite configurations have
the specified Gaussian mean width as their tangent price at `y`. -/
def HasTangentMeanWidth (δ : Finset E → ℝ) (y : E) : Prop :=
  ∀ (U : Finset E) (hU : U.Nonempty),
    Tendsto (fun h : ℝ ↦ δ (U.image (fun w ↦ y + h • w)) / h)
      (𝓝[>] 0) (𝓝 (meanWidth U hU))

variable (δ : Finset E → ℝ)
  (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
  (hsub : IntersectingSubmodular δ)
  {S : Finset E}
  (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) →
    δ (S ∪ T) = δ S)

include hmono hsub hhull

omit [BorelSpace E] in
/-- At a fixed dilation `M`, the price increment at a site is bounded to
first order by the width increment of the centered dilate. -/
theorem eventually_price_increment_div_le_dilated {y : E} (hy : y ∈ S) (v : E)
    (htangent : HasTangentMeanWidth δ y) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    let U := (centeredSites S y).image (M • ·)
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      meanWidth (insert v U) (Finset.insert_nonempty _ _) -
      meanWidth U ((Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _) + ε := by
  let U := (centeredSites S y).image (M • ·)
  have hU : U.Nonempty := (Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _
  have hlim := (htangent (insert v U) (Finset.insert_nonempty _ _)).sub (htangent U hU)
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM), happ] with h hh hbound
  let P := U.image (fun w ↦ y + h • w)
  have hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [smul_smul]
    apply segment_subset_convexHull (s := (S : Set E)) hy ha
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨mul_nonneg hh.1.le hM.le, ((lt_div_iff₀ hM).mp hh.2).le⟩
  have hinc := price_increment_le_of_hull_patch δ hmono hsub hhull (hU.image _) hPS
    (y + h • v)
  simp only [Finset.image_insert, ← sub_div] at hbound
  exact (div_le_div_of_nonneg_right hinc hh.1.le).trans hbound.le

/-- Upper right marginal price at a site in terms of the positive part of the
motion projected onto directions supporting that site. -/
theorem eventually_price_increment_div_le_normalCone {y : E} (hy : y ∈ S)
    (v : E) (htangent : HasTangentMeanWidth δ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      Real.sqrt (2 * Real.pi) *
        (∫ u in normalConeAtZero (centeredSites S y), max ⟪u, v⟫ 0 ∂stdGaussian E) + ε := by
  have h0 : 0 ∈ centeredSites S y := Finset.mem_image.mpr ⟨y, hy, sub_self y⟩
  have hlim := tendsto_meanWidth_insert_smul_sub h0 v
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨M, hM, hnear⟩ := ((eventually_gt_atTop (0 : ℝ)).and happ).exists
  filter_upwards [eventually_price_increment_div_le_dilated δ hmono hsub hhull hy v htangent
    hM (half_pos hε)] with h hbound
  linarith

end

end

end DiagonalPrice

/-! # Passing from interior tangent prices to the price of a Euclidean patch

At a positive dilation, the marginal bound at each occupied site involves its
normal cone. These cones partition the Gaussian directions up to null sets.
-/

namespace DiagonalPrice

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dilation about the origin preserves the normal cone at the corresponding site. -/
theorem normalConeAtZero_centeredSites_smul (S : Finset E) (v : E) {t : ℝ} (ht : 0 < t) :
    normalConeAtZero (centeredSites (S.image (t • ·)) (t • v)) =
      normalConeAtZero (centeredSites S v) := by
  ext u
  simp [mem_normalConeAtZero_centeredSites, real_inner_smul_right, ht]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def marginal (S : Finset E) (v : E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u in normalConeAtZero (centeredSites S v),
    max ⟪u, v⟫ 0 ∂stdGaussian E

/-- The collective dilation increment is at most the sum of the individual
normal-cone marginals, even when several of the new sites coincide. -/
private theorem eventually_dilation_increment_div_le
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (t : ℝ)
    (hlocal : ∀ v ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (insert (t • v + h • v) (S.image (t • ·))) - δ (S.image (t • ·))) / h ≤
        marginal S v + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (S.image ((t + h) • ·)) - δ (S.image (t • ·))) / h ≤ meanWidth S ⟨0, h0⟩ + ε := by
  intro ε hε
  have hS : S.Nonempty := ⟨0, h0⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset S).mpr
    (fun v hv ↦ hlocal v hv (ε / S.card) (div_pos hε hcard))]
    with h (hh : 0 < h) hbound
  have hc := conditioning_image_le hmono hsub (hS.image (t • ·)) S ((t + h) • ·)
  calc
    _ ≤ (∑ v ∈ S, (δ (insert ((t + h) • v) (S.image (t • ·))) - δ (S.image (t • ·)))) / h :=
      div_le_div_of_nonneg_right (by linarith only [hc]) hh.le
    _ = ∑ v ∈ S, (δ (insert (t • v + h • v) (S.image (t • ·))) -
        δ (S.image (t • ·))) / h := by rw [Finset.sum_div]; simp_rw [add_smul]
    _ ≤ ∑ v ∈ S, (marginal S v + ε / S.card) := Finset.sum_le_sum hbound
    _ = meanWidth S ⟨0, h0⟩ + ε := by
      rw [Finset.sum_add_distrib, show ∑ v ∈ S, marginal S v = meanWidth S ⟨0, h0⟩ from
        sum_normalCone_marginals h0, Finset.sum_const, nsmul_eq_mul]
      field_simp

/-- The patch reduction of the flat diagonal law. Translate a relative interior
site to the origin and include it in `S`. The tangent hypothesis is used only at
strictly interior dilations of its vertices. The hull condition concerns the
dilated configurations inside the given patch. -/
theorem flatDiagonalLaw_of_tangentMeanWidth
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (hzero : δ {0} = 0)
    (hhull : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ T : Finset E,
      (T : Set E) ⊆ convexHull ℝ (S.image (t • ·) : Set E) →
      δ (S.image (t • ·) ∪ T) = δ (S.image (t • ·)))
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ δ (S.image (t • ·))))
    (hcont : ContinuousOn (fun t : ℝ ↦ δ (S.image (t • ·))) (Icc 0 1))
    (htan : ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ S, HasTangentMeanWidth δ (t • v)) :
    δ S = meanWidth S ⟨0, h0⟩ := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have htan₀ : HasTangentMeanWidth δ 0 := by simpa using htan 0 ⟨le_rfl, zero_lt_one⟩ 0 h0
  have h := convexPatch_price_eq_of_eventually_increment_le hconv hcont
    (by simpa [Finset.image_const hS] using hzero) (by simpa using htan₀ S hS) ?_
  · simpa using h
  · intro t ht
    apply eventually_dilation_increment_div_le δ hmono hsub h0 t
    intro v hv ε hε
    have hy := Finset.mem_image_of_mem (t • ·) hv
    have hlocal := eventually_price_increment_div_le_normalCone δ
      (fun _ _ _ h ↦ hmono h) hsub (hhull t ht) hy v
      (htan t ⟨ht.1.le, ht.2⟩ v hv) hε
    simpa only [marginal, normalConeAtZero_centeredSites_smul S v ht.1] using hlocal

end

end

end DiagonalPrice

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Pullback -/
/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
Sources in OAI/LinearAlgebra/SpectralBooks:
PatchHull PatchPullback PatchContinuity TangentProperties

Citations in source comments (e.g. “manuscript”) as in those originals.
-/


namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! # Finite convex hulls inside a patch

Keeping all occupied sites fixed and moving one extra index along a straight
segment yields the convexity of its price sublevel within the patch.
-/

namespace DiagonalPrice

noncomputable section

section

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ : Finset E → ℝ}

theorem JointlyConvexPriceOn.price_insert_of_mem_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) : δ (insert z S) = δ S := by
  have hzC := convexHull_min hSC hc hz
  have hsub : (↑(insert z S) : Set E) ⊆ C := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hzC hSC
  refine le_antisymm ?_ (hmono hS (Finset.subset_insert _ _) hsub)
  let L := {w : E | δ (insert w S) ≤ δ S}
  have hSL : (S : Set E) ⊆ C ∩ L := fun x hx ↦ ⟨hSC hx, by simp [L, Finset.insert_eq_of_mem hx]⟩
  suffices hCL : Convex ℝ (C ∩ L) from (convexHull_min hSL hCL hz).2
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  let P := S.image (fun s ↦ (s, s))
  have hin : ∀ p ∈ insert (x,y) P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hx.1, hy.1⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hSC hs, hSC hs⟩
  have h := hj (insert (x,y) P) (Finset.insert_nonempty _ _) hin a b ha hb hab
  have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
  simp [P, Finset.image_image, Function.comp_def, hid] at h
  change δ (insert (a • x + b • y) S) ≤ δ S
  calc
    _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
    _ ≤ a * δ S + b * δ S := add_le_add
      (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem JointlyConvexPriceOn.price_union_of_subset_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hT' : (T : Set E) ⊆ convexHull ℝ (S : Set E) :=
      fun _ hy ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    have hUC : (↑(S ∪ T) : Set E) ⊆ C := by
      simpa only [Finset.coe_union] using Set.union_subset hSC (hT'.trans (convexHull_min hSC hc))
    rw [Finset.union_insert, hj.price_insert_of_mem_convexHull hc hmono _
      (hS.mono Finset.subset_union_left) hUC (convexHull_mono hsub (hT (Finset.mem_insert_self z T))),
      ih hT']

end

end

end DiagonalPrice

/-! # Restricting finite prices to an affine subspace -/

namespace DiagonalPrice

noncomputable section

section

open scoped Classical

/-- Intersecting submodularity pulls back along an injection of sites. -/
theorem IntersectingSubmodular.pullback {E F : Type*} [DecidableEq E] [DecidableEq F]
    {δ : Finset F → ℝ} (h : IntersectingSubmodular δ) (f : E → F) (hf : Function.Injective f) :
    IntersectingSubmodular (fun S ↦ δ (S.image f)) := by
  intro A B hI
  simpa only [Finset.image_union, Finset.image_inter A B hf] using
    h (A := A.image f) (B := B.image f) (Finset.image_inter A B hf ▸ hI.image f)

/-- Monotonicity of prices is preserved under a relabeling or an identification of sites. -/
theorem monotone_price_image {E F : Type*} [DecidableEq F] {δ : Finset F → ℝ}
    (h : Monotone δ) (f : E → F) : Monotone (fun S : Finset E ↦ δ (S.image f)) :=
  fun _ _ hST ↦ h (Finset.image_subset_image hST)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint convexity pulls back by any affine map carrying the source patch into
the target patch. In particular this applies to an affine isometry onto the
affine span of a finite configuration. -/
theorem JointlyConvexPriceOn.pullback {C : Set E} {C' : Set F} {δ : Finset F → ℝ}
    (hj : JointlyConvexPriceOn C' δ) (f : E →ᵃ[ℝ] F) (hf : Set.MapsTo f C C') :
    JointlyConvexPriceOn C (fun S ↦ δ (S.image f)) := by
  intro P hP hPC a b ha hb hab
  let pair := fun p : E × E ↦ (f p.1, f p.2)
  have hmap : ∀ p ∈ P.image pair, p.1 ∈ C' ∧ p.2 ∈ C' := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hf (hPC q hq).1, hf (hPC q hq).2⟩
  have h := hj (P.image pair) (hP.image _) hmap a b ha hb hab
  have hcomb (p : E × E) : f (a • p.1 + b • p.2) = a • f p.1 + b • f p.2 := by
    rw [show a = 1-b by linarith, ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
    exact f.apply_lineMap _ _ _
  simpa only [pair, Finset.image_image, Function.comp_def, hcomb] using h

/-- Restrict all the diagonal price laws along an affine isometric embedding. -/
theorem DiagonalPriceLawsOn.comp_affineIsometry {C : Set F} {δ : Finset F → ℝ}
    (H : DiagonalPriceLawsOn C δ) (f : E →ᵃⁱ[ℝ] F) :
    DiagonalPriceLawsOn (f ⁻¹' C) (fun S ↦ δ (S.image f)) where
  monotone := monotone_price_image H.monotone f
  submodular := H.submodular.pullback f f.injective
  jointlyConvex := H.jointlyConvex.pullback f.toAffineMap (fun _ hx ↦ hx)
  wire a ha b hb := by simpa using H.wire (f a) ha (f b) hb
  triangle_le := by
    intro a ha b hb c hc
    simpa using H.triangle_le (f a) ha (f b) hb (f c) hc

end

end

end DiagonalPrice

/-! # Continuity of the price of moving sites

An extra site can inherit a binary common label from any occupied site for the
cost of a single wire. Summing these relocation costs gives continuity even
when sites collide or approach the boundary of a convex patch.
-/

namespace DiagonalPrice

open Filter Set
open scoped Classical Topology
section

variable {E ι : Type*} [PseudoMetricSpace E] {C : Set E}

private theorem patchPrice_sub_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    δ (S.image y) - δ (S.image x) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  let B := S.image x
  have he : S.image y ⊆ B ∪ S.image y := Finset.subset_union_right
  have hupper := (hmono (hS.image _) he).trans
    (conditioning_union_image_le_of_nonempty hmono hsub (hS.image x) S y)
  refine (sub_le_iff_le_add'.mpr hupper).trans (Finset.sum_le_sum fun i hi => ?_)
  have hxi : {x i} ⊆ B := Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hi)
  have hsingle : δ {x i} = 0 := by simpa using hpair _ (hx i hi) _ (hx i hi)
  have h := price_increment_le_of_subset δ hmono hsub (Finset.singleton_nonempty _) hxi (y i)
  simpa only [hpair _ (hy i hi) _ (hx i hi), hsingle, sub_zero, dist_comm (y i)] using h

/-- Transport bound for a list of sites moving within the patch, with repetitions allowed. -/
theorem patchPrice_dist_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    dist (δ (S.image x)) (δ (S.image y)) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [patchPrice_sub_le δ hmono hsub hpair S hS x y hx hy]
  · simpa only [dist_comm] using patchPrice_sub_le δ hmono hsub hpair S hS y x hy hx

/-- A finite configuration moving continuously in a patch has a continuous diagonal price. -/
theorem continuousOn_price_image {A : Type*} [TopologicalSpace A] {I : Set A}
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (f : ι → A → E)
    (hC : ∀ i ∈ S, ∀ t ∈ I, f i t ∈ C) (hf : ∀ i ∈ S, ContinuousOn (f i) I) :
    ContinuousOn (fun t => δ (S.image fun i => f i t)) I := by
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g := fun s => ∑ i ∈ S, dist (f i s) (f i t))
    (.of_forall fun _ => dist_nonneg)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact patchPrice_dist_le δ hmono hsub hpair S hS (fun i => f i s) (fun i => f i t)
      (fun i hi => hC i hi s hs) (fun i hi => hC i hi t ht)
  · simpa using tendsto_finsetSum S (fun i hi => tendsto_iff_dist_tendsto_zero.mp (hf i hi t ht))

end

end DiagonalPrice

/-! # Structural properties of tangent diagonal prices

Blowing up a patch at an interior point preserves its finite price
inequalities and makes the limiting price homogeneous.
-/

namespace DiagonalPrice

noncomputable section

section

open Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ D : Finset E → ℝ} {y : E}

theorem IsTangentPriceAt.monotone (ht : IsTangentPriceAt δ y D) (hy : y ∈ interior C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    ⦃S T : Finset E⦄ (hS : S.Nonempty) (hST : S ⊆ T) : D S ≤ D T := by
  apply le_of_tendsto_of_tendsto (ht S hS) (ht T (hS.mono hST))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy T] with h (hh : 0 < h) hTC
  apply div_le_div_of_nonneg_right _ hh.le
  exact hmono (hS.image _) (Finset.image_subset_image hST) hTC

theorem IsTangentPriceAt.intersectingSubmodular (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C)
    (hsubmod : ∀ ⦃A B : Finset E⦄, (A : Set E) ⊆ C → (B : Set E) ⊆ C → (A ∩ B).Nonempty →
      δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B) :
    IntersectingSubmodular D := by
  intro A B hI
  have hA := hI.mono Finset.inter_subset_left
  have hB := hI.mono Finset.inter_subset_right
  have hU := hA.mono (Finset.subset_union_left (s₂ := B))
  apply le_of_tendsto_of_tendsto ((ht _ hU).add (ht _ hI)) ((ht _ hA).add (ht _ hB))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy A,
    eventually_patch_image_subset hy B] with h (hh : 0 < h) hAC hBC
  let g := fun x : E ↦ y + h • x
  have hinj : Function.Injective g := (add_right_injective y).comp (smul_right_injective E hh.ne')
  have heq := Finset.image_inter A B hinj
  have hsub := hsubmod hAC hBC (heq ▸ hI.image g)
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  change δ ((A ∪ B).image g) + δ ((A ∩ B).image g) ≤ _
  rw [Finset.image_union, heq]
  exact hsub

theorem IsTangentPriceAt.jointlyConvex (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C) (hj : JointlyConvexPriceOn C δ) : JointlyConvexPrice D := by
  intro P hP a b ha hb hab
  let M (p : E × E) := a • p.1 + b • p.2
  apply le_of_tendsto_of_tendsto (ht (P.image M) (hP.image _))
    (((ht (P.image Prod.fst) (hP.image _)).const_mul a).add
      ((ht (P.image Prod.snd) (hP.image _)).const_mul b))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy (P.image Prod.fst),
    eventually_patch_image_subset hy (P.image Prod.snd)] with h (hh : 0 < h) h₁ h₂
  let g := fun x : E ↦ y + h • x
  let mapPair := fun p : E × E ↦ (g p.1, g p.2)
  have hin : ∀ p ∈ P.image mapPair, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨h₁ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)),
      h₂ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq))⟩
  have hineq := hj (P.image mapPair) (hP.image _) hin a b ha hb hab
  have hmap (p : E × E) : a • (g p.1) + b • (g p.2) = g (M p) := by
    dsimp [g, M]
    rw [smul_add, smul_add, smul_add, smul_comm a h, smul_comm b h]
    calc
      _ = (a • y + b • y) + (h • a • p.1 + h • b • p.2) := by abel
      _ = _ := by rw [← add_smul, hab, one_smul]
  simp only [Finset.image_image, Function.comp_def, mapPair, hmap] at hineq
  change δ ((P.image M).image g) / _ ≤ a * (δ ((P.image Prod.fst).image g) / _) +
    b * (δ ((P.image Prod.snd).image g) / _)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  simpa only [Finset.image_image, Function.comp_def] using hineq

theorem IsTangentPriceAt.homogeneous (ht : IsTangentPriceAt δ y D)
    (S : Finset E) (hS : S.Nonempty) (t : ℝ) (htpos : 0 < t) :
    D (S.image (t • ·)) = t * D S := by
  have hlim := tangentPrice_rescale (f := fun h : ℝ ↦ δ (S.image fun x ↦ y + h • x))
    (ht S hS) htpos
  apply tendsto_nhds_unique (ht _ (hS.image _))
  simpa only [Finset.image_image, Function.comp_def, smul_smul, mul_comm t] using hlim

end

end

end DiagonalPrice

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
