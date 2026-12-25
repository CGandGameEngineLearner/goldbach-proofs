module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.IsClosedConvexNonempty
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.LeftMemIccDistComm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.MidpointEuclideanGeometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

theorem dist_geodesicPoint_le (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (geodesicPoint x y t) (geodesicPoint x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  MetricSpaceMidTheory.distBound_39 x y x' y' ht
theorem distBound_4 (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  MetricSpaceMidTheory.distBound_4 x x' y y'
theorem iccDistEq {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (geodesicPoint x y t) = geodesicPoint (f x) (f y) t :=
  MetricSpaceMidTheory.iccDistEq hf h ht
theorem distIdentity_13 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist x (geodesicPoint x y t) = t * dist x y :=
  MetricSpaceMidTheory.distIdentity_13 x y ht
theorem distIdentity_16 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (geodesicPoint x y t) y = (1 - t) * dist x y :=
  MetricSpaceMidTheory.distIdentity_16 x y ht
theorem pIdentity {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = geodesicPoint x y t :=
  MetricSpaceMidTheory.pIdentity ht h₁ h₂
theorem midIdentity_2 (x y : X) : mid x y = mid y x :=
  MetricSpaceMidTheory.midIdentity_2 x y
theorem distBound_20 (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  MetricSpaceMidTheory.distBound_20 x y z
theorem tendstoGt_7 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => geodesicPoint (x i) (y i) (t i)) l (𝓝 (geodesicPoint a b τ)) :=
  MetricSpaceMidTheory.tendstoGt_7 hx hy ht h hτ
theorem distBound_43 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  MetricSpaceMidTheory.distBound_43 a b c d
theorem distIdentity_60 {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (geodesicPoint x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (geodesicPoint z x s) (geodesicPoint z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  MetricSpaceMidTheory.distIdentity_60 hτ h hs ht
theorem lipschitzDistEqEq {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : Isometry f) (x y : X)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (geodesicPoint x y t) = geodesicPoint (f x) (f y) t :=
  iccDistEq hf.lipschitz (hf.dist_eq x y) ht
theorem isometrySmulClosureEq {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • geodesicPoint x y t = geodesicPoint (g • x) (g • y) t := lipschitzDistEqEq (isometry_smul X g) x y ht
theorem IsGeodesicallyConvex.existsCharZeroIsAlgClosed_2 {K : Set X} (h : IsGeodesicallyConvex K) : IsGeodesicallyConvex (closure K) :=
  MetricSpaceMidTheory.closureInProof_2 h
theorem IsGeodesicallyConvex.memIInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, IsGeodesicallyConvex (K i)) : IsGeodesicallyConvex (⋂ i, K i) :=
  fun x hx y hy t ht => Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem IsGeodesicallyConvex.aevalIdentity_24 {K K' : Set X} (h : IsGeodesicallyConvex K) (h' : IsGeodesicallyConvex K') : IsGeodesicallyConvex (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem IsClosedConvexNonempty.aevalIdentity_23 [Nonempty X] : IsClosedConvexNonempty (Set.univ : Set X) := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, by simp⟩
theorem IsClosedConvexNonempty.aevalIdentity_24 {K K' : Set X} (h : IsClosedConvexNonempty K) (h' : IsClosedConvexNonempty K') (ne : (K ∩ K').Nonempty) : IsClosedConvexNonempty (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.aevalIdentity_24 h'.convex, ne⟩
theorem IsClosedConvexNonempty.memIInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, IsClosedConvexNonempty (K i)) (ne : (⋂ i, K i).Nonempty) :
    IsClosedConvexNonempty (⋂ i, K i) := ⟨isClosed_iInter fun i => (h i).closed, .memIInter fun i => (h i).convex, ne⟩
theorem memSetOfEqMetricSpaceEq {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : IsGeodesicallyConvex {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [lipschitzDistEqEq hf x y ht, lipschitzDistEqEq hg x y ht, hx, hy]
theorem rangeInProof_23 {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] [Nonempty X] {f : X → Y} (hf : Isometry f) :
    IsClosedConvexNonempty (Set.range f) :=
  MetricSpaceMidTheory.rangeInProof_23 hf
theorem IsClosedConvexNonempty.iccHaveI {K : Set X} (h : IsClosedConvexNonempty K) : IsCompleteCAT0 K :=
  MetricSpaceMidTheory.toCompleteSpaceClosed h
theorem IsClosedConvexNonempty.haveIInProof {K : Set X} (h : IsClosedConvexNonempty K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.iccHaveI; geodesicPoint x y t : K) : X) = geodesicPoint (x : X) y t :=
  haveI := h.iccHaveI; lipschitzDistEqEq isometry_subtype_coe x y ht
omit [IsCompleteCAT0 X] in
theorem priorityNormedAddCommGroup [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : IsCompleteCAT0 X :=
  MetricSpaceMidTheory.priorityNormedAddCommGroup hD h
instance (priority := 100) midpointEuclideanGeometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : IsCompleteCAT0 E :=
  MetricSpaceMidTheory.midpointEuclideanGeometry
end IsCompleteCAT0

end ArithmeticProofFramework
