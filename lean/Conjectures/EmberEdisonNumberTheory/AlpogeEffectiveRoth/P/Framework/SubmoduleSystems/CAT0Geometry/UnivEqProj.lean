module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.DistProj
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

theorem projLeDist {K : Set X} (h : IsClosedConvexNonempty K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (tEqPolynomial K x).choose_spec h
theorem projMembership {K : Set X} (h : IsClosedConvexNonempty K) (x : X) : proj K x ∈ K := (projLeDist h x).1
theorem distBound_36 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (z : X) : dist z (distBoundInter s w x) ^ 2 + ∑ i ∈ s, w i * dist (distBoundInter s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 := (distBound_50 s w x).choose_spec h0 h1 z
theorem distBound_14 {K : Set X} (h : IsClosedConvexNonempty K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y :=
  MetricSpaceConvexTheory.distBound_14 h x hy
theorem pEqProj {K : Set X} (h : IsClosedConvexNonempty K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x :=
  MetricSpaceConvexTheory.pEqProj h hp hd
theorem projEqX {K : Set X} (h : IsClosedConvexNonempty K) {x : X} (hx : x ∈ K) : proj K x = x :=
  MetricSpaceConvexTheory.projEqX h hx
theorem projIdentity_4 {K K' : Set X} (h : IsClosedConvexNonempty K) (h' : IsClosedConvexNonempty K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  MetricSpaceConvexTheory.projIdentity_4 h h' hs hx
theorem projIdentity_5 {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : IsClosedConvexNonempty K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  MetricSpaceConvexTheory.projIdentity_5 hf h x
theorem lipschitzWithProj {K : Set X} (h : IsClosedConvexNonempty K) : LipschitzWith 1 (proj K) :=
  MetricSpaceConvexTheory.lipschitzWithProj h
theorem distLeR {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  MetricSpaceConvexTheory.distLeR x r h
theorem mulActionFixedPoints {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : IsClosedConvexNonempty (MulAction.fixedPoints G X) :=
  MetricSpaceConvexTheory.mulActionFixedPoints h
theorem tendstoGtProj {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, IsClosedConvexNonempty (K n))
    (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  MetricSpaceConvexTheory.tendstoGtProj h hK ne x
theorem closureGtProj {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, IsClosedConvexNonempty (K n))
    (hK : Monotone K) (x : X) : IsClosedConvexNonempty (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨MetricSpaceConvexTheory.closureInProof h hK, MetricSpaceConvexTheory.closureGtProj h hK x⟩
theorem distLeR_2 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X} (hK : IsClosedConvexNonempty K)
    (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  MetricSpaceConvexTheory.distLeR_2 hK x r hx h
section distInProof_18
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem kMembership_3 {K : Set X} (hK : IsClosedConvexNonempty K) (hx : ∀ i ∈ s, x i ∈ K) : distBoundInter s w x ∈ K :=
  MetricSpaceConvexTheory.kMembership_3 s w x h0 h1 hK hx
theorem kMembershipRangeGt {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (distBoundInter s w x) = distBoundInter s w fun i => f (x i) :=
  MetricSpaceConvexTheory.kMembershipRangeGt s w x h0 h1 hf
theorem distBound_58 (y : ι → X) : dist (distBoundInter s w x) (distBoundInter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  MetricSpaceConvexTheory.distBound_58 s w x h0 h1 y
theorem sumEquivBIdentityGt {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    distBoundInter t (fun k => w (e k)) (fun k => x (e k)) = distBoundInter s w x :=
  MetricSpaceConvexTheory.sumEquivBIdentityGt s w x h0 h1 t e he
end distInProof_18
theorem univEqProj [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) :
    distBoundInter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  MetricSpaceConvexTheory.univEqProj y
end IsCompleteCAT0

end ArithmeticProofFramework
