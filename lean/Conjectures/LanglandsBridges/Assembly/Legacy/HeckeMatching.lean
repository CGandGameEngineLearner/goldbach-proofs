import Conjectures.Liuxiv.CommonSplittingTransport
import Conjectures.Liuxiv.SphericalHeckeTensor

/-! An interface test for the actual four-condition locus in Theorem 1.2.
Only require a Satake character on semisimple classes, and only form the
target character after obtaining a nonzero fixed vector at every input place.
-/
namespace Liuxiv.HeckeMatching
open LGroupHomomorphism FunctorialityFromReciprocity CommonSplittingTransport
open SphericalHeckeTensor

universe u

def HasFixed {L E : Type*} [Group L] [AddCommGroup E] [DistribMulAction L E]
    (hyp : Subgroup L → Prop) : Prop :=
  ∃ K : Subgroup L, hyp K ∧ ∃ x : E, x ≠ 0 ∧ ∀ g ∈ K, g • x = x

variable {W Δ G H Place Rep : Type*} [Group W] [Group Δ] [Group G] [Group H]
  (p : W →* Δ) (σ : Δ →* MulAut G) (τ : Δ →* MulAut H)
  (d : WeilCocycleData (σ.comp p) (τ.comp p)) (I : Place → Subgroup W)
  (frob : Place → W)
  {L : Place → Type*} [∀ v, Group (L v)]
  {E : Rep → Place → Type*} [∀ πH v, AddCommGroup (E πH v)]
  [∀ πH v, DistribMulAction (L v) (E πH v)]
  (hyp : ∀ v : Place, Subgroup (L v) → Prop)
  (sph : Place → Prop)

abbrev U := goodPlaces12 (fun v => I v ≤ (σ.comp p).ker)
  (fun v => I v ≤ (τ.comp p).ker) (fun v => ∀ w ∈ I v, d.a w = 1) sph

abbrev Spherical (πH : Rep) (v : Place) := HasFixed (E := E πH v) (hyp v)

variable (k : Type*) [CommRing k] (AH AG : ↥(U p σ τ d I sph) → Type u)
  [∀ v, CommRing (AH v)] [∀ v, Algebra k (AH v)]
  [∀ v, CommRing (AG v)] [∀ v, Algebra k (AG v)]
  (b : ∀ v, AH v →ₐ[k] AG v) (χ : ∀ v, AG v →ₐ[k] k)
  (ss : ∀ v : Place, Quot (TwistedConj τ (p (frob v))) → Prop)
  (charH : ∀ v : ↥(U p σ τ d I sph), {s // ss v.val s} → (AH v →ₐ[k] k))
  (source : ∀ v : ↥(U p σ τ d I sph), Quot (TwistedConj σ (p (frob v.val))))
  (target : ∀ (πH : Rep) (v : ↥(U p σ τ d I sph)),
    Spherical (E := E) hyp πH v.val → {s // ss v.val s})

/-- For an actual family of source actions the spherical predicate can be the
existence of nonzero hyperspecial fixed vectors. No finite exceptional set
is removed. The source inertia input is needed only on the source open. -/
theorem joint_locus {LG EG : Place → Type*} [∀ v, Group (LG v)]
    [∀ v, AddCommGroup (EG v)] [∀ v, DistribMulAction (LG v) (EG v)]
    (hypG : ∀ v : Place, Subgroup (LG v) → Prop)
    (ρ : effectiveOver p σ)
    (hs : ∀ v ∈ goodPlacesPi (fun v => I v ≤ (σ.comp p).ker)
      (fun v => I v ≤ ((jointMap σ τ).comp p).ker)
      (fun v => HasFixed (E := EG v) (hypG v)), I v ≤ ρ.val.ker) :
    U p σ τ d I (fun v => HasFixed (E := EG v) (hypG v)) =
      goodPlacesPi (fun v => I v ≤ (σ.comp p).ker)
        (fun v => I v ≤ ((jointMap σ τ).comp p).ker)
        (fun v => HasFixed (E := EG v) (hypG v)) ∩
      goodPlaces13 (fun v => I v ≤ (τ.comp p).ker)
        (fun v => I v ≤ (transferMinimal p σ τ d ρ).val.ker) :=
  locus_equal p σ τ d I ρ _ hs

noncomputable def transferred (v : ↥(U p σ τ d I sph)) := rFrobClass p σ τ d (frob v.val) (source v)

/-- The existential witness and all its extra properties are shared.
P can include the implication from the centralizer test to cuspidality. -/
theorem same_representation (P : Rep → Prop)
    (hsep : ∀ v, Function.Injective (charH v))
    (hss : ∀ v : ↥(U p σ τ d I sph), ss v.val (transferred p σ τ d I frob sph source v))
    (hloc : ∀ v, (χ v).comp (b v) = charH v ⟨_, hss v⟩) :
    (∃ πH : Rep, P πH ∧ ∀ v : ↥(U p σ τ d I sph), ∃ h : Spherical (E := E) hyp πH v.val,
      (target πH v h).val = transferred p σ τ d I frob sph source v) ↔
    (∃ πH : Rep, P πH ∧ ∃ hs : ∀ v : ↥(U p σ τ d I sph), Spherical (E := E) hyp πH v.val,
      globalChar k AH (fun v => charH v (target πH v (hs v))) =
        (globalChar k AG χ).comp (mapTensor k b)) := by
  have eq (πH : Rep) (hs : ∀ v : ↥(U p σ τ d I sph), Spherical (E := E) hyp πH v.val) :=
    satake_matching_iff k b χ charH hsep (fun v => target πH v (hs v))
      (fun v => ⟨_, hss v⟩) hloc
  constructor
  · rintro ⟨πH, hP, h⟩
    have hs : ∀ v : ↥(U p σ τ d I sph), Spherical (E := E) hyp πH v.val := fun v => (h v).choose
    exact ⟨πH, hP, hs, (eq πH hs).mpr fun v => Subtype.ext (h v).choose_spec⟩
  · rintro ⟨πH, hP, hs, he⟩
    exact ⟨πH, hP, fun v => ⟨hs v, congrArg Subtype.val ((eq πH hs).mp he v)⟩⟩

#print axioms joint_locus
#print axioms same_representation
end Liuxiv.HeckeMatching
