
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.Index



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open MeasureTheory MeasureTheory.Measure
open scoped Pointwise Classical ENNReal NNReal
namespace Haar
variable {G : Type} [Group G]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def conjugate (K : Subgroup G) (p : G) := K.map (MulAut.conj p).toMonoidHom

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem mem_conj {K : Subgroup G} {p x : G} :
    x ∈ conjugate K p ↔ p⁻¹ * x * p ∈ K := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    change p⁻¹ * (p*a*p⁻¹) * p ∈ K
    rw [mul_assoc p a p⁻¹,inv_mul_cancel_left,inv_mul_cancel_right]; exact ha
  intro h
  exact ⟨_,h,by change p * (p⁻¹*x*p) * p⁻¹ = x; rw [← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
structure Level (K : Subgroup G) : Prop where
  compact : IsCompact (K : Set G)
  opened : IsOpen (K : Set G)

variable {K L : Subgroup G}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem Level.conj (h : Level K) (p : G) : Level (conjugate K p) := by
  let e := (Homeomorph.mulLeft p).trans (Homeomorph.mulRight p⁻¹)
  exact ⟨h.compact.image e.continuous, e.isOpenMap _ h.opened⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem Level.inf (h : Level K) (l : Level L) : Level (K ⊓ L) :=
  ⟨h.compact.inter_right (L.isClosed_of_isOpen l.opened), h.opened.inter l.opened⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem Level.index_pos (h : Level K) (l : Level L) : 0 < L.relIndex K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp h.compact
  have := (L.subgroupOf K).quotient_finite_of_isOpen (l.opened.preimage continuous_subtype_val)
  exact Nat.card_pos (α := K ⧸ L.subgroupOf K)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Partition a compact open level into translates. The measure may live
in additive coordinates, provided the translates inside the level have equal mass. -/
theorem index_volume (h : Level K) (l : Level L) {Z : Type} [MeasurableSpace Z]
    (μ : Measure Z) (z : G → Z) (inj : Function.Injective z)
    (meas : ∀ s, IsOpen s → MeasurableSet (z '' s))
    (same : ∀ x ∈ K, ∀ s : Set G, IsCompact s → μ (z '' (x • s)) = μ (z '' s)) :
    μ (z '' (K : Set G)) = L.relIndex K * μ (z '' (↑(K ⊓ L) : Set G)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp h.compact
  let Q := K ⧸ L.subgroupOf K
  have : Finite Q := (L.subgroupOf K).quotient_finite_of_isOpen (l.opened.preimage continuous_subtype_val)
  let W := (↑(K ⊓ L) : Set G)
  let f := fun i : Q => i.out.val • W
  have mem (x : K) (i : Q) : x.val ∈ f i ↔ i = (x : Q) := by
    rw [← show (i.out : Q) = i from Quotient.out_eq i,QuotientGroup.eq]
    change x.val ∈ f _ ↔ i.out.val⁻¹*x.val ∈ L
    rw [show (i.out : Q) = i from Quotient.out_eq i]
    constructor
    · rintro ⟨a,ha,e⟩
      change i.out.val*a = x.val at e
      rw [← e,inv_mul_cancel_left]; exact ha.2
    intro t
    exact ⟨_,⟨K.mul_mem (K.inv_mem i.out.property) x.property,t⟩,mul_inv_cancel_left _ _⟩
  have sub (i : Q) : f i ⊆ (K : Set G) := by
    rintro _ ⟨a,ha,rfl⟩
    exact K.mul_mem i.out.property ha.1
  have cover : (K : Set G) = ⋃ i, f i := by
    refine Set.Subset.antisymm (fun x hx => Set.mem_iUnion.mpr ?_) (Set.iUnion_subset sub)
    exact ⟨_,(mem ⟨x,hx⟩ _).mpr rfl⟩
  have dis : Pairwise (fun i j => Disjoint (z '' f i) (z '' f j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
    obtain rfl := inj e
    let x : K := ⟨_,sub i ha⟩
    exact hij (((mem x i).mp ha).trans ((mem x j).mp hb).symm)
  rw [cover,Set.image_iUnion,measure_iUnion dis (fun i =>
    meas _ ((Homeomorph.mulLeft i.out.val).isOpenMap _ (h.inf l).opened))]
  have t (i : Q) : μ (z '' f i) = μ (z '' W) :=
    same _ i.out.property _ (h.inf l).compact
  simp_rw [t]
  let := Fintype.ofFinite Q
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rfl

section Modular
variable [LocallyCompactSpace G]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem ratio (h : Level K) (p : G) :
    modularCharacter p * ((conjugate K p).relIndex K : ℝ≥0) = K.relIndex (conjugate K p) := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  let L := conjugate K p
  have l := h.conj p
  have mass : μ L = (modularCharacter p : ℝ≥0∞) * μ K := by
    have pre : (L : Set G) = (fun x => p⁻¹ * x) ⁻¹' ((fun x => x*p) ⁻¹' (K : Set G)) :=
      Set.ext fun _ => mem_conj
    have : (Measure.map (fun x => x*p) μ).Regular := Regular.map (Homeomorph.mulRight p)
    rw [pre,measure_preimage_mul,← Measure.map_apply (measurable_mul_const _) h.opened.measurableSet,
      isMulLeftInvariant_eq_smul_of_regular (Measure.map (fun x => x*p) μ) μ,smul_apply,ENNReal.smul_def,smul_eq_mul]
    rfl
  have idx {A B : Subgroup G} (a : Level A) (b : Level B) :
      μ A = B.relIndex A * μ (↑(A ⊓ B) : Set G) := by
    simpa only [Set.image_id] using index_volume a b μ id Function.injective_id
      (fun s hs => by rw [Set.image_id]; exact hs.measurableSet)
      (fun x _ s _ => by rw [Set.image_id,Set.image_id,measure_smul])
  rw [idx l h,idx h l,inf_comm,← mul_assoc] at mass
  apply ENNReal.coe_injective
  rw [ENNReal.coe_mul,ENNReal.coe_natCast,ENNReal.coe_natCast]
  exact (ENNReal.mul_left_inj ((h.inf l).opened.measure_pos μ ⟨1,(K ⊓ L).one_mem⟩).ne'
    (h.inf l).compact.measure_lt_top.ne).mp mass.symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem on_level (h : Level K) {p : G} (hp : p ∈ K) : modularCharacter p = 1 := by
  have e : conjugate K p = K := by
    ext x
    rw [mem_conj,Subgroup.mul_mem_cancel_right _ hp,Subgroup.mul_mem_cancel_left _ (K.inv_mem hp)]
  simpa [e] using ratio h p
end Modular
end Haar

end LFInfra.ParabolicEisensteinTheta
end
