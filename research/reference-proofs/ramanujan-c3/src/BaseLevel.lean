import Level
namespace ResearchSupport.Defs.Ramanujan.C3
open Filter
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

lemma open_level (v : Place F) : IsOpen (H.level v : Set (H.localPoints v)) := by
  have c (i : MatrixSlot n) : Continuous (fun g : H.localPoints v => entriesInv g.val i) := by
    rcases i with ⟨b,i,j⟩
    cases b
    · exact (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_elem i j
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  have he : (H.level v : Set (H.localPoints v)) =
      ⋂ i : MatrixSlot n, {g | entriesInv g.val i ∈ LocalIntegers v} := by
    ext g
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨h,h'⟩ ⟨b,i,j⟩
      cases b
      · exact h' i j
      · exact h i j
    · exact fun h => ⟨fun i j => h (true,i,j),fun i j => h (false,i,j)⟩
  rw [he]
  exact isOpen_iInter_of_finite fun i => (Valued.isOpen_valuationSubring _).preimage (c i)

def all_integral : Subgroup H.adelic where
  carrier := {x | ∀ v, x v ∈ H.level v}
  one_mem' v := (H.level v).one_mem
  mul_mem' hx hy v := (H.level v).mul_mem (hx v) (hy v)
  inv_mem' hx v := (H.level v).inv_mem (hx v)

lemma product_compact {ι : Type} {R : ι → Type} [∀ i, TopologicalSpace (R i)]
    (A : ∀ i, Set (R i)) (ho : ∀ i, IsOpen (A i)) (hc : ∀ i, IsCompact (A i)) :
    IsCompact (Set.range (RestrictedProduct.structureMap R A cofinite)) ∧
    IsOpen (Set.range (RestrictedProduct.structureMap R A cofinite)) := by
  have hc' : ∀ i, CompactSpace (A i) := fun i => isCompact_iff_compactSpace.mp (hc i)
  have h := RestrictedProduct.isOpenEmbedding_structureMap ho
  exact ⟨isCompact_range h.continuous,h.isOpen_range⟩

include k in
theorem integral_level_properties : IsCompact (all_integral H : Set H.adelic) ∧
    IsOpen (all_integral H : Set H.adelic) := by
  let A := fun v => (H.level v : Set (H.localPoints v))
  have he : (all_integral H : Set H.adelic) =
      Set.range (RestrictedProduct.structureMap (fun v => H.localPoints v) A cofinite) := by
    rw [RestrictedProduct.range_structureMap]
    rfl
  rw [he]
  exact product_compact A (open_level H) (compact_level H k)

def base_level (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] : BundleLevel H.adelic :=
  ⟨all_integral H,(integral_level_properties H k).2,(integral_level_properties H k).1⟩
