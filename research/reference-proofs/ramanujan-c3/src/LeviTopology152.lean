import BaseTopology152
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

omit [IsTopologicalGroup G] in
theorem closed_levi [T2Space G] (R : LeviDecomposition G) : IsClosed (R.L : Set G) := by
  let S : Set R.P := {g | (R.proj g).val = g.val}
  have hs : IsClosed S := isClosed_eq (continuous_subtype_val.comp R.continuous) continuous_subtype_val
  have e : (R.L : Set G) = Subtype.val '' S := by
    ext g
    constructor
    · intro hg
      exact ⟨Subgroup.inclusion R.le ⟨g,hg⟩,congrArg Subtype.val (R.retract ⟨g,hg⟩),rfl⟩
    · rintro ⟨p,hp,rfl⟩
      change (R.proj p).val = p.val at hp
      rw [← hp]; exact (R.proj p).property
  rw [e]
  exact R.closed.isClosedMap_subtype_val _ hs

theorem mod_center_topology [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (R : LeviDecomposition G) :
    SecondCountableTopology (ModCenter R.L) ∧ T2Space (ModCenter R.L) ∧
    LocallyCompactSpace (ModCenter R.L) := by
  let : LocallyCompactSpace R.L := (closed_levi R).locallyCompactSpace
  have : SecondCountableTopology R.L := (Topology.IsEmbedding.subtypeVal).secondCountableTopology
  exact ⟨inferInstance,center_t2,inferInstance⟩

variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n) (v : Ramanujan.Place F)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

include k in
theorem group_second : SecondCountableTopology (H.localPoints v) := by
  have := GRPeriods.field_countable (F := F) k
  have hfield := local_second v
  have hm : SecondCountableTopology (Matrix (Fin n) (Fin n) (LocalField v)) := by
    change SecondCountableTopology (Fin n → Fin n → LocalField v)
    infer_instance
  have hop : SecondCountableTopology (Matrix (Fin n) (Fin n) (LocalField v))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have hu : SecondCountableTopology (MatGroup n (LocalField v)) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  exact (Topology.IsEmbedding.subtypeVal).secondCountableTopology

include k in
theorem group_compact : LocallyCompactSpace (H.localPoints v) := by
  obtain ⟨hc,ho⟩ := GroupModel.level_compact_open k H v
  exact hc.locallyCompactSpace_of_mem_nhds_of_group (ho.mem_nhds (H.level v).one_mem)

#print axioms mod_center_topology
#print axioms group_second
#print axioms group_compact
