import CutSamples152
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open Filter Topology
theorem center_t2 [T2Space G] : T2Space (ModCenter G) := by
  have e : (Subgroup.center G : Set G) = ⋂ a : G, {g : G | a*g = g*a} := by
    ext g
    simp [Subgroup.mem_center_iff]
  have : IsClosed (Subgroup.center G : Set G) := by
    rw [e]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  infer_instance

variable {F : Type} [Field F] (v : Ramanujan.Place F)
theorem local_second [Countable F] : SecondCountableTopology (LocalField v) := by
  let : Countable (WithVal v.val.valuation) := Countable.of_equiv F (WithVal.equiv v.val.valuation).symm
  have : TopologicalSpace.SeparableSpace (LocalField v) :=
    UniformSpace.Completion.denseRange_coe.separableSpace (UniformSpace.Completion.continuous_coe _)
  let : Countable v.val.ValueGroup := v.val.valuation_surjective.countable
  let w := (Valued.v (R := LocalField v) (Γ₀ := v.val.ValueGroup)).toMonoidWithZeroHom
  have : Countable w.ValueGroup₀ :=
    Function.Injective.countable (f := MonoidWithZeroHom.ValueGroup₀.embedding (f := w))
      (fun _ _ => MonoidWithZeroHom.ValueGroup₀.embedding_inj.mp)
  have cu : Countable w.ValueGroup₀ˣ := Function.Injective.countable
    (f := fun u : w.ValueGroup₀ˣ => u.val) (fun _ _ => Units.ext)
  have : (𝓝 (0 : LocalField v)).IsCountablyGenerated :=
    by
      apply (Valued.hasBasis_nhds_zero (LocalField v) v.val.ValueGroup).isCountablyGenerated
  have : (uniformity (LocalField v)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  infer_instance

#print axioms center_t2
#print axioms local_second
