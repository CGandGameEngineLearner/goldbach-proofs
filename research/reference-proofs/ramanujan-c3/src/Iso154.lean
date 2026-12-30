import Shift154
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {χ : Subgroup.center G →* ℂˣ} (A : Phase χ)
  [MeasurableSpace (ModCenter G)] (μ : Measure (ModCenter G))

variable [BorelSpace (ModCenter G)] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]

def action : G →* End ℂ (space A μ) where
  toFun a := {
    toFun := fun f => ⟨_,(rotated A μ f a).1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    change f.val (x*1) = f.val x
    rw [mul_one]
  map_mul' a b := by
    ext f x
    change f.val (x*(a*b)) = f.val (x*a*b)
    rw [mul_assoc]

theorem realization :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (R : Translation G E),
      L2Norm R μ ∧ ∀ f, f ∈ space A μ → ∃ v, R.eval v = f := by
  let := NormedAddCommGroup.induced _ _ (embed A μ) (embed_inj A μ)
  let : InnerProductSpace ℂ (space A μ) := InnerProductSpace.induced (embed A μ)
  have en (f : space A μ) : ENNReal.ofReal ‖f‖ = eLpNorm (coord A f.val) 2 μ := by
    change ENNReal.ofReal ‖embed A μ f‖ = _
    rw [ofReal_norm]
    exact Lp.eNorm_toLp f.property.2.2
  have hn (a : G) (f : space A μ) : ‖action A μ a f‖ = ‖f‖ := by
    apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).mp
    rw [en,en]
    exact (rotated A μ f a).2
  refine ⟨space A μ,_,_,⟨(space A μ).subtype,Subtype.val_injective,action A μ,
    fun _ _ _ => rfl,hn⟩,?_,fun f hf => ⟨⟨f,hf⟩,rfl⟩⟩
  intro f c hc
  have he : c = fun q => ‖coord A f.val q‖ := by
    funext q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    rw [hc,coord_norm A f.property.1]
    rfl
  rw [he,eLpNorm_norm _ f.property.2.2.aestronglyMeasurable,en]

#print axioms realization
