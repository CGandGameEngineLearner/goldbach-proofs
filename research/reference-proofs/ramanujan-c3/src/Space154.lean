import Coord154
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {χ : Subgroup.center G →* ℂˣ} (A : Phase χ)
  [MeasurableSpace (ModCenter G)] (μ : Measure (ModCenter G))

def space : Submodule ℂ (G → ℂ) where
  carrier := {f | Cov χ f ∧ Continuous f ∧ MemLp (coord A f) 2 μ}
  zero_mem' := ⟨fun g z => by simp,continuous_zero,by rw [map_zero];exact MemLp.zero⟩
  add_mem' := by
    rintro f g ⟨hf,cf,mf⟩ ⟨hg,cg,mg⟩
    exact ⟨fun x z => by simp only [Pi.add_apply,hf x z,hg x z,mul_add],
      cf.add cg,by rw [map_add];exact mf.add mg⟩
  smul_mem' := by
    rintro a f ⟨hf,cf,mf⟩
    exact ⟨fun x z => by simp only [Pi.smul_apply,hf x z,smul_eq_mul,mul_left_comm],
      continuous_const.smul cf,by rw [map_smul];exact mf.const_smul _⟩

def embed : space A μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := f.property.2.2.toLp _
  map_add' f g := by
    simp only [Submodule.coe_add,map_add]
    exact MemLp.toLp_add f.property.2.2 g.property.2.2
  map_smul' a f := by
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,map_smul]
    exact MemLp.toLp_const_smul a f.property.2.2

omit [IsTopologicalGroup G] in
theorem embed_inj [μ.IsOpenPosMeasure] : Function.Injective (embed A μ) := by
  intro f g h
  have he := (MemLp.toLp_eq_toLp_iff f.property.2.2 g.property.2.2).mp h
  have e := Measure.eq_of_ae_eq he (coord_cont A f.property.1 f.property.2.1)
    (coord_cont A g.property.1 g.property.2.1)
  apply Subtype.ext
  funext x
  have ex := congrFun e (↑x : ModCenter G)
  rw [coord_mk A f.property.1, coord_mk A g.property.1] at ex
  exact (div_left_inj₀ (norm_ne_zero_iff.mp (by rw [A.unit];exact one_ne_zero))).mp ex

#print axioms embed_inj
