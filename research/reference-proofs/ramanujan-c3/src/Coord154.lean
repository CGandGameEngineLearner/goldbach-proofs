import Phase154
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {χ : Subgroup.center G →* ℂˣ} (A : Phase χ) {f : G → ℂ}
def coord : (G → ℂ) →ₗ[ℂ] (ModCenter G → ℂ) where
  toFun f q := f q.out / A.val q.out
  map_add' _ _ := by ext1; exact add_div _ _ _
  map_smul' _ _ := by ext1; exact mul_div_assoc _ _ _

omit [IsTopologicalGroup G] in
theorem coord_mk (hf : Cov χ f) (g : G) : coord A f ↑g = f g / A.val g := by
  obtain ⟨z,hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center G) g
  change f (↑g : ModCenter G).out / A.val (↑g : ModCenter G).out = _
  rw [hz,hf,A.cov,mul_div_mul_left _ _ (χ z).ne_zero]

omit [IsTopologicalGroup G] in
theorem coord_norm (hf : Cov χ f) (g : G) : ‖coord A f ↑g‖ = ‖f g‖ := by
  rw [coord_mk A hf,norm_div,A.unit,div_one]

omit [IsTopologicalGroup G] in
theorem coord_cont (hf : Cov χ f) (h : Continuous f) : Continuous (coord A f) := by
  apply (QuotientGroup.isQuotientMap_mk (Subgroup.center G)).continuous_iff.mpr
  rw [show coord A f ∘ QuotientGroup.mk = fun g => f g / A.val g from funext (coord_mk A hf)]
  exact h.div A.cont fun g => norm_ne_zero_iff.mp (by rw [A.unit];exact one_ne_zero)

#print axioms coord_cont
#print axioms coord_norm
