import Patch154
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def Cov (χ : Subgroup.center G →* ℂˣ) (f : G → ℂ) :=
  ∀ (g : G) (z : Subgroup.center G), f (g*z.val) = (χ z : ℂ) * f g

structure Phase (χ : Subgroup.center G →* ℂˣ) where
  val : G → ℂ
  cov : Cov χ val
  cont : Continuous val
  unit : ∀ g, ‖val g‖ = 1

variable {χ : Subgroup.center G →* ℂˣ} {f : G → ℂ}
theorem phase_exists (ho : IsOpen (K : Set G)) (hf : ∀ g, ∀ a ∈ K, f (g*a) = f g)
    (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1) (hc : Cov χ f) (h : f 1 ≠ 0) : Nonempty (Phase χ) := by
  refine ⟨⟨fun g => f ((rep K g)⁻¹*g) / f 1,?_,fixed_cont ho ?_,?_⟩⟩
  · intro g z
    have e : rep K (g*z.val) = rep K g := by
      unfold rep cell
      rw [QuotientGroup.mk_mul_of_mem g z.property]
    dsimp only
    rw [e,← mul_assoc,hc,mul_div_assoc]
  · intro g a ha
    have e : cell K (g*a) = cell K g := by
      exact QuotientGroup.mk_mul_of_mem (↑g : ModCenter G)
        (Subgroup.mem_map.mpr ⟨a,ha,rfl⟩)
    have er : rep K (g*a) = rep K g := by unfold rep;rw [e]
    rw [er,← mul_assoc,hf _ a ha]
  · intro g
    obtain ⟨a,ha,z,e⟩ := rep_spec K g
    have ea : f a = f 1 := by simpa using hf 1 a ha
    rw [e,hc,ea,mul_div_cancel_right₀ _ h,hχ]

#print axioms phase_exists
