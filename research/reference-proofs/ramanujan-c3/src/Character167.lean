import Cover167
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem eigen_character {B : Type} [CommRing B] [Algebra ℂ B] (Φ : B →ₐ[ℂ] End ℂ E)
    {v : E} (hv : v ≠ 0) (h : ∀ b, ∃ z : ℂ, Φ b v = z • v) :
    ∃ f : B →ₐ[ℂ] ℂ, ∀ b, Φ b v = f b • v := by
  choose f hf using h
  have inj : Function.Injective (fun z : ℂ => z • v) := smul_left_injective ℂ hv
  refine ⟨{ toFun := f
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_
            commutes' := ?_ },hf⟩
  · apply inj
    change f 1 • v = (1 : ℂ) • v
    rw [← hf,map_one,one_smul];rfl
  · intro a b
    apply inj
    change f (a*b) • v = (f a * f b) • v
    rw [← hf,map_mul,mul_apply_eq_comp,hf,map_smul,hf,mul_comm,mul_smul]
  · apply inj
    change f 0 • v = (0 : ℂ) • v
    rw [← hf,map_zero,zero_smul];rfl
  · intro a b
    apply inj
    change f (a+b) • v = (f a + f b) • v
    rw [← hf,map_add,LinearMap.add_apply,hf,hf,add_smul]
  · intro c
    apply inj
    change f (algebraMap ℂ B c) • v = c • v
    rw [← hf,Φ.commutes]
    rfl
#print axioms eigen_character
