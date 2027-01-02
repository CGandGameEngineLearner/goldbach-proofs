import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceCenterCharacter
namespace LiuGlobalTransfer.Form
noncomputable section
set_option maxHeartbeats 6000000
variable {A : Type} [Group A] (χ : A →* ℂˣ)

def twistLinear : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun f x := (χ x).val * f x
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

theorem twistShift (a : A) (g : A → ℂ) :
    rightReg A a (twistLinear χ g) = (χ a).val • twistLinear χ (rightReg A a g) := by
  funext x
  change (χ (x*a)).val * g (x*a) = (χ a).val * ((χ x).val * g (x*a))
  rw [map_mul,Units.val_mul,mul_comm (χ x).val,mul_assoc]

theorem twistInjective : Function.Injective (twistLinear χ) := by
  intro x y h
  funext a
  exact mul_left_cancel₀ (χ a).ne_zero (congrFun h a)

theorem twistCyclic (f : A → ℂ) :
    cyclic (twistLinear χ f) = (cyclic f).map (twistLinear χ) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
  · rintro _ ⟨a,rfl⟩
    change rightReg A a (twistLinear χ f) ∈ (cyclic f).map (twistLinear χ)
    rw [twistShift]
    exact Submodule.smul_mem _ _ ⟨_,cyclic_shift _ (cyclic_self f),rfl⟩
  · rintro _ ⟨a,rfl⟩
    change twistLinear χ (rightReg A a f) ∈ cyclic _
    have h := cyclic_shift a (cyclic_self (twistLinear χ f))
    rw [twistShift] at h
    simpa only [smul_smul,inv_mul_cancel₀ (χ a).ne_zero,one_smul] using
      (cyclic (twistLinear χ f)).smul_mem (χ a).val⁻¹ h

theorem twistFixed (a : A) (h : χ a = 1) (g : A → ℂ) :
    rightReg A a (twistLinear χ g) = twistLinear χ g ↔ rightReg A a g = g := by
  rw [twistShift,h,Units.val_one,one_smul]
  exact (twistInjective χ).eq_iff

theorem twistAverage (f : A → ℂ) (R : Finset A) (z x : A)
    (triv : ∀ y ∈ R, χ y = 1) (van : (∑ y ∈ R, f (y*z*x)) = 0) :
    (∑ y ∈ R, twistLinear χ f (y*z*x)) = 0 := by
  calc
    _ = (χ (z*x)).val * ∑ y ∈ R, f (y*z*x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      change (χ (y*z*x)).val * _ = _
      rw [mul_assoc y,map_mul χ y,triv y hy,one_mul]
    _ = 0 := by rw [van,mul_zero]
#print axioms twistCyclic
#print axioms twistAverage
end
end LiuGlobalTransfer.Form
