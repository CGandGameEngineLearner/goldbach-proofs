import LiftEigen124
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open Field Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {v : Place F} {ℓ : ℕ} [Fact ℓ.Prime]
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

def RawTensorBound : Prop :=
  ∀ y : V ⊗[ℂ] V, y ≠ 0 →
    (∃ H : Subgroup p.frame.degree.ker, IsOpen (H : Set p.frame.degree.ker) ∧
      ∀ a ∈ H, TensorProduct.map (rawLocal s p a.val) (rawLocal s p a.val) y = y) →
    ∀ z : ℂ, TensorProduct.map (rawLocal s p p.geometricFrob) (rawLocal s p p.geometricFrob) y =
      z • y → ‖z‖ ≤ 1

theorem raw_bound_tensor [Module.Finite ℂ V] (hw : WDRestriction s p t P)
    (hb : RawTensorBound s p) : TensorBoundary P := by
  intro x hx hk z he
  obtain ⟨u,hu,ha,hu'⟩ := hw.1.2
  have hc := (FrobeniusUnipotentCentralizer F v p ℓ t ι (KummerInertiaNonzero F v p ℓ t ι)
    V B s P hw).2
  rw [hu',← mul_assoc,Units.inv_mul,one_mul] at hc
  obtain ⟨y,hy,hk',he'⟩ := lift_eigen_kernel (tensor_unip u hu) (square_commute ha)
    (nil_square_commute hc.symm) x hx he hk
  refine hb y hy ⟨_,P.inertiaSmooth,raw_on_kernel s p t P hw y hk'⟩ z ?_
  change TensorProduct.map (s.σ (p.toGlobal p.geometricFrob)).val.val
    (s.σ (p.toGlobal p.geometricFrob)).val.val y = _
  rw [hu',square_mul]
  exact he'

#print axioms raw_bound_tensor
