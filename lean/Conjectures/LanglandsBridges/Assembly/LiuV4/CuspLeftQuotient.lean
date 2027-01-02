import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspRadicalGroup
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspHaarAverage
namespace LiuGlobalTransfer.Parabolic
open Form
set_option maxHeartbeats 5000000
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (U : Subgroup A) (D : Subgroup U)
def leftPoint (u : U) : U ⧸ D := QuotientGroup.mk (u⁻¹)

theorem leftFibres (x y : U) : leftPoint U D x = leftPoint U D y ↔ x*y⁻¹ ∈ D := by
  unfold leftPoint
  rw [QuotientGroup.eq,inv_inv]

theorem leftSurj : Function.Surjective (leftPoint U D) := by
  intro y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨a⁻¹,by simp [leftPoint]⟩

theorem leftContinuous : Continuous (leftPoint U D) :=
  QuotientGroup.continuous_mk.comp continuous_inv

theorem descendVector {rat : A → Prop} {f g : A → ℂ} {N : Submodule ℂ (A → ℂ)}
    (aut : Automorphic rat f N) (hg : g ∈ cyclic f)
    (hd : ∀ d ∈ D, rat d.val) (x : A) :
    ∃ φ : U ⧸ D → ℂ, IsLocallyConstant φ ∧ ∀ z : U, φ (leftPoint U D z) = g (z.val*x) := by
  classical
  let l := Function.surjInv (leftSurj U D)
  have eq : ∀ y, leftPoint U D (l y) = y := Function.surjInv_eq (leftSurj U D)
  let φ := fun y => g ((l y).val*x)
  have ev (z : U) : φ (leftPoint U D z) = g (z.val*x) := by
    let a := l (leftPoint U D z)
    have h := hd _ ((leftFibres U D a z).mp (eq _))
    have t := cyclicLeft aut.2.2.2.1 hg _ h (z.val*x)
    simpa [φ,a,mul_assoc] using t
  refine ⟨φ,?_,ev⟩
  have h : IsLocallyConstant (fun a => rightReg A a g) := (aut.2.2.2.2.1 g hg).1
  intro s
  apply (QuotientGroup.isQuotientMap_mk D).isOpen_preimage.mp
  have pre : (QuotientGroup.mk : U → U ⧸ D) ⁻¹' (φ ⁻¹' s) =
      (fun z : U => z.val⁻¹*x) ⁻¹' ((fun a => rightReg A a g) ⁻¹' {k | k 1 ∈ s}) := by
    ext z
    have e := ev z⁻¹
    simp only [leftPoint,inv_inv,Subgroup.coe_inv] at e
    change φ (QuotientGroup.mk z) ∈ s ↔ g (1*(z.val⁻¹*x)) ∈ s
    rw [e,one_mul]
  rw [pre]
  exact (h _).preimage (continuous_subtype_val.inv.mul continuous_const)
#print axioms descendVector
end LiuGlobalTransfer.Parabolic
