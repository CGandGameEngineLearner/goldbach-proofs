import New.Congruences.BrumerStark.RibetReciprocity
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # The ray-class arrow on the ordinary Ribet extension

Corollary 9.6 descends the restriction to the class-field Galois group through the
Artin quotient. Group-ring equivariance follows from the cocycle law. -/

namespace ERH.DKRibet

open LinearMap Submodule TensorProduct
open scoped MonoidAlgebra

variable {R G Q V A : Type*} [CommRing R] [Group G] [CommGroup Q]
  [AddCommGroup A] [Module ℤ[Q] A] [AddCommGroup V] [Module R V]
  [Algebra ℤ[Q] R] [Module ℤ[Q] V] [IsScalarTower ℤ[Q] R V]

/-- Corollary 9.6, before and after change of coefficients. The Artin projection is
onto the actual ray-class group. The arithmetic condition on κ is its vanishing on
the kernel of that projection. The images of the two constructed maps are B⁰ over the
respective coefficient rings. -/
theorem artin_class_map (π : G →* Q) (hπ : Function.Surjective π) (χ : G →* Rˣ)
    (hχ : ∀ g, algebraMap ℤ[Q] R (MonoidAlgebra.of ℤ Q (π g)) = (χ g : R))
    (κ : G → V) (hk : ∀ g h, κ (g*h) = κ g + (χ g : R) • κ h)
    (rec : π.ker →* Multiplicative A) (hs : Function.Surjective rec)
    (heq : ∀ g n, (rec (kernelConjugate π g n)).toAdd =
      MonoidAlgebra.of ℤ Q (π g) • (rec n).toAdd)
    (hunr : ∀ n ∈ rec.ker, κ n.val = 0) :
    ∃ (α : A →ₗ[ℤ[Q]] V) (αR : (R ⊗[ℤ[Q]] A) →ₗ[R] V),
      (∀ n, α (rec n).toAdd = κ n.val) ∧
      (∀ a, αR (1 ⊗ₜ a) = α a) ∧
      (α.range : Set V) = κ '' (π.ker : Set G) ∧
      αR.range = span R (κ '' (π.ker : Set G)) := by
  have h1 (n : π.ker) : (χ n.val : R) = 1 := by
    rw [← hχ, show π n.val = 1 from n.property, map_one, map_one]
  let kr : π.ker →* Multiplicative V :=
    { toFun := fun n ↦ Multiplicative.ofAdd (κ n.val)
      map_one' := by
        change κ 1 = 0
        simpa using (hk 1 1).symm
      map_mul' := fun n m ↦ by
        change κ (n.val*m.val) = κ n.val + κ m.val
        rw [hk, h1, one_smul] }
  have hker : rec.ker ≤ kr.ker := fun n hn ↦ hunr n hn
  let e := QuotientGroup.quotientKerEquivOfSurjective rec hs
  let f := (QuotientGroup.lift rec.ker kr hker).comp e.symm.toMonoidHom
  have hrec (n : π.ker) : f (rec n) = kr n := by
    have hn : e (QuotientGroup.mk n) = rec n := rfl
    simp [f, ← hn, QuotientGroup.lift_mk]
  let a : A →ₗ[ℤ] V := AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ (f (Multiplicative.ofAdd x)).toAdd
      map_zero' := f.map_one
      map_add' := fun x y ↦ f.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) }
  have ha (n : π.ker) : a (rec n).toAdd = κ n.val := congrArg Multiplicative.toAdd (hrec n)
  have hconj (g : G) (n : π.ker) : κ (kernelConjugate π g n).val = (χ g : R) • κ n.val := by
    have h := hk (kernelConjugate π g n).val g
    have hmul : (kernelConjugate π g n).val * g = g * n.val := by simp [kernelConjugate, mul_assoc]
    rw [hmul, hk g n.val, h1, one_smul, add_comm (κ g), add_left_inj] at h
    exact h.symm
  have he (q : Q) (x : A) : a (MonoidAlgebra.single q (1 : ℤ) • x) =
      MonoidAlgebra.single q (1 : ℤ) • a x := by
    obtain ⟨g,rfl⟩ := hπ q
    obtain ⟨n,hn⟩ := hs (Multiplicative.ofAdd x)
    have hx : (rec n).toAdd = x := congrArg Multiplicative.toAdd hn
    rw [← hx]
    change a (MonoidAlgebra.of ℤ Q (π g) • (rec n).toAdd) = MonoidAlgebra.of ℤ Q (π g) • a (rec n).toAdd
    rw [← heq, ha, ha, hconj, ← hχ, algebraMap_smul]
  let α := MonoidAlgebra.equivariantOfLinearOfComm a he
  have hrange : (α.range : Set V) = κ '' (π.ker : Set G) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨n,hn⟩ := hs (Multiplicative.ofAdd x)
      exact ⟨n.val,n.property,(ha n).symm.trans (congrArg a (congrArg Multiplicative.toAdd hn))⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨(rec ⟨g,hg⟩).toAdd, ha ⟨g,hg⟩⟩
  refine ⟨α, α.liftBaseChange R, ha, LinearMap.liftBaseChange_one_tmul R α, hrange, ?_⟩
  rw [LinearMap.range_liftBaseChange, hrange]

end ERH.DKRibet
