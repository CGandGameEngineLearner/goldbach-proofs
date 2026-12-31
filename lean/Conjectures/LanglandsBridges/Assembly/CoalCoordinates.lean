import Conjectures.LanglandsBridges.Assembly.CoordinateModel
import Conjectures.LanglandsBridges.Assembly.BaseCoordinates
import Conjectures.LanglandsBridges.BridgeV1IntegralCoalgebraMatrixGenerators
namespace V1Assembly
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 3000000
variable (k : Type) [Field k] {K : Type} [Group K] (s : K →* K) (q : ℕ)

def CoalData : Prop :=
  let O := PowerSeries k
  ∃ (R A : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsPrincipalIdealRing R)
    (_ : CommRing A) (_ : Algebra R A) (_ : Coalgebra R A) (_ : Module.Free R A)
    (_ : Algebra.FiniteType R A) (_ : Algebra.FormallySmooth R A) (_ : Algebra R O)
    (e : K ≃ (A →ₐ[R] O)) (σ : k →+* k),
    (Ideal.span {algebraMap O (O ⊗[R] A) PowerSeries.X}).IsPrime ∧
    (∀ a, e 1 a = algebraMap R O (Coalgebra.counit (R:=R) a)) ∧
    (∀ x y a, e (x*y) a = LinearMap.mul' R O
      (TensorProduct.map (e x).toLinearMap (e y).toLinearMap (Coalgebra.comul (R:=R) a))) ∧
    (∀ x a, e (s x) a = PowerSeries.map σ (e x a)) ∧
    ∀ a, σ a = a^q

theorem coalCoordinates (data : CoalData k s q) : CoordinateData k s q := by
  obtain ⟨R,A,_,_,_,_,_,_,_,_,_,_,e,σ,prime,unit,mul,fr,pow⟩ := data
  let O := PowerSeries k
  obtain ⟨i,u,smooth,hg,ev⟩ := baseCoordinates R O A
  obtain ⟨m,_,c,_,_,_,counit,_,gen,rule⟩ :=
    Conjectures.LanglandsBridges.BridgeV1IntegralCoalgebraMatrixGenerators R A ∅
  refine ⟨O ⊗[R] A, inferInstance, inferInstance, smooth, m, i ∘ c, e.trans u, σ,
    ?_, prime, ?_, ?_, ?_, pow⟩
  · let D := Algebra.adjoin O (Set.range (i ∘ c))
    have h : Algebra.adjoin R (Set.range c) ≤ (D.restrictScalars R).comap i := by
      apply Algebra.adjoin_le
      rintro _ ⟨a,rfl⟩
      exact Algebra.subset_adjoin (show i (c a) ∈ Set.range (i ∘ c) from ⟨a,rfl⟩)
    rw [gen] at h
    apply top_unique
    rw [←hg]
    apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    exact h (show a ∈ (⊤ : Subalgebra R A) from trivial)
  · intro a b
    simp only [Equiv.trans_apply, Function.comp_apply, ev, unit, counit]
    split <;> simp
  · intro x y a b
    simp only [Equiv.trans_apply, Function.comp_apply, ev]
    have hm := (rule O).2 (e x) (e y) (e (x*y)) (mul x y)
    have ee := congrArg (fun M : Matrix (Fin m) (Fin m) O => M a b) hm
    dsimp only at ee
    rw [Matrix.mul_apply] at ee
    exact ee
  · intro x a
    simp only [Equiv.trans_apply, Function.comp_apply, ev, fr]
#print axioms Conjectures.LanglandsBridges.BridgeV1IntegralCoalgebraMatrixGenerators
#print axioms coalCoordinates
end
end V1Assembly
