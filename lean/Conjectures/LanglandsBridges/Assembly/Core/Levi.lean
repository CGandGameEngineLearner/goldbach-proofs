import Conjectures.LanglandsBridges.V24Part7CuspidalSumWithAllMatrixTests
import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Boundary

open Module
namespace LiuAssembly
noncomputable section

variable {k Δ : Type} [Field k] [Group Δ] {d : ℕ}
abbrev MatParam (k Δ : Type) [Field k] [Group Δ] (d : ℕ) :=
  Δ →* Matrix (Fin d) (Fin d) k

def CompletelyReducible (U : MatParam k Δ d) : Prop :=
  ∀ W : Submodule k (Fin d → k), (∀ g x, x ∈ W → (U g).mulVec x ∈ W) →
    ∃ W' : Submodule k (Fin d → k), (∀ g x, x ∈ W' → (U g).mulVec x ∈ W') ∧ IsCompl W W'

def invariantSpace (U : MatParam k Δ d) : Submodule k (Fin d → k) where
  carrier := {x | ∀ g, (U g).mulVec x = x}
  add_mem' := fun {x y} hx hy g => by rw [Matrix.mulVec_add,hx g,hy g]
  zero_mem' := fun g => Matrix.mulVec_zero _
  smul_mem' := fun c x hx g => by rw [Matrix.mulVec_smul,hx g]

theorem fixed_le {U A : MatParam k Δ d} (P : Matrix (Fin d) (Fin d) k)
    (hp : IsUnit P) (h : ∀ g, P * U g = A g * P) :
    finrank k (invariantSpace A) ≤ finrank k (invariantSpace U) := by
  obtain ⟨p,rfl⟩ := hp
  let Q : Matrix (Fin d) (Fin d) k := ↑(p⁻¹)
  have hl : Q * p.val = 1 := p.inv_val
  have hr : p.val * Q = 1 := p.val_inv
  have hi (g : Δ) : U g * Q = Q * A g := by
    calc
      _ = Q * (p.val * U g) * Q := by rw [← mul_assoc,hl,one_mul]
      _ = _ := by rw [h];simp only [mul_assoc,hr,mul_one]
  have hh (x : invariantSpace A) : Q.mulVec x.val ∈ invariantSpace U := by
    intro g
    rw [Matrix.mulVec_mulVec,hi,← Matrix.mulVec_mulVec,x.property g]
  let L : invariantSpace A →ₗ[k] invariantSpace U :=
    (Q.mulVecLin.comp (invariantSpace A).subtype).codRestrict _ hh
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  intro x y he
  have e : Q.mulVec x.val = Q.mulVec y.val := congrArg Subtype.val he
  apply Subtype.ext
  simpa only [Matrix.mulVec_mulVec,hr,Matrix.one_mulVec] using congrArg p.val.mulVec e

theorem adjoint_bound [CharZero k] [TopologicalSpace k] [IsTopologicalRing k]
    [T2Space k] [TopologicalSpace Δ] {Y : Type}
    (U A : MatParam k Δ d) (F : Y → Δ) (hu : Continuous U) (ha : Continuous A)
    (su : CompletelyReducible U) (sa : CompletelyReducible A)
    (hd : Dense {x : Δ | ∃ (y : Y) (g : Δ), x = g * F y * g⁻¹})
    (he : ∀ y i, i ≤ d → (U (F y)).charpoly.coeff i = (A (F y)).charpoly.coeff i) :
    finrank k (invariantSpace A) ≤ finrank k (invariantSpace U) := by
  obtain ⟨P,hp,h⟩ := CuspidalSteps.matrix_equiv CuspidalSteps.trace_equiv U A su sa
    (CuspidalSteps.traces U A F hu ha hd he)
  exact fixed_le P hp h

variable {I V : Type} [AddCommGroup V] [Module ℂ V]

structure HeckeTest (I : Type) where
  n : ℕ
  word : Fin n → List I
  weight : Fin n → ℂ

def HeckeTest.op (T : HeckeTest I) (H : I → Module.End ℂ V) (y : V) : V :=
  ∑ j, T.weight j • wordAction H (T.word j) y

def HeckeTest.eval (T : HeckeTest I) (c : I → ℂ) : ℂ :=
  ∑ j, T.weight j * wordValue c (T.word j)

theorem HeckeTest.eigen (T : HeckeTest I) (H : I → Module.End ℂ V)
    (c : I → ℂ) (y : V) (he : ∀ i, H i y = c i • y) :
    T.op H y = T.eval c • y := by
  simp only [op, eval, wordAction_eigen H c y he,smul_smul,Finset.sum_smul]

/-- The coefficient field has its own topology. The scalar comparison with
complex coefficients is algebraic. Detection allows a different set of
Frobenius elements and a different Levi parameter for each eigenvector.
The extraction of those parameters from automorphic forms is still required. -/
def LeviDetection (H : I → Module.End ℂ V) (c : I → ℂ) (B : Submodule ℂ V) : Prop :=
  ∃ (E Λ Y : Type) (_ : Field E) (_ : CharZero E) (_ : TopologicalSpace E)
    (_ : IsTopologicalRing E) (_ : T2Space E) (_ : Group Λ) (_ : TopologicalSpace Λ)
    (ι : E →+* ℂ) (n : ℕ) (U : MatParam E Λ n) (F : Y → Λ)
    (T : Y → ℕ → HeckeTest I),
    Continuous U ∧ CompletelyReducible U ∧
    (∀ v i, i ≤ n → (T v i).eval c = ι ((U (F v)).charpoly.coeff i)) ∧
    ∀ y ∈ B, y ≠ 0 → (∃ b : I → ℂ, ∀ i, H i y = b i • y) →
    ∃ (A : MatParam E Λ n) (S : Set Y) (ℓ : Module.Dual ℂ V),
      Continuous A ∧ CompletelyReducible A ∧
      finrank E (invariantSpace U) < finrank E (invariantSpace A) ∧
      Dense {x : Λ | ∃ (v : S) (g : Λ), x = g * F v.val * g⁻¹} ∧ ℓ y ≠ 0 ∧
      ∀ v ∈ S, ∀ i, i ≤ n → ℓ ((T v i).op H y) = ι ((A (F v)).charpoly.coeff i) * ℓ y

def BoundaryCriterion (H : I → Module.End ℂ V) (c : I → ℂ) (B : Submodule ℂ V) : Prop :=
  SeparatesBoundary H c B ∨ LeviDetection H c B

theorem BoundaryCriterion.eq_zero {H : I → Module.End ℂ V} {c : I → ℂ}
    {B : Submodule ℂ V} (h : BoundaryCriterion H c B)
    (y : V) (hy : y ∈ B) (he : ∀ i, H i y = c i • y) : y = 0 := by
  rcases h with h | ⟨E,Λ,Y,_,_,_,_,_,_,_,ι,n,U,F,T,hu,su,ht,detect⟩
  · exact h.eq_zero y hy he
  by_contra hn
  obtain ⟨A,S,ℓ,ha,sa,hlt,hd,hℓ,hle⟩ := detect y hy hn ⟨c,he⟩
  apply (not_le.mpr hlt)
  apply adjoint_bound U A (fun v : S => F v.val) hu ha su sa hd
  intro v i hi
  apply ι.injective
  apply mul_right_cancel₀ hℓ
  have e := hle v.val v.property i hi
  rw [(T v.val i).eigen H c y he,map_smul,smul_eq_mul,ht _ _ hi] at e
  exact e

end
end LiuAssembly
#print axioms LiuAssembly.adjoint_bound
#print axioms LiuAssembly.BoundaryCriterion.eq_zero
