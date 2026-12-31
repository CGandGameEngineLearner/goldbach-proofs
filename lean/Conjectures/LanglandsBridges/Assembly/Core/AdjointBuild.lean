import Conjectures.LanglandsBridges.Assembly.Core.AdjointTrace
import Conjectures.LanglandsBridges.Assembly.Core.CentralTangent
open Module
noncomputable section
namespace LiuAssembly.ProperLevi

variable {k M N I Δ Λ : Type} [Field k] [CharZero k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [Group Δ] [Fintype Δ]
  [Group Λ] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] [TopologicalSpace Λ]
  {d : ℕ} {P : RootPairing I k M N}

/-- The coefficient embedding is algebraic. Analytic differentiation is
performed only on the complex side, with no topology transfer. -/
def adjointOfCentralizer (b : P.Base) (δ : Representation k Δ N) (ι : k →+* ℂ)
    (e : N →ₗ[k] (Fin d → k)) (he : Function.Injective e)
    (U : MatParam k Λ d) (cont : Continuous U) (ss : CompletelyReducible U)
    {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (D : Submonoid B) (ρ : Λ →* Bˣ) (finite : FiniteModuloCenter D ρ)
    (L : (Fin d → k) → B)
    (exp : ∀ x, ∀ t : ℂ, NormedSpace.exp (t • L x) ∈ D)
    (adj : ∀ g x, L ((U g).mulVec x) * (ρ g).val = (ρ g).val * L x)
    (toral : ∀ x, (∀ h ∈ D, Commute (L x) h) → ∃ y, e y = x)
    (root : ∀ i ∈ b.support, ∃ h ∈ D, ∃ z : B, z ≠ 0 ∧
      ∀ y, L (e y) * h - h * L (e y) = ι (P.toLinearMap (P.root i) y) • z)
    (pin : ∀ g : Δ, ∃ w : Λ, ∀ y, (∀ i ∈ b.support, P.toLinearMap (P.root i) y = 0) →
      (U w).mulVec (e y) = e (δ g y)) : Adjoint where
  k := k
  Λ := Λ
  M := M
  N := N
  I := I
  Δ := Δ
  P := P
  b := b
  δ := δ
  ι := ι
  d := d
  U := U
  e := e
  inj := he
  cont := cont
  ss := ss
  small := by
    intro x hx
    have fix (w) : Commute (ρ w).val (L x) := by
      have a := adj w x
      rw [hx w] at a
      exact a.symm
    have h := central_tangent D ρ finite (L x) (exp x) fix
    obtain ⟨y,rfl⟩ := toral x h
    have hz (i) (hi : i ∈ b.support) : P.toLinearMap (P.root i) y = 0 := by
      obtain ⟨a,ha,z,hn,hr⟩ := root i hi
      have eq := hr y
      rw [(h a ha).eq,sub_self] at eq
      exact ι.injective (((smul_eq_zero.mp eq.symm).resolve_right hn).trans (map_zero ι).symm)
    refine ⟨y,⟨?_,hz⟩,rfl⟩
    intro g
    obtain ⟨w,hw⟩ := pin g
    exact he ((hw y hz).symm.trans (hx w))

namespace Adjoint
variable (D : Adjoint)

/-- The three types of generators used on the cocharacter subspace:
torus, pinned action, and root elements for the Levi simple roots. -/
def generators (J : Set D.I) : Set (Matrix (Fin D.d) (Fin D.d) D.k) :=
  {a | (∀ y, a.mulVec (D.e y) = D.e y) ∨
       (∃ g, ∀ y, a.mulVec (D.e y) = D.e (D.δ g y)) ∨
       (∃ i ∈ J, ∃ z, ∀ y, a.mulVec (D.e y) =
          D.e y + D.P.toLinearMap (D.P.root i) y • z)}

theorem levi_fixes (J : Set D.I) (A : MatParam D.k D.Λ D.d)
    (gen : ∀ g, A g ∈ Submonoid.closure (D.generators J))
    (y : D.N) (hy : FixedCenter J D.δ D.P y) : D.e y ∈ invariantSpace A := by
  intro g
  let S : Submonoid (Matrix (Fin D.d) (Fin D.d) D.k) :=
    { carrier := {a | a.mulVec (D.e y) = D.e y}
      one_mem' := Matrix.one_mulVec _
      mul_mem' := by
        intro a b ha hb
        change a.mulVec _ = _ at ha
        change b.mulVec _ = _ at hb
        change (a*b).mulVec _ = _
        rw [← Matrix.mulVec_mulVec,hb,ha] }
  have le : Submonoid.closure (D.generators J) ≤ S := by
    apply Submonoid.closure_le.mpr
    intro a ha
    change a.mulVec (D.e y) = D.e y
    rcases ha with h | ⟨g,h⟩ | ⟨i,hi,z,h⟩
    · exact h y
    · rw [h,hy.1 g]
    · rw [h,hy.2 i hi,zero_smul,add_zero]
  exact le (gen g)
end Adjoint
end LiuAssembly.ProperLevi
#print axioms LiuAssembly.ProperLevi.adjointOfCentralizer
#print axioms LiuAssembly.ProperLevi.Adjoint.levi_fixes
