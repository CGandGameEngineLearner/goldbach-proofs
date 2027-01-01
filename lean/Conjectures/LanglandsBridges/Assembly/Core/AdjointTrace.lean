import Conjectures.LanglandsBridges.Assembly.Core.LeviTrace
open Module
noncomputable section
namespace LiuAssembly.ProperLevi

/-- Pinning and the target fixed-space bound are shared by all proper Levis. -/
structure Adjoint where
  k : Type
  [fieldK : Field k]
  [charK : CharZero k]
  [topK : TopologicalSpace k]
  [ringK : IsTopologicalRing k]
  [hausK : T2Space k]
  Λ : Type
  [grp : Group Λ]
  [topΛ : TopologicalSpace Λ]
  M : Type
  N : Type
  [addM : AddCommGroup M]
  [modM : Module k M]
  [addN : AddCommGroup N]
  [modN : Module k N]
  I : Type
  Δ : Type
  [groupΔ : Group Δ]
  [finΔ : Fintype Δ]
  P : RootPairing I k M N
  b : P.Base
  δ : Representation k Δ N
  ι : k →+* ℂ
  d : ℕ
  U : MatParam k Λ d
  e : N →ₗ[k] (Fin d → k)
  inj : Function.Injective e
  cont : Continuous U
  ss : CompletelyReducible U
  small : ∀ x ∈ invariantSpace U, ∃ y, FixedCenter (b.support : Set I) δ P y ∧ e y = x

attribute [instance] Adjoint.fieldK Adjoint.charK Adjoint.topK Adjoint.ringK Adjoint.hausK
  Adjoint.grp Adjoint.topΛ Adjoint.addM Adjoint.modM Adjoint.addN Adjoint.modN
  Adjoint.groupΔ Adjoint.finΔ

namespace Adjoint
variable {Z V Y : Type} [AddCommGroup V] [Module ℂ V] (D : Adjoint)
    (F : Y → D.Λ) (T : Y → HeckeTest Z)
    (H : Z → Module.End ℂ V) (c : Z → ℂ)

def LeviWitness (J : Set D.I) (y : V) : Prop :=
  ∃ (A : MatParam D.k D.Λ D.d) (S : Set Y) (ℓ : Module.Dual ℂ V),
    Continuous A ∧ CompletelyReducible A ∧
    (∀ x, FixedCenter J D.δ D.P x → D.e x ∈ invariantSpace A) ∧
    Dense {g : D.Λ | ∃ (v : S) (h : D.Λ), g = h * F v.val * h⁻¹} ∧
    ℓ y ≠ 0 ∧ ∀ v ∈ S, ℓ ((T v).op H y) = D.ι ((A (F v)).trace) * ℓ y

theorem vanish (ht : ∀ v, (T v).eval c = D.ι ((D.U (F v)).trace))
    (J : Set D.I) (hj : J ⊂ (D.b.support : Set D.I)) (hd : Stable D.b J D.δ)
    (y : V) (hy : ∀ i, H i y = c i • y)
    (detect : y ≠ 0 → D.LeviWitness F T H J y) : y = 0 := by
  by_contra hn
  obtain ⟨A,S,ℓ,ha,sa,large,dense,hl,h⟩ := detect hn
  obtain ⟨v,hv⟩ := trace_separates D.b J D.δ D.U A (fun v : S => F v.val)
    D.cont ha D.ss sa dense hj hd D.e D.inj D.small large
  apply hv
  apply D.ι.injective
  apply mul_right_cancel₀ hl
  have eq := h v.val v.property
  rw [(T v.val).eigen H c y hy,map_smul,smul_eq_mul,ht] at eq
  exact eq
end Adjoint
end LiuAssembly.ProperLevi
#print axioms LiuAssembly.ProperLevi.Adjoint.vanish
