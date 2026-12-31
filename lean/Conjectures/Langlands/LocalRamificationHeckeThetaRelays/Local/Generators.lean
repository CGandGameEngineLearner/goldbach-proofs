import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Smooth
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.RepresentationTheory.Invariants

namespace LanglandsBCKit.LocalInterfaces

/-! The compact induction of the trivial representation of an open
subgroup, in the finite support model on left cosets. -/

noncomputable section
namespace LanglandsBCLocal

universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Coset

variable (K : OpenSubgroup G)

abbrev action := Representation.ofMulAction ℂ G (G ⧸ K.toSubgroup)

def delta : MonoidAlgebra ℂ (G ⧸ K.toSubgroup) :=
  MonoidAlgebra.single (QuotientGroup.mk (1 : G)) 1

theorem fixed (g : G) (hg : g ∈ K) : action K g (delta K) = delta K := by
  unfold action delta
  rw [Representation.ofMulAction_single]
  congr 1
  change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : G) (s := K.toSubgroup)
  symm
  rw [QuotientGroup.eq, inv_one, one_mul, mul_one]
  exact hg

theorem smooth [IsTopologicalGroup G] : Smooth (action K) := by
  intro f
  induction f using MonoidAlgebra.induction_linear with
  | zero => exact ⟨⊤, fun _ _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨U, hu⟩ := hx
    obtain ⟨V, hv⟩ := hy
    exact ⟨U ⊓ V, fun g hg => by rw [map_add, hu g hg.1, hv g hg.2]⟩
  | single c r =>
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨OpenSubgroup.comap (MulAut.conj a⁻¹).toMonoidHom
      (IsTopologicalGroup.continuous_conj a⁻¹) K, ?_⟩
    intro g hg
    rw [action, Representation.ofMulAction_single]
    congr 1
    change QuotientGroup.mk (g * a) = QuotientGroup.mk a (s := K.toSubgroup)
    symm
    rw [QuotientGroup.eq, ← mul_assoc]
    change a⁻¹ * g * (a⁻¹)⁻¹ ∈ K at hg
    rwa [inv_inv] at hg

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {v : V} (h : ∀ g ∈ K, ρ g v = v)

def orbit : (G ⧸ K.toSubgroup) → V :=
  Quotient.lift (fun a => ρ a v) (by
    intro a b hab
    have e := h _ (QuotientGroup.leftRel_apply.mp hab)
    calc
      ρ a v = ρ a (ρ (a⁻¹ * b) v) := congrArg (ρ a) e.symm
      _ = ρ b v := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left])

def extend : (action K).IntertwiningMap ρ where
  toLinearMap := Finsupp.linearCombination ℂ (orbit K h) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply]
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single c r =>
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
      rw [action, Representation.ofMulAction_single]
      change Finsupp.linearCombination ℂ (orbit K h) (Finsupp.single
        (QuotientGroup.mk (g*a)) r) =
        ρ g (Finsupp.linearCombination ℂ (orbit K h) (Finsupp.single (QuotientGroup.mk a) r))
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
      change r • ρ (g*a) v = r • ρ g (ρ a v)
      rw [map_mul, mul_apply_eq_comp]

theorem extendDelta : extend K h (delta K) = v := by
  change Finsupp.linearCombination ℂ (orbit K h)
    (Finsupp.single (QuotientGroup.mk (1 : G)) 1) = v
  rw [Finsupp.linearCombination_single, one_smul]
  change ρ 1 v = v
  rw [map_one]
  rfl

theorem detect {f g : (action K).IntertwiningMap ρ} (e : f (delta K) = g (delta K)) : f = g := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro w
  change f w = g w
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single c r =>
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    have he : MonoidAlgebra.single (QuotientGroup.mk a) r = r • action K a (delta K) := by
      rw [action, delta, Representation.ofMulAction_single, MonoidAlgebra.smul_single]
      change _ = MonoidAlgebra.single (QuotientGroup.mk (a * 1)) (r * 1)
      rw [mul_one, mul_one]
    rw [he, map_smul, map_smul, f.isIntertwining, g.isIntertwining, e]

def fixedEquiv (ρ : Representation ℂ G V) :
    (action K).IntertwiningMap ρ ≃ Representation.invariants (ρ.comp K.toSubgroup.subtype) where
  toFun f := ⟨f (delta K), fun g => by
    change ρ g.val (f (delta K)) = _
    rw [← f.isIntertwining, fixed K g.val g.property]⟩
  invFun v := extend K (v := v.val) (ρ := ρ) (fun g hg => v.property ⟨g, hg⟩)
  left_inv f := detect K (extendDelta _ _)
  right_inv v := Subtype.ext (extendDelta _ _)

variable [IsTopologicalGroup G]

abbrev generator : SmoothRep.{u,u} G := (smooth K).asObject

end Coset
end LanglandsBCLocal
end

end LanglandsBCKit.LocalInterfaces
