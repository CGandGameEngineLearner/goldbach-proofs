
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.EndoscopicData
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace CharacterAlgebra
open Multiplicative MonoidAlgebra
variable {I X Y : Type} [AddCommGroup X] [AddCommGroup Y]

abbrev RingOf (X : Type) [AddCommGroup X] := MonoidAlgebra ℂ (Multiplicative X)

def exponential (x : Multiplicative X) : Points X →* ℂ where
  toFun t := t x
  map_one' := rfl
  map_mul' _ _ := rfl

def characters (X : Type) [AddCommGroup X] : Multiplicative X →* (Points X → ℂ) where
  toFun x := exponential x
  map_one' := by funext t; change (↑(t 1) : ℂ) = 1; rw [map_one]; rfl
  map_mul' x y := by funext t; change (↑(t (x*y)) : ℂ) = _; rw [map_mul]; rfl

def evaluate (X : Type) [AddCommGroup X] : RingOf X →ₐ[ℂ] (Points X → ℂ) :=
  lift ℂ _ _ (characters X)

def probe (f : X →ₗ[ℤ] ℤ) : Points X where
  toFun x := (Units.mk0 (2:ℂ) (by norm_num)) ^ f x.toAdd
  map_one' := by simp
  map_mul' _ _ := by rw [toAdd_mul,map_add,zpow_add]

theorem separation [Module.Free ℤ X] : Function.Injective (@exponential X _) := by
  intro x y h
  by_contra e
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℤ
    (sub_ne_zero.mpr (toAdd.injective.ne e))
  have eq := congrArg (fun u : Points X →* ℂ => ‖u (probe f)‖) h
  have r : (2:ℝ)^f x.toAdd = (2:ℝ)^f y.toAdd := by
    simpa [probe,exponential,Units.val_zpow_eq_zpow_val,norm_zpow] using eq
  apply hf
  rw [map_sub, (zpow_right_injective₀ (by norm_num : (0:ℝ)<2) (by norm_num)) r,sub_self]

theorem faithful [Module.Free ℤ X] : Function.Injective (evaluate X) := by
  have lin : LinearIndependent ℂ (characters X) :=
    (linearIndependent_monoidHom (Points X) ℂ).comp exponential separation
  intro x y h
  apply coeff_injective
  apply (show Function.Injective (Finsupp.linearCombination ℂ (characters X)) from lin)
  simpa only [evaluate,lift_apply,Finsupp.linearCombination_apply] using h

variable (P : RootDatum I X Y)

theorem coordinate_ring : (evaluate X).range = (dualSpec P).regular := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    change evaluate X p ∈ (dualSpec P).regular
    induction p using MonoidAlgebra.induction_on with
    | of m =>
      rw [evaluate,lift_of]
      exact Algebra.subset_adjoin ⟨m.toAdd,rfl⟩
    | add x y hx hy => rw [map_add]; exact (dualSpec P).regular.add_mem hx hy
    | smul r x hx => rw [map_smul]; exact (dualSpec P).regular.smul_mem hx r
  · apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    exact ⟨MonoidAlgebra.of _ _ (ofAdd x),lift_of _ _⟩

def fixed : Subalgebra ℂ (RingOf X) :=
  (invariants (dualSpec P).moves).comap (evaluate X)

theorem fixed_image : (fixed P).map (evaluate X) = Satake (dualSpec P) := by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨coordinate_ring P ▸ (show evaluate X p ∈ (evaluate X).range from ⟨p,rfl⟩), hp⟩
  · intro f hf
    obtain ⟨p,rfl⟩ := (show f ∈ (evaluate X).range by rw [coordinate_ring P]; exact hf.1)
    exact ⟨p,hf.2,rfl⟩

def satakeEquiv [Module.Free ℤ X] : fixed P ≃ₐ[ℂ] Satake (dualSpec P) :=
  ((fixed P).equivMapOfInjective _ faithful).trans (Subalgebra.equivOfEq _ _ (fixed_image P))

def substitution (f : X →+ Y) : RingOf X →ₐ[ℂ] RingOf Y :=
  mapDomainAlgHom ℂ ℂ f.toMultiplicative

theorem naturality (f : X →+ Y) (p : RingOf X) (t : Points Y) :
    evaluate Y (substitution f p) t = evaluate X p (t.comp f.toMultiplicative) := by
  induction p using MonoidAlgebra.induction_on with
  | of m =>
    change evaluate Y (mapDomain f.toMultiplicative (single m 1)) t =
      evaluate X (single m 1) (t.comp f.toMultiplicative)
    rw [mapDomain_single]
    rw [evaluate,evaluate,lift_single,lift_single,one_smul,one_smul]
    rfl
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | smul r x hx => simp only [map_smul,Pi.smul_apply,hx]

end CharacterAlgebra

end LanglandsGroups.EndoscopyLGroup
