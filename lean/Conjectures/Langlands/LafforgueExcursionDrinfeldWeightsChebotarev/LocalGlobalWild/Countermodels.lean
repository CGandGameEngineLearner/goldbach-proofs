
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.ValuationOrbit
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.Powers
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Degree characters and dependence of scalar classes on coefficient embeddings
-/



noncomputable section
namespace LFInfra.LocalGlobalWild
open FunctionFieldWeilProjection AbsoluteInertia ValuationOrbit WeilGroupDegree
open scoped ComplexConjugate
namespace Countermodels

/-- The split one-dimensional torus has trivial twisting. -/
def scalar (z : ℂˣ) : Quot (TwistedConj (1 : Unit →* MulAut ℂˣ) ()) :=
  Quot.mk _ z

theorem separates : Function.Injective scalar := by
  intro x y h
  have eq := (class_test (1 : Unit →* MulAut ℂˣ) (δ := ()) x y).mp h (fun z => x = z)
    (by intro g z; change x = g * z * g⁻¹ ↔ _; rw [mul_comm g, mul_inv_cancel_right])
  exact eq.mp rfl

section
open Cardinal
/-- No topology on the field isomorphism is asserted. -/
theorem padicAlgCl_equiv_complex (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (PadicAlgCl ℓ ≃+* ℂ) := by
  have h₁ : #(ℚ_[ℓ]) ≤ 𝔠 := by
    calc
      _ ≤ #(PadicSeq ℓ) := Cardinal.mk_quotient_le
      _ ≤ #(ℕ → ℚ) := Cardinal.mk_le_of_injective (f := fun x : PadicSeq ℓ => x.val)
        (fun x y h => Subtype.ext h)
      _ = 𝔠 := by simp
  have h₂ : #(PadicAlgCl ℓ) = 𝔠 :=
    le_antisymm
      ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] (PadicAlgCl ℓ)).trans
        (max_le h₁ Cardinal.aleph0_le_continuum))
      (continuum_le_cardinal_of_module ℚ_[ℓ] (PadicAlgCl ℓ))
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (h₂ ▸ Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.mp (h₂.trans Cardinal.mk_complex.symm))

end

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p] {K : Type} [Field K]

def character (z : Kˣ) : (weilSubgroup (projection k F p)) →* Kˣ where
  toFun g := z ^ degInt (projection k F p) g
  map_one' := by simp
  map_mul' g h := by simp [zpow_add]

theorem unramified (z : Kˣ) (v : GlobalFunctionFieldPlace k F) (A : Above v)
    (i : (weilSubgroup (projection k F p))) (hi : i.val ∈ inertia A.val) : character p z i = 1 := by
  change z ^ degInt _ i = 1
  rw [(degInt_eq_zero_iff _ i).mpr (MonoidHom.mem_ker.mp (inertia_geometric v p A hi)), zpow_zero]
end


def changed (e : PadicAlgCl 2 ≃+* ℂ) (z : (PadicAlgCl 2)ˣ) (a : (weilSubgroup (projection (ZMod 3) (RatFunc (ZMod 3)) 3))) :=
  scalar (Units.map e.toMonoidHom (character 3 z a))

/-- One Weil lift, one globally unramified character and two abstract field
isomorphisms. The images are exactly i and -i. -/
theorem coefficient_F3 :
    ∃ (A : Above ((ratFuncInftyPlace (ZMod 3)))) (a : (weilSubgroup (projection (ZMod 3) (RatFunc (ZMod 3)) 3))) (e e' : PadicAlgCl 2 ≃+* ℂ) (z : (PadicAlgCl 2)ˣ),
      Lifts ((ratFuncInftyPlace (ZMod 3))) A 3 a ∧ e ≠ e' ∧
      (∀ (v : GlobalFunctionFieldPlace (ZMod 3) (RatFunc (ZMod 3))) (B : Above v) (i : (weilSubgroup (projection (ZMod 3) (RatFunc (ZMod 3)) 3))),
        i.val ∈ inertia B.val → character 3 z i = 1) ∧
      e (character 3 z a).val = Complex.I ∧ e' (character 3 z a).val = -Complex.I ∧
      changed e z a ≠ changed e' z a := by
  obtain ⟨A⟩ := exists_above ((ratFuncInftyPlace (ZMod 3)))
  obtain ⟨a,ha,hd⟩ := weil_lift ((ratFuncInftyPlace (ZMod 3))) A (ratFunc_isGlobalFunctionField _ inferInstance) 3
  obtain ⟨e⟩ := padicAlgCl_equiv_complex 2
  let z := Units.mk0 (e.symm Complex.I) (by simp)
  let e' := e.trans starRingAut
  have hz : character 3 z a = z := by
    change z ^ degInt _ a = z
    rw [hd, ratFuncInftyPlace_degree, Nat.cast_one, zpow_one]
  have h : e (character 3 z a).val = Complex.I := by rw [hz]; exact e.apply_symm_apply _
  have h' : e' (character 3 z a).val = -Complex.I := by
    change conj (e _) = _
    rw [h, Complex.conj_I]
  have ne : e (character 3 z a).val ≠ e' (character 3 z a).val := by
    rw [h,h']
    intro he
    have := congrArg Complex.im he
    norm_num at this
  exact ⟨A,a,e,e',z,ha,fun he => ne (congrArg (fun f : PadicAlgCl 2 ≃+* ℂ => f _) he),
    unramified 3 z,h,h',fun he => ne (congrArg Units.val (separates he))⟩

alias coefficient_F₃ := coefficient_F3

end Countermodels
end LFInfra.LocalGlobalWild
end
