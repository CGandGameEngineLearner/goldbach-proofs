import Conjectures.LanglandsBridges.Assembly.Descent

noncomputable section
open IntermediateField
namespace DanusWeil.Places
variable (k : Type) [Field k] [Fintype k]

/-- Every congruence on integer degrees is detected on a finite constant field. -/
theorem degree_neighbourhood (m : ℕ) (hm : 0 < m) :
    ∃ V : Set (G k), IsOpen V ∧ 1 ∈ V ∧ ∀ n : ℤ, phi k ^ n ∈ V ↔ (m : ℤ) ∣ n := by
  obtain ⟨p, hp⟩ := CharP.exists k
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime k p⟩
  let : NeZero m := ⟨hm.ne'⟩
  let i : FiniteField.Extension k p m →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let L := i.fieldRange
  let e : FiniteField.Extension k p m ≃ₐ[k] L := i.equivFieldRange
  have hdim : Module.finrank k L = m := e.toLinearEquiv.finrank_eq.symm.trans
    (FiniteField.finrank_extension k p m)
  let : Finite L := Finite.of_surjective e e.surjective
  let : FiniteDimensional k L := Module.finite_of_finrank_pos (by rw [hdim];exact hm)
  let : Normal k L := inferInstance
  let r : Gal(AlgebraicClosure k/k) →* Gal(L/k) := AlgEquiv.restrictNormalHom L
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  have hr : r σ = FiniteField.frobeniusAlgEquivOfAlgebraic k L := by
    ext x
    rw [show r σ = σ.restrictNormal L from rfl,AlgEquiv.restrictNormal_apply]
    change (x.val) ^ Fintype.card k = ((x ^ Fintype.card k : L) : AlgebraicClosure k)
    exact (map_pow L.val x _).symm
  refine ⟨(L.fixingSubgroup : Set (Gal(AlgebraicClosure k/k))),L.fixingSubgroup_isOpen,
    L.fixingSubgroup.one_mem,fun n => ?_⟩
  have ho : orderOf (r (σ⁻¹)) = m := by
    rw [map_inv,orderOf_inv,hr,FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,hdim]
  rw [← ho,orderOf_dvd_iff_zpow_eq_one,← map_zpow]
  constructor
  · intro h
    ext x
    rw [show r (σ⁻¹ ^ n) = (σ⁻¹ ^ n).restrictNormal L from rfl, AlgEquiv.restrictNormal_apply]
    exact h x
  · intro h x
    change (σ⁻¹ ^ n) x.val = x.val
    rw [← AlgEquiv.restrictNormal_apply L (σ⁻¹ ^ n) x]
    exact congrArg (fun a : Gal(L/k) => (a x).val) h
#print axioms degree_neighbourhood
end DanusWeil.Places
