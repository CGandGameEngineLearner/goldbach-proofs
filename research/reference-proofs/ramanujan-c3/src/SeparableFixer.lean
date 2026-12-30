import GeometricPeriodAgreement
namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

open IntermediateField
variable {K : Type} [Field K] [Algebra F K]

def sepPart (L : IntermediateField F K) : IntermediateField F K :=
  (separableClosure F L).map L.val

theorem sep_fixes (L : IntermediateField F K) [Algebra.IsAlgebraic F L] :
    (sepPart L).fixingSubgroup = L.fixingSubgroup := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    have e : σ.toRingEquiv.toRingHom.comp (algebraMap L K) = algebraMap L K := by
      apply IsPurelyInseparable.injective_comp_algebraMap (separableClosure F L) L K
      apply RingHom.ext
      intro x
      exact h x.val.val ⟨x.val,x.property,rfl⟩
    intro x hx
    exact DFunLike.congr_fun e (⟨x,hx⟩ : L)
  · rintro h _ ⟨y,_,rfl⟩
    exact h y.val y.property

theorem sep_finite (L : IntermediateField F K) [FiniteDimensional F L] :
    FiniteDimensional F (sepPart L) ∧ Algebra.IsSeparable F (sepPart L) := by
  let e := IntermediateField.equivMap (separableClosure F L) L.val
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
    Algebra.IsSeparable.of_algHom _ _ e.symm.toAlgHom⟩
