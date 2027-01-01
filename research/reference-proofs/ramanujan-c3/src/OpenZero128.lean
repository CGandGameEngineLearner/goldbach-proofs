import SphericalAgreement127
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)

omit [FiniteDimensional ℂ V] in
theorem open_zero (hop : Q.openOrbit) (hz : Q.N = 0) (X : End ℂ V)
    (hw : ∀ t : ℂ, Q.twisted (t • X)) : X = 0 := by
  obtain ⟨q,hq,ho⟩ := hop
  rw [hz] at hq
  obtain ⟨f,hf⟩ := restrictLine q 0 X
  have hn : f * Polynomial.X ≠ 0 := by
    apply mul_ne_zero _ Polynomial.X_ne_zero
    intro e
    exact hq (by simpa [e] using (hf 0).symm)
  obtain ⟨t,ht⟩ := (Polynomial.finite_setOfPred_isRoot hn).exists_notMem
  change (f * Polynomial.X).eval t ≠ 0 at ht
  rw [Polynomial.eval_mul,hf,smul_zero,zero_add,Polynomial.eval_X,mul_ne_zero_iff] at ht
  obtain ⟨g,_,_,he⟩ := ho _ (hw t) ht.1
  rw [hz,map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left ht.2

#print axioms open_zero
