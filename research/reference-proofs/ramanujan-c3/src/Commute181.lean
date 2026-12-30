import Perfect181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open BoundedContinuousFunction
variable {Y K : Type} [TopologicalSpace Y] [NormedField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

variable (S : Subring (Y →ᵇ K))

theorem sub_perfect : S ≤ perfectClosure p S := by
  intro f hf
  have h : f ∈ rootsAt p S 0 := by
    change f ^ p ^ 0 ∈ S
    rwa [pow_zero,pow_one]
  exact Subring.le_topologicalClosure _ ((le_iSup (rootsAt p S) 0) h)

variable [IsAlgClosed K]

theorem take_root (f : Y →ᵇ K) (hf : f ^ p ∈ perfectClosure p S) :
    f ∈ perfectClosure p S := by
  have h : rootFunction p (f ^ p) = f := by
    ext y
    have hy := DFunLike.congr_fun (rootFunction_pow p (f ^ p)) y
    rw [pow_apply,pow_apply] at hy
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp
    rw [sub_pow_expChar,hy,sub_self]
  exact h ▸ root_mem p S (f ^ p) hf

theorem commute_closure :
    perfectClosure p S.topologicalClosure = perfectClosure p S := by
  have hcl : IsClosed (perfectClosure p S : Set (Y →ᵇ K)) :=
    Subring.isClosed_topologicalClosure _
  apply le_antisymm
  · refine Subring.topologicalClosure_minimal _ (iSup_le fun n f hf => ?_) hcl
    change f ^ p ^ n ∈ S.topologicalClosure at hf
    induction n generalizing f with
    | zero =>
      rw [pow_zero,pow_one] at hf
      exact Subring.topologicalClosure_minimal _ (sub_perfect p S) hcl hf
    | succ n ih =>
      rw [pow_succ',pow_mul] at hf
      exact take_root p S f (ih _ hf)
  apply Subring.topologicalClosure_mono
  exact iSup_mono fun n _ h => Subring.le_topologicalClosure S h
#print axioms commute_closure
