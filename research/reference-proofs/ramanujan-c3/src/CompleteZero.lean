import DerivedCompletion
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {B : DualFrame W V} {D : WeilFrame W}

omit [FiniteDimensional ℂ V] in
theorem complete_zero (P : LocalWD D B) (hz : P.N = 0) :
    Completes P (P.r.comp (MonoidHom.fst W SL)) := by
  refine ⟨⟨fun _ => rfl,2,le_rfl,by simp [hz],?_⟩,?_,?_⟩
  · intro t
    change (P.r 1).val.val = truncated 2 P.N t
    simp [hz,truncated,Finset.sum_range_succ]
  · intro s
    change (P.r 1).val ∈ B.J
    rw [map_one]
    exact B.J.one_mem
  intro x l
  refine ⟨MvPolynomial.C (l x),fun s => ?_⟩
  change l ((P.r 1).val.val x) = _
  simp

theorem pure_zero_of_unramified_spectrum (P : LocalWD D B) (hz : P.N = 0)
    (h : UnitRoots (P.r D.frob).val.val) : PureZero P :=
  (pure_iff_roots P).mpr ⟨_,complete_zero P hz,h⟩
