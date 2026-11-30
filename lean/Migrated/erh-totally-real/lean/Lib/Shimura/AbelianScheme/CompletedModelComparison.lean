import Lib.Shimura.AbelianScheme.CMCompletedGoodOpen

/-! # Comparing a prescribed CM model with its completions -/

noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField New.Variety

namespace New.ModelDescent

/-- At a finite place the integral model is the pullback to the actual
completed valuation ring. Its generic projection is compatible with the given
one over the ring of integers. -/
theorem completion_of_integralModel {K O : Type} [Field K] [NumberField K] [Ring O]
    {A : Over (Spec (.of (𝓞 K)))} [IsAbelianScheme A] [ModuleObj O A]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj O X]
    {p : (Over.map (specMap (algebraMap (𝓞 K) K))).obj X ⟶ A}
    (hp : IsGroupBaseChange (R := O) _ p) (v : FinPlace K) :
    let V := v.adicCompletionIntegers K
    let F := v.adicCompletion K
    let a := specMap (algebraMap (𝓞 K) V)
    let b := specMap (algebraMap K F)
    let j := specMap (algebraMap V F)
    ∃ q : (Over.map j).obj ((Over.pullback b).obj X) ⟶ (Over.pullback a).obj A,
      IsGroupBaseChange (R := O) j q ∧
        q.left ≫ pullback.fst A.hom a =
          pullback.fst X.hom b ≫ p.left := by
  let V := v.adicCompletionIntegers K
  let F := v.adicCompletion K
  let a := specMap (algebraMap (𝓞 K) V)
  let b := specMap (algebraMap K F)
  let j := specMap (algebraMap V F)
  have tower : (algebraMap V F).comp (algebraMap (𝓞 K) V) =
      (algebraMap K F).comp (algebraMap (𝓞 K) K) := rfl
  have eqn : j ≫ a = b ≫ specMap (algebraMap (𝓞 K) K) :=
    (spMap_comp_eq tower).trans (spMap_comp_eq rfl).symm
  obtain ⟨q, hq, qf⟩ := compose_linear_base_changes rfl
    (isGroupBaseChange_counit (O := O) (A := X) b) hp
  obtain ⟨u, hu, uf⟩ := factor_linear_base_change j a eqn hq
  exact ⟨u, hu, uf.trans qf⟩

/-- The generic fibre of an integral CM abelian scheme has a good model over
the completion at each prime of its own number field. -/
theorem completedModels_of_integralGroup {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    (A : Over (Spec (.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (v : FinPlace K) :
    HasCompleteGoodModelAt ((Over.pullback (specMap (algebraMap (𝓞 K) K))).obj A) v := by
  let V := v.adicCompletionIntegers K
  let F := v.adicCompletion K
  have : IsAdicComplete (IsLocalRing.maximalIdeal V) V := isAdicComplete_completionIntegers v
  obtain ⟨q, hq, _⟩ := completion_of_integralModel
    (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (specMap (algebraMap (𝓞 K) K))) v
  refine ⟨F, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, this,
    inferInstance, inferInstance, inferInstance, inferInstance, _, inferInstance, inferInstance, q, hq, ?_⟩
  intro z
  rw [← GroundTheory.Global.algebraMap_mem_maximalIdeal_adicCompletionIntegers_iff (K := K) v z]
  have eqz : algebraMap V F (algebraMap (𝓞 K) V z) = algebraMap K F (algebraMap (𝓞 K) K z) := rfl
  exact ⟨fun h ↦ ⟨_, h, eqz⟩, fun ⟨y, hy, h⟩ ↦
    (FaithfulSMul.algebraMap_injective V F (h.trans eqz.symm)) ▸ hy⟩

variable {K L O : Type} [Field K] [Field L] [NumberField L] [Ring O]
    (f : K →+* L) {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj O X]
    (A : Over (Spec (.of (𝓞 L)))) [IsAbelianScheme A] [ModuleObj O A]

/-- Compatibility of the two generic projections at a specified completion of
the field of an integral model. Both maps have the same source, the base change
of the original group over the original field. -/
def HasCompatibleCompletionAt
    (p : (Over.map (specMap f)).obj ((Over.pullback (specMap (algebraMap (𝓞 L) L))).obj A) ⟶ X)
    (w : FinPlace L) : Prop :=
  let V := w.adicCompletionIntegers L
  let F := w.adicCompletion L
  let a := specMap (algebraMap (𝓞 L) V)
  let b := specMap (algebraMap L F)
  let j := specMap (algebraMap V F)
  let η := specMap (algebraMap (𝓞 L) L)
  let u := specMap ((algebraMap L F).comp f)
  let Z := (Over.pullback u).obj X
  ∃ (q : (Over.map j).obj Z ⟶ (Over.pullback a).obj A)
    (r : (Over.map b).obj Z ⟶ (Over.pullback η).obj A),
    IsGroupBaseChange (R := O) j q ∧ IsGroupBaseChange (R := O) b r ∧
    r.left ≫ p.left = pullback.fst X.hom u ∧
    q.left ≫ pullback.fst A.hom a = r.left ≫ pullback.fst A.hom η

theorem hasCompatibleCompletionAt
    {p : (Over.map (specMap f)).obj ((Over.pullback (specMap (algebraMap (𝓞 L) L))).obj A) ⟶ X}
    (hp : IsGroupBaseChange (R := O) _ p) (w : FinPlace L) : HasCompatibleCompletionAt (O := O) f A p w := by
  let V := w.adicCompletionIntegers L
  let F := w.adicCompletion L
  let a := specMap (algebraMap (𝓞 L) V)
  let b := specMap (algebraMap L F)
  let j := specMap (algebraMap V F)
  let η := specMap (algebraMap (𝓞 L) L)
  let u := specMap ((algebraMap L F).comp f)
  have hx := isGroupBaseChange_counit (O := O) (A := X) (specMap f)
  obtain ⟨e, _, he⟩ := exists_linearIso_over_model hx hp
  obtain ⟨t, ht, tf⟩ := factor_linear_base_change b (specMap f) (d := u) (spMap_comp_eq rfl)
    (isGroupBaseChange_counit (O := O) (A := X) u)
  have hr := transport_linear_base_change ht e
  obtain ⟨_, hz, zf⟩ := compose_linear_base_changes rfl hr (isGroupBaseChange_counit (O := O) (A := A) η)
  have tower : (algebraMap V F).comp (algebraMap (𝓞 L) V) =
      (algebraMap L F).comp (algebraMap (𝓞 L) L) := rfl
  have eqn : j ≫ a = b ≫ η := (spMap_comp_eq tower).trans (spMap_comp_eq rfl).symm
  obtain ⟨q, hq, qf⟩ := factor_linear_base_change j a eqn hz
  refine ⟨q, t ≫ e.hom, hq, hr, ?_, qf.trans zf⟩
  have h : e.hom.left ≫ p.left = pullback.fst X.hom (specMap f) :=
    congrArg CommaMorphism.left he
  change (t.left ≫ e.hom.left) ≫ p.left = pullback.fst X.hom u
  rw [Category.assoc, h]
  exact tf

end New.ModelDescent
