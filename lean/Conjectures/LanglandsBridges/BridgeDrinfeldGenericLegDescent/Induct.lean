import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.InductBase
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.InductGlue

namespace GD

variable {k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem mem_cl_iff (x : I → Ω) (s : Set I) (y : Ω) :
    y ∈ cl (k := k) x s ↔ IsAlgebraic (Algebra.adjoin k (x '' s)) y :=
  mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff

theorem cl_mono (x : I → Ω) {s t : Set I} (h : s ⊆ t) :
    cl (k := k) x s ≤ cl (k := k) x t := by
  intro y hy
  exact (mem_cl_iff x t y).mpr (((mem_cl_iff x s y).mp hy).tower_top_of_subalgebra_le
    (Algebra.adjoin_mono (Set.image_mono h)))

theorem coord_mem_cl (x : I → Ω) {s : Set I} {i : I} (hi : i ∈ s) :
    x i ∈ cl (k := k) x s :=
  mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨x i,
    IntermediateField.subset_adjoin k _ ⟨i,hi,rfl⟩⟩ : IntermediateField.adjoin k (x '' s)))

theorem cl_univ (x : I → Ω) (hx : IsTranscendenceBasis k x) :
    cl (k := k) x Set.univ = ⊤ := by
  apply top_unique
  intro z _
  rw [mem_cl_iff, Set.image_univ]
  exact hx.isAlgebraic.isAlgebraic z

theorem cl_insert_alg (x : I → Ω) {s : Set I} {i : I} {y : Ω}
    (hy : y ∈ cl (k := k) x (insert i s)) :
    IsAlgebraic (Algebra.adjoin (cl (k := k) x s) {x i}) y := by
  let C := cl (k := k) x s
  let B := Algebra.adjoin C ({x i} : Set Ω)
  have hle : Algebra.adjoin k (x '' insert i s) ≤ B.restrictScalars k := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,hj,rfl⟩
    rcases Set.mem_insert_iff.mp hj with he|hj
    · subst j
      exact Algebra.subset_adjoin (R := C) (s := ({x i} : Set Ω)) (Set.mem_singleton _)
    · exact B.algebraMap_mem (⟨x j,coord_mem_cl x hj⟩ : C)
  exact ((mem_cl_iff x _ _).mp hy).tower_top_of_subalgebra_le hle

theorem cl_compl_alg (x : I → Ω) (hx : IsTranscendenceBasis k x) (i : I) (y : Ω) :
    IsAlgebraic (Algebra.adjoin (cl (k := k) x {i}ᶜ) {x i}) y := by
  apply cl_insert_alg
  rw [show insert i ({i}ᶜ : Set I) = Set.univ by ext j; simp; tauto, cl_univ x hx]
  trivial

theorem cl_compl_trans (x : I → Ω) (hx : IsTranscendenceBasis k x) (i : I) :
    Transcendental (cl (k := k) x {i}ᶜ) (x i) := by
  have h : Transcendental (IntermediateField.adjoin k (x '' {i}ᶜ)) (x i) :=
    IntermediateField.transcendental_adjoin_iff.mpr
      (hx.1.transcendental_adjoin (s := {i}ᶜ) (i := i) (by simp))
  exact h.algebraicClosure

variable [IsAlgClosed Ω]

set_option maxHeartbeats 400000 in
theorem match_insert (x : I → Ω) (hx : IsTranscendenceBasis k x)
    {s : Set I} {i : I} (hi : i ∉ s) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ y ∈ cl (k := k) x s, τ y = y) (ht : τ (x i) = x i) :
    ∃ g : Ω ≃ₐ[k] Ω, (∀ y ∈ cl (k := k) x {i}ᶜ, g y = y) ∧
      (∀ y ∈ cl (k := k) x (insert i s), g y = τ y) := by
  let C := cl (k := k) x s
  let D := cl (k := k) x {i}ᶜ
  have hle : C ≤ D := cl_mono x (by
    intro j hj hji
    exact hi ((Set.mem_singleton_iff.mp hji) ▸ hj))
  letI : Algebra C D := (IntermediateField.inclusion hle).toAlgebra
  haveI : IsScalarTower C D Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosed C := by
    change IsAlgClosed (algebraicClosure (IntermediateField.adjoin k (x '' s)) Ω)
    exact IsAlgClosure.isAlgClosed (IntermediateField.adjoin k (x '' s))
  let τ' : Ω ≃ₐ[C] Ω :=
    { τ.toRingEquiv with commutes' := fun z => hτ z.val z.property }
  obtain ⟨g,hg⟩ := legGlue (D := D) (x i) (cl_compl_trans x hx i) (cl_compl_alg x hx i) τ' ht
  exact ⟨g.restrictScalars k, fun y hy => g.commutes (⟨y,hy⟩ : D),
    fun y hy => hg y (cl_insert_alg x hy)⟩

set_option maxHeartbeats 400000 in
theorem inductLegs [Fintype I] [Nonempty I] (x : I → Ω)
    (hx : IsTranscendenceBasis k x) (z : Ω)
    (h : ∀ i, ∀ σ : Ω ≃ₐ[k] Ω, (∀ y ∈ cl (k := k) x {i}, σ y = y) →
      (∀ y ∈ cl (k := k) x {i}ᶜ, σ y = y) → σ z = z)
    (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ i, ∀ y ∈ cl (k := k) x {i}, σ y = y) : σ z = z := by
  classical
  have aux (s : Finset I) : ∃ g : Ω ≃ₐ[k] Ω, g z = z ∧
      (∀ i, ∀ y ∈ cl (k := k) x {i}, g y = y) ∧
      ∀ y ∈ cl (k := k) x s, g y = σ y := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨AlgEquiv.refl,rfl,fun _ _ _ => rfl,fun y hy => ?_⟩
      obtain ⟨i⟩ := ‹Nonempty I›
      exact (hσ i y (cl_mono x (by simp) hy)).symm
    | @insert i s hi ih =>
      obtain ⟨g,hg,hg1,hgs⟩ := ih
      let τ := σ.trans g.symm
      have hτ (y : Ω) (hy : y ∈ cl (k := k) x s) : τ y = y := by
        rw [show τ y = g.symm (σ y) from rfl, ← hgs y hy, AlgEquiv.symm_apply_apply]
      have hτi (y : Ω) (hy : y ∈ cl (k := k) x {i}) : τ y = y := by
        rw [show τ y = g.symm (σ y) from rfl, hσ i y hy, ← hg1 i y hy, AlgEquiv.symm_apply_apply]
        exact (hg1 i y hy).symm
      obtain ⟨u,hu,hu'⟩ := match_insert x hx (s := s) (i := i) hi τ hτ
        (hτi _ (coord_mem_cl x (Set.mem_singleton _)))
      have hui (j : I) (y : Ω) (hy : y ∈ cl (k := k) x {j}) : u y = y := by
        by_cases he : j = i
        · subst j
          rw [hu' y (cl_mono x (Set.singleton_subset_iff.mpr (Set.mem_insert i _)) hy),
            hτi y hy]
        · exact hu y (cl_mono x (Set.singleton_subset_iff.mpr he) hy)
      refine ⟨u.trans g, by rw [AlgEquiv.trans_apply,h i u (hui i) hu,hg],
        fun j y hy => by rw [AlgEquiv.trans_apply,hui j y hy,hg1 j y hy], ?_⟩
      rw [Finset.coe_insert]
      intro y hy
      rw [AlgEquiv.trans_apply, hu' y hy]
      exact g.apply_symm_apply _
  obtain ⟨g,hg,_,he⟩ := aux Finset.univ
  rw [Finset.coe_univ,cl_univ x hx] at he
  exact (he z (by trivial)).symm.trans hg

end GD
