import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.ExtendCore
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Tensor

namespace GD
open scoped TensorProduct

variable {k L Ω I : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L]
  [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

set_option maxHeartbeats 400000 in
theorem single (D : IntermediateField k Ω) (u : L →ₐ[k] Ω) (t : L)
    (hL : ∀ a : L, IsAlgebraic (Algebra.adjoin k {t}) a)
    (ht : Transcendental D (u t)) (hΩ : ∀ z : Ω, IsAlgebraic (Algebra.adjoin D {u t}) z)
    (v : L ≃ₐ[k] L) (hv : ∀ z, IsAlgebraic k z → v z = z)
    (hc : ∀ z, IsAlgebraic k z → u z ∈ D) :
    ∃ g : Ω ≃ₐ[k] Ω, (∀ z : L, g (u z) = u (v z)) ∧ ∀ a ∈ D, g a = a := by
  let C := algebraicClosure k L
  haveI : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  let φ : C →ₐ[k] D := (u.comp C.val).codRestrict D.toSubalgebra
    (fun c => hc c.val (mem_algebraicClosure_iff.mp c.property))
  letI : Algebra C D := φ.toAlgebra
  letI : Algebra C Ω := (u.comp C.val).toAlgebra
  haveI : IsScalarTower C D Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let u' : L →ₐ[C] Ω := { u.toRingHom with commutes' := fun _ => rfl }
  let v' : L ≃ₐ[C] L := { v.toRingEquiv with
    commutes' := fun c => hv c.val (mem_algebraicClosure_iff.mp c.property) }
  have hL' : ∀ a : L, IsAlgebraic (Algebra.adjoin C {t}) a :=
    fun a => transfer (AlgHom.id k L) (D := C) (hL a)
  haveI : IsDomain (D ⊗[C] L) := tensorDomain C D L
  obtain ⟨g,hg⟩ := lift_one u' t hL' ht hΩ v'
  refine ⟨g.restrictScalars k,hg,fun a ha => ?_⟩
  exact g.commutes (⟨a,ha⟩ : D)

set_option maxHeartbeats 400000 in
theorem coordinate (t : L) (hL : ∀ a : L, IsAlgebraic (Algebra.adjoin k {t}) a)
    (u : I → L →ₐ[k] Ω)
    (hi : AlgebraicIndependent k (fun i => u i t))
    (ha : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => u i t))) z)
    (i : I) (v : L ≃ₐ[k] L) (hv : ∀ z, IsAlgebraic k z → v z = z) :
    ∃ g : Ω ≃ₐ[k] Ω, (∀ z, g (u i z) = u i (v z)) ∧ ∀ j, j ≠ i → ∀ z, g (u j z) = u j z := by
  classical
  let x := fun j => u j t
  let s : Set I := {i}ᶜ
  let K := IntermediateField.adjoin k (x '' s)
  let D := (algebraicClosure K Ω).restrictScalars k
  have hK : Transcendental K (x i) :=
    IntermediateField.transcendental_adjoin_iff.mpr
      (hi.transcendental_adjoin (s := s) (i := i) (by simp [s]))
  have ht : Transcendental D (u i t) := hK.algebraicClosure
  have hrest (j : I) (hj : j ≠ i) (z : L) : u j z ∈ D := by
    apply mem_algebraicClosure_iff.mpr
    apply IntermediateField.isAlgebraic_adjoin_iff.mpr
    have hle : Algebra.adjoin k ({u j t} : Set Ω) ≤ Algebra.adjoin k (x '' s) :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ⟨j,hj,rfl⟩)
    exact (transfer (u j) (D := k) (hL z)).tower_top_of_subalgebra_le hle
  have hΩ (z : Ω) : IsAlgebraic (Algebra.adjoin D {u i t}) z := by
    let B := Algebra.adjoin D ({u i t} : Set Ω)
    have hle : Algebra.adjoin k (Set.range x) ≤ B.restrictScalars k := by
      apply Algebra.adjoin_le
      rintro _ ⟨j,rfl⟩
      by_cases h : j = i
      · subst j
        exact Algebra.subset_adjoin (R := D) (s := ({u i t} : Set Ω)) (Set.mem_singleton _)
      · exact B.algebraMap_mem (⟨u j t,hrest j h t⟩ : D)
    exact (ha z).tower_top_of_subalgebra_le hle
  have hc (z : L) (hz : IsAlgebraic k z) : u i z ∈ D :=
    mem_algebraicClosure_iff.mpr ((hz.algHom (u i)).tower_top (L := K))
  obtain ⟨g,hg,hfix⟩ := single D (u i) t hL ht hΩ v hv hc
  exact ⟨g,hg,fun j hj z => hfix _ (hrest j hj z)⟩

theorem extend [Fintype I] (t : L) (hb : IsTranscendenceBasis k (fun _ : Unit => t))
    (u : I → L →ₐ[k] Ω)
    (_hc : ∀ i h z, IsAlgebraic k z → u i z = u h z)
    (hi : AlgebraicIndependent k (fun i => u i t))
    (ha : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => u i t))) z)
    (v : I → L ≃ₐ[k] L) (hv : ∀ i z, IsAlgebraic k z → v i z = z) :
    ∃ g : Ω ≃ₐ[k] Ω, ∀ i z, g (u i z) = u i (v i z) := by
  classical
  have hL : ∀ a : L, IsAlgebraic (Algebra.adjoin k {t}) a := by
    have h := hb.isAlgebraic
    rw [Set.range_const] at h
    exact fun a => h.isAlgebraic a
  have aux (s : Finset I) : ∃ g : Ω ≃ₐ[k] Ω,
      (∀ i ∈ s, ∀ z, g (u i z) = u i (v i z)) ∧ ∀ j ∉ s, ∀ z, g (u j z) = u j z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨AlgEquiv.refl,by simp,fun _ _ _ => rfl⟩
    | @insert i s his ih =>
      obtain ⟨g,hg,hfix⟩ := ih
      obtain ⟨p,hp,hq⟩ := coordinate t hL u hi ha i (v i) (hv i)
      refine ⟨g.trans p,?_,?_⟩
      · intro j hj z
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [AlgEquiv.trans_apply,hfix _ his,hp]
        · rw [AlgEquiv.trans_apply,hg _ hj,hq _ (by rintro rfl; contradiction)]
      · intro j hj z
        rw [Finset.mem_insert, not_or] at hj
        rw [AlgEquiv.trans_apply,hfix _ hj.2,hq _ hj.1]
  obtain ⟨g,hg,-⟩ := aux Finset.univ
  exact ⟨g,fun i => hg i (Finset.mem_univ _)⟩

end GD
