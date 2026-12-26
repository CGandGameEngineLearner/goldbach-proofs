import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealPlace

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

variable {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
  [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
  {E : WeierstrassCurve K} [E.IsElliptic]

open InfinitePlace Completion Conjectures.CenterManuscripts

private theorem place_of_emb {F : Type} [Field F] [Algebra K F] (η : F →+* ℝ) :
    ∃ v : InfinitePlace K, v.IsReal ∧ Nonempty (F →ₐ[K] v.Completion) := by
  let φ := Complex.ofRealHom.comp (η.comp (algebraMap K F))
  have hr : ComplexEmbedding.IsReal φ := by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    simp [φ]
  let v := InfinitePlace.mk φ
  have hv : v.IsReal := isReal_mk_iff.mpr hr
  let e := ringEquivRealOfIsReal hv
  refine ⟨v,hv,⟨{ (e.symm.toRingHom.comp η) with commutes' := ?_ }⟩⟩
  intro x
  change e.symm (η (algebraMap K F x)) = algebraMap K v.Completion x
  rw [RingEquiv.symm_apply_eq]
  apply Complex.ofReal_injective
  unfold e
  rw [ringEquivRealOfIsReal_apply, extensionEmbeddingOfIsReal_apply]
  have ht : extensionEmbedding v (algebraMap K v.Completion x) = v.embedding x :=
    extensionEmbedding_coe v ((WithAbs.equiv v.1).symm x)
  rw [ht,show v.embedding = φ from embedding_mk_eq_of_isReal hr]
  rfl

private theorem ext_lift {F A B : Type} [Field F] [Field A] [Field B] [Algebra K F]
    [Algebra K A] [Algebra K B] [Algebra.IsAlgebraic K A] [IsAlgClosed B]
    (u : F →ₐ[K] A) (v : F →ₐ[K] B) :
    ∃ ι : A →ₐ[K] B, ∀ z, ι (u z) = v z := by
  letI := u.toAlgebra
  letI := v.toAlgebra
  haveI : IsScalarTower K F A := .of_algebraMap_eq fun z => (u.commutes z).symm
  haveI : IsScalarTower K F B := .of_algebraMap_eq fun z => (v.commutes z).symm
  haveI : Algebra.IsAlgebraic F A := Algebra.IsAlgebraic.tower_top (K:=K) F
  let i : A →ₐ[F] B := IsAlgClosed.lift
  exact ⟨i.restrictScalars K, i.commutes⟩

private theorem moves_i {v : InfinitePlace K} (hv : v.IsReal)
    {x : L v.Completion} (hx : x^2 = -1) : ∃ s : G v.Completion, s x ≠ x := by
  by_contra! h
  letI : CharZero v.Completion := (extensionEmbedding v).charZero
  have hx' : ∃ t : v.Completion, algebraMap v.Completion (L v.Completion) t = x := by
    apply IntermediateField.mem_bot.mp
    rw [← InfiniteGalois.fixedField_bot]
    exact fun τ => h τ
  obtain ⟨t,ht⟩ := hx'
  have ht' : t^2 = -1 := by
    apply (algebraMap v.Completion (L v.Completion)).injective
    rw [map_pow,ht,hx,map_neg,map_one]
  let e := ringEquivRealOfIsReal hv
  have ht'' : (e t)^2 = -1 := by rw [← map_pow,ht',map_neg,map_one]
  nlinarith [sq_nonneg (e t)]

private theorem eq_res {σ θ : GalH K H} (hs : σ * σ = 1)
    (hθ : ∀ x, σ x = x → θ x = x) {i : H} (hi : θ i ≠ i) : θ = σ := by
  have hs' (x : H) : σ (σ x) = x := DFunLike.congr_fun hs x
  have h (x : H) : θ x = x ∨ θ x = σ x := by
    have h₁ := hθ (x+σ x) (by rw [map_add, hs', add_comm])
    have h₂ := hθ (x*σ x) (by rw [map_mul, hs', mul_comm])
    rw [map_add] at h₁
    rw [map_mul] at h₂
    apply or_iff_not_imp_left.mpr
    intro hn
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (θ x - x)*(θ x - σ x) = 0 from by
      linear_combination θ x * h₁ - h₂)).resolve_left (sub_ne_zero.mpr hn)
  have hei := (h i).resolve_left hi
  apply AlgEquiv.ext
  intro x
  rcases h x with e|e
  · rcases h (x+i) with h'|h'
    · rw [map_add,e] at h'
      exact (hi (add_left_cancel h')).elim
    · rw [map_add,map_add,hei] at h'
      exact add_right_cancel h'
  · exact e

theorem has_lift (d : SplitData E (4*m) M H) {σ : GalH K H} (hs : σ*σ=1) (hn : ¬ Neg σ) :
    ∃ (v : InfinitePlace K) (ι : L K →ₐ[K] L v.Completion) (s : G v.Completion) (b : G K),
      s ≠ 1 ∧ (∀ x, s (ι x) = ι (b x)) ∧ res H b = σ := by
  obtain ⟨η⟩ := real_neg hn
  obtain ⟨v,hv,⟨ξ⟩⟩ := place_of_emb (K:=K) η
  obtain ⟨ι,hι⟩ := ext_lift (H.val.comp (Fix σ).val)
    ((IsScalarTower.toAlgHom K v.Completion (L v.Completion)).comp ξ)
  obtain ⟨i,hi⟩ := root_i d
  have hi' : ι (H.val i) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, hi,map_neg,map_one,map_neg,map_one]
  obtain ⟨s,hs'⟩ := moves_i hv hi'
  obtain ⟨b,hb⟩ := IntegralOrbit.pull_aut ι (s.restrictScalars K)
  change ∀ x, s (ι x) = ι (b x) at hb
  refine ⟨v,ι,s,b,fun h => hs' (DFunLike.congr_fun h _),hb,
    eq_res hs ?_ (i:=i) ?_⟩
  · intro x hx
    let z : Fix σ := ⟨x,fix_mem.mpr hx⟩
    have hz : ι x.val = algebraMap v.Completion (L v.Completion) (ξ z) := hι z
    apply Subtype.ext
    apply ι.injective
    change ι (res H b x).val = ι x.val
    rw [AlgEquiv.restrictNormalHom_apply H b,← hb,hz]
    exact s.commutes _
  · intro h
    apply hs'
    rw [hb]
    change ι (b i.val) = ι i.val
    rw [← AlgEquiv.restrictNormalHom_apply H b]
    exact congrArg (fun z : H => ι z.val) h

end RealSel
end
