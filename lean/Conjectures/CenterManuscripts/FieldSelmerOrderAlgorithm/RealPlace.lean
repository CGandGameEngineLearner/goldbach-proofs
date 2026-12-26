import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealFixed

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

variable {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
  [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
  {E : WeierstrassCurve K} [E.IsElliptic]

open InfinitePlace Completion

theorem fixed_scalar {v : InfinitePlace K} {s : G v.Completion} (hs : s ≠ 1)
    {x : L v.Completion} (hx : s x = x) :
    ∃ t : v.Completion, algebraMap v.Completion (L v.Completion) t = x := by
  letI : CharZero v.Completion := (extensionEmbedding v).charZero
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_bot]
  intro τ
  change τ.val x = x
  by_cases ht : τ = 1
  · rw [show τ.val = 1 from congrArg Subtype.val ht];rfl
  · rw [inf_small v τ.val s (by exact fun e => ht (Subtype.ext e)) hs]
    exact hx

theorem real_only {v : InfinitePlace K} {s : G v.Completion} (hs : s ≠ 1) :
    v.IsReal := by
  rcases v.isReal_or_isComplex with hv|hv
  · exact hv
  exfalso
  apply hs
  let e := ringEquivComplexOfIsComplex hv
  letI := e.toRingHom.toAlgebra
  let i : L v.Completion →ₐ[v.Completion] ℂ := IsAlgClosed.lift
  apply AlgEquiv.ext
  intro x
  obtain ⟨u,hu⟩ := e.surjective (i x)
  have h : algebraMap v.Completion (L v.Completion) u = x :=
    i.injective ((i.commutes u).trans hu)
  rw [← h]
  exact s.commutes u

theorem res_neg {v : InfinitePlace K} {s : G v.Completion} (hs : s ≠ 1)
    (ι : L K →ₐ[K] L v.Completion) (b : G K) (hb : ∀ x, s (ι x) = ι (b x)) :
    ¬ Neg (res H b) := by
  let σ := res H b
  let f := (ι.toRingHom.comp H.val.toRingHom).comp (Fix σ).val.toRingHom
  let i := algebraMap v.Completion (L v.Completion)
  have hf (x : Fix σ) : ∃ t, i t = f x := by
    apply fixed_scalar hs
    change s (ι (x.val.val)) = ι x.val.val
    rw [hb, ← AlgEquiv.restrictNormalHom_apply H b]
    exact congrArg (fun t : H => ι t.val) (fix_mem.mp x.property)
  choose g hg using hf
  let j : Fix σ →+* v.Completion :=
    { toFun := g
      map_zero' := i.injective (by rw [hg,map_zero,map_zero])
      map_one' := i.injective (by rw [hg,map_one,map_one])
      map_mul' := fun a b => i.injective (by rw [hg,map_mul,map_mul,hg,hg])
      map_add' := fun a b => i.injective (by rw [hg,map_add,map_add,hg,hg]) }
  exact neg_real ((ringEquivRealOfIsReal (real_only hs)).toRingHom.comp j)

theorem res_sq {v : InfinitePlace K} {s : G v.Completion} (hs : s ≠ 1) : s*s = 1 := by
  by_contra ne
  exact hs (mul_left_cancel ((inf_small v _ s ne hs).trans (mul_one s).symm))

theorem pull_sq {v : InfinitePlace K} {s : G v.Completion} (hs : s ≠ 1)
    (ι : L K →ₐ[K] L v.Completion) (b : G K) (hb : ∀ x, s (ι x) = ι (b x)) :
    res H b * res H b = 1 := by
  have he : b*b=1 := by
    apply AlgEquiv.ext
    intro x
    apply ι.injective
    change ι (b (b x)) = ι x
    rw [← hb,← hb]
    exact DFunLike.congr_fun (res_sq hs) (ι x)
  rw [←map_mul,he,map_one]

end RealSel
end
