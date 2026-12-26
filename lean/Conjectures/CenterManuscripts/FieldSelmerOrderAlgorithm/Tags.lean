import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.TagSound
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.TagCRT
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.FamilyLaw
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodFinal

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable {v : Place K}

theorem tags : TagsSpec := by
  intro K _ _ E _ M H _ _ _ m D β c hm d g hD hc hk
  constructor
  · intro ht v
    by_cases hv : (D:𝓞 K) ∈ v.asIdeal
    · exact tag_sound hD ht hv
    exact Good.good_local hm d g hc hk v hv
  intro hf
  obtain ⟨J,_,_,_,h,P,hp⟩ := family hc hD hf
  letI := finiteS J hD
  letI := Fintype.ofFinite (S J D)
  obtain ⟨a,hs,ha⟩ := tag_crt (K:=K) (F:=J) hD
  let i := IntermediateField.inclusion h
  let l := (Finset.univ : Finset (S J D)).toList
  refine ⟨J,inferInstance,inferInstance,inferInstance,i,l.map (fun w => (a w,P w)),?_,?_⟩
  · rw [List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _)]
    simp only [l, Finset.toList_toFinset,Function.comp_def]
    exact hs
  intro p hp'
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp'
  refine ⟨(ha w).1,fun γ ρ e => ?_⟩
  by_cases f : push γ w = w
  · left
    obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=J) (L K) γ
    change res J σ = γ at hσ
    have eq : res H σ = ρ := by
      have t : res H σ β = ρ β := i.injective
        ((inc_move h σ β).symm.trans ((congrArg (fun δ : GalH K J => δ (i β)) hσ).trans e))
      apply AlgEquiv.ext;intro x
      obtain ⟨u,rfl⟩ := (show Function.Surjective (FieldSysCommon.val β) from
        FieldRect.val_onto β g.span) x
      change (res H σ).toAlgHom.toRingHom (FieldSysCommon.val β u) =
        ρ.toAlgHom.toRingHom (FieldSysCommon.val β u)
      rw [Code.val_map,Code.val_map]
      exact congrArg (fun y => FieldSysCommon.val y u) t
    have ht := law_eq (c:=c) (P:=P) h hp σ w
    rw [hσ,eq,f] at ht
    exact sub_eq_iff_eq_add.mpr (ht.trans (add_comm ..))
  exact Or.inr ((ha w).2 γ f)
end Places

end
end SelOrder
