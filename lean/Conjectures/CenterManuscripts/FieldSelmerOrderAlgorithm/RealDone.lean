import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealSigns
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealLocal
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealTors
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealGroup
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealLift

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

variable {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
  [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
  {E : WeierstrassCurve K} [E.IsElliptic]

open Conjectures.CenterManuscripts InfinitePlace Completion

variable {v : InfinitePlace K}

private theorem loc_move (E : WeierstrassCurve K) (ι : L K →ₐ[K] L v.Completion)
    (s : G v.Completion) (b : G K) (hb : ∀ x, s (ι x) = ι (b x))
    (P : Pts E H) :
    locAct E s (embed E (ι.comp H.val) P) =
      embed E (ι.comp H.val) (Action E (res H b) P) := by
  have h := move_act E ι s b hb (embed E H.val P)
  rw [act_embed] at h
  change locAct E s (Affine.Point.map (W':=E.toAffine) ι
    (Affine.Point.map (W':=E.toAffine) H.val P)) =
    Affine.Point.map (W':=E.toAffine) ι (Affine.Point.map (W':=E.toAffine) H.val _) at h
  rw [Affine.Point.map_map,Affine.Point.map_map] at h
  exact h

private theorem loc_rise (E : WeierstrassCurve K) (c : Cand E H (4*m))
    (ι : L K →ₐ[K] L v.Completion) (b : G K) :
    embed E ι (rise E c b) = embed E (ι.comp H.val) (c (res H b)).val :=
  Affine.Point.map_map (W':=E.toAffine) H.val ι _

theorem of_test {c : Cand E H (4*m)} (hc : coc E c) (ht : Test E c)
    (v : InfinitePlace K) : localSolution E (rise E c) v.Completion := by
  intro ι
  have h1 : rise E c 1 = 0 := by
    have h := rise_coc E hc 1 1
    rw [one_mul] at h
    have hh : act E 1 (rise E c 1) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    exact Affine.Point.map_injective (W':=E.toAffine) (1:G K).toAlgHom
      (hh.trans (map_zero _).symm)
  have one (σ : G K) (h : ∀ x, ι x = ι (σ x)) : σ=1 :=
    AlgEquiv.ext fun x => ι.injective (h x).symm
  by_cases hex : ∃ s : G v.Completion, s ≠ 1
  · obtain ⟨s,hs⟩ := hex
    obtain ⟨b,hb⟩ := IntegralOrbit.pull_aut ι (s.restrictScalars K)
    change ∀ x, s (ι x) = ι (b x) at hb
    obtain ⟨t,ht⟩ := ((ht (res H b)).resolve_left (not_not.mpr (pull_sq hs ι b hb))).resolve_left
      (res_neg hs ι b hb)
    let P := embed E (ι.comp H.val) t.val
    refine ⟨P,fun τ σ h => ?_⟩
    by_cases hτ : τ = 1
    · subst τ
      simp only [one σ h,h1,map_zero]
      exact (sub_eq_zero.mpr (by cases P <;> rfl)).symm
    have he := inf_small v τ s hτ hs
    subst τ
    have he' : σ=b := AlgEquiv.ext fun x => ι.injective ((h x).symm.trans (hb x))
    subst σ
    change embed E ι (rise E c b) = locAct E s P - P
    unfold P
    rw [loc_rise,loc_move E ι s b hb,← map_sub,ht]
  · refine ⟨0,fun τ σ h => ?_⟩
    have ht : τ=1 := by_contra fun ht => hex ⟨τ,ht⟩
    subst τ
    simp only [one σ h,h1,map_zero,sub_zero]

theorem to_test (d : SplitData E (4*m) M H) {c : Cand E H (4*m)}
    (kill : ∀ σ, m • (c σ).val = 0)
    (h : ∀ v : InfinitePlace K, localSolution E (rise E c) v.Completion) :
    Test E c := by
  intro σ
  by_cases hs : σ*σ=1
  case neg => exact Or.inl hs
  right
  by_cases hn : Neg σ
  · exact Or.inl hn
  right
  obtain ⟨v,ι,s,b,hne,hb,rfl⟩ := has_lift d hs hn
  obtain ⟨P,hP⟩ := h v ι
  have hp : locAct E s P - P = embed E (ι.comp H.val) (c (res H b)).val :=
    (hP s b hb).symm.trans (loc_rise E c ι b)
  have hm : m ≠ 0 := by have := d.hm; omega
  obtain ⟨T,hT,he⟩ := bound_tors (locAct E s) (loc_inv E hne) (loc_half E hne) hm
    (by rw [←map_nsmul,kill,map_zero]) hp
  letI : CharZero v.Completion := (extensionEmbedding v).charZero
  obtain ⟨t,rfl⟩ := tors_desc d (ι.comp H.val) hT
  refine ⟨t,Affine.Point.map_injective (W':=E.toAffine) (ι.comp H.val) ?_⟩
  change embed E (ι.comp H.val) (Action E (res H b) t.val - t.val) =
    embed E (ι.comp H.val) (c (res H b)).val
  rw [map_sub, ← loc_move E ι s b hb]
  exact he

theorem done : RealSpec := by
  intro K _ _ H M _ _ _ m E _ d
  exact ⟨test_signs d, fun _ hc kill => ⟨of_test hc,to_test d kill⟩⟩

end RealSel
end
