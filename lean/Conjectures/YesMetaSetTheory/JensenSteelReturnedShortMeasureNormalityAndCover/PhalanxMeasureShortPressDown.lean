import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureShortComponent
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCritical
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceComposition

/-! # 回返测度下有限坐标测试的压低

把原代表与同一分量的坐标图复合。低于临界点的种子先取严格尾，
临界点种子直接使用原回归测试。压低后的常值集仍与实际测试域相交。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从同一 `U` 中取出实际常值集，每个坐标都还给出原测试的代表。 -/
theoremₛ js_measure_short_press_down_l {ω κ K X R L U n a D f i α A J : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (oκ : M.IsOrdinal κ)
    (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hn : M.mem n ω) (haX : M.mem a X) (fa : Fn0_d n L a)
    (space : Ep_space_d κ n D) (hfX : M.mem f X) (ff : Fn0_d D κ f)
    (edge : Rd_entry_d i α a)
    (regressive : ∀ s, M.mem s A → ∀ y z, Rd_entry_d s y f → Rd_entry_d i z s → M.mem y z)
    (hJ : M.mem J U) (preimage : Js_measure_preimage_d κ L n a A J)
    (ultra : Sf_ultra_d X κ U) (press : Dj_press_down_d X κ U)
    (tails : ∀ β, M.mem β κ → ∃ W, M.mem W U ∧ ∀ x, M.mem x W → M.mem β x) :
    ∃ β W, M.mem β κ ∧ M.mem β α ∧ M.mem W U ∧
      ∀ x, M.mem x W → ∃ s, M.mem s A ∧ Fn0_d n κ s ∧
        Js_measure_patch_d κ L n a x s ∧ Rd_entry_d s β f := by
  obtain_dep ⟨c, model⟩ := source.code
  have hD := source.space_mem_l Z hn space
  obtain_dep ⟨p, hp, fp, graph⟩ := js_measure_short_coordinates_l Z source source.cardinal_mem
    hL succ hn haX fa hD space
  have ffX := ff.mono_target_l (source.transitive κ source.cardinal_mem)
  obtain_dep ⟨g, hg, comp⟩ := sc_compose_l Z source.omega source.transitive model source.theory
    source.cardinal_mem hD hp hfX fp ffX
  have value {x y : M.Domain} (hx : M.mem x J) (xy : Rd_entry_d x y g) :
      ∃ s, M.mem s A ∧ Fn0_d n κ s ∧ Js_measure_patch_d κ L n a x s ∧ Rd_entry_d s y f := by
    have hxκ := preimage.1 x hx
    obtain_dep ⟨s, hs, fs, patch⟩ := (preimage.2 x hxκ).mp hx
    have xp := (graph x s).mpr ⟨hxκ, fs, patch⟩
    exact ⟨s, hs, fs, patch, (comp.value_l fp ffX xp).mp xy⟩
  have reg {x y : M.Domain} (hx : M.mem x J) (xy : Rd_entry_d x y g) :
      (α = κ → M.mem y x) ∧ (M.mem α κ → M.mem y α) := by
    obtain_dep ⟨s, hs, _, patch, sy⟩ := value hx xy
    obtain ⟨hi, αL⟩ := fa.bound_l edge
    rcases patch i hi α αL edge with same | low
    · exact ⟨fun _ => regressive s hs y x sy same.2,
        fun h => (KP.mem_irrefl_d (ZF.modelsKP Z) κ (same.1 ▸ h)).elim⟩
    · exact ⟨fun h => (KP.mem_irrefl_d (ZF.modelsKP Z) κ (h ▸ low.1)).elim,
        fun _ => regressive s hs y α sy low.2⟩
  obtain_dep ⟨Q, hQ, qJ, regQ⟩ : ∃ Q, M.mem Q U ∧ M.MemberSubset Q J ∧
      ∀ x y, M.mem x Q → Rd_entry_d x y g → M.mem y x := by
    rcases (succ α).mp (fa.bound_l edge).2 with low | same
    · obtain_dep ⟨T, hT, above⟩ := tails α low
      obtain_dep ⟨Q, hQ, qJ, qT⟩ := ultra.base.meet J T hJ hT
      refine ⟨Q, hQ, qJ, fun x y hx xy => ?_⟩
      have inJ := qJ x hx
      exact (oκ.mem (preimage.1 x inJ)).transitive α (above x (qT x hx)) y ((reg inJ xy).2 low)
    · have eq := Z.1.eq_of_same_members α κ same
      exact ⟨J, hJ, fun _ h => h, fun _ _ hx xy => (reg hx xy).1 eq⟩
  obtain_dep ⟨β, V, hβ, hV, sameValue⟩ := press Q g hQ hg.1 comp.1 regQ
  obtain_dep ⟨W, hW, wQ, wV⟩ := ultra.base.meet Q V hQ hV
  obtain_dep ⟨x, hx⟩ := ultra.proper W hW
  have below : M.mem β α := by
    rcases (succ α).mp (fa.bound_l edge).2 with low | same
    · exact (reg (qJ x (wQ x hx)) (sameValue x (wV x hx))).2 low
    · exact (Z.1.eq_of_same_members α κ same).symm ▸ hβ
  exact ⟨β, W, hβ, below, hW, fun x hx => value (qJ x (wQ x hx)) (sameValue x (wV x hx))⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
