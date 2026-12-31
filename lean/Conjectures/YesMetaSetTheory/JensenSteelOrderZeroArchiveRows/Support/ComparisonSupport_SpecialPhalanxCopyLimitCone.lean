import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranch
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # 新极限的全部实际入腿

Jensen–Steel 5.16、MSS 3.17。原稀疏图中通往新极限的入腿，恰好
从没有后续根或下降的指标出发。覆盖由同一极限行的代表给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 按实际入腿收集上方极限锥。全域包含可用的首个指标，
    包括分支的末次下降或其最后经过的根。 -/
theoremₛ js_phalanx_full_limit_cone_l
    {ω a α T Q G E A K N L D s b d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ r, M.mem r D → ∃ i, M.SuccessorOf r i)
    (branch : ∀ i, M.mem i b ↔ M.mem i s ∧ Rd_entry_d i s T)
    (coverage : It_limit_d T Q G s)
    (row : Rd_entry_d s d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) :
    ∃ B P, (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i s ∧ It_map_d G i s f := by
  have noDrop : ¬ M.mem s D := by
    intro h
    obtain_dep ⟨i, step⟩ := dropSteps s h
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  obtainₛ B, readB := ⟪i ∈ s | ∃ f, It_map_d(G, i, s, f)⟫
  have clean i : M.mem i B ↔ Js_phalanx_limit_index_d a b T D i := by
    constructor
    · intro hi
      obtain_dep ⟨his, f, hf⟩ := (readB i).mp hi
      have isEdge := tree.map_order i s f hf
      refine ⟨(branch i).mpr ⟨his, isEdge⟩, ?_⟩
      intro r hr ir different blocked
      have rs := ((branch r).mp hr).2
      rcases blocked with ra | eq | drop
      · exact different (tree.map_root i s f r hf (Or.inl ra) ir rs).symm
      · exact different (tree.map_root i s f r hf (Or.inr eq) ir rs).symm
      · exact different (tree.map_drop i s f r hf drop ir rs)
    · intro hi
      obtain ⟨his, isEdge⟩ := (branch i).mp hi.1
      refine (readB i).mpr ⟨his, maps.available i s isEdge ?_⟩
      intro r ir rs different blocked
      rcases tree.order.forward r s rs with eq | strict
      · subst r
        rcases blocked with sa | eq | drop
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (limit.1.transitive a ha s sa)
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (eq.symm ▸ ha)
        · exact noDrop drop
      · exact hi.2 r ((branch r).mpr ⟨strict, rs⟩) ir different blocked
  obtainₛ _R, _range, P, pf, readP := ⟪i ∈ B ↦ f | It_map_d(G, i, s, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case unique =>
    intro i _ f g hf hg
    obtain_dep ⟨p, pair, pf⟩ := hf
    obtain_dep ⟨q, tag, qg⟩ := hg
    exact tree.maps.2 p f g pf (kpair_unique_l M Z.1 tag pair ▸ qg)
  have incoming i f : Rd_entry_d i f P ↔ M.mem i s ∧ It_map_d G i s f :=
    (readP i f).trans ⟨fun ⟨hi, leg⟩ => ⟨((readB i).mp hi).1, leg⟩,
      fun ⟨hi, leg⟩ => ⟨(readB i).mpr ⟨hi, f, leg⟩, leg⟩⟩
  refine ⟨B, P, clean, ⟨⟨target.1, pf.1, pf.2.1, ?_, ?_⟩, ?_⟩, incoming⟩
  · intro i f c X R hf ic source
    exact maps.typed i s f c X R d Y S ((incoming i f).mp hf).2 ic row source target.1
  · intro i j f u v ij iu jv x y z xy yz
    exact maps.commute i j s f v u ij ((incoming j v).mp jv).2 ((incoming i u).mp iu).2 x y z xy yz
  · intro y hy
    obtain_dep ⟨i, hi, _, f, hf, x, xy⟩ := coverage d Y S row target.1.1 y hy
    exact ⟨i, f, x, (incoming i f).mpr ⟨hi, hf⟩, xy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
