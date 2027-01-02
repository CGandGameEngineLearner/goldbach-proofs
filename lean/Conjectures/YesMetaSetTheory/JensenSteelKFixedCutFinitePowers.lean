import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
  YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.LargeCardinal Definitional.Project

theorem Conjectures.YesMetaSetTheory.JensenSteelKFixedCutFinitePowers : (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω α K K' c d X R Y S j : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω α K X R)
    (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω α K' Y S)
    (sourceModel : YesMetaZFC.SetTheory.Internal.Smem_d
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R)
    (targetModel : YesMetaZFC.SetTheory.Internal.Smem_d
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S)
    (arrow : YesMetaZFC.SetTheory.Internal.Smap_d
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω c d X Y j)
    (fixed : ∀ x, M.mem x α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x j),
    YesMetaZFC.SetTheory.LargeCardinal.Ea_subset_d ω α X Y) := by
  intro M Z ω α K K' c d X R Y S j source target sourceModel targetModel arrow fixed
  let Kp := ZF.modelsKP Z
  let I := kp_pair_l Kp
  intro n B A hn space sub inSource
  have sourceSpace := source.space_mem_l Z hn space
  have targetSpace := target.space_mem_l Z hn space
  obtain_dep ⟨image, imageInTarget, imageEdge⟩ := arrow.1.1.2.2 A inSource
  have natural := arrow.natural_l Z source.omega source.transitive target.transitive
    sourceModel targetModel source.omega_mem
  have tupleFixed s (hs : M.mem s B) : Rd_entry_d s s j := by
    have fn := (space s).mp hs
    exact arrow.fixed_function_l Z source.omega source.transitive target.transitive
      sourceModel targetModel (natural n hn)
      (fun i hi => natural i (source.omega.transitive Kp n hn i hi))
      source.cardinal_mem (source.transitive B sourceSpace s hs) fn
      (fun _ _ edge => fixed _ (fn.bound_l edge).2)
  have agrees s (hs : M.mem s B) : M.mem s A ↔ M.mem s image :=
    Smap_d.member_l I Z source.omega sourceModel targetModel arrow
      (tupleFixed s hs) imageEdge
  let env : Env M 1 := ⟨fun _ => image, fun _ => image⟩
  let formula : UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1) }
  have reads s : formula.denote env s ↔ M.mem s image := by
    simp only [formula, schema_eval, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨trace, traceInTarget, traceSpec⟩ :=
    sc_separate_source_l I Z target.omega target.transitive targetModel target.theory
      formula (by simp only [schema_read, formula]; exact .mem _ _)
      env (fun _ => imageInTarget) targetSpace
  have same : trace = A := Z.1.eq_of_same_members trace A fun s => by
    rw [traceSpec s, reads s]
    exact ⟨fun ⟨hs, hit⟩ => (agrees s hs).mpr hit,
      fun h => ⟨sub s h, (agrees s (sub s h)).mp h⟩⟩
  exact same ▸ traceInTarget
