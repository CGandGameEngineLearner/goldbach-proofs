import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseForbiddenRowTransport

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal Stacking

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 原厚种子的精确逆像保持 `τ`-闭性。聚点的共尾度由背景模型中的
实际限制图计算。 -/
theoremₛ js_thick_collapsing_exact_seed_tau_club_l
    {ω Ω τ c e X R B R' j Γ ΓB : M.Domain}
    (hω : M.IsOmega ω) (oΩ : M.IsOrdinal Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (club : Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ Γ)
    (height : Ra_height_d Ω X) (heightB : Ra_height_d Ω B)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ)
    (seedInHeight : M.MemberSubset ΓB Ω)
    (unbounded : Oc_unbounded_d Ω ΓB) :
    Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ ΓB := by
  refine ⟨seedInHeight, unbounded, ?_⟩
  intro δ δΩ cfδ acc
  have oδ := oΩ.mem δΩ
  have δB : M.mem δ B := ((heightB δ).mp δΩ).1
  obtain_dep ⟨d, dX, δd⟩ := map.1.1.2.2 δ δB
  have od := map.ordinal_l (ZFC.models_zf_l V) hω trB trX target model δd oδ
  have dΩ : M.mem d Ω := (height d).mpr ⟨dX, od⟩
  obtainₛ initialMap, restriction := ⟪j ↾ δ⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have fn := restriction.isSetFunctionFromTo map.1.1 (trB δ δB)
  have original {x y : M.Domain} (edge : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y initialMap) :
      Rd_entry_d x y j := ((restriction.2 x y).mp edge).2
  have increasing {x y a b : M.Domain} (xa : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x a initialMap)
      (yb : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y b initialMap) (xy : M.mem x y) : M.mem a b :=
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω target model map (original xa) (original yb)).mp xy
  have below {x y : M.Domain} (edge : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y initialMap) : M.mem y d :=
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω target model map (original edge) δd).mp
      (fn.input_mem_of_pairMember edge)
  obtainₛ values, range := ⟪ranₛ(initialMap)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via fn
  obtainₛ σ, union := ⟪⋃values⟫
  have oσ : M.IsOrdinal σ := Structure.IsOrdinal.of_union (ZF.modelsKP (ZFC.models_zf_l V)) union (fun y hy => by
    obtain_dep ⟨x, edge⟩ := (range y).mp hy
    exact od.mem (below edge))
  have σd : M.MemberSubset σ d := by
    intro a ha
    obtain_dep ⟨y, yValues, ay⟩ := (union a).mp ha
    obtain_dep ⟨x, edge⟩ := (range y).mp yValues
    exact od.transitive y (below edge) a ay
  have σΩ : M.mem σ Ω := ordinal_down_l (ZF.modelsKP (ZFC.models_zf_l V)) oσ oΩ σd dΩ
  have valueBelow {x y : M.Domain} (xy : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y initialMap) : M.mem y σ := by
    obtain_dep ⟨z, zδ, xz, _⟩ := acc.2 x (fn.input_mem_of_pairMember xy)
    obtain_dep ⟨w, _, zw⟩ := fn.2.2 z zδ
    exact (union y).mpr ⟨w, (range w).mpr ⟨z, zw⟩, increasing xy zw xz⟩
  have accΓ : Oc_acc_d Γ σ := by
    constructor
    · obtain_dep ⟨x, xδ, xΓB⟩ := acc.1
      obtain_dep ⟨y, _, xy⟩ := fn.2.2 x xδ
      exact ⟨y, valueBelow xy, (image y).mpr ⟨x, xΓB, original xy⟩⟩
    · intro a aσ
      obtain_dep ⟨y, yValues, ay⟩ := (union a).mp aσ
      obtain_dep ⟨x, xy⟩ := (range y).mp yValues
      obtain_dep ⟨z, zδ, xz, zΓB⟩ := acc.2 x (fn.input_mem_of_pairMember xy)
      obtain_dep ⟨w, _, zw⟩ := fn.2.2 z zδ
      have wσ := valueBelow zw
      exact ⟨w, wσ, (oσ.mem wσ).transitive y (increasing xy zw xz) a ay,
        (image w).mpr ⟨z, zΓB, original zw⟩⟩
  have limit := accΓ.limit_l oσ
  have ordValues : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initialMap δ :=
    ⟨⟨oδ, fn.1, fn.2.1⟩, fun _ _ _ edge => oσ.mem (valueBelow edge)⟩
  have cofinal : M.IsCofinalNondecreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initialMap δ σ :=
    ⟨limit, ⟨ordValues, fun _ _ _ _ xy _ _ xa yb => Or.inr (increasing xa yb xy)⟩,
      ⟨oσ, ordValues, values, range, union⟩, fun _ _ _ edge => valueBelow edge⟩
  obtain_dep ⟨ν, cfσ⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) limit
  have eq := cofinal.cofinality_eq_lengthCofinality (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) cfδ cfσ
  have σΓ := club.2.2 σ σΩ (eq.symm ▸ cfσ) accΓ
  obtain_dep ⟨i, iΓB, iσ⟩ := (image σ).mp σΓ
  have iΩ : M.mem i Ω := seedInHeight i iΓB
  rcases oΩ.compare_eq_l (ZFC.models_zf_l V).1 iΩ δΩ with iδ | iδ | δi
  · exact iδ ▸ iΓB
  · have row : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i σ initialMap := (restriction.2 i σ).mpr ⟨iδ, iσ⟩
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) σ (valueBelow row)).elim
  · have dσ := (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω target model map δd iσ).mp δi
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) d (σd d dσ)).elim


end YesMetaZFC.SetTheory.InnerModel.NoWoodin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
  YesMetaZFC.SetTheory.InnerModel.NoWoodin YesMetaZFC.SetTheory.Internal
  YesMetaZFC.SetTheory.LargeCardinal YesMetaZFC.SetTheory.Ideal Definitional.Project

theorem Conjectures.YesMetaSetTheory.JensenSteelExactSeedStrongThickPullback : (∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω Ω τ c e X R B R' j allowed critical Γ ΓB archiveB archive : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))) Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))) e B R') (model : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))) c X R)
    (map : YesMetaZFC.SetTheory.Internal.Smap_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))) ω e c B X j) (archiveEdge : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d archiveB archive j)
    (nx : Nonempty {x // M.mem x X})
    (pair : ∀ x y, M.mem x X → M.mem y X → ∃ p, M.mem p X ∧ YesMetaZFC.SetTheory.Pair_d M p x y)
    (nxB : Nonempty {x // M.mem x B})
    (pairB : ∀ x y, M.mem x B → M.mem y B → ∃ p, M.mem p B ∧ YesMetaZFC.SetTheory.Pair_d M p x y)
    (inside : M.MemberSubset Ω X) (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω X) (heightB : YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω B)
    (strong : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))) Ω τ allowed Γ)
    (image : YesMetaZFC.SetTheory.Ev_image_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))) j ΓB Γ)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b a j)
    (unbounded : YesMetaZFC.SetTheory.Ideal.Oc_unbounded_d Ω ΓB)
    (criticalRead : ∀ μ, M.mem μ critical ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_archive_critical_point_d archive μ)
    (readAllowed : ∀ a, M.mem a allowed ↔
      ∃ ha : M.mem a Ω, ∃ μ : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Domain,
        (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).IsCofinality (YesMetaZFC.SetTheory.Internal.rt_pair_l trX nx (YesMetaZFC.SetTheory.ZFC.models_zf_l V).1 pair) μ
          ⟨a, inside a ha⟩ ∧ ¬ M.mem μ.val critical),
    ∃ criticalB allowedB,
      (∀ ν, M.mem ν criticalB ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_archive_critical_point_d archiveB ν) ∧
      (∀ b, M.mem b allowedB ↔
        ∃ hb : M.mem b Ω, ∃ ν : (YesMetaZFC.SetTheory.InnerModel.rt_model_l B nxB).Domain,
          (YesMetaZFC.SetTheory.InnerModel.rt_model_l B nxB).IsCofinality (YesMetaZFC.SetTheory.Internal.rt_pair_l trB nxB (YesMetaZFC.SetTheory.ZFC.models_zf_l V).1 pairB) ν
            ⟨b, ((heightB b).mp hb).1⟩ ∧ ¬ M.mem ν.val criticalB) ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))) Ω τ allowedB ΓB) := by
  intro M V ω Ω τ c e X R B R' j allowed critical Γ ΓB archiveB archive
    hω regularΩ trB trX target model map archiveEdge nx pair nxB pairB
    inside height heightB strong image read unbounded criticalRead readAllowed
  let Z := ZFC.models_zf_l V
  obtain_dep ⟨criticalB, criticalReadB⟩ := js_stack_archive_critical_set_exists_l Z archiveB
  have forward ν μ (edge : Rd_entry_d ν μ j) (member : M.mem ν criticalB) :
      M.mem μ critical := by
    obtain_dep ⟨_, _, _, row, index, extender, _, _, _, _, _, rowMem, tag⟩ :=
      js_collapsing_archive_critical_row_image_l V hω trB trX target model map
        archiveEdge edge ((criticalReadB ν).mp member)
    exact (criticalRead μ).mpr ⟨row, index, extender, rowMem, tag⟩
  obtain_dep ⟨allowedB, readB, subset⟩ :=
    js_collapsing_allowed_forbidden_critical_pullback_l V hω regularΩ trB trX
      target model map nx pair nxB pairB inside heightB readAllowed forward strong.2 read
  have clubB := js_thick_collapsing_exact_seed_tau_club_l V hω regularΩ.isCardinal.1
    trB trX target model map strong.1 height heightB image
    (fun b hb => ((read b).mp hb).1) unbounded
  exact ⟨criticalB, allowedB, criticalReadB, readB, clubB, subset⟩
