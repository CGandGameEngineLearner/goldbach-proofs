import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxFirstOverflowMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromSequenceStability.PhalanxOverflowStability

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromSequenceStability :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Zf := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Zf)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let triple := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let total := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  let largest := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_largest_cardinal_d Zf
  let cf := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d (M := M)
  let next := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Zf
  let normalMeasure := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d (M := M)
  let ownerMeasure := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_owner_measure_d Zf
  let sequenceMove := fun (Q E Seq : M.Domain) =>
    ∀ {i c X R p κ ℓ F : M.Domain}, entry i c Q → pair c X R →
      entry i p E → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ℓ F →
      ∃ A ν row, entry i A Seq ∧ M.mem row A ∧ triple row ν κ F
  let sequenceStable := fun (ω Ω Q Seq i : M.Domain) =>
    ∀ {c X R A γ κ : M.Domain}, entry i c Q → pair c X R → entry i A Seq →
      height Ω X → largest X γ → cf X κ γ →
      ¬ (∃ ν row ℓ F, M.mem row A ∧ triple row ν κ F ∧ total ω κ ℓ X F)
  let absorbMeasure := fun (ω Ω s Q L Seq : M.Domain) =>
    ∀ {k c X R γ κ δ cut U : M.Domain}, M.mem k s → entry k c Q → pair c X R →
      height Ω X → largest X γ → cf X κ γ → next X κ δ → entry k cut L →
      (δ = cut ∨ M.mem δ cut) → normalMeasure X κ U →
      ∃ A ν row ℓ F H, entry k A Seq ∧ M.mem row A ∧ triple row ν κ F ∧
        total ω κ ℓ X F ∧ ownerMeasure ω X κ ℓ F H U
  ∀ {ω Ω a α T Q G E Applied Degrees N L D H Seq : M.Domain}
    (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Zf a α T Q G E Applied Degrees N L D)
    (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Zf ω a T Q G D)
    (ωΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω) (shortTree : M.mem α Ω)
    (sources : ∀ h v, entry h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Zf ω v)
    (literal : ∀ i c, entry i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
    (rootsHeight : ∀ i c X R, (M.mem i a ∨ i = a) → entry i c Q →
      YesMetaZFC.SetTheory.KPair_d M c X R → ¬ M.mem Ω X)
    (rootsMeasure : ∀ {i j b d X R Y S γ κ δ cut U}, M.mem i j → (j = a ∨ M.mem j a) →
      entry i b Q → entry j d Q → YesMetaZFC.SetTheory.KPair_d M b X R → YesMetaZFC.SetTheory.KPair_d M d Y S →
      height Ω X → largest X γ → cf X κ γ →
      next X κ δ → entry i cut L →
      (δ = cut ∨ M.mem δ cut) → ¬ normalMeasure Y κ U)
    (comparison : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_comparison_geometry_d Zf ω a Q E L H)
    (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d T E N)
    (successorGeometry : ∀ {i s k c b d p Y S}, M.mem s α → M.mem a s → M.SuccessorOf s i →
      YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s → entry i c Q → entry k b Q → entry s d Q →
      entry i p E → YesMetaZFC.SetTheory.Internal.Smem_d I d Y S →
      ∃ b₀ κ ℓ F degree P V X U O R B ix transitions rel q C W e A stage,
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_successor_geometry_d Zf ω Ω T Q G E Applied Degrees N L D i s k c b b₀ d p κ ℓ F
          degree P V X U O R Y B ix transitions rel q C W e A stage)
    (dropSteps : ∀ r, M.mem r D → ∃ i, M.SuccessorOf r i)
    (finiteDrops : ∀ s, M.mem s α → M.mem a s → M.IsLimitOrdinal s →
      ∃ Δ, YesMetaZFC.SetTheory.Finite_d I ω Δ ∧
        ∀ h, M.mem h Δ ↔ M.mem h s ∧ entry h s T ∧ M.mem h D)
    (coverage : ∀ s, M.mem s α → M.mem a s → M.IsLimitOrdinal s → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T Q G s)
    (sequenceMoves : sequenceMove Q E Seq)
    (stabilityOnBoundedPrefix : ∀ {s}, M.mem s α → M.mem a s →
      (∀ h c X R, M.mem h s → entry h c Q → YesMetaZFC.SetTheory.KPair_d M c X R → ¬ M.mem Ω X) →
      ∀ h, M.mem h s → sequenceStable ω Ω Q Seq h)
    (absorption : ∀ {s}, M.mem s α → M.mem a s →
      absorbMeasure ω Ω s Q L Seq),
    ∀ i c X R, entry i c Q → YesMetaZFC.SetTheory.KPair_d M c X R → ¬ M.mem Ω X := by
  intro M ZC
  dsimp only
  intro ω Ω a α T Q G E Applied Degrees N L D H Seq
  intro tree maps ωΩ regular shortTree sources literal rootsHeight rootsMeasure comparison first successorGeometry
  intro dropSteps finiteDrops coverage sequenceMoves stabilityOnBoundedPrefix absorption
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_height_bound_from_sequence_stability_l
    ZC tree maps ωΩ regular shortTree sources literal rootsHeight rootsMeasure comparison first successorGeometry
    dropSteps finiteDrops coverage sequenceMoves stabilityOnBoundedPrefix absorption
