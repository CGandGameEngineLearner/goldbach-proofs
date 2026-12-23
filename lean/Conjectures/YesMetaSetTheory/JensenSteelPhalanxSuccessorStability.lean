import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorNondrop.PhalanxSuccessorNondrop
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeBound
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxMeasureRoutes.PhalanxPrefixMeasureRoutes
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability.PhalanxSuccessorFullHeight
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability.PhalanxSuccessorStability

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let layer := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let largest := fun (X γ : M.Domain) =>
    M.IsOrdinal γ ∧ M.mem γ X ∧
      (∀ a f, M.mem a γ → M.mem f X → ¬ M.IsSetBijectionFromTo I f a γ) ∧
      ∀ a, M.mem a X → M.IsOrdinal a → ∃ f, M.mem f X ∧
        YesMetaZFC.SetTheory.Internal.Sc_index_d γ a f
  ∀ {ω Ω T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree
      P V X U O R Y S B ix maps rel q C W e : M.Domain}
    (hw : M.IsOmega ω)
    (step : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d
      T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree)
    (owner : membership c O R) (ownerTrans : M.TransitiveSet O)
    (predecessor : membership b P V) (applied : membership b₀ X U)
    (target : membership d Y S)
    (locality : YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω O R κ ℓ F)
    (earlier : ∀ h v X R, M.mem h s → entry h v Q → membership v X R → ¬ M.mem Ω X)
    (proper : b₀ ≠ b → ∃ A a β, M.IsOrdinal a ∧ M.mem β a ∧ layer A a P ∧ layer A β X)
    (reps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_degree_representatives_d Kp ω κ ℓ F X degree B)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d B ix maps rel q C W)
    (collapse : YesMetaZFC.SetTheory.Wc_graph_d C W e)
    (bij : M.IsSetBijectionFromTo I e C Y),
    (M.IsUncountableCardinal I ω Ω → (∃ A a, M.IsOrdinal a ∧ layer A a P) →
      M.mem Ω Y → b₀ = b ∧ ¬ M.mem s D ∧ X = P ∧ U = V ∧ height Ω P) ∧
    (∀ {a α G N L A stage : M.Domain}
      (ωΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω)
      (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
      (hs : M.mem s α) (afterRoot : M.mem a s)
      (sources : ∀ h v, entry h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω v)
      (targetTrans : M.TransitiveSet Y)
      (stageOrd : M.IsOrdinal stage) (predecessorLayer : layer A stage P)
      (acceptable : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp A stage)
      (actualArrow : b₀ = b → ¬ M.mem s D →
        ∃ j, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s j ∧
          YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω c b₀ d j p)
      (powers : ∀ n D, M.mem n ω → M.mem D O → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D →
        ∃ H, M.mem H O ∧ YesMetaZFC.SetTheory.FilterZF.Source_d O D H)
      (classify : ∀ J, YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ J P V →
        (∀ u, M.mem u P → M.IsOrdinal u → ∃ β X θ μ, M.IsLimitOrdinal β ∧ M.mem β stage ∧
          layer A β X ∧ height μ X ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cardinal_cut_d Kp P θ μ ∧
          M.mem μ Ω ∧ M.mem J X ∧ M.mem u X) ∨
        (∃ γ η, largest P γ ∧ M.mem γ Ω ∧
          YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d P η γ ∧
          ∀ u, M.mem u γ → ∃ β X θ μ, M.IsLimitOrdinal β ∧ M.mem β stage ∧
            layer A β X ∧ height μ X ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cardinal_cut_d Kp P θ μ ∧
            M.mem μ Ω ∧ M.mem J X ∧ M.mem u X))
      (onSequence : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
      (selected : onSequence i κ ℓ F)
      (ownerStable : ∀ γ μ len ext, largest O γ →
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d O μ γ →
        onSequence i μ len ext → ¬ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ len O ext)
      (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d T E N)
      (exchange : ∀ h v l, M.mem h i → entry h v N → entry h l L →
        M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l O ∧
          ∀ a f, M.mem a l → M.mem f O → ¬ M.IsSetBijectionFromTo I f a l)
      (prefixStable : ∀ T' Q' G' E' Applied' Degrees' N' L' D',
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a s T' Q' G' E' Applied' Degrees' N' L' D' →
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_restriction_d s T Q G E Applied Degrees N L D
          T' Q' G' E' Applied' Degrees' N' L' D' →
        ∀ γ cut δ U, M.mem k i → entry k b Q' → entry i c Q' → entry k cut L' →
          height Ω P → largest P γ → YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d P κ γ →
          YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z P κ δ →
          (δ = cut ∨ M.mem δ cut) → ¬ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d O κ U),
      ¬ M.mem Ω Y) := by
  intro M Z
  dsimp only
  intro ω Ω T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree
    P V X U O R Y S B ix maps rel q C W e hw step owner ownerTrans
    predecessor applied target locality earlier proper reps limit collapse bij
  constructor
  · intro background predecessorLayer overflow
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_successor_overflow_full_height_l
      Z hw background step owner ownerTrans predecessor applied target locality earlier proper
      predecessorLayer reps limit collapse bij overflow
  · intro a α G N L A stage ωΩ regular tree hs afterRoot sources targetTrans stageOrd
      predecessorLayer acceptable actualArrow powers classify onSequence selected ownerStable first exchange prefixStable
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_original_successor_stable_height_l
      Z hw ωΩ regular tree hs afterRoot step sources owner ownerTrans predecessor applied target targetTrans
      locality earlier proper stageOrd predecessorLayer acceptable reps limit collapse bij actualArrow powers
      classify onSequence selected ownerStable first exchange prefixStable
