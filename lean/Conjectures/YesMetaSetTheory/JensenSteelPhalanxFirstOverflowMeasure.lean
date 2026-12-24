import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTailCone
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability.PhalanxSuccessorStability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.Model.SetTheory.Source.CollectionBasis
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxFirstOverflowMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxStabilityGeometry
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxSuccessorObstruction

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let member := YesMetaZFC.SetTheory.Internal.Smem_d I
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let acceptable := YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp
  let source := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let measureOn := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d (M := M)
  let largest := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_largest_cardinal_d Z
  let cofinality := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d (M := M)
  let internalSuccessor := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z
  let comparison := fun (ω κ θ ρ X R Y S : M.Domain) =>
    ∃ K J A α P μ τ C,
      source ω κ K X R ∧ source ω κ J Y S ∧
      M.IsOrdinal α ∧ level A α X ∧ acceptable A α ∧
      M.IsOrdinal μ ∧ level P μ Y ∧ acceptable P μ ∧
      M.MemberSubset τ α ∧ M.mem τ μ ∧ level A τ C ∧ level P τ C ∧
      (∀ x, M.mem x C → (M.mem x P ↔ M.mem x A)) ∧
      M.IsOrdinal ρ ∧ height ρ C ∧ M.mem ρ Y ∧ M.IsLimitOrdinal θ ∧ (θ = ρ ∨ M.mem θ ρ) ∧
      (θ = ρ → height ρ X ∨
        ∃ ζ f, M.mem ζ ρ ∧ M.mem f X ∧ M.IsSetBijectionFromTo I f ζ ρ) ∧
      ∀ ζ f, M.mem ζ ρ → M.mem f Y → ¬ M.IsSetBijectionFromTo I f ζ ρ
  ∀ {ω Ω a α T Q G E Applied Degrees N L D H : M.Domain}
    (tree : tables a α T Q G E Applied Degrees N L D)
    (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T Q G D)
    (ωΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω) (shortTree : M.mem α Ω)
    (sources : ∀ h v, entry h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω v)
    (literal : ∀ i c, entry i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
    (rootsHeight : ∀ i c X R, (M.mem i a ∨ i = a) → entry i c Q →
      pair c X R → ¬ M.mem Ω X)
    (rootsMeasure : ∀ {i j b d X R Y S γ κ δ cut U}, M.mem i j →
      (j = a ∨ M.mem j a) → entry i b Q → entry j d Q → pair b X R → pair d Y S →
      height Ω X → largest X γ → cofinality X κ γ → internalSuccessor X κ δ →
      entry i cut L → (δ = cut ∨ M.mem δ cut) → ¬ measureOn Y κ U)
    (cutOrdinal : ∀ i cut, entry i cut L → M.IsOrdinal cut)
    (localSection : ∀ {i j b d X R Y S κ δ cut p}, M.mem i j →
      entry i b Q → entry j d Q → pair b X R → pair d Y S →
      internalSuccessor X κ δ → (δ = cut ∨ M.mem δ cut) →
      (i = a ∨ M.mem a i) → entry i p E → entry i cut L →
      ∃ κ₀ ℓ F ρ, payload p κ₀ ℓ F ∧ entry i ρ H ∧ comparison ω κ δ ρ X R Y S)
    (firstSection : ∀ {i j b d X R Y S κ δ cut c W V p}, M.mem i j →
      entry i b Q → entry j d Q → pair b X R → pair d Y S →
      internalSuccessor X κ δ → (δ = cut ∨ M.mem δ cut) →
      M.mem i a → entry a c Q → pair c W V → entry a p E → entry i cut L →
      M.mem cut W ∧
      (∀ ζ f, M.mem ζ cut → M.mem f W → ¬ M.IsSetBijectionFromTo I f ζ cut) ∧
      ∃ κ₀ ℓ F ρ, payload p κ₀ ℓ F ∧ entry a ρ H ∧ comparison ω κ cut ρ W V Y S)
    (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d T E N)
    (successorData : ∀ {i s k c b d p Y S}, M.mem s α → M.mem a s → M.SuccessorOf s i →
      YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s →
      entry i c Q → entry k b Q → entry s d Q → entry i p E → member d Y S →
      ∃ b₀ κ ℓ F degree P V X U O R B ix transitions rel q C W e A stage,
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d
          T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree ∧
        member c O R ∧ M.TransitiveSet O ∧ member b P V ∧ member b₀ X U ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω O R κ ℓ F ∧
        (b₀ ≠ b → ∃ A a β, M.IsOrdinal a ∧ M.mem β a ∧ level A a P ∧ level A β X) ∧
        M.IsOrdinal stage ∧ level A stage P ∧ acceptable A stage ∧
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_degree_representatives_d
          Kp ω κ ℓ F X degree B ∧
        YesMetaZFC.SetTheory.Internal.Di_limit_d B ix transitions rel q C W ∧
        YesMetaZFC.SetTheory.Wc_graph_d C W e ∧ M.IsSetBijectionFromTo I e C Y ∧
        (b₀ = b → ¬ M.mem s D →
          ∃ j, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s j ∧
            YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω c b₀ d j p) ∧
        (∀ n D, M.mem n ω → M.mem D O → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D →
          ∃ J, M.mem J O ∧ YesMetaZFC.SetTheory.FilterZF.Source_d O D J) ∧
        (∀ J, source ω κ J P V →
          (∀ u, M.mem u P → M.IsOrdinal u → ∃ β X θ μ, M.IsLimitOrdinal β ∧ M.mem β stage ∧
            level A β X ∧ height μ X ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cardinal_cut_d Kp P θ μ ∧
            M.mem μ Ω ∧ M.mem J X ∧ M.mem u X) ∨
          (∃ γ η, largest P γ ∧ M.mem γ Ω ∧ cofinality P η γ ∧
            ∀ u, M.mem u γ → ∃ β X θ μ, M.IsLimitOrdinal β ∧ M.mem β stage ∧
              level A β X ∧ height μ X ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cardinal_cut_d Kp P θ μ ∧
              M.mem μ Ω ∧ M.mem J X ∧ M.mem u X)) ∧
        (∀ h v l, M.mem h i → entry h v N → entry h l L →
          M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l O ∧
            ∀ a f, M.mem a l → M.mem f O → ¬ M.IsSetBijectionFromTo I f a l))
    (dropSteps : ∀ r, M.mem r D → ∃ i, M.SuccessorOf r i)
    (finiteDrops : ∀ s, M.mem s α → M.mem a s → M.IsLimitOrdinal s →
      ∃ Δ, YesMetaZFC.SetTheory.Finite_d I ω Δ ∧
        ∀ h, M.mem h Δ ↔ M.mem h s ∧ entry h s T ∧ M.mem h D)
    (coverage : ∀ s, M.mem s α → M.mem a s → M.IsLimitOrdinal s →
      YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T Q G s)
    (high : ∃ i c X R, entry i c Q ∧ pair c X R ∧ M.mem Ω X),
    ∃ s i d Y S, M.mem s α ∧ M.mem a s ∧ M.SuccessorOf s i ∧
      entry s d Q ∧ pair d Y S ∧ M.mem Ω Y ∧
      (∀ h c X R, M.mem h s → entry h c Q → pair c X R → ¬ M.mem Ω X) ∧
      ∃ k b P V c O R γ p κ ℓ F J U,
        YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s ∧ entry k b Q ∧ pair b P V ∧
        entry i c Q ∧ pair c O R ∧ entry i p E ∧ payload p κ ℓ F ∧
        height Ω P ∧ largest P γ ∧ cofinality P κ γ ∧
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_owner_measure_d Z ω O κ ℓ F J U ∧
        measureOn P κ U ∧
        (k = i ∨ (M.mem k i ∧ ∃ cut δ, entry k cut L ∧
          internalSuccessor P κ δ ∧ (δ = cut ∨ M.mem δ cut))) := by
  intro M ZC
  dsimp only
  intro ω Ω a α T Q G E Applied Degrees N L D H
  intro tree maps ωΩ regular shortTree sources literal rootsHeight rootsMeasure
  intro cutOrdinal localSection firstSection first successorData dropSteps finiteDrops coverage high
  refine YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_first_overflow_has_prior_measure_l
    ZC tree maps ωΩ regular shortTree sources literal rootsHeight rootsMeasure
    ⟨cutOrdinal, @localSection, @firstSection⟩ first ?_ dropSteps finiteDrops coverage high
  intro i s k c b d p Y S hs afterRoot successor pred ownerRow predecessorRow targetRow move target
  obtain ⟨b₀, κ, ℓ, F, degree, P, V, X, U, O, R, B, ix, transitions, rel, q, C, W, e, A, stage,
    step, owner, ownerTransitive, predecessor, applied, locality, proper, stageOrdinal, predecessorLayer,
    acceptable, representatives, quotient, collapse, targetBijection, arrow, powers, classification,
    exchangeCardinality⟩ :=
    successorData hs afterRoot successor pred ownerRow predecessorRow targetRow move target
  exact ⟨b₀, κ, ℓ, F, degree, P, V, X, U, O, R, B, ix, transitions, rel, q, C, W, e, A, stage,
    ⟨step, owner, ownerTransitive, predecessor, applied, locality, proper, stageOrdinal, predecessorLayer,
      acceptable, representatives, quotient, collapse, targetBijection, arrow, powers, classification,
      exchangeCardinality⟩⟩
