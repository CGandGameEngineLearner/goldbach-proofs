import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry
import Conjectures.YesMetaSetTheory.JensenSteelCoverComparisonRightFirstMovement.CoverComparisonRightEqualSuccessor

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverComparisonRightFirstMovement :
let Edge := @YesMetaZFC.SetTheory.InnerModel.Rd_entry_d
let Smem := @YesMetaZFC.SetTheory.Internal.Smem_d
let Step := @YesMetaZFC.SetTheory.LargeCardinal.It_step_d
let Limit := @YesMetaZFC.SetTheory.LargeCardinal.It_limit_d
let TreeMem := @YesMetaZFC.SetTheory.LargeCardinal.It_mem_d
let Map := @YesMetaZFC.SetTheory.LargeCardinal.It_map_d
let Critical := @YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d
let Source := @YesMetaZFC.SetTheory.LargeCardinal.It_source_d
let Payload := @YesMetaZFC.SetTheory.LargeCardinal.It_payload_d
let Tables := @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d
let Maps := @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d
let FirstStep := @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_branch_start_d
let Exchange := @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d
let HullRows := @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω a β T Q G E A K N L D r t g c W R d Y S μ μImage : M.Domain}
    (tree : Tables Z a β T Q G E A K N L D)
    (maps : Maps Z ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → Step Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → Limit T Q G s)
    (literal : ∀ i b, Edge i b Q → TreeMem I b)
    (isRoot : M.mem r a ∨ r = a) (terminal : Map G r t g)
    (rootRow : Edge r c Q) (root : Smem I c W R) (tw : M.TransitiveSet W)
    (tipRow : Edge t d Q) (target : Smem I d Y S) (ty : M.TransitiveSet Y)
    (critical : Critical I W g μ μImage),
    ∃ s i k b v q e p X P y, M.mem s β ∧ M.mem a s ∧ Edge s t T ∧ M.SuccessorOf s i ∧
      Edge r k T ∧ YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s ∧ Edge i b Q ∧ Edge k v Q ∧ Edge s q Q ∧
      Map G k s e ∧
      Edge i p E ∧ YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b v q e p ∧ Smem I v X P ∧ Critical I X e μ y ∧
      ∀ v u, M.mem v s → Edge v t T → Map G r v u →
        ∀ x, x = μ ∨ M.mem x μ → Edge x x u) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω a β T Q G E A K N L D r t g s i p e h c W R d Y S μ μImage ν : M.Domain}
    (start : FirstStep a β T G E r t s i p e h)
    (tree : Tables Z a β T Q G E A K N L D)
    (maps : Maps Z ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → Step Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → Limit T Q G s)
    (sources : ∀ i b, Edge i b Q → Source Z ω b)
    (literal : ∀ i b, Edge i b Q → TreeMem I b)
    (isRoot : M.mem r a ∨ r = a) (terminal : Map G r t g)
    (rootRow : Edge r c Q) (root : Smem I c W R) (tw : M.TransitiveSet W)
    (tipRow : Edge t d Q) (target : Smem I d Y S) (ty : M.TransitiveSet Y)
    (critical : Critical I W g μ μImage)
    (first : Exchange T E N) (exchange : Edge r ν N) (below : M.mem μ ν),
    ∃ ℓ F K₀ b V U y, Payload p μ ℓ F ∧ M.mem μ ℓ ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K₀ W R ∧
      Edge s b Q ∧ Smem I b V U ∧ M.TransitiveSet V ∧ YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ ℓ F c b e ∧
      Critical I W e μ y) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω a β T Q G E A Degrees N L D r t f a' β' T' Q' G' E' A' Degrees' N' L' D' r' t' g
      c X R d Y S cut Γ C labels keys eval tuples targetKeys targetEval
      ordinalPart δ θ τ sourceAllowed targetAllowed thickSeed sourceThick targetThick : M.Domain}
    (leftTree : Tables Z a β T Q G E A Degrees N L D)
    (rightTree : Tables Z a' β' T' Q' G' E' A' Degrees' N' L' D')
    (leftMaps : Maps Z ω a T Q G D)
    (rightMaps : Maps Z ω a' T' Q' G' D')
    (leftSteps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → Step Z ω T Q G E i s)
    (rightSteps : ∀ i s, M.mem s β' → M.mem a' s → M.SuccessorOf s i → Step Z ω T' Q' G' E' i s)
    (rightLimits : ∀ s, M.mem s β' → M.mem a' s → M.IsLimitOrdinal s → Limit T' Q' G' s)
    (leftSources : ∀ h v, Edge h v Q → Source Z ω v)
    (rightSources : ∀ h v, Edge h v Q' → Source Z ω v)
    (leftLiteral : ∀ h v, Edge h v Q → TreeMem I v)
    (rightLiteral : ∀ h v, Edge h v Q' → TreeMem I v)
    (leftRoot : M.mem r a ∨ r = a) (rightRoot : M.mem r' a' ∨ r' = a')
    (leftAfter : M.mem a t) (rightAfter : M.mem a' t')
    (leftRootRow : Edge r c Q) (rightRootRow : Edge r' c Q')
    (leftTargetRow : Edge t d Q) (rightTargetRow : Edge t' d Q')
    (rootModel : Smem I c X R) (targetModel : Smem I d Y S) (targetTrans : M.TransitiveSet Y)
    (leftTerminal : Map G r t f) (rightTerminal : Map G' r' t' g)
    (leftFirst : Exchange T E N) (rightFirst : Exchange T' E' N')
    (oldExchange : M.mem r a → ∀ ν, Edge r ν N → M.MemberSubset ν cut)
    (rightExchange : ∀ κ ν, Edge r ν N → M.mem κ ν →
      ∃ ν', Edge r' ν' N' ∧ M.mem κ ν')
    (sourceGraph : M.IsSetFunctionFromTo I eval keys X)
    (targetGraph : M.IsSetFunctionFromTo I targetEval targetKeys Y)
    (tupleSpace : YesMetaZFC.SetTheory.Fseq_space_d I ω X tuples) (tableDomain : M.IsCartesianProduct I keys labels tuples)
    (leftRows : HullRows I ω X Y labels eval targetEval f)
    (rightRows : HullRows I ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, Edge x y f) ∧ (∃ x, Edge x y g))
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → Edge x x f)
    (rightFixed : ∀ x, M.mem x C → Edge x x g)
    (ordinalMap : M.IsCofinalOrdinalSequence I ordinalPart δ θ)
    (agrees : ∀ x y, M.PairMember I x y ordinalPart → Edge x y f)
    (targetSpec : ∀ B, M.mem B targetThick ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I Y θ τ targetAllowed B)
    (strong : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ sourceAllowed thickSeed)
    (continuous : ∀ x y, M.mem x thickSeed → M.IsCofinality I τ x → M.PairMember I x y ordinalPart →
      ∀ z, M.mem z y → ∃ v w, M.mem v x ∧ M.PairMember I v w ordinalPart ∧ M.mem z w)
    (allowed : ∀ x y, M.mem x thickSeed → M.PairMember I x y ordinalPart → M.mem y targetAllowed)
    (sourceSeeds : ∀ B, M.mem B sourceThick → M.MemberSubset B X)
    (refineRightSeed : ∀ B, M.mem B targetThick →
      ∃ A B', M.mem A sourceThick ∧ M.MemberSubset B' B ∧ YesMetaZFC.SetTheory.Ev_image_d I g A B')
    (definable : ∀ {s i p e h κ ℓ F}, FirstStep a β T G E r t s i p e h →
      Payload p κ ℓ F → M.mem κ cut → YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_weasel_def_at_d I ω X labels eval sourceThick κ)
    (separate : ∀ {s i p e h s' i' p' e' h' κ ℓ ℓ' F F'}, M.mem r a →
      FirstStep a β T G E r t s i p e h →
      FirstStep a' β' T' G' E' r' t' s' i' p' e' h' →
      Payload p κ ℓ F → Payload p' κ ℓ' F' →
      ((ℓ = ℓ' ∧ p ≠ p') ∨ ∃ v U W, Edge v U F ∧ Edge v W F' ∧ U ≠ W) ∧
      ∀ η, (η = ℓ ∨ η = ℓ') → M.MemberSubset η ℓ → M.MemberSubset η ℓ' →
        ∀ x, M.mem x η → Edge x x h ∧ Edge x x h')
    (cover : ∀ {s i p e h κ ℓ F}, FirstStep a β T G E r t s i p e h →
      Payload p κ ℓ F → M.mem κ cut →
      ∀ n D, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D → M.MemberSubset D C ∧
        ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ Edge x y f) →
          YesMetaZFC.SetTheory.Fc_hull_d I ω X labels eval A H → ∃ P collapse, M.TransitiveSet P ∧ YesMetaZFC.SetTheory.Mc_iso_d H P collapse ∧
            ∀ B, M.mem B X → M.MemberSubset B D → M.mem B P),
    r = a) := by
  exact ⟨@YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_first_movement_l, @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_branch_start_d.payload_at_terminal_critical_l, @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_exclude_old_root_from_definability_l⟩
