import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoverCriticalDownstairsOriginalCopyLegs

/-! # Claim 5.23 的原选行与支撑限制

完成扩张子在上方拥有者的实际序列截段中按 Jensen 索引识别。另一本地
迹按完成行读取施加支撑。短图由完成图和该支撑的有界分离方程决定。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_downstairs_cut_pair_d / js_downstairs_cut_pair_m (ω L p) in M :=
  ⟪∃ s ∈ p, ∃ a ∈ s, ∃ t ∈ p, ∃ U ∈ t, kpair0_sat_l(p, a, U) ∧
    ∃ n ∈ ω, Fn0_d(n, L, a)⟫

private theorem js_downstairs_cut_pair_delta_l {n : Nat} (ω L p : Term n) :
    (js_downstairs_cut_pair_m ω L p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.existsMem _ (fn0_delta_l ..))))))

private set_predicate Js_downstairs_cut_members_d / js_downstairs_cut_members_m (ω L H F) in M :=
  ⟪(∀ p ∈ F, p ∈ H ∧ Js_downstairs_cut_pair_d(ω, L, p)) ∧
    (∀ p ∈ H, Js_downstairs_cut_pair_d(ω, L, p) → p ∈ F)⟫

private theorem js_downstairs_cut_members_delta_l {n : Nat} (ω L H F : Term n) :
    (js_downstairs_cut_members_m ω L H F).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (js_downstairs_cut_pair_delta_l ..)))
    (.forallMem _ (.imp (js_downstairs_cut_pair_delta_l ..) (.mem ..)))

private theoremₛ js_downstairs_cut_pair_intro_l {ω L p a U : M.Domain}
    (pair : KPair_d M p a U) (support : ∃ n, M.mem n ω ∧ Fn0_d n L a) :
    Js_downstairs_cut_pair_d ω L p := by
  obtain_dep ⟨s, sp, ha⟩ := (kpair_union_l M pair a).mpr (Or.inl rfl)
  obtain_dep ⟨t, tp, Ut⟩ := (kpair_union_l M pair U).mpr (Or.inr rfl)
  exact ⟨s, sp, a, ha, t, tp, U, Ut, pair, support⟩

private theoremₛ js_downstairs_cut_members_l {ω L H F : M.Domain}
    (graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) F)
    (read : ∀ a U, Rd_entry_d a U F ↔ (∃ n, M.mem n ω ∧ Fn0_d n L a) ∧ Rd_entry_d a U H) :
    Js_downstairs_cut_members_d ω L H F := by
  constructor
  · intro p pF
    obtain_dep ⟨a, U, pair⟩ := graph p pF
    obtain_dep ⟨support, q, code, qH⟩ := (read a U).mp ⟨p, pair, pF⟩
    exact ⟨kpair_unique_l M Z.1 code pair ▸ qH, js_downstairs_cut_pair_intro_l pair support⟩
  · intro p pH supports
    obtain_dep ⟨_, _, a, _, _, _, U, _, pair, support⟩ := supports
    obtain_dep ⟨q, code, qF⟩ := (read a U).mpr ⟨support, p, pair, pH⟩
    exact kpair_unique_l M Z.1 code pair ▸ qF

private theoremₛ js_downstairs_cut_read_l {ω L H F : M.Domain}
    (cut : Js_downstairs_cut_members_d ω L H F) (a U : M.Domain) :
    Rd_entry_d a U F ↔ (∃ n, M.mem n ω ∧ Fn0_d n L a) ∧ Rd_entry_d a U H := by
  constructor
  · rintro ⟨p, pair, pF⟩
    obtain_dep ⟨pH, _, _, a₀, _, _, _, U₀, _, code, support⟩ := cut.1 p pF
    have same := (kpair_injective_l M code pair).1
    exact ⟨same ▸ support, p, pair, pH⟩
  · rintro ⟨support, p, pair, pH⟩
    exact ⟨p, pair, cut.2 p pH (js_downstairs_cut_pair_intro_l pair support)⟩

/-- 有界查询在上方读取全部支撑，包含拥有者图值域以外的坐标。 -/
private theoremₛ js_downstairs_cut_image_l
    {ω c d X R Y S σ L L' H H' F F' : M.Domain}
    (hω : M.IsOmega ω) (trans : M.TransitiveSet X) (trans' : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y σ)
    (omega : Rd_entry_d ω ω σ) (length : Rd_entry_d L L' σ)
    (full : Rd_entry_d H H' σ) (short : Rd_entry_d F F' σ) :
    Js_downstairs_cut_members_d ω L H F ↔ Js_downstairs_cut_members_d ω L' H' F' := by
  let env (w B G g : M.Domain) : Env M 4 :=
    ⟨Fin.cases g (Fin.cases G (Fin.cases B (fun _ => w))), fun _ => g⟩
  let φ : Formula 1 4 := js_downstairs_cut_members_m (.bound 3) (.bound 2) (.bound 1) .newest
  have read (w B G g : M.Domain) :
      Formula.satisfies (env w B G g) φ ↔ Js_downstairs_cut_members_d w B G g :=
    js_downstairs_cut_members_sat_l Z.1 (env w B G g) (.bound 3) (.bound 2) (.bound 1) .newest
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω trans trans' mx my map φ
    (js_downstairs_cut_members_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (js_downstairs_cut_members_delta_l ..)
    (env ω L H F) (env ω L' H' F') (Fin.cases short (Fin.cases full (Fin.cases length (fun _ => omega))))
  exact (read ω L H F).symm.trans (moved.trans (read ω L' H' F'))

private theoremₛ js_downstairs_completed_tag_image_l
    {ω c d X R Y S σ r r' l κ H : M.Domain}
    (hω : M.IsOmega ω) (trans : M.TransitiveSet X) (trans' : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y σ)
    (edge : Rd_entry_d r r' σ) (tag : Rd_triple_d r l κ H) :
    ∃ l' κ' H', Rd_triple_d r' l' κ' H' ∧ Rd_entry_d l l' σ ∧ Rd_entry_d H H' σ := by
  obtain_dep ⟨q, inner, outer⟩ := tag
  obtain ⟨lX, qX⟩ := outer.mem_l M trans (map.1.1.input_mem_of_pairMember edge)
  obtain ⟨κX, HX⟩ := inner.mem_l M trans qX
  obtain_dep ⟨l', _, index⟩ := map.1.1.2.2 l lX
  obtain_dep ⟨q', _, sub⟩ := map.1.1.2.2 q qX
  obtain_dep ⟨κ', _, critical⟩ := map.1.1.2.2 κ κX
  obtain_dep ⟨H', _, graph⟩ := map.1.1.2.2 H HX
  exact ⟨l', κ', H', ⟨q', (map.kpair_l Z hω trans trans' mx my sub critical graph).mp inner,
    (map.kpair_l Z hω trans trans' mx my edge index sub).mp outer⟩, index, graph⟩

private theoremₛ js_downstairs_copy_locality_at_move_l
    {ω a α τ Q G E Applied Degree Nu Lam Drops i s b N T K p κ L F : M.Domain}
    (rows : Js_phalanx_tables_d Z a α τ Q G E Applied Degree Nu Lam Drops)
    (step : It_step_d Z ω τ Q G E i s) (ownerRow : Rd_entry_d i b Q)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K N T) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T)
    (move : Rd_entry_d i p E) (payload : It_payload_d p κ L F) :
    It_local_d (kp_pair_l (ZF.modelsKP Z)) ω N T κ L F := by
  obtain_dep ⟨_, b₀, _, _, _, p₀, _, ib, _, _, _, ip, kind⟩ := step
  have sameOwner := rows.models.2 i b₀ b ib ownerRow
  have sameMove := rows.moves.2 i p₀ p ip move
  subst b₀ p₀
  rcases kind with ⟨empty, _⟩ | active
  · obtain_dep ⟨r, pair, _⟩ := payload
    obtain_dep ⟨t, ht, _⟩ := (kpair_union_l M pair κ).mpr (Or.inl rfl)
    exact (empty t ht).elim
  · exact active.local_mem_l Z owner.omega owner.transitive mn payload

/-- 对原操作的两项独立读取。完成行在所属序列截段中，实际施加长度在
    以完成行为键的短长度迹中。 -/
structure Js_downstairs_indexed_selection_trace_d
    (i E Seq Choice View Cut : M.Domain) : Prop where
  read : ∀ A r l p κ L F H, Rd_entry_d i A Seq → Rd_entry_d i r Choice →
    M.mem r A → Rd_triple_d r l κ H → Rd_entry_d i p E → It_payload_d p κ L F →
    M.mem r View ∧ Rd_entry_d r L Cut

/-- 从拥有者的原尾腿限制及两侧实际选行产生第 123 轮所需的
    `copiedGraph`。上方使用自己的操作阶段，完成索引由拥有者图搬运。
    短长度迹只记录标量，上方原短图由全支撑或真限制方程识别。 -/
theoremₛ js_cover_downstairs_copied_graph_from_selection_trace_l
    {ω κ KN KN' N T N' T' b b' σ ρ
      a α τ Q G E Applied Degree Nu Lam Drops i s Seq Choice A B View Cut
      a' α' τ' Q' G' E' Applied' Degree' Nu' Lam' Drops' i' s' Seq' Choice' View' Cut' : M.Domain}
    (lower : Js_phalanx_tables_d Z a α τ Q G E Applied Degree Nu Lam Drops)
    (upper : Js_phalanx_tables_d Z a' α' τ' Q' G' E' Applied' Degree' Nu' Lam' Drops')
    (lowerStep : It_step_d Z ω τ Q G E i s) (upperStep : It_step_d Z ω τ' Q' G' E' i' s')
    (lowerOwner : Rd_entry_d i b Q) (upperOwner : Rd_entry_d i' b' Q')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ) (restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ ρ N)
    (leftSequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Seq)
    (lowerTrace : Js_downstairs_indexed_selection_trace_d i E Seq Choice View Cut)
    (upperTrace : Js_downstairs_indexed_selection_trace_d i' E' Seq' Choice' View' Cut')
    (viewInOwner : M.mem View N) (cutInOwner : M.mem Cut N)
    (viewOnTail : Rd_entry_d View View' ρ) (cutOnTail : Rd_entry_d Cut Cut' ρ)
    (upperCutFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Cut')
    (upperAt : ∀ l l', Js_cover_first_disagreement_d A B l → Rd_entry_d l l' σ →
      Steel_indexed_application_d ω Q' E' Seq' Choice' i' l' ∧ Js_cover_single_index_d View' l') :
    ∀ l p L F, Js_cover_first_disagreement_d A B l →
      Js_cover_indexed_move_d ω Q E Nu Seq Choice i A p κ L l F →
      ∃ p' upperK L' F', Rd_entry_d i' p' E' ∧ It_payload_d p' upperK L' F' ∧ Rd_entry_d F F' σ := by
  have viewImage := (restrict.2 View View').mpr ⟨viewInOwner, viewOnTail⟩
  have cutImage := (restrict.2 Cut Cut').mpr ⟨cutInOwner, cutOnTail⟩
  intro l p L F least selected
  obtain_dep ⟨_, A₀, r, p₀, κ₀, L₀, F₀, H, _, seq, pick, owned, tag, move, payload, _, short⟩ :=
    selected.completed
  have sameSequence := leftSequences.2 i A₀ A seq selected.sequence
  have sameMove := lower.moves.2 i p₀ p move selected.operation
  subst A₀ p₀
  obtain ⟨sameCritical, sameSupport, sameGraph⟩ := payload.unique_l selected.payload
  subst κ₀ L₀ F₀
  obtain ⟨rView, lengthRead⟩ := lowerTrace.read A r l p κ L F H seq pick owned tag move payload
  obtain_dep ⟨imageRow, _, rowImage⟩ := map.1.1.2.2 r (owner.transitive View viewInOwner r rView)
  have rViewImage := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega mn mn' rowImage viewImage).mp rView
  obtain_dep ⟨l', imageK, imageH, imageTag, indexImage, completedImage⟩ :=
    js_downstairs_completed_tag_image_l Z owner.omega owner.transitive owner'.transitive mn mn' map rowImage tag
  obtain ⟨application, single⟩ := upperAt l l' least indexImage
  obtain_dep ⟨_, A', r', p', upperK, L', F', H', _, seq', pick', owned', tag', move', payload', _, short'⟩ :=
    application
  obtain ⟨rView', lengthRead'⟩ := upperTrace.read A' r' l' p' upperK L' F' H'
    seq' pick' owned' tag' move' payload'
  have rowEq := single imageRow r' imageK upperK imageH H' rViewImage rView' imageTag tag'
  subst imageRow
  have completedEq := (imageTag.unique_l tag').2.2
  subst imageH
  obtain_dep ⟨imageL, _, lengthImage⟩ := map.1.1.2.2 L
    (rd_entry_transitive_l owner.transitive cutInOwner lengthRead).2
  have imageRead := (map.entry_l Z owner.omega owner.transitive owner'.transitive
    mn mn' rowImage lengthImage cutImage).mp lengthRead
  have supportEq := upperCutFunction.2 r' imageL L' imageRead lengthRead'
  subst imageL
  refine ⟨p', upperK, L', F', move', payload', ?_⟩
  rcases short with ⟨full, eq⟩ | ⟨proper, read⟩
  · have full' := map.1.1.1.2 L L' l' lengthImage (full.symm ▸ indexImage)
    rcases short' with ⟨_, eq'⟩ | ⟨proper', _⟩
    · have image : Rd_entry_d F H' σ := eq.symm ▸ completedImage
      exact eq'.symm ▸ image
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) l' (full' ▸ proper')).elim
  · have proper' := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega mn mn' lengthImage indexImage).mp proper
    rcases short' with ⟨full', _⟩ | ⟨_, read'⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) l' (full' ▸ proper')).elim
    · have loc := js_downstairs_copy_locality_at_move_l Z lower lowerStep lowerOwner owner mn move payload
      have loc' := js_downstairs_copy_locality_at_move_l Z upper upperStep upperOwner owner' mn' move' payload'
      have rel := (loc.function_l Z owner.transitive (owner.algebra_l (ZF.modelsKP Z)).pair owner.code).1
      have rel' := (loc'.function_l Z owner'.transitive (owner'.algebra_l (ZF.modelsKP Z)).pair owner'.code).1
      obtain_dep ⟨_, _, _, FN, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
      obtain_dep ⟨imageF, _, graphImage⟩ := map.1.1.2.2 F FN
      have omega := map.omega_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive owner'.transitive mn mn' owner.omega_mem
      have cut := (js_downstairs_cut_image_l Z owner.omega owner.transitive owner'.transitive
        mn mn' map omega lengthImage completedImage graphImage).mp (js_downstairs_cut_members_l Z rel read)
      have imageRel : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) imageF := by
        intro q hq
        obtain_dep ⟨_, _, _, x, _, _, _, y, _, pair, _⟩ := cut.1 q hq
        exact ⟨x, y, pair⟩
      have eq := imageRel.eq_of_pairMember_iff Z.1 rel' fun x y =>
        (js_downstairs_cut_read_l cut x y).trans (read' x y).symm
      exact eq ▸ graphImage

/-- 将两个实际选行迹交给原正常后继的逐代表复制。 -/
theoremₛ js_cover_downstairs_native_normal_copy_from_selection_trace_l
    {ω κ κ' KX KY KN KN' X R Y S N T N' T' c d b b' π σ e e'
      a α τ Q G E Applied Degree Nu Lam Drops i s β
      a' α' τ' Q' G' E' Applied' Degree' Nu' Lam' Drops' i' s' β'
      Seq Choice A B bound C C' U V ρ high high'
      span Qₗ Gₗ Qᵤ Gᵤ H cutSlot archiveSlot f g
      Seq' Choice' View View' Cut Cut' : M.Domain}
    (lower : Js_phalanx_tables_d Z a α τ Q G E Applied Degree Nu Lam Drops)
    (upper : Js_phalanx_tables_d Z a' α' τ' Q' G' E' Applied' Degree' Nu' Lam' Drops')
    (lowerStep : It_step_d Z ω τ Q G E i s) (upperStep : It_step_d Z ω τ' Q' G' E' i' s')
    (hs : M.mem s α) (hs' : M.mem s' α')
    (lowerPred : It_pred_d τ β s) (upperPred : It_pred_d τ' β' s')
    (lowerRoot : Rd_entry_d β c Q) (upperRoot : Rd_entry_d β' d Q')
    (lowerOwner : Rd_entry_d i b Q) (upperOwner : Rd_entry_d i' b' Q')
    (lowerTarget : Rd_entry_d s e Q) (upperTarget : Rd_entry_d s' e' Q')
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KX X R) (parent' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (boundOrdinal : M.IsOrdinal bound)
    (candidate : ∃ l, M.mem l bound ∧ Js_cover_sequence_disagree_d A B l)
    (selection : ∀ l, M.mem l bound → Js_cover_first_disagreement_d A B l →
      ∃ p L F, Js_cover_indexed_move_d ω Q E Nu Seq Choice i A p κ L l F)
    (copy : Js_cover_copy_rows_d Z ω span Qₗ Gₗ Qᵤ Gᵤ H)
    (cutInSpan : M.mem cutSlot span) (archiveInSpan : M.mem archiveSlot span)
    (ownerCopy : Rd_entry_d cutSlot σ H) (archiveCopy : Rd_entry_d archiveSlot ρ H)
    (leftModelRow : Rd_entry_d cutSlot b Qₗ) (rightModelRow : Rd_entry_d cutSlot b' Qᵤ)
    (leftCut : It_map_d Gₗ cutSlot archiveSlot f)
    (rightCut : It_map_d Gᵤ cutSlot archiveSlot g)
    (upperMaps : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Gᵤ)
    (leftGraph : Fn0_d N U f) (rightGraph : Fn0_d N' V g)
    (leftFixed : ∀ x, M.mem x N → Rd_entry_d x x f)
    (rightFixed : ∀ y, M.mem y N' → Rd_entry_d y y g)
    (tail : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω C C' U V ρ)
    (archiveCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) U ρ high high') (below : M.mem κ high)
    (leftSequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Seq)
    (lowerTrace : Js_downstairs_indexed_selection_trace_d i E Seq Choice View Cut)
    (upperTrace : Js_downstairs_indexed_selection_trace_d i' E' Seq' Choice' View' Cut')
    (viewInOwner : M.mem View N) (cutInOwner : M.mem Cut N)
    (viewOnTail : Rd_entry_d View View' ρ) (cutOnTail : Rd_entry_d Cut Cut' ρ)
    (upperCutFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Cut')
    (upperAt : ∀ l l', Js_cover_first_disagreement_d A B l → Rd_entry_d l l' σ →
      Steel_indexed_application_d ω Q' E' Seq' Choice' i' l' ∧ Js_cover_single_index_d View' l') :
    M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ ρ N ∧
      ∃ l p L F p' L' F' j j' q q' H₀ Rel0 H₀' Rel0' k,
        Js_cover_first_disagreement_d A B l ∧
        Rd_entry_d i p E ∧ Rd_entry_d i' p' E' ∧ Rd_entry_d p p' ρ ∧
        It_payload_d p κ L F ∧ It_payload_d p' κ L' F' ∧
        Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ ∧
        It_map_d G β s j ∧ It_map_d G' β' s' j' ∧
        Smdl_d (kp_pair_l (ZF.modelsKP Z)) e H₀ Rel0 ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' H₀' Rel0' ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X H₀ j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e' Y H₀' j' ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e e' H₀ H₀' k ∧
        (∀ D D', Rd_entry_d D D' k ↔ M.mem D H₀ ∧
          ∃ h f, Ep_repr_d q h f D ∧ Js_early_root_value_d ω κ L X Y π σ q' h f D') ∧
        (∀ x x' D D', Rd_entry_d x x' π → Rd_entry_d x D j → Rd_entry_d x' D' j' →
          Rd_entry_d D D' k) ∧ (Wf_rel_d H₀' Rel0' → Wf_rel_d H₀ Rel0) := by
  obtain ⟨map, restrict⟩ := js_cover_downstairs_original_owner_trace_l Z
    copy cutInSpan archiveInSpan ownerCopy archiveCopy leftModelRow rightModelRow mn.1 mn'.1
    leftCut rightCut upperMaps leftGraph rightGraph leftFixed rightFixed tail
  have copiedGraph := js_cover_downstairs_copied_graph_from_selection_trace_l Z
    (κ := κ) lower upper lowerStep upperStep lowerOwner upperOwner owner owner' mn mn'
    map restrict leftSequences lowerTrace upperTrace viewInOwner cutInOwner viewOnTail cutOnTail
    upperCutFunction upperAt
  exact js_cover_downstairs_native_normal_copy_from_extender_row_l Z
    lower upper lowerStep upperStep hs hs' lowerPred upperPred lowerRoot upperRoot
    lowerOwner upperOwner lowerTarget upperTarget parent parent' owner owner' mx my mn mn'
    root critical boundOrdinal candidate selection copy cutInSpan archiveInSpan
    ownerCopy archiveCopy leftModelRow rightModelRow leftCut rightCut upperMaps
    leftGraph rightGraph leftFixed rightFixed tail archiveCritical below copiedGraph

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

