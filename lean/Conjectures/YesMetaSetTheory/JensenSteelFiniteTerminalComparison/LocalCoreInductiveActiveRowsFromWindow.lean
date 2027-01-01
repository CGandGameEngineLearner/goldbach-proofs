import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.LocalCoreInductiveInternalActiveRows


/-! # Original active rows from a Jensen archive window

A Jensen successor contains the two original graph sections read on a
cover of the comparison bound. The image of their pair identifies the
same sections in the target. An internal bounded formula then determines
the two tag fibers of the image of the archive cut.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The indicated archive column reads the original graph on the bound. -/
def Js_local_core_archive_column_read_d (bound archive label original : M.Domain) : Prop :=
  ∀ p tag, KPair_d M tag p label → M.mem tag bound →
    (M.mem tag archive ↔ M.mem p original)

/-- On the larger cover, retain each original pair with a tag in the cover. -/
def Js_local_core_archive_window_d (cover label original window : M.Domain) : Prop :=
  ∀ p, M.mem p window ↔ M.mem p original ∧ ∃ tag, M.mem tag cover ∧ KPair_d M tag p label

/-- The window parameter keeps the two original graph sections in order. -/
def Js_local_core_archive_window_pair_d
    (cover moveLabel rowLabel moves rows parameter : M.Domain) : Prop :=
  ∃ moveWindow rowWindow, KPair_d M parameter moveWindow rowWindow ∧
    Js_local_core_archive_window_d cover moveLabel moves moveWindow ∧
    Js_local_core_archive_window_d cover rowLabel rows rowWindow

/-- At one label the trace has the same members as the original archive
inside the comparison bound. -/
def Js_local_core_window_trace_read_d (bound archive trace label : M.Domain) : Prop :=
  ∀ p tag, KPair_d M tag p label →
    (M.mem tag trace ↔ M.mem tag bound ∧ M.mem tag archive)

private theorem js_local_core_archive_window_of_fiber_l
    {cover archive trace label original window : M.Domain}
    (cut : Ra_cut_d archive cover trace)
    (read : Js_local_core_archive_column_read_d cover archive label original)
    (fiber : Rd_fun_d .fiber trace label trace window) :
    Js_local_core_archive_window_d cover label original window := by
  intro p
  refine (fiber p).trans ⟨?_, ?_⟩
  · rintro ⟨tag, code, ht⟩
    obtain ⟨inCover, inArchive⟩ := (ra_cut_iff_l.mp cut tag).mp ht
    exact ⟨(read p tag code inCover).mp inArchive, tag, inCover, code⟩
  · rintro ⟨hp, tag, inCover, code⟩
    exact ⟨tag, code, (ra_cut_iff_l.mp cut tag).mpr ⟨inCover, (read p tag code inCover).mpr hp⟩⟩

include Z in
/-- Use the actual successor closure to obtain both graph sections on the
cover and their ordered pair inside the carrier. -/
theoremₛ js_local_core_archive_window_pair_at_jensen_l
    {base X archive cover moveLabel rowLabel moves rows : M.Domain}
    (step : Ja_step_d archive base X) (coverX : M.mem cover X)
    (moveX : M.mem moveLabel X) (rowX : M.mem rowLabel X)
    (readMoves : Js_local_core_archive_column_read_d cover archive moveLabel moves)
    (readRows : Js_local_core_archive_column_read_d cover archive rowLabel rows) :
    ∃ parameter, M.mem parameter X ∧
      Js_local_core_archive_window_pair_d cover moveLabel rowLabel moves rows parameter := by
  have closed := (ja_step_spec_l (ZF.models_kpi_l Z) step).1
  obtain_dep ⟨trace, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) archive cover
  have traceX := closed.2 cover coverX trace cut
  obtain_dep ⟨movesOnCover, movesX, moveFiber⟩ := closed.1.exists_l (ZF.modelsKP Z) .fiber traceX moveX traceX
  obtain_dep ⟨rowsOnCover, rowsX, rowFiber⟩ := closed.1.exists_l (ZF.modelsKP Z) .fiber traceX rowX traceX
  obtain_dep ⟨parameter, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total movesOnCover rowsOnCover
  have parameterX := closed.1 .opair movesOnCover rowsOnCover movesOnCover movesX rowsX movesX parameter
    (rd_opair_value_l Z.1 pair)
  exact ⟨parameter, parameterX, movesOnCover, rowsOnCover, pair,
    js_local_core_archive_window_of_fiber_l cut readMoves moveFiber,
    js_local_core_archive_window_of_fiber_l cut readRows rowFiber⟩

private theoremₛ js_local_core_window_pair_coordinates_l
    {ω c d X R Y S k p p' a b : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (pq : Rd_entry_d p p' k) (pair : KPair_d M p a b) :
    ∃ a' b', Rd_entry_d a a' k ∧ Rd_entry_d b b' k ∧ KPair_d M p' a' b' := by
  obtain ⟨aX, bX⟩ := pair.mem_l M tX (map.1.1.input_mem_of_pairMember pq)
  obtain_dep ⟨a', _, ea⟩ := map.1.1.2.2 a aX
  obtain_dep ⟨b', _, eb⟩ := map.1.1.2.2 b bX
  exact ⟨a', b', ea, eb, (map.kpair_l Z hω tX tY source target pq ea eb).mp pair⟩

private set_predicate Js_local_core_window_trace_check_d / js_local_core_window_trace_m (T D l W) in M :=
  ⟪(∀ t ∈ T, ∀ s ∈ t, ∀ p ∈ s, kpair0_sat_l(t, p, l) → t ∈ D ∧ p ∈ W) ∧
    (∀ t ∈ D, ∀ p ∈ W, kpair0_sat_l(t, p, l) → t ∈ T)⟫

private theorem js_local_core_window_trace_delta_l {n : Nat} (T D l W : Term n) :
    (js_local_core_window_trace_m T D l W).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.forallMem _ (.imp (kpair0_delta_l ..) (.conj (.mem ..) (.mem ..))))))
    (.forallMem _ (.forallMem _ (.imp (kpair0_delta_l ..) (.mem ..))))

private theorem js_local_core_window_trace_check_l {trace bound label window : M.Domain} :
    Js_local_core_window_trace_check_d trace bound label window ↔
      ∀ p tag, KPair_d M tag p label → (M.mem tag trace ↔ M.mem tag bound ∧ M.mem p window) := by
  constructor
  · intro read p tag code
    refine ⟨fun ht => ?_, fun h => read.2 tag h.1 p h.2 code⟩
    obtain ⟨s, hs, hp⟩ := (kpair_union_l M code p).mpr (Or.inl rfl)
    exact read.1 tag ht s hs p hp code
  · intro read
    exact ⟨fun tag ht _ _ p _ code => (read p tag code).mp ht,
      fun tag ht p hp code => (read p tag code).mpr ⟨ht, hp⟩⟩

private theorem js_local_core_archive_window_read_l
    {cover bound archive label original window : M.Domain}
    (covering : M.MemberSubset bound cover)
    (windowRead : Js_local_core_archive_window_d cover label original window)
    (read : Js_local_core_archive_column_read_d bound archive label original)
    {p tag : M.Domain} (code : KPair_d M tag p label) (ht : M.mem tag bound) :
    M.mem tag archive ↔ M.mem p window :=
  (read p tag code ht).trans ((windowRead p).trans
    ⟨And.left, fun hp => ⟨hp, tag, covering tag ht, code⟩⟩).symm

/-- The original comparison transports the bounded formula over the trace,
its bound, the fixed label and the corresponding section of the window. -/
private theoremₛ js_local_core_window_trace_image_l
    {ω c d X R Y S k trace trace' bound bound' label window window' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (traceImage : Rd_entry_d trace trace' k) (boundImage : Rd_entry_d bound bound' k)
    (labelImage : Rd_entry_d label label k) (windowImage : Rd_entry_d window window' k)
    (read : ∀ p tag, KPair_d M tag p label →
      (M.mem tag trace ↔ M.mem tag bound ∧ M.mem p window)) :
    ∀ p tag, KPair_d M tag p label →
      (M.mem tag trace' ↔ M.mem tag bound' ∧ M.mem p window') := by
  let ρ (T D W : M.Domain) : Env M 4 :=
    ⟨Fin.cases T (Fin.cases D (Fin.cases label (fun _ => W))), fun _ => T⟩
  let φ : Formula 1 4 := js_local_core_window_trace_m .newest (.bound 1) (.bound 2) (.bound 3)
  have readFormula (T D W : M.Domain) : Formula.satisfies (ρ T D W) φ ↔
      Js_local_core_window_trace_check_d T D label W :=
    js_local_core_window_trace_sat_l Z.1 (ρ T D W) .newest (.bound 1) (.bound 2) (.bound 3)
  have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tX tY source target map φ
    (js_local_core_window_trace_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (js_local_core_window_trace_delta_l ..) (ρ trace bound window) (ρ trace' bound' window')
    (Fin.cases traceImage (Fin.cases boundImage (Fin.cases labelImage (fun _ => windowImage))))
  exact js_local_core_window_trace_check_l.mp ((readFormula trace' bound' window').mp
    (move.mp ((readFormula trace bound window).mpr (js_local_core_window_trace_check_l.mpr read))))

/-- The source successor produces its actual cut. The target image reads both
original archives at the relevant labels, including on target tags outside
the pointwise image. -/
theoremₛ js_local_core_archive_trace_of_window_pair_image_l
    {ω c d X R Y S k base archive archive' bound bound' cover cover' moveLabel rowLabel
      moves moves' rows rows' parameter parameter' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (step : Ja_step_d archive base X)
    (boundImage : Rd_entry_d bound bound' k) (coverImage : Rd_entry_d cover cover' k)
    (covering : M.MemberSubset bound cover)
    (moveLabelImage : Rd_entry_d moveLabel moveLabel k) (rowLabelImage : Rd_entry_d rowLabel rowLabel k)
    (parameterImage : Rd_entry_d parameter parameter' k)
    (windows : Js_local_core_archive_window_pair_d cover moveLabel rowLabel moves rows parameter)
    (windows' : Js_local_core_archive_window_pair_d cover' moveLabel rowLabel moves' rows' parameter')
    (readLeftMoves : Js_local_core_archive_column_read_d bound archive moveLabel moves)
    (readRightMoves : Js_local_core_archive_column_read_d bound' archive' moveLabel moves')
    (readLeftRows : Js_local_core_archive_column_read_d bound archive rowLabel rows)
    (readRightRows : Js_local_core_archive_column_read_d bound' archive' rowLabel rows') :
    ∃ trace trace', Ra_cut_d archive bound trace ∧ Rd_entry_d trace trace' k ∧
      Js_local_core_window_trace_read_d bound' archive' trace' moveLabel ∧
      Js_local_core_window_trace_read_d bound' archive' trace' rowLabel := by
  obtain_dep ⟨moveWindow, rowWindow, pair, readMoves, readRows⟩ := windows
  obtain_dep ⟨moveWindow', rowWindow', pair', readMoves', readRows'⟩ := windows'
  obtain_dep ⟨moveImage, rowImage, em, er, imagePair⟩ :=
    js_local_core_window_pair_coordinates_l Z hω tX tY source target map parameterImage pair
  obtain ⟨sameMove, sameRow⟩ := kpair_injective_l M imagePair pair'
  subst moveImage
  subst rowImage
  have covering' := (map.subset_l Z hω tX tY source target boundImage coverImage).mp covering
  have closed := (ja_step_spec_l (ZF.models_kpi_l Z) step).1
  obtain_dep ⟨trace, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) archive bound
  have traceX := closed.2 bound (map.1.1.input_mem_of_pairMember boundImage) trace cut
  obtain_dep ⟨trace', _, traceImage⟩ := map.1.1.2.2 trace traceX
  have carry {label window window' original original' : M.Domain}
      (labelEdge : Rd_entry_d label label k) (windowEdge : Rd_entry_d window window' k)
      (leftWindow : Js_local_core_archive_window_d cover label original window)
      (rightWindow : Js_local_core_archive_window_d cover' label original' window')
      (leftRead : Js_local_core_archive_column_read_d bound archive label original)
      (rightRead : Js_local_core_archive_column_read_d bound' archive' label original') :
      Js_local_core_window_trace_read_d bound' archive' trace' label := by
    have left p tag (code : KPair_d M tag p label) :=
      (ra_cut_iff_l.mp cut tag).trans (and_congr_right
        (js_local_core_archive_window_read_l covering leftWindow leftRead code))
    have moved := js_local_core_window_trace_image_l Z hω tX tY source target map
      traceImage boundImage labelEdge windowEdge left
    intro p tag code
    exact (moved p tag code).trans (and_congr_right fun ht =>
      (js_local_core_archive_window_read_l covering' rightWindow rightRead code ht).symm)
  exact ⟨trace, trace', cut, traceImage,
    carry moveLabelImage em readMoves readMoves' readLeftMoves readRightMoves,
    carry rowLabelImage er readRows readRows' readLeftRows readRightRows⟩

/-- Transport one original operation row by its tag in the actual cut. -/
private theoremₛ js_local_core_archived_row_image_l
    {ω c d X R Y S k trace trace' archive archive' bound bound' label
      β i x original original' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (traceImage : Rd_entry_d trace trace' k) (labelImage : Rd_entry_d label label k)
    (traceCut : Ra_cut_d archive bound trace)
    (traceRead : Js_local_core_window_trace_read_d bound' archive' trace' label)
    (leftRead : Js_local_core_archived_operation_column_d β bound archive label original)
    (rightRead : Js_local_core_archive_column_read_d bound' archive' label original')
    (keep : ∃ s, M.mem s β ∧ M.SuccessorOf s i) (entry : Rd_entry_d i x original) :
    ∃ i' x', Rd_entry_d i i' k ∧ Rd_entry_d x x' k ∧ Rd_entry_d i' x' original' := by
  obtain_dep ⟨p, pair, hp⟩ := entry
  obtain_dep ⟨tag, code⟩ := (kp_pair_l (ZF.modelsKP Z)).total p label
  have ht := (leftRead.bounded i x p tag pair code hp).mpr keep
  have ha := (leftRead.read p tag code ht).mpr hp
  have inTrace := (ra_cut_iff_l.mp traceCut tag).mpr ⟨ht, ha⟩
  have tagX := tX trace (map.1.1.input_mem_of_pairMember traceImage) tag inTrace
  obtain_dep ⟨tag', _, tagImage⟩ := map.1.1.2.2 tag tagX
  obtain_dep ⟨p', label', pImage, actualLabelImage, code'⟩ :=
    js_local_core_window_pair_coordinates_l Z hω tX tY source target map tagImage code
  have labelEq := map.1.1.1.2 label label' label actualLabelImage labelImage
  subst label'
  have inTrace' := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω source target tagImage traceImage).mp inTrace
  obtain ⟨inBound', inArchive'⟩ := (traceRead p' tag' code').mp inTrace'
  have hp' := (rightRead p' tag' code' inBound').mp inArchive'
  obtain_dep ⟨i', x', ei, ex, pair'⟩ :=
    js_local_core_window_pair_coordinates_l Z hω tX tY source target map pImage pair
  exact ⟨i', x', ei, ex, p', pair', hp'⟩

private theoremₛ js_local_core_windows_query_agreement_l
    {ω c d X R Y S k i i' index r r' κ κ' H H' rows rows' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (graphImage : Rd_entry_d H H' k)
    (leftFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) rows) (rightFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) rows')
    (leftEntry : Rd_entry_d i r rows) (rightEntry : Rd_entry_d i' r' rows')
    (leftCode : Rd_triple_d r index κ H) (rightCode : Rd_triple_d r' index κ' H') :
    ∀ a B, Rd_entry_d a a k → Rd_entry_d B B k →
      (Js_local_core_indexed_active_query_d rows i index a B ↔
        Js_local_core_indexed_active_query_d rows' i' index a B) := by
  intro a B ha hB
  have read {P j u μ G : M.Domain} (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P)
      (entry : Rd_entry_d j u P) (code : Rd_triple_d u index μ G) :
      Js_local_core_indexed_active_query_d P j index a B ↔ Js_local_core_active_measure_d G a B := by
    constructor
    · rintro ⟨v, ν, F, U, row, tag, component, test⟩
      have sameRow := fn.2 j v u row entry
      subst v
      have sameGraph := (tag.unique_l code).2.2
      exact js_local_core_active_measure_read_l.mpr ⟨U, sameGraph ▸ component, test⟩
    · intro test
      obtain ⟨U, component, hit⟩ := js_local_core_active_measure_read_l.mp test
      exact ⟨u, μ, G, U, entry, code, component, hit⟩
  let ρ (G : M.Domain) : Env M 3 := ⟨Fin.cases B (Fin.cases a (fun _ => G)), fun _ => G⟩
  let φ : Formula 1 3 := js_local_core_active_measure_m (.bound 2) (.bound 1) .newest
  have decode (G : M.Domain) : Formula.satisfies (ρ G) φ ↔ Js_local_core_active_measure_d G a B :=
    js_local_core_active_measure_sat_l Z.1 (ρ G) (.bound 2) (.bound 1) .newest
  have delta : φ.IsDelta0 :=
    .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.mem ..))))
  have carry := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tX tY source target map φ
    (js_local_core_active_measure_m_freeClosed _ _ _ rfl rfl rfl) delta
    (ρ H) (ρ H') (Fin.cases hB (Fin.cases ha (fun _ => graphImage)))
  exact (read leftFn leftEntry leftCode).trans ((decode H).symm.trans
    (carry.trans ((decode H').trans (read rightFn rightEntry rightCode).symm)))

/-- Jensen–Steel 6.2. The move tag supplies the target original application.
The selected-row tag identifies its completed index and transports the
original measure query through that same comparison. -/
private theoremₛ js_local_core_original_active_queries_from_window_trace_l
    {ω c d X R Y S k trace trace' bound bound' archive archive' moveLabel rowLabel
      root root' len len' order order' models models' maps maps' moves moves'
      owners owners' rows rows' β stage stage' index : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (traceImage : Rd_entry_d trace trace' k) (traceCut : Ra_cut_d archive bound trace)
    (moveTrace : Js_local_core_window_trace_read_d bound' archive' trace' moveLabel)
    (rowTrace : Js_local_core_window_trace_read_d bound' archive' trace' rowLabel)
    (indexImage : Rd_entry_d index index k)
    (moveLabelImage : Rd_entry_d moveLabel moveLabel k) (rowLabelImage : Rd_entry_d rowLabel rowLabel k)
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (leftIndexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows')
    (leftMoves : Js_local_core_archived_operation_column_d β bound archive moveLabel moves)
    (rightMoves : Js_local_core_archive_column_read_d bound' archive' moveLabel moves')
    (leftRows : Js_local_core_archived_operation_column_d β bound archive rowLabel rows)
    (rightRows : Js_local_core_archive_column_read_d bound' archive' rowLabel rows')
    (keep : ∃ s, M.mem s β ∧ M.SuccessorOf s stage)
    (rightIncreasing : ∀ i j l l', M.mem i j →
      Steel_indexed_application_d ω models' moves' owners' rows' i l →
      Steel_indexed_application_d ω models' moves' owners' rows' j l' → M.mem l l')
    (leftApplication : Steel_indexed_application_d ω models moves owners rows stage index)
    (rightApplication : Steel_indexed_application_d ω models' moves' owners' rows' stage' index) :
    Rd_entry_d stage stage' k ∧ ∀ a B, Rd_entry_d a a k → Rd_entry_d B B k →
      (Js_local_core_indexed_active_query_d rows stage index a B ↔
        Js_local_core_indexed_active_query_d rows' stage' index a B) := by
  obtain_dep ⟨_, _, _, _, _, _, p, sourceCritical, _, _, _, r, H,
    _, _, _, _, _, _, _, move, payload, _, _, selected, _, selectedCode, _⟩ :=
    leftApplication.original_step_l Z leftTree
  obtain_dep ⟨key, p', keyEdge, payloadEdge, move'⟩ :=
    js_local_core_archived_row_image_l Z hω tX tY source target map traceImage moveLabelImage
      traceCut moveTrace leftMoves rightMoves keep move
  obtain_dep ⟨key', row', keyEdge', rowEdge, selected'⟩ :=
    js_local_core_archived_row_image_l Z hω tX tY source target map traceImage rowLabelImage
      traceCut rowTrace leftRows rightRows keep selected
  have keyEq := map.1.1.1.2 stage key key' keyEdge keyEdge'
  subst key'
  obtain_dep ⟨q, outer, inner⟩ := payload
  obtain_dep ⟨κ₁, q₁, _, qEdge, outer'⟩ :=
    js_local_core_window_pair_coordinates_l Z hω tX tY source target map payloadEdge outer
  obtain_dep ⟨L₁, F₁, _, _, inner'⟩ :=
    js_local_core_window_pair_coordinates_l Z hω tX tY source target map qEdge inner
  have payload' : It_payload_d p' κ₁ L₁ F₁ := ⟨q₁, outer', inner'⟩
  obtain_dep ⟨index₁, native⟩ := rightIndexed.total key p' κ₁ L₁ F₁ move' payload'
  obtain_dep ⟨s₁, _, _, _, _, _, _, κ₂, _, _, _, row₁, H₁,
    hs₁, succ₁, _, _, _, _, _, _, _, _, _, nativeEntry, _, nativeCode, _⟩ :=
    native.original_step_l Z rightTree
  have rowEq := rightIndexed.row_function.2 key row' row₁ selected' nativeEntry
  subst row'
  obtain_dep ⟨q₂, inner₂, outer₂⟩ := selectedCode
  obtain_dep ⟨index₂, q₃, indexEdge, innerEdge, outer₃⟩ :=
    js_local_core_window_pair_coordinates_l Z hω tX tY source target map rowEdge outer₂
  obtain_dep ⟨κ₃, H₂, _, graphEdge, inner₃⟩ :=
    js_local_core_window_pair_coordinates_l Z hω tX tY source target map innerEdge inner₂
  have imageCode : Rd_triple_d row₁ index₂ κ₃ H₂ := ⟨q₃, inner₃, outer₃⟩
  have sameCode := imageCode.unique_l nativeCode
  have indexFixed := map.1.1.1.2 index index₂ index indexEdge indexImage
  have nativeIndex : index₁ = index := sameCode.1.symm.trans indexFixed
  subst index₁
  have nativeGraph : Rd_entry_d H H₁ k := sameCode.2.2 ▸ graphEdge
  obtain_dep ⟨s', _, _, _, _, _, _, _, _, _, _, _, _, hs', succ', _⟩ :=
    rightApplication.original_step_l Z rightTree
  have ordinal := rightTree.diagram.order.ordinal
  have keyOrdinal := (ordinal.mem hs₁).mem succ₁.predecessor_mem
  have stageOrdinal := (ordinal.mem hs').mem succ'.predecessor_mem
  have sameKey : key = stage' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) keyOrdinal stageOrdinal with equal | before | after
    · exact equal
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) index (rightIncreasing key stage' index index before native rightApplication)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) index (rightIncreasing stage' key index index after rightApplication native)).elim
  subst key
  have sourceCode : Rd_triple_d r index sourceCritical H := ⟨q₂, inner₂, outer₂⟩
  exact ⟨keyEdge, js_local_core_windows_query_agreement_l Z hω tX tY source target map nativeGraph
    leftIndexed.row_function rightIndexed.row_function selected nativeEntry sourceCode nativeCode⟩

/-- A row of the actual local stage table supplies the target window.
The source window is built from its Jensen successor. Its image is
identified by lookup at the transported key of the same stage table. -/
theoremₛ js_local_core_archive_window_image_from_stage_row_l
    {ω c d X R Y S k base archive cover moveLabel rowLabel moves rows
      stageTable stageTable' stageKey stageKey' parameter' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (step : Ja_step_d archive base X)
    (coverX : M.mem cover X) (moveX : M.mem moveLabel X) (rowX : M.mem rowLabel X)
    (readMoves : Js_local_core_archive_column_read_d cover archive moveLabel moves)
    (readRows : Js_local_core_archive_column_read_d cover archive rowLabel rows)
    (tableImage : Rd_entry_d stageTable stageTable' k) (keyImage : Rd_entry_d stageKey stageKey' k)
    (leftSelected : ∀ parameter,
      Js_local_core_archive_window_pair_d cover moveLabel rowLabel moves rows parameter →
        Rd_entry_d stageKey parameter stageTable)
    (rightFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) stageTable')
    (rightSelected : Rd_entry_d stageKey' parameter' stageTable') :
    ∃ parameter, Js_local_core_archive_window_pair_d cover moveLabel rowLabel moves rows parameter ∧
      Rd_entry_d parameter parameter' k := by
  obtain_dep ⟨parameter, parameterX, windows⟩ :=
    js_local_core_archive_window_pair_at_jensen_l Z step coverX moveX rowX readMoves readRows
  obtain_dep ⟨image, _, parameterEdge⟩ := map.1.1.2.2 parameter parameterX
  have entry := (map.entry_l Z hω tX tY source target keyImage parameterEdge tableImage).mp
    (leftSelected parameter windows)
  have same := rightFunction.2 stageKey' image parameter' entry rightSelected
  exact ⟨parameter, windows, same ▸ parameterEdge⟩

/-- The actual stage tables and the source Jensen successor give the two
archive-trace reads on the original member comparison. The stage-key image
and the agreement on the original selected-row queries follow. -/
theoremₛ js_local_core_original_active_queries_from_window_l
    {ω c d X R Y S k cut base bound bound' cover cover' archive archive' moveLabel rowLabel
      stageTable stageTable' stageKey stageKey' parameter'
      root root' len len' order order' models models' maps maps' moves moves'
      owners owners' rows rows' β stage stage' index : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (sourceStep : Ja_step_d archive base X)
    (boundImage : Rd_entry_d bound bound' k) (coverImage : Rd_entry_d cover cover' k)
    (covering : M.MemberSubset bound cover)
    (fixedBelow : ∀ x, M.mem x cut → Rd_entry_d x x k)
    (indexBelow : M.mem index cut)
    (moveLabelBelow : M.mem moveLabel cut) (rowLabelBelow : M.mem rowLabel cut)
    (readCoverMoves : Js_local_core_archive_column_read_d cover archive moveLabel moves)
    (readCoverRows : Js_local_core_archive_column_read_d cover archive rowLabel rows)
    (tableImage : Rd_entry_d stageTable stageTable' k) (keyImage : Rd_entry_d stageKey stageKey' k)
    (leftSelected : ∀ parameter,
      Js_local_core_archive_window_pair_d cover moveLabel rowLabel moves rows parameter →
        Rd_entry_d stageKey parameter stageTable)
    (rightFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) stageTable')
    (rightSelected : Rd_entry_d stageKey' parameter' stageTable')
    (rightWindow : Js_local_core_archive_window_pair_d cover' moveLabel rowLabel moves' rows' parameter')
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (leftIndexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows')
    (leftMoves : Js_local_core_archived_operation_column_d β bound archive moveLabel moves)
    (rightMoves : Js_local_core_archive_column_read_d bound' archive' moveLabel moves')
    (leftRows : Js_local_core_archived_operation_column_d β bound archive rowLabel rows)
    (rightRows : Js_local_core_archive_column_read_d bound' archive' rowLabel rows')
    (keep : ∃ s, M.mem s β ∧ M.SuccessorOf s stage)
    (rightIncreasing : ∀ i j l l', M.mem i j →
      Steel_indexed_application_d ω models' moves' owners' rows' i l →
      Steel_indexed_application_d ω models' moves' owners' rows' j l' → M.mem l l')
    (leftApplication : Steel_indexed_application_d ω models moves owners rows stage index)
    (rightApplication : Steel_indexed_application_d ω models' moves' owners' rows' stage' index) :
    Rd_entry_d stage stage' k ∧ ∀ a B, Rd_entry_d a a k → Rd_entry_d B B k →
      (Js_local_core_indexed_active_query_d rows stage index a B ↔
        Js_local_core_indexed_active_query_d rows' stage' index a B) := by
  have em := fixedBelow moveLabel moveLabelBelow
  have er := fixedBelow rowLabel rowLabelBelow
  obtain_dep ⟨_, windows, parameterImage⟩ :=
    js_local_core_archive_window_image_from_stage_row_l Z hω tX tY source target map sourceStep
      (map.1.1.input_mem_of_pairMember coverImage) (map.1.1.input_mem_of_pairMember em)
      (map.1.1.input_mem_of_pairMember er) readCoverMoves readCoverRows
      tableImage keyImage leftSelected rightFunction rightSelected
  obtain_dep ⟨_, _, traceCut, traceImage, moveTrace, rowTrace⟩ :=
    js_local_core_archive_trace_of_window_pair_image_l Z hω tX tY source target map sourceStep
      boundImage coverImage covering em er parameterImage windows rightWindow leftMoves.read rightMoves
      leftRows.read rightRows
  exact js_local_core_original_active_queries_from_window_trace_l Z hω tX tY source target map
    traceImage traceCut moveTrace rowTrace (fixedBelow index indexBelow) em er leftTree rightTree
    leftIndexed rightIndexed leftMoves rightMoves leftRows rightRows keep rightIncreasing
    leftApplication rightApplication

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
