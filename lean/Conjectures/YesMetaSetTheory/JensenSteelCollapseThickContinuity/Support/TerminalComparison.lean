import Conjectures.YesMetaSetTheory.JensenSteelLastRootComparison.CoverComparisonExchangeCritical
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit


/-! # 最后一个根到原比较终点的低段固定性

Jensen–Steel 5.6–5.7。沿同一张实际图作内部归纳。后继使用原交换点
约束活动超幂，极限通过原入腿代表读取像的成员。恒等末根图也包含在结论中。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_cover_limit_point_d / js_cover_limit_point_m (cut f x) in M :=
  ⟪x ∈ cut → ∀ y, Rd_entry_d(x, y, f) → esp_eq(y, x)⟫

private set_predicate Js_cover_root_fixed_d / js_cover_root_fixed_m (a G cut s) in M :=
  ⟪∀ f, It_map_d(G, a, s, f) → ∀ x ∈ cut, Rd_entry_d(x, x, f)⟫

private theoremₛ js_cover_last_root_prefix_map_l
    {ω a β T Q G E A Degrees N L D i s f : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (endMap : It_map_d G a s f) (ai : Rd_entry_d a i T) (onBranch : Rd_entry_d i s T) :
    ∃ g, It_map_d G a i g := by
  apply maps.available a i ai
  intro r ar ri different blocked
  have rs := tree.order.trans r i s ri onBranch
  rcases blocked with earlier | same | drop
  · exact different (tree.map_root a s f r endMap (Or.inl earlier) ar rs).symm
  · exact different (tree.map_root a s f r endMap (Or.inr same) ar rs).symm
  · exact different (tree.map_drop a s f r endMap drop ar rs)

/-- 每个极限代表都能从末根或末根以上读出。由原链复合，低序数的像只有
    原成员的像，再对低序数作内部成员归纳。 -/
private theoremₛ js_cover_last_root_limit_fixed_l
    {ω a β T Q G E A Degrees N L D s f cut c X R b Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (rootRow : Rd_entry_d a c Q) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetRow : Rd_entry_d s b Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S) (trans : M.TransitiveSet Y)
    (oCut : M.IsOrdinal cut) (low : M.MemberSubset cut X)
    (endMap : It_map_d G a s f) (coverage : It_limit_d T Q G s)
    (earlier : ∀ i g, M.mem i s → It_map_d G a i g → ∀ x, M.mem x cut → Rd_entry_d x x g) :
    ∀ x, M.mem x cut → Rd_entry_d x x f := by
  have asTree := tree.map_order a s f endMap
  have hs := (tree.order.bound a s asTree).2
  have emb := maps.typed a s f c X R b Y S endMap rootRow targetRow rootModel.1 target.1
  let φ : UnarySchema 2 := { code := closedₛ js_cover_limit_point_m (.bound 1) (.bound 2) .newest }
  let ρ : Env M 2 := ⟨Fin.cases cut (fun _ => f), fun _ => cut⟩
  have sat x : φ.denote ρ x ↔ Js_cover_limit_point_d cut f x := by
    simp only [φ, schema_eval, js_cover_limit_point_sat_l Z.1]
    rfl
  have fixed x (hx : M.mem x cut) y (xy : Rd_entry_d x y f) : y = x := by
    apply (sat x).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ ?_ x) hx y xy
    intro x ih
    apply (sat x).mpr
    intro hx y xy
    apply Z.1.eq_of_same_members y x
    intro z
    constructor
    · intro zy
      have zY := trans y (emb.1.1.output_mem_of_pairMember xy) z zy
      obtain_dep ⟨i, hi, onBranch, g, ig, w, wz⟩ := coverage b Y S targetRow target.1.1 z zY
      have ai : Rd_entry_d a i T := by
        rcases tree.order.chain a i s asTree onBranch with forward | backward
        · exact forward
        · have same := tree.map_root i s g a ig (Or.inr rfl) backward asTree
          subst i
          exact tree.order.refl a tree.last_root
      obtain_dep ⟨p, ap⟩ := js_cover_last_root_prefix_map_l Z tree maps endMap ai onBranch
      obtain_dep ⟨d, stageRow⟩ := (tree.model_domain i).mp (tree.order.ordinal.transitive s hs i hi)
      obtain_dep ⟨W, V, stage, _⟩ := literal i d stageRow
      have rootToStage := maps.typed a i p c X R d W V ap rootRow stageRow rootModel.1 stage.1
      have intoLimit := maps.typed i s g d W V b Y S ig stageRow targetRow stage.1 target.1
      have oldFixed := earlier i p hi ap
      have xx := oldFixed x hx
      obtain_dep ⟨y', _, xy'⟩ := intoLimit.1.1.2.2 x (rootToStage.1.1.output_mem_of_pairMember xx)
      have eq := emb.1.1.1.2 x y' y (maps.commute a i s p g f ap ig endMap x x y' xx xy') xy
      have wx := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega stage target intoLimit wz (eq ▸ xy')).mpr zy
      have wCut := oCut.transitive x hx w wx
      have image := maps.commute a i s p g f ap ig endMap w w z (oldFixed w wCut) wz
      have same := (sat w).mp (ih w wx) wCut z image
      exact same.symm ▸ wx
    · intro zx
      have zCut := oCut.transitive x hx z zx
      obtain_dep ⟨z', _, zz⟩ := emb.1.1.2.2 z (low z zCut)
      have same := (sat z).mp (ih z zx) zCut z' zz
      exact (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega rootModel target emb (same ▸ zz) xy).mp zx
  intro x hx
  obtain_dep ⟨y, _, xy⟩ := emb.1.1.2.2 x (low x hx)
  exact fixed x hx y xy ▸ xy

private theoremₛ js_cover_last_root_fixed_l
    {ω a β T Q G E A Degrees N L D h cut c X R : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (first : Js_first_exchange_d T E N) (oldRoot : M.mem h a) (exchange : Rd_entry_d h cut N)
    (oCut : M.IsOrdinal cut) (rootRow : Rd_entry_d a c Q) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset cut X) : ∀ s f, It_map_d G a s f → ∀ x, M.mem x cut → Rd_entry_d x x f := by
  let φ : UnarySchema 3 := { code := closedₛ js_cover_root_fixed_m (.bound 1) (.bound 2) (.bound 3) .newest }
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases G (fun _ => cut)), fun _ => a⟩
  have sat s : φ.denote ρ s ↔ Js_cover_root_fixed_d a G cut s := by
    simp only [φ, schema_eval, js_cover_root_fixed_sat_l Z.1]
    rfl
  suffices induction : ∀ s, (∀ i, M.mem i s → φ.denote ρ i) → φ.denote ρ s by
    exact fun s => (sat s).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ induction s)
  intro s ih
  apply (sat s).mpr
  intro f endMap
  have asTree := tree.map_order a s f endMap
  have hs := (tree.order.bound a s asTree).2
  have os := tree.order.ordinal.mem hs
  have prev i g (hi : M.mem i s) (ig : It_map_d G a i g) := (sat i).mp (ih i hi) g ig
  by_cases same : s = a
  · subst s
    have self := maps.typed a a f c X R c X R endMap rootRow rootRow rootModel.1 rootModel.1
    intro x hx
    obtain_dep ⟨y, hy, xy⟩ := self.1.1.2.2 x (low x hx)
    obtain_dep ⟨z, _, yz⟩ := self.1.1.2.2 y hy
    have eq := self.1.1.1.2 x z y (maps.commute a a a f f f endMap endMap endMap x y z xy yz) xy
    exact (self.1.2 x y y xy (eq ▸ yz)).symm ▸ xy
  have afterRoot := (tree.order.forward a s asTree).resolve_left (fun eq => same eq.symm)
  rcases os.classify Z.1 with empty | ⟨i, _, succ⟩ | limit
  · exact (empty a afterRoot).elim
  · obtain_dep ⟨k, c₀, d, b, j, p, pred, ownerRow, parentRow, targetRow, edge, move, kind⟩ :=
      steps i s hs afterRoot succ
    have ak := ((pred.2 a).mp asTree).resolve_left (fun eq => same eq.symm)
    have ks := tree.map_order k s j edge
    obtain_dep ⟨g, ag⟩ := js_cover_last_root_prefix_map_l Z tree maps endMap ak ks
    have previous := prev k g pred.1 ag
    have edgeFixed : ∀ x, M.mem x cut → Rd_entry_d x x j := by
      rcases kind with ⟨_, _, _, identity⟩ | active
      · obtain_dep ⟨W, V, parent, _⟩ := literal k d parentRow
        obtain_dep ⟨Y, S, target, _⟩ := literal s b targetRow
        have firstLeg := maps.typed a k g c X R d W V ag rootRow parentRow rootModel.1 parent.1
        have stepLeg := maps.typed k s j d W V b Y S edge parentRow targetRow parent.1 target.1
        intro x hx
        obtain_dep ⟨y, _, xy⟩ := stepLeg.1.1.2.2 x (firstLeg.1.1.output_mem_of_pairMember (previous x hx))
        exact (identity x y xy).symm ▸ xy
      · have hk : M.mem h k := (tree.order.forward a k ak).elim (fun eq => eq ▸ oldRoot)
          (fun lt => (tree.order.ordinal.mem ((tree.order.bound a k ak).2)).transitive a lt h oldRoot)
        exact js_cover_comparison_exchange_step_fixed_l Z sources literal first exchange oCut hk
          succ pred ownerRow parentRow targetRow move active
    exact fun x hx => maps.commute a k s g j f ag edge endMap x x x (previous x hx) (edgeFixed x hx)
  · obtain_dep ⟨b, targetRow⟩ := (tree.model_domain s).mp hs
    obtain_dep ⟨Y, S, target, trans⟩ := literal s b targetRow
    exact js_cover_last_root_limit_fixed_l Z tree maps literal rootRow rootModel targetRow target trans oCut low
      endMap (limits s hs afterRoot limit) prev

/-- §5.7 的原比较箭头。根排除给出根等式后，同一个原终点映射的字面
    初等性、区间无下降以及 `κ_α` 以下的逐点固定性可同时读取。 -/
theoremₛ js_cover_comparison_last_root_embedding_l
    {ω a β T Q G E A Degrees N L D h cut r t f c X R b Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (first : Js_first_exchange_d T E N) (oldRoot : M.mem h a) (exchange : Rd_entry_d h cut N)
    (oCut : M.IsOrdinal cut) (selected : r = a)
    (rootRow : Rd_entry_d r c Q) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (low : M.MemberSubset cut X)
    (targetRow : Rd_entry_d t b Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S) (endMap : It_map_d G r t f) :
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c b X Y f ∧
      (∀ i, Rd_entry_d r i T → Rd_entry_d i t T → i ≠ r → ¬ M.mem i D) ∧
      ∀ x, M.mem x cut → Rd_entry_d x x f := by
  subst r
  refine ⟨maps.typed a t f c X R b Y S endMap rootRow targetRow rootModel.1 target.1, ?_, ?_⟩
  · intro i ai it different drop
    exact different (tree.map_drop a t f i endMap drop ai it)
  · exact js_cover_last_root_fixed_l Z tree maps steps limits sources literal first oldRoot exchange oCut
      rootRow rootModel low t f endMap

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

/-! # The actual terminal embedding on the M-side comparison branch

The terminal map is constructed on the actual selected second-root branch from
that branch's no-drop evidence.  Elementarity and fixation below the exchange
cut then come from the original comparison graph and its exchange-step bounds.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Construct the actual last-root terminal map from the selected branch and
its no-drop evidence.  Root blockers are excluded by the tree order; drop
blockers are excluded by the supplied branch-wide cleanliness evidence. -/
theoremₛ js_local_core_terminal_map_readback_l
    {ω one β T Q G E A Degrees N L D t : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D) :
    ∃ f, It_map_d G one t f := by
  apply maps.available one t onBranch
  intro r oneR rT different blocked
  have ht := tree.order.bound r t rT
  have oR := tree.order.ordinal.mem ht.1
  rcases blocked with rOne | same | drop
  · rcases tree.order.forward one r oneR with eq | oneR'
    · exact different eq.symm
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) r (oR.transitive one oneR' r rOne)
  · exact different same
  · exact noDrop r oneR rT different drop

/-- The concrete terminal-map producer for Jensen--Steel 6.1.  The map is
constructed on the actual selected last-root branch; the existing last-root
comparison theorem supplies elementarity, absence of drops, and pointwise
fixation below `α`. -/
theoremₛ js_local_core_terminal_embedding_l
    {ω zero one β T Q G E A Degrees N L D α t c X R d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D) :
    ∃ f, It_map_d G one t f ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f ∧
      (∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D) ∧
      ∀ x, M.mem x α → Rd_entry_d x x f := by
  obtain_dep ⟨f, lastMap⟩ :=
    js_local_core_terminal_map_readback_l Z tree maps onBranch noDrop
  obtain_dep ⟨lastArrow, clean, lastFixed⟩ :=
    js_cover_comparison_last_root_embedding_l Z tree maps steps limits sources literal
      first second.predecessor_mem exchange oα rfl lastRootRow lastRoot low
      targetRow target lastMap
  exact ⟨f, lastMap, lastArrow, clean, lastFixed⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
