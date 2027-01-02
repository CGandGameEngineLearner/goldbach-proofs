import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.StackNonuniversalBirthArchiveMembership
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.WeakAnswerTreeSyntax


/-! # Jensen–Steel 4.24 Claim 2 的原候选登记 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原末序列在宏索引 `i` 的规范四元组。被动列及主动顶列都取自 `G`。 -/
set_predicate Js_stack_birth_prefix_d / js_stack_birth_prefix_m (G i r) in M
    using (ZF.modelsKP Z), Z.1 :=
  ⟪∃ V η P T, Rd_quad_d(r, V, η, P, T) ∧ Ja_value_d(G, i, V) ∧
    KP.ord0_sat_l(η) ∧ Ra_height_d(η, V) ∧
    (∀ p, p ∈ P ↔ p ∈ G ∧ Je_seq_index_below_d(p, η)) ∧
    (∀ p, p ∈ T ↔ p ∈ G ∧ ∃ k F, Rd_triple_d(p, η, k, F))⟫

/-- 用内部替代在给定的宏索引集合上构造原四元组表及其值域。 -/
theoremₛ js_stack_birth_prefix_enumeration_l (G n : M.Domain) :
    ∃ pool F, M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) pool F ∧ Fn0_d n pool F ∧
      ∀ i r, Rd_entry_d i r F ↔ M.mem i n ∧ Js_stack_birth_prefix_d G i r := by
  obtainₛ pool, range, F, fn, read :=
    ⟪i ∈ n ↦ r | Js_stack_birth_prefix_d(G, i, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i _
    obtain_dep ⟨V, level⟩ := ja_value_exists_l (ZF.models_kpi_l Z) G i
    obtain_dep ⟨η, oη, height⟩ := KP.ordinal_part_l (ZF.modelsKP Z) (ja_value_trans_l (ZF.models_kpi_l Z) level)
    obtainₛ P, passive := ⟪p ∈ G | Je_seq_index_below_d(p, η)⟫ using (kp_pair_l (ZF.modelsKP Z))
    obtainₛ T, top := ⟪p ∈ G | ∃ k F, Rd_triple_d(p, η, k, F)⟫ using (kp_pair_l (ZF.modelsKP Z))
    obtain_dep ⟨r, code⟩ := rd_quad_exists_l (ZF.modelsKP Z) V η P T
    exact ⟨r, V, η, P, T, code, level, oη, height, passive, top⟩
  case unique =>
    intro i _ r r' h h'
    obtain_dep ⟨V, η, P, T, code, level, _, height, passive, top⟩ := h
    obtain_dep ⟨V', η', P', T', code', level', _, height', passive', top'⟩ := h'
    have sameV := ja_value_unique_l (ZF.models_kpi_l Z) level' level
    subst V'
    have sameHeight := Z.1.eq_of_same_members η' η fun x => (height' x).trans (height x).symm
    subst η'
    have samePassive := Z.1.eq_of_same_members P' P fun x => (passive' x).trans (passive x).symm
    have sameTop := Z.1.eq_of_same_members T' T fun x => (top' x).trans (top x).symm
    subst P' T'
    obtain_dep ⟨p, pair, q, tail, head⟩ := code
    obtain_dep ⟨p', pair', q', tail', head'⟩ := code'
    have samePair := (kp_pair_l (ZF.modelsKP Z)).unique pair' pair
    subst p'
    have sameTail := (kp_pair_l (ZF.modelsKP Z)).unique tail' tail
    subst q'
    exact (kp_pair_l (ZF.modelsKP Z)).unique head head'
  have allValues : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) pool F :=
    fun r => (range r).trans (exists_congr fun i => (read i r).symm)
  exact ⟨pool, F, allValues, fn0_of_function_l (ZF.modelsKP Z) fn, read⟩

/-- 第一投影和生成整个候选的第一壳可用于对象语言分离。 -/
private set_predicate Js_stack_birth_archive_core_d / js_stack_birth_archive_core_m (ω Ω V P) in M
    using (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)), Z.1 :=
  ⟪∃ Q d W q, Ra_cut_d(P, V, Q) ∧ Spred_d(d, V, Q, W) ∧
    Ra_pr1_d(ω, d, V, Ω) ∧ Ra_generated_d(ω, P, V, Ω, q)⟫

private theoremₛ js_stack_birth_archive_core_iff_l {ω Ω i V P : M.Domain}
    (oi : M.IsOrdinal i) (level : Ja_value_d P i V) :
    Js_stack_birth_archive_core_d Z ω Ω V P ↔
      ∃ Q d W q j, Ra_cut_d P V Q ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d V Q W ∧
        Ra_pr1_d (ZF.modelsKP Z) ω d V Ω ∧ Ra_c1_d (ZF.modelsKP Z) ω Q i V Ω q V V Q j i := by
  constructor
  · rintro ⟨Q, d, W, q, cut, pred, proj, generated⟩
    obtain_dep ⟨Q', β, L, S, cut', oβ, order, seed, hull⟩ := generated
    have same := ra_cut_unique_l Z.1 cut' cut
    subst Q'
    obtain_dep ⟨j, map, identity⟩ := spred_s1_identity_l (ZF.modelsKP Z) pred
    have self x (hx : M.mem x V) : Rd_entry_d x x j := (identity x x).mpr ⟨hx, rfl⟩
    have collapse : Mc_iso_d V V j := by
      refine ⟨⟨fn0_of_function_l (ZF.modelsKP Z) map.inject.1, fun x hx => ⟨x, self x hx⟩, ?_⟩, map.inject.2⟩
      intro a b x y ax by'
      rw [← ((identity a x).mp ax).2, ← ((identity b y).mp by').2]
    have inverse x y : M.PairMember (kp_pair_l (ZF.modelsKP Z)) y x j ↔ Rd_entry_d x y j := by
      constructor
      · intro yx
        obtain ⟨hy, eq⟩ := (identity y x).mp yx
        exact (identity x y).mpr ⟨eq ▸ hy, eq.symm⟩
      · intro xy
        obtain ⟨hx, eq⟩ := (identity x y).mp xy
        exact (identity y x).mpr ⟨eq ▸ hx, eq.symm⟩
    have trace y : M.mem y Q ↔ ∃ x, M.mem x Q ∧ Rd_entry_d x y j := by
      exact ⟨fun hy => ⟨y, hy, self y (cut.1 y hy).1⟩,
        fun ⟨x, hx, xy⟩ => ((identity x y).mp xy).2 ▸ hx⟩
    exact ⟨Q, d, W, q, j, cut, pred, proj, ⟨⟨S, β, L, seed, oβ, order, hull⟩,
      ⟨oi, ja_value_trace_l (ZF.models_kpi_l Z) oi level cut, fun _ hx => hx⟩, ⟨j, collapse, inverse, trace⟩,
      ⟨d, W, d, W, pred, pred, map⟩, collapse.bijection_l (ZF.modelsKP Z),
      fun x hx => self x (hull.1 x ((seed x).mpr (Or.inl hx)))⟩⟩
  · rintro ⟨Q, d, W, q, j, cut, pred, proj, core⟩
    obtain_dep ⟨S, β, L, seed, oβ, order, hull⟩ := core.hull
    exact ⟨Q, d, W, q, cut, pred, proj, Q, β, L, S, cut, oβ, order, seed, hull⟩

private set_predicate Js_stack_birth_archive_response_d / js_stack_birth_archive_response_m
    (ω D A Ψ) in M using Z, Z.1 :=
  ⟪Fn0_d(D, A, Ψ) ∧ ∀ t B, rd_entry0_sat_l(t, B, Ψ) →
    ∃ s T Q J, Rd_quad_d(t, s, T, Q, J) ∧ KP.limit0_sat_l(s) ∧
      (∃ e, Co_inj0_d(s, ω, e)) ∧ it_wf_branch_sat_l(ω, s, T, Q, J, B)⟫

private theoremₛ js_stack_birth_archive_response_iff_l {ω D A Ψ : M.Domain} :
    Js_stack_birth_archive_response_d Z ω D A Ψ ↔
      Js_stack_countable_limit_responses_d Z ω D A Ψ := by
  constructor
  · rintro ⟨fn, positions⟩
    refine ⟨fn, fun t B edge => ?_⟩
    obtain_dep ⟨s, T, Q, J, code, limit, ⟨e, inj⟩, branch⟩ := positions t B edge
    exact ⟨s, T, Q, J, code, limit, ⟨e, (co_inj0_iff_l (ZF.modelsKP Z)).mp inj⟩, branch⟩
  · rintro ⟨fn, positions⟩
    refine ⟨fn, fun t B edge => ?_⟩
    obtain_dep ⟨s, T, Q, J, code, limit, ⟨e, inj⟩, branch⟩ := positions t B edge
    exact ⟨s, T, Q, J, code, limit, ⟨e, (co_inj0_iff_l (ZF.modelsKP Z)).mpr inj⟩, branch⟩

/-- 一个新增档案行在原末序列的索引处有第一核与全部原合法位置的良基应答。 -/
set_predicate Js_stack_birth_archive_at_d / js_stack_birth_archive_at_m
    (ω Ω G R Legal F r) in M using Z, Z.1 :=
  ⟪∃ i V η P T, rd_entry0_sat_l(i, r, F) ∧ Rd_quad_d(r, V, η, P, T) ∧
    (∃ h ∈ i, Ja_value_d(G, h, R)) ∧ Js_stack_birth_archive_core_d(ω, Ω, V, P) ∧
    ∃ D A Ψ, (∀ t, t ∈ D ↔ rd_entry0_sat_l(r, t, Legal)) ∧
      Js_stack_birth_archive_response_d(ω, D, A, Ψ)⟫

/-- `Legal` 按候选码给出原合法位置。`C` 保存先前档案及满足应答条件的原行。 -/
structure Js_stack_birth_registry_d (ω Ω G n R Legal C₀ F C : M.Domain) : Prop where
  prefixes : ∀ i r, Rd_entry_d i r F ↔ M.mem i n ∧ Js_stack_birth_prefix_d G i r
  archive : ∀ r, M.mem r C ↔ M.mem r C₀ ∨ Js_stack_birth_archive_at_d Z ω Ω G R Legal F r

/-- 从原末序列的宏索引枚举构造内部档案。分离出的新增行保持原码和原索引。 -/
theoremₛ js_stack_birth_registry_l (ω Ω G n R Legal C₀ : M.Domain) :
    ∃ C F, Js_stack_birth_registry_d Z ω Ω G n R Legal C₀ F C ∧ M.MemberSubset C₀ C := by
  obtain_dep ⟨pool, F, range, _, prefixes⟩ := js_stack_birth_prefix_enumeration_l Z G n
  obtainₛ fresh, read := ⟪r ∈ pool | Js_stack_birth_archive_at_d(ω, Ω, G, R, Legal, F, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ C, union := ⟪C₀ ∪ fresh⟫ using (kp_pair_l (ZF.modelsKP Z))
  have freshRead r : M.mem r fresh ↔ Js_stack_birth_archive_at_d Z ω Ω G R Legal F r := by
    refine (read r).trans ⟨And.right, fun entry => ⟨?_, entry⟩⟩
    obtain_dep ⟨i, _, _, _, _, hit, _⟩ := entry
    exact (range r).mpr ⟨i, hit⟩
  exact ⟨C, F, ⟨prefixes, fun r => (union r).trans (or_congr Iff.rfl (freshRead r))⟩,
    fun r hr => (union r).mpr (Or.inl hr)⟩

include Z in
private theoremₛ js_stack_birth_level_iff_l
    {G P i V η : M.Domain} (oi : M.IsOrdinal i) (height : Ra_height_d η V)
    (indexed : Je_seq_indexed_d G) (passive : Je_seq_passive_cut_d G η P) :
    Ja_value_d G i V ↔ Ja_value_d P i V := by
  have agrees (tr : M.TransitiveSet V) p (hp : M.mem p V) : M.mem p G ↔ M.mem p P := by
    refine ⟨fun pG => ?_, fun pP => ((passive p).mp pP).1⟩
    obtain_dep ⟨i, k, F, oi, tag⟩ := indexed p pG
    have iV : M.mem i V := by
      obtain_dep ⟨_, _, pair⟩ := tag
      exact (pair.mem_l M tr hp).1
    exact (passive p).mpr ⟨pG, i, (height i).mpr ⟨iV, oi⟩, k, F, tag⟩
  exact ⟨fun level => ja_value_congr_l (ZF.models_kpi_l Z) oi level (agrees (ja_value_trans_l (ZF.models_kpi_l Z) level)),
    fun level => ja_value_congr_l (ZF.models_kpi_l Z) oi level (fun p hp => (agrees (ja_value_trans_l (ZF.models_kpi_l Z) level) p hp).symm)⟩

/-- 原出生宏索引给出同一个候选码及其在档案中的成员证明。 -/
theoremₛ Js_stack_birth_registry_d.register_l
    {ω Ω G n N R Legal C₀ F C i V r η P T D A Ψ : M.Domain}
    (registry : Js_stack_birth_registry_d Z ω Ω G n R Legal C₀ F C)
    (on : M.IsOrdinal n) (last : Ja_value_d G n N) (indexed : Je_seq_indexed_d G)
    (candidate : Js_stack_birth_archive_candidate_d Z ω Ω G N R i V r η P T)
    (positions : ∀ t, M.mem t D ↔ Rd_entry_d r t Legal)
    (responses : Js_stack_countable_limit_responses_d Z ω D A Ψ) :
    Rd_entry_d i r F ∧ M.mem r C := by
  obtain_dep ⟨Q, d, W, q, j, cut, pred, proj, core⟩ := candidate.firstCore
  have oi := core.level.1
  have native := (js_stack_birth_level_iff_l Z oi candidate.height indexed candidate.passive).mpr candidate.level
  have inn := ra_level_lt_l (ZF.models_kpi_l Z) on oi last native candidate.inLast
  have row := (registry.prefixes i r).mpr ⟨inn, V, η, P, T, candidate.code, native,
    candidate.ordinal, candidate.height, candidate.passive, candidate.top⟩
  have sound := (js_stack_birth_archive_core_iff_l Z oi candidate.level).mpr
    ⟨Q, d, W, q, j, cut, pred, proj, core⟩
  have response := (js_stack_birth_archive_response_iff_l Z).mpr responses
  exact ⟨row, (registry.archive r).mpr (Or.inr
    ⟨i, V, η, P, T, row, candidate.code, candidate.extendsRoot, sound, D, A, Ψ, positions, response⟩)⟩

private theoremₛ Js_stack_birth_registry_d.read_prefix_l
    {ω Ω G n R Legal C₀ F C i r V η P T : M.Domain}
    (registry : Js_stack_birth_registry_d Z ω Ω G n R Legal C₀ F C)
    (row : Rd_entry_d i r F) (code : Rd_quad_d r V η P T) :
    M.mem i n ∧ Ja_value_d G i V ∧ M.IsOrdinal η ∧ Ra_height_d η V ∧
      Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η T := by
  obtain_dep ⟨inn, V', η', P', T', code', level, ord, height, passive, top⟩ :=
    (registry.prefixes i r).mp row
  obtain ⟨rfl, rfl, rfl, rfl⟩ := code'.unique_l code
  exact ⟨inn, level, ord, height, passive, top⟩

/-- 从新增行读回原候选和覆盖全部原合法位置的实际良基应答。 -/
theoremₛ Js_stack_birth_registry_d.read_registered_l
    {ω Ω G n N R Legal C₀ F C r : M.Domain}
    (registry : Js_stack_birth_registry_d Z ω Ω G n R Legal C₀ F C)
    (on : M.IsOrdinal n) (last : Ja_value_d G n N) (indexed : Je_seq_indexed_d G)
    (registered : Js_stack_birth_archive_at_d Z ω Ω G R Legal F r) :
    ∃ i V η P T D A Ψ, Rd_entry_d i r F ∧
      Js_stack_birth_archive_candidate_d Z ω Ω G N R i V r η P T ∧
      (∀ t, M.mem t D ↔ Rd_entry_d r t Legal) ∧ Js_stack_countable_limit_responses_d Z ω D A Ψ := by
  obtain_dep ⟨i, V, η, P, T, row, code, extendsRoot, sound, D, A, Ψ, positions, response⟩ := registered
  obtain ⟨inn, level, ord, height, passive, top⟩ := registry.read_prefix_l Z row code
  have oi := on.mem inn
  have native := (js_stack_birth_level_iff_l Z oi height indexed passive).mp level
  exact ⟨i, V, η, P, T, D, A, Ψ, row,
    ⟨extendsRoot, ja_value_mem_l (ZF.models_kpi_l Z) inn level last, ord, height, native, passive, top, code,
      (js_stack_birth_archive_core_iff_l Z oi native).mp sound⟩,
    positions, (js_stack_birth_archive_response_iff_l Z).mp response⟩

/-- 先前档案经原比较识别为 `G` 的候选。旧行的第一投影和原四元组一并保留。 -/
def Js_stack_birth_prior_rows_d (ω Ω G n C₀ : M.Domain) : Prop :=
  ∀ {r V η P T}, M.mem r C₀ → Rd_quad_d r V η P T → ∃ i Q d S, M.mem i n ∧
    Js_stack_birth_prefix_d G i r ∧
    Ra_cut_d P V Q ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d V Q S ∧ Ra_pr1_d (ZF.modelsKP Z) ω d V Ω

/-- Claim 1 的末行读数把旧候选放到此次登记使用的同一宏索引。 -/
theoremₛ js_stack_birth_prior_rows_of_last_read_l
    {ω Ω G n N C₀ : M.Domain}
    (on : M.IsOrdinal n) (last : Ja_value_d G n N) (indexed : Je_seq_indexed_d G)
    (aligned : ∀ {r V η P T}, M.mem r C₀ → Rd_quad_d r V η P T →
      M.mem V N ∧ Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η T)
    (layers : ∀ {r V η P T}, M.mem r C₀ → Rd_quad_d r V η P T →
      M.IsOrdinal η ∧ Ra_height_d η V ∧ Ra_level_d P V)
    (projectum : ∀ {r V η P T}, M.mem r C₀ → Rd_quad_d r V η P T →
      ∃ Q d S, Ra_cut_d P V Q ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d V Q S ∧ Ra_pr1_d (ZF.modelsKP Z) ω d V Ω) :
    Js_stack_birth_prior_rows_d Z ω Ω G n C₀ := by
  intro r V η P T hr code
  obtain ⟨vN, passive, top⟩ := aligned hr code
  obtain_dep ⟨oη, height, i, oi, level⟩ := layers hr code
  have native := (js_stack_birth_level_iff_l Z oi height indexed passive).mpr level
  have inn := ra_level_lt_l (ZF.models_kpi_l Z) on oi last native vN
  obtain_dep ⟨Q, d, S, cut, pred, proj⟩ := projectum hr code
  exact ⟨i, Q, d, S, inn, ⟨V, η, P, T, code, native, oη, height, passive, top⟩, cut, pred, proj⟩

private theoremₛ Js_stack_birth_registry_d.projectum_row_l
    {ω Ω G n N R Legal C₀ F C r V η P T : M.Domain}
    (registry : Js_stack_birth_registry_d Z ω Ω G n R Legal C₀ F C)
    (on : M.IsOrdinal n) (last : Ja_value_d G n N) (indexed : Je_seq_indexed_d G)
    (prior : Js_stack_birth_prior_rows_d Z ω Ω G n C₀) (hr : M.mem r C)
    (code : Rd_quad_d r V η P T) :
    ∃ i Q d S, Rd_entry_d i r F ∧
      Ra_cut_d P V Q ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d V Q S ∧ Ra_pr1_d (ZF.modelsKP Z) ω d V Ω := by
  rcases (registry.archive r).mp hr with old | registered
  · obtain_dep ⟨i, Q, d, S, inn, originalRow, cut, pred, proj⟩ := prior old code
    exact ⟨i, Q, d, S, (registry.prefixes i r).mpr ⟨inn, originalRow⟩, cut, pred, proj⟩
  · obtain_dep ⟨i, V', η', P', T', _, _, _, row, candidate, _, _⟩ :=
      registry.read_registered_l Z on last indexed registered
    obtain ⟨rfl, rfl, rfl, rfl⟩ := candidate.code.unique_l code
    obtain_dep ⟨Q, d, S, _, _, cut, pred, proj, _⟩ := candidate.firstCore
    exact ⟨i, Q, d, S, row, cut, pred, proj⟩

/-- 并栈的宏索引是已登记层索引的并。有最高候选时，读回仍给出该候选的载体。 -/
theoremₛ js_stack_birth_registry_union_l
    {ω Ω F N Rrel G n R Legal C₀ Enum C lam : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω F N Rrel)
    (next : Js_internal_cardinal_successor_d Z N Ω lam)
    (on : M.IsOrdinal n) (last : Ja_value_d G n N)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) G n) (indexed : Je_seq_indexed_d G)
    (registry : Js_stack_birth_registry_d Z ω Ω G n R Legal C₀ Enum C)
    (prior : Js_stack_birth_prior_rows_d Z ω Ω G n C₀) :
    ∃ U b δ E, M.IsOrdinal b ∧ M.IsOrdinal δ ∧ Ja_value_d G b U ∧ Ra_height_d δ U ∧
      Je_seq_passive_cut_d G δ E ∧ M.MemberSubset δ lam ∧
      ∀ x, M.mem x U ↔ ∃ r V η P T, M.mem r C ∧ Rd_quad_d r V η P T ∧ M.mem x V := by
  obtainₛ b, read := ⟪j ∈ n | ∃ r ∈ C, ∃ i, rd_entry0_sat_l(i, r, Enum) ∧ j ∈ i⟫ using (kp_pair_l (ZF.modelsKP Z))
  have boundIndex {i r : M.Domain} (row : Rd_entry_d i r Enum) : M.mem i n :=
    ((registry.prefixes i r).mp row).1
  have into {i r : M.Domain} (hr : M.mem r C) (row : Rd_entry_d i r Enum) :
      M.MemberSubset i b := fun j ji =>
    (read j).mpr ⟨on.transitive i (boundIndex row) j ji, r, hr, i, row, ji⟩
  have ob : M.IsOrdinal b := KP.ordinal_of_transitive_l (ZF.modelsKP Z) (by
    intro j hj k kj
    obtain_dep ⟨_, r, hr, i, row, ji⟩ := (read j).mp hj
    exact into hr row k ((on.mem (boundIndex row)).transitive j ji k kj))
      (fun j hj => on.mem ((read j).mp hj).1)
  obtain_dep ⟨U, stack⟩ := ja_value_exists_l (ZF.models_kpi_l Z) G b
  obtain_dep ⟨δ, oδ, height⟩ := KP.ordinal_part_l (ZF.modelsKP Z) (ja_value_trans_l (ZF.models_kpi_l Z) stack)
  obtainₛ E, passive := ⟪p ∈ G | Je_seq_index_below_d(p, δ)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have members x : M.mem x U ↔
      ∃ r V η P T, M.mem r C ∧ Rd_quad_d r V η P T ∧ M.mem x V := by
    constructor
    · intro xU
      obtain_dep ⟨j, jb, X, jLevel, Y, step, xY⟩ := (ja_value_equation_l (ZF.models_kpi_l Z) stack x).mp xU
      obtain_dep ⟨_, r, hr, i, row, ji⟩ := (read j).mp jb
      obtain_dep ⟨_, V, η, P, T, code, level, _, _, _, _⟩ := (registry.prefixes i r).mp row
      exact ⟨r, V, η, P, T, hr, code, (ja_value_equation_l (ZF.models_kpi_l Z) level x).mpr ⟨j, ji, X, jLevel, Y, step, xY⟩⟩
    · rintro ⟨r, V, η, P, T, hr, code, xV⟩
      obtain_dep ⟨i, _, _, _, row, _⟩ := registry.projectum_row_l Z on last indexed prior hr code
      have level := (registry.read_prefix_l Z row code).2.1
      exact ja_value_mono_l (ZF.models_kpi_l Z) (into hr row) level stack x xV
  obtain_dep ⟨oLam, _, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z source next
  refine ⟨U, b, δ, E, ob, oδ, stack, height, passive, ?_, members⟩
  intro x xδ
  obtain ⟨xU, ox⟩ := (height x).mp xδ
  obtain_dep ⟨r, V, η, P, T, hr, code, xV⟩ := (members x).mp xU
  obtain_dep ⟨i, Q, d, S, row, cut, pred, proj⟩ := registry.projectum_row_l Z on last indexed prior hr code
  obtain ⟨inn, level, oη, vHeight, vPassive, _⟩ := registry.read_prefix_l Z row code
  have oi := on.mem inn
  have pLevel := (js_stack_birth_level_iff_l Z oi vHeight indexed vPassive).mp level
  obtain_dep ⟨ρ, actual, covered⟩ := ra_pr1_exists_l Z source.omega pred (ja_value_trans_l (ZF.models_kpi_l Z) level)
  have low : M.MemberSubset Ω V := Ra_pr1_d.unique_l (ZF.modelsKP Z) actual proj ▸ covered
  obtain_dep ⟨D, missing, query⟩ := proj.2.1
  obtain_dep ⟨ηLam, _, _, _, _, _⟩ := js_stack_candidate_first_omission_bound_l Z source next on last
    acceptable indexed (ja_value_mem_l (ZF.models_kpi_l Z) inn level last) oη ⟨i, oi, pLevel⟩
    vHeight vPassive cut pred low query missing
  exact oLam.transitive η ηLam x ((vHeight x).mpr ⟨xV, ox⟩)

/-- 第 126 轮应答图经过原索引登记，原并栈成员公式读取同一个出生候选。 -/
theoremₛ js_stack_nonuniversal_successor_cut_of_birth_registry_l
    {ω Ω F N Rrel G n C E U b δ lam R C₀ Legal Enum : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω F N Rrel)
    (next : Js_internal_cardinal_successor_d Z N Ω lam)
    (on : M.IsOrdinal n) (last : Ja_value_d G n N)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) G n) (indexed : Je_seq_indexed_d G)
    (cardinalΩ : ∀ ξ f, M.mem ξ Ω → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ξ Ω)
    (base : Ra_level_d G R) (rU : M.MemberSubset R U)
    (ob : M.IsOrdinal b) (oδ : M.IsOrdinal δ)
    (stack : Ja_value_d G b U) (height : Ra_height_d δ U) (ΩU : M.mem Ω U)
    (passive : Je_seq_passive_cut_d G δ E) (bound : M.MemberSubset δ lam)
    (registry : Js_stack_birth_registry_d Z ω Ω G n R Legal C₀ Enum C)
    (copiesAndReplies : ∀ {root i V r η P T : M.Domain}, Smem_d (kp_pair_l (ZF.modelsKP Z)) root N Rrel →
      Js_stack_birth_archive_candidate_d Z ω Ω G N R i V r η P T →
      ∃ D D' H Fcopy Freply, (∀ t, M.mem t D ↔ Rd_entry_d r t Legal) ∧
        Js_stack_countable_prefix_replies_d Z ω root D D' H Fcopy Freply)
    (members : ∀ x, M.mem x U ↔
      ∃ r V η P T, M.mem r C ∧ Rd_quad_d r V η P T ∧ M.mem x V) :
    ∃ β L, M.mem β n ∧ M.mem L N ∧ M.IsLimitOrdinal β ∧
      Ja_value_d G β L ∧ Ra_height_d lam L ∧ U = L ∧ δ = lam ∧ Je_seq_passive_cut_d G lam E := by
  refine js_stack_nonuniversal_successor_cut_of_limit_replies_l Z source next on last
    acceptable indexed cardinalΩ base rU ob oδ stack height ΩU passive bound
    (fun r t => Rd_entry_d r t Legal) copiesAndReplies ?_ members
  intro i V r η P T D A Ψ candidate positions response
  exact ⟨r, (registry.register_l Z on last indexed candidate positions response).2, candidate.code⟩

/-- 由原末序列、原策略应答和旧档案构造该比较使用的档案与并栈，再读出后继截点。 -/
theoremₛ js_stack_nonuniversal_successor_cut_of_constructed_archive_l
    {ω Ω F N Rrel G n lam R C₀ Legal : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω F N Rrel)
    (next : Js_internal_cardinal_successor_d Z N Ω lam)
    (on : M.IsOrdinal n) (last : Ja_value_d G n N)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) G n) (indexed : Je_seq_indexed_d G)
    (cardinalΩ : ∀ ξ f, M.mem ξ Ω → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ξ Ω)
    (base : Ra_level_d G R)
    (aligned : ∀ {r V η P T}, M.mem r C₀ → Rd_quad_d r V η P T →
      M.mem V N ∧ Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η T)
    (layers : ∀ {r V η P T}, M.mem r C₀ → Rd_quad_d r V η P T →
      M.IsOrdinal η ∧ Ra_height_d η V ∧ Ra_level_d P V)
    (projectum : ∀ {r V η P T}, M.mem r C₀ → Rd_quad_d r V η P T →
      ∃ Q d S, Ra_cut_d P V Q ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d V Q S ∧ Ra_pr1_d (ZF.modelsKP Z) ω d V Ω)
    (seed : ∃ r V η P T, M.mem r C₀ ∧ Rd_quad_d r V η P T ∧ M.MemberSubset R V ∧ M.mem Ω V)
    (copiesAndReplies : ∀ {root i V r η P T : M.Domain}, Smem_d (kp_pair_l (ZF.modelsKP Z)) root N Rrel →
      Js_stack_birth_archive_candidate_d Z ω Ω G N R i V r η P T →
      ∃ D D' H Fcopy Freply, (∀ t, M.mem t D ↔ Rd_entry_d r t Legal) ∧
        Js_stack_countable_prefix_replies_d Z ω root D D' H Fcopy Freply) :
    ∃ C Enum U b E β, Js_stack_birth_registry_d Z ω Ω G n R Legal C₀ Enum C ∧
      M.MemberSubset C₀ C ∧ M.IsOrdinal b ∧ Ja_value_d G b U ∧
      (∀ x, M.mem x U ↔ ∃ r V η P T, M.mem r C ∧ Rd_quad_d r V η P T ∧ M.mem x V) ∧
      M.mem β n ∧ M.mem U N ∧ M.IsLimitOrdinal β ∧ Ja_value_d G β U ∧
      Ra_height_d lam U ∧ Je_seq_passive_cut_d G lam E := by
  have prior : Js_stack_birth_prior_rows_d Z ω Ω G n C₀ := by
    intro r V η P T hr code
    exact js_stack_birth_prior_rows_of_last_read_l Z on last indexed aligned layers projectum hr code
  obtain_dep ⟨C, Enum, registry, retained⟩ := js_stack_birth_registry_l Z ω Ω G n R Legal C₀
  obtain_dep ⟨U, b, δ, E, ob, oδ, stack, height, passive, bound, members⟩ :=
    js_stack_birth_registry_union_l Z source next on last acceptable indexed registry prior
  obtain_dep ⟨r, V, η, P, T, hr, code, rV, ΩV⟩ := seed
  have vU x (hx : M.mem x V) : M.mem x U :=
    (members x).mpr ⟨r, V, η, P, T, retained r hr, code, hx⟩
  have rU : M.MemberSubset R U := fun x hx => vU x (rV x hx)
  obtain_dep ⟨β, L, βn, LN, limit, lev, vHeight, same, _, cut⟩ :=
    js_stack_nonuniversal_successor_cut_of_birth_registry_l Z source next on last acceptable indexed
      cardinalΩ base rU ob oδ stack height (vU Ω ΩV) passive bound registry copiesAndReplies members
  subst L
  exact ⟨C, Enum, U, b, E, β, registry, retained, ob, stack, members, βn, LN, limit, lev, vHeight, cut⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
