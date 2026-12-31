import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverCountableBadTreeMeasuredTruth
import Conjectures.YesMetaSetTheory.JensenSteelOriginalParameterFormulaTests.CoverCountableFormulaEnvironments
import Conjectures.YesMetaSetTheory.JensenSteelCountableRepresentativeProjectionTable.CoverCountableRepresentativeProjectionTable

/-! # §5.22 坏树查询行与源赋值槽方程

本模块处理 `js_cover_countable_derived_measure_signed_los_row_l` 的 `queryRead` 前提。

`Pe_assign_d I ω D X R env f v` 只断言 `f` 含有 `ω` 上由 `env` 给出的逐点像
`i ↦ g_i(v)`；它对 `f` 的其它成员不作任何限制。因此该前提对 `f` 单调，而
`Jcf_candidate_env_d W Compat r v f` 由 `Compat` 的单值性唯一确定 `f`。本模块把这一
冲突写成可编译的反驳定理：只要 `D` 中有一个候选，原样的 `queryRead` 前提即不可满足。

同时本模块给出两项正面内容：

* `js_cover_countable_bad_tree_query_row_l`：由原代表投影行（`readCompat`）读回
  候选环境的槽方程 `Rd_entry_d i x fenv ↔ …`；
* `jbqa_source_row_l`：按图复合构造源内求值行 `v ↦ h (v ∘ q)`，并证明其逐点读法。

最后把原有限槽及填充槽的求值接到有类型的赋值域上，应用同一派生测度的有符号 Łoś 方程。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 有序对成员对关系集合单调。 -/
theoremₛ jbqa_pair_member_mono_l {a b F G : M.Domain} (sub : M.MemberSubset F G)
    (h : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b F) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b G := by
  obtain_dep ⟨q, hq, hqf⟩ := h
  exact ⟨q, hq, sub q hqf⟩

/-- `Pe_assign_d` 只读取 `f` 中的有序对成员，故对 `f` 单调。 -/
theoremₛ jbqa_pe_assign_mono_l {b D X R a f f' p : M.Domain}
    (h : Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) b D X R a f p) (sub : M.MemberSubset f f') :
    Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) b D X R a f' p := by
  intro i hi
  obtain_dep ⟨g, x, hg, hfun, hval, hx⟩ := h i hi
  exact_pack ⟨g, x, hg, hfun, hval, jbqa_pair_member_mono_l Z sub hx⟩

/-- 若 `queryRead` 成立，则任何严格超集 `g ⊇ f`（`f ∈ g`）都与 `f` 给出同一候选环境，
而候选环境由 `Compat` 唯一确定，于是 `f ∈ f`，与基础公理矛盾。 -/
theoremₛ jbqa_query_read_strict_superset_l
    {ω D X R env W E Compat r v f g : M.Domain}
    (hv : M.mem v D)
    (read : ∀ v f, M.mem v D →
      (Jcf_candidate_env_d W Compat r v f ↔ Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env f v))
    (compatible : Fn0_d W E Compat)
    (candidate : Jcf_candidate_env_d W Compat r v f)
    (sub : M.MemberSubset f g) (loop : M.mem f g) : False := by
  have assign : Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env f v := (read v f hv).mp candidate
  have assign' : Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env g v := jbqa_pe_assign_mono_l Z assign sub
  have candidate' : Jcf_candidate_env_d W Compat r v g := (read v g hv).mpr assign'
  have same : f = g := jcf_candidate_env_unique_l Z compatible candidate candidate'
  have self : M.mem f f :=
    Eq.mp (congrArg (fun t => M.mem f t) same.symm) loop
  exact YesMetaZFC.SetTheory.KP.mem_irrefl_d (ZF.modelsKP Z) f self

/-- 原样的 `queryRead` 前提不可满足：模型内取 `g = f ∪ {f}` 即可。 -/
theoremₛ jbqa_query_read_impossible_l
    {ω D X R env W E Compat r v f : M.Domain}
    (hv : M.mem v D)
    (read : ∀ v f, M.mem v D →
      (Jcf_candidate_env_d W Compat r v f ↔ Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env f v))
    (compatible : Fn0_d W E Compat)
    (candidate : Jcf_candidate_env_d W Compat r v f) : False := by
  rcases YesMetaZFC.SetTheory.KP.exists_singleton (ZF.modelsKP Z) f with ⟨one, hone⟩
  rcases YesMetaZFC.SetTheory.KP.exists_unionOfTwo (ZF.modelsKP Z) f one with ⟨g, hg⟩
  exact jbqa_query_read_strict_superset_l Z hv read compatible candidate
    (fun t ht => (hg t).mpr (Or.inl ht))
    ((hg f).mpr (Or.inr ((hone f).mpr rfl)))

/-- `js_cover_countable_derived_measure_signed_los_row_l` 的 `compatible`、`candidateTotal`
与 `queryRead` 三条前提在 `D` 非空时互相矛盾，故该行定理按原样只能空真成立。 -/
theoremₛ jbqa_signed_los_row_vacuous_l
    {ω D X R env W E Compat r : M.Domain}
    (compatible : Fn0_d W E Compat)
    (candidateTotal : ∀ v, M.mem v D →
      ∃ f, M.mem f E ∧ Jcf_candidate_env_d W Compat r v f)
    (queryRead : ∀ v f, M.mem v D →
      (Jcf_candidate_env_d W Compat r v f ↔ Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env f v))
    {v : M.Domain} (hv : M.mem v D) : False := by
  obtain_dep ⟨f, _, candidate⟩ := candidateTotal v hv
  exact jbqa_query_read_impossible_l Z hv queryRead compatible candidate

/-- 原代表投影行读回候选环境的槽方程：候选环境恰好是有限赋值 `n` 在 `ω` 上的填充，
`n` 内按 `Jcf_parameter_value_d` 取值，`n` 外取基点 `u`。 -/
theoremₛ js_cover_countable_bad_tree_query_row_l
    {ω V L X f s D A Len RowParams PA PB PG PJ u R W Compat r fenv : M.Domain}
    (readCompat : ∀ w fenv, Rd_entry_d w fenv Compat ↔
      ∃ r s, KPair_d M w r s ∧ M.mem r R ∧ M.mem s D ∧
        Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f s D A Len RowParams PA PB PG PJ u r fenv)
    (candidate : Jcf_candidate_env_d W Compat r s fenv) :
    ∃ n, Rd_entry_d r n Len ∧
      ∀ i x, Rd_entry_d i x fenv ↔ M.mem i ω ∧
        ((M.mem i n ∧ Jcf_parameter_value_d ω V L X f s D A Len RowParams PA PB PG PJ r n i x) ∨
          (¬ M.mem i n ∧ x = u)) := by
  obtain_dep ⟨w, _, pair, edge⟩ := candidate
  obtain_dep ⟨r', s', pair', _, _, env⟩ := (readCompat w fenv).mp edge
  obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M pair' pair
  obtain_dep ⟨n, _, hfinite, hfill⟩ := env
  exact ⟨n, hfinite.1, fun _ _ => jcf_finite_fill_original_l Z hfinite hfill⟩

/-- 按图复合构造源内求值行。给定条目函数 `h : B → X`、投影 `q : m → ω` 与候选
`s : ω → V`，源内统一化给出 `g ∈ X` 且 `g(v) = h (v ∘ q)`；唯一性由 `Cp0_d` 的单值性
与 `h` 的单值性给出。 -/
theoremₛ jbqa_source_row_l
    {ω c X R D V m q h B : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (hD : M.mem D X)
    (hBX : M.mem B X) (hmω : M.mem m ω) (hωX : M.mem ω X) (hVX : M.mem V X)
    (hqX : M.mem q X) (hhX : M.mem h X)
    (fq : Fn0_d m ω q) (fh : Fn0_d B X h)
    (candidates : ∀ v, M.mem v D → Fn0_d ω V v)
    (ordinates : ∀ v t, M.mem v D → Cp0_d m ω V q v t → M.mem t B) :
    ∃ g, Sfun_d X D g ∧
      ∀ v t y, M.mem v D → Cp0_d m ω V q v t → Rd_entry_d t y h → Rd_entry_d v y g := by
  obtain_dep ⟨P, hPX, coords⟩ := (theory.algebra_l _ (ZF.modelsKP Z) hX hm).envelope_l hhX
  let ρ : Env M 6 := ⟨Fin.cases B (Fin.cases m (Fin.cases ω (Fin.cases V (Fin.cases q (fun _ => h))))),
    fun _ => h⟩
  let φ : BinarySchema 6 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (cp0_m (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 2) .newest)
        (rd_entry0_m .newest (.bound 1) (.bound 8))) }
  have sat v y : φ.denote ρ v y ↔ ∃ t, M.mem t B ∧ Cp0_d m ω V q v t ∧ Rd_entry_d t y h := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      cp0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  have hd : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.conj (cp0_delta_l ..) (rd_entry0_delta_l ..))
  obtain_dep ⟨g, hgX, fgP, hs⟩ := sc_uniform_source_l Z hω hX hm theory φ hd ρ
    (Fin.cases hBX (Fin.cases (hX ω hωX m hmω) (Fin.cases hωX (Fin.cases hVX
      (Fin.cases hqX (fun _ => hhX))))))
    hD hPX (fun v hv => by
      obtain_dep ⟨t, hcomp⟩ := cp0_exists_l (ZF.modelsKP Z) fq (candidates v hv)
      have htB : M.mem t B := ordinates v t hv hcomp
      obtain_dep ⟨y, _, hty⟩ := fh.2.1 t htB
      exact ⟨y, (coords t y hty).2, (sat v y).mpr ⟨t, htB, hcomp, hty⟩⟩)
  have fgX : Fn0_d D X g := fgP.retarget_l fun v y hvy => by
    obtain_dep ⟨t, _, _, hty⟩ := (sat v y).mp (hs v y hvy)
    exact (fh.bound_l hty).2
  refine ⟨g, ⟨hgX, P, hPX, fgP⟩, fun v t y hv hcomp hty => ?_⟩
  obtain_dep ⟨y', _, hvy'⟩ := fgX.2.1 v hv
  obtain_dep ⟨t', _, hcomp', hty'⟩ := (sat v y').mp (hs v y' hvy')
  have eqt : t' = t := cp0_unique_l Z.1 fq (candidates v hv) hcomp' hcomp
  have hty'' : Rd_entry_d t' y h :=
    Eq.mp (congrArg (fun u => Rd_entry_d u y h) eqt.symm) hty
  have eqy : y' = y := (fn0_function_l (ZF.modelsKP Z) fh).1.2 t' y' y hty' hty''
  exact Eq.mp (congrArg (fun u => Rd_entry_d v u g) eqy) hvy'


private set_predicate Jbqa_slot_d / jbqa_slot_m (D X W Compat r i g) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪Fn0_d(D, X, g) ∧ ∀ v ∈ D, ∀ f, Jcf_candidate_env_d(W, Compat, r, v, f) →
    ∀ x ∈ X, rd_entry0_sat_l(i, x, f) → rd_entry0_sat_l(v, x, g)⟫

/-- Collect the original projected representative functions into one source assignment.
    Only the original function and projection rows need source membership. The domain
    of each function is separated in the source, and the remaining slots use a constant. -/
theoremₛ js_cover_countable_bad_tree_source_assignment_l
    {ω c V L X R D Q S C U A Len Params RowParams
      P PA PB PG Proj PJ f u r E W Compat : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (hDX : M.mem D X)
    (hωX : M.mem ω X) (hVX : M.mem V X)
    (table : Js_countable_formula_environment_table_d
      Z ω V L X Q D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hr : M.mem r Q) (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (compatible : Fn0_d W E Compat)
    (candidateTotal : ∀ v, M.mem v D →
      ∃ a, M.mem a E ∧ Jcf_candidate_env_d W Compat r v a)
    (readCompat : ∀ w a, Rd_entry_d w a Compat ↔
      ∃ r v, KPair_d M w r v ∧ M.mem r Q ∧ M.mem v D ∧
        Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f v D A Len RowParams PA PB PG PJ u r a)
    (rowMembers : ∀ e h q, Rd_entry_d e h PG → Rd_entry_d e q PJ → M.mem h X ∧ M.mem q X) :
    ∃ env, M.mem env E ∧ Pe_repr_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env ∧
      ∀ v a, M.mem v D → Jcf_candidate_env_d W Compat r v a → Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env a v := by
  obtain_dep ⟨n, _, rn⟩ := table.lengths.2.1 r hr
  have readSlot v a (ha : Jcf_candidate_env_d W Compat r v a) i x :
      Rd_entry_d i x a ↔ M.mem i ω ∧
        ((M.mem i n ∧ Jcf_parameter_value_d ω V L X f v D A Len RowParams PA PB PG PJ r n i x) ∨
          (¬ M.mem i n ∧ x = u)) := by
    obtain_dep ⟨m, rm, read⟩ := js_cover_countable_bad_tree_query_row_l Z readCompat ha
    have eq := (fn0_function_l (ZF.modelsKP Z) table.lengths).1.2 r m n rm rn
    subst m
    exact read i x
  obtain_dep ⟨base, B, hbase, hB, baseFn, baseRead⟩ :=
    sc_constant_l Z hω hX hm theory hDX table.base
  have builds i (hi : M.mem i ω) : ∃ g, M.mem g X ∧ Jbqa_slot_d D X W Compat r i g := by
    by_cases hin : M.mem i n
    · obtain_dep ⟨p, _, rp⟩ := table.parameters.2.1 r hr
      obtain_dep ⟨a, _, ra⟩ := table.supports.2.1 r hr
      have hp := table.row_spec r n p rn rp
      obtain_dep ⟨e, he, ie⟩ := hp.2.1 i hin
      obtain_dep ⟨b, _, eb⟩ := table.entry_supports.2.1 e he
      obtain_dep ⟨T, _, eT⟩ := table.entry_tests.2.1 e he
      obtain_dep ⟨h, _, eh⟩ := table.entry_functions.2.1 e he
      obtain_dep ⟨q, _, eq⟩ := table.entry_projections.2.1 e he
      obtain_dep ⟨m, hmω, fq, qb⟩ := table.entry_projection e b T h q eb eT eh eq
      obtain_dep ⟨Dom, fh, sub⟩ := table.entry_types e b T h q eb eT eh eq
      obtain_dep ⟨hhX, hqX⟩ := rowMembers e h q eh eq
      have hDomX := sc_function_domain_mem_l Z hω hX hm theory hhX fh
      have admissible v t (hv : M.mem v D) (eval : Cp0_d m ω V q v t) : M.mem t Dom :=
        sub t (table.entry_admissible e T q m v t eT eq fq hv eval)
      obtain_dep ⟨g, sfun, graph⟩ := jbqa_source_row_l Z hω hX hm theory hDX
        hDomX hmω hωX hVX hqX hhX fq fh table.candidates admissible
      refine ⟨g, sfun.1, sfun.function_l hX, ?_⟩
      intro v hv a' candidate x _ entry
      obtain_dep ⟨_, raw | outside⟩ := (readSlot v a' candidate i x).mp entry
      · obtain_dep ⟨t, eval⟩ := cp0_exists_l (ZF.modelsKP Z) fq (table.candidates v hv)
        have ht := table.entry_admissible e T q m v t eT eq fq hv eval
        obtain_dep ⟨y, _, hy⟩ := fh.2.1 t (sub t ht)
        have native : Jcf_parameter_value_d ω V L X f v D A Len RowParams PA PB PG PJ r n i y :=
          ⟨a, p, e, b, T, h, q, m, t, ra, rn, rp, ie, eb, eT, eh, eq, hmω, fq, qb,
            table.row_cover r a n p i e b ra rn rp ie eb, hv, table.candidates v hv, eval, ht, hy⟩
        exact jcf_parameter_value_unique_l Z table native raw.2 ▸ graph v t y hv eval hy
      · exact (outside.1 hin).elim
    · refine ⟨base, hbase, baseFn.mono_target_l (hX B hB), ?_⟩
      intro v hv a candidate x _ entry
      obtain_dep ⟨_, inside | raw⟩ := (readSlot v a candidate i x).mp entry
      · exact (hin inside.1).elim
      · exact (baseRead v x).mpr ⟨hv, raw.2⟩
  have slotUnique i (hi : M.mem i ω) g g'
      (hg : Jbqa_slot_d D X W Compat r i g) (hg' : Jbqa_slot_d D X W Compat r i g') : g = g' := by
    apply hg.1.ext_l Z.1 hg'.1
    intro v hv
    obtain_dep ⟨a, ha, candidate⟩ := candidateTotal v hv
    obtain_dep ⟨x, hx, entry⟩ := ((hE a).mp ha).2.2 i hi
    exact ⟨x, hg.2 v hv a candidate x hx entry, hg'.2 v hv a candidate x hx entry⟩
  obtainₛ env, envFn, envRead := ⟪i ∈ ω ↦ g ∈ X | Jbqa_slot_d(D, X, W, Compat, r, i, g)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case bound =>
    intro i g hi hg
    obtain_dep ⟨g', hg'X, hg'⟩ := builds i hi
    exact (slotUnique i hi g g' hg hg').symm ▸ hg'X
  have repr i g (_hi : M.mem i ω) (ig : Rd_entry_d i g env) : Rf_fun_d (kp_pair_l (ZF.modelsKP Z)) X R D g := by
    have slot := ((envRead i g).mp ig).2
    have sfun := sc_function_domain_l (theory.algebra_l _ (ZF.modelsKP Z) hX hm)
      (envFn.output_mem_of_pairMember ig) slot.1
    exact (rf_fun_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hX hm hDX).mpr sfun
  refine ⟨env, (hE env).mpr envFn, repr, ?_⟩
  intro v a hv candidate i hi
  have ha : M.mem a E := by
    obtain_dep ⟨_, _, _, edge⟩ := candidate
    exact (compatible.bound_l edge).2
  obtain_dep ⟨x, hx, ix⟩ := ((hE a).mp ha).2.2 i hi
  obtain_dep ⟨g, hg, ig⟩ := envFn.2.2 i hi
  have gv := ((envRead i g).mp ig).2.2 v hv a candidate x hx ix
  exact ⟨g, x, ig, repr i g hi ig, (rf_val_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hX hm hg).mpr gv, ix⟩

/-- 仅在 `E = {}^ω X` 上把原候选环境与逐点赋值互译。
    反向利用实际候选环境的总性和两张函数图的外延性。 -/
theoremₛ jbqa_typed_query_read_l
    {ω c D X R E W Compat r env : M.Domain}
    (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X) (henv : M.mem env E)
    (candidateTotal : ∀ v, M.mem v D →
      ∃ g, M.mem g E ∧ Jcf_candidate_env_d W Compat r v g)
    (candidateAssign : ∀ v g, M.mem v D → Jcf_candidate_env_d W Compat r v g →
      Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env g v) :
    ∀ v f, M.mem v D → M.mem f E →
      (Jcf_candidate_env_d W Compat r v f ↔ Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env f v) := by
  intro v f hv hf
  refine ⟨candidateAssign v f hv, fun point => ?_⟩
  obtain_dep ⟨g, hg, row⟩ := candidateTotal v hv
  have hfFn := (hE f).mp hf
  have hgFn := (hE g).mp hg
  have agree := point.agree_right_l (kp_pair_l (ZF.modelsKP Z)) (candidateAssign v g hv row)
    (rf_ext_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hX hm) ((hE env).mp henv).1 hfFn.1 hgFn.1
  have same : f = g := hfFn.1.1.eq_of_pairMember_iff Z.1 hgFn.1.1
    (fun i x => ⟨fun h => (agree i x (hfFn.input_mem_of_pairMember h)).mp h,
      fun h => (agree i x (hgFn.input_mem_of_pairMember h)).mpr h⟩)
  exact same.symm ▸ row

/-- 原环境表的有限槽和填充槽分别从源代表 `env` 的图读回。
    只在函数空间内比较候选环境，从实际目标满足推出同一原支撑上的正负测度一结论。 -/
theoremₛ js_cover_countable_derived_measure_typed_signed_los_l
    {ω c X R D E o G p C T A z W Compat r PosTrace NegTrace
      U π seed n L K Y Pred Pred' D'
      V L₀ f₀ A₀ Len RowParams PA PB PG PJ u R₀ S₀ C₀ U₀ Params P₀ Proj : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X Pred Y Pred' π)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (uniform : Sc_uniform_d (kp_pair_l (ZF.modelsKP Z)) ω X R D)
    (hDX : M.mem D X) (closed : Rd_closed_d X)
    (imageD : Rd_entry_d D D' π) (hseedD' : M.mem seed D')
    (posIn : M.mem PosTrace X) (negIn : M.mem NegTrace X)
    (hvalue : Es_value_d (kp_pair_l (ZF.modelsKP Z)) π K L seed U) (ha : Fn0_d n L seed)
    (hD : ∀ s, M.mem s D ↔ Fn0_d n K s)
    (hG : ∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d D X g)
    (hModel : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R o G p C T)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X) (hA : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω A)
    (hz : M.mem z A) (hωX : M.mem ω X) (hVX : M.mem V X)
    (table : Js_countable_formula_environment_table_d
      Z ω V L₀ X R₀ D S₀ C₀ U₀ A₀ Len Params RowParams P₀ PA PB PG Proj PJ f₀ u)
    (hr : M.mem r R₀)
    (compatible : Fn0_d W E Compat)
    (candidateTotal : ∀ v, M.mem v D →
      ∃ f, M.mem f E ∧ Jcf_candidate_env_d W Compat r v f)
    (posRead : ∀ v, M.mem v PosTrace ↔ M.mem v D ∧
      ∃ f, Jcf_candidate_env_d W Compat r v f ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c z f)
    (negRead : ∀ v, M.mem v NegTrace ↔ M.mem v D ∧
      ∃ f, Jcf_candidate_env_d W Compat r v f ∧ ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c z f)
    (readCompat : ∀ w f, Rd_entry_d w f Compat ↔
      ∃ r v, KPair_d M w r v ∧ M.mem r R₀ ∧ M.mem v D ∧
        Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L₀ X f₀ v D A₀ Len RowParams PA PB PG PJ u r f)
    (rowMembers : ∀ e h q, Rd_entry_d e h PG → Rd_entry_d e q PJ → M.mem h X ∧ M.mem q X) :
    ∃ env e, M.mem env E ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e ω C ∧ Rs_eval_d (kp_pair_l (ZF.modelsKP Z)) ω D X R p env e ∧
      (Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω o z e → M.mem PosTrace U) ∧
      (¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω o z e → M.mem NegTrace U) := by
  obtain_dep ⟨env, henv, repr, candidateAssign⟩ := js_cover_countable_bad_tree_source_assignment_l
    Z hω hX hm theory hDX hωX hVX table hr hE compatible candidateTotal readCompat rowMembers
  have inG g (rf : Rf_fun_d (kp_pair_l (ZF.modelsKP Z)) X R D g) : M.mem g G := by
    have sfun := (rf_fun_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hX hm hDX).mp rf
    exact (hG g).mpr ⟨sfun.1, sfun.function_l hX⟩
  obtain_dep ⟨e, he, hv⟩ := rs_eval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z inG hModel.map.projection hE henv repr
  have queryRead := jbqa_typed_query_read_l Z hX hm hE henv candidateTotal candidateAssign
  obtain_dep ⟨n₀, D₀, ha₀, hD₀, hSeed⟩ := hvalue
  have hn₀ : n₀ = n := ha₀.domain_eq_l Z.1 ha
  subst n₀
  have hD₀eq : D₀ = D :=
    Z.1.eq_of_same_members D₀ D fun s => (hD₀ s).trans (hD s).symm
  subst D₀
  obtain_dep ⟨P, hP, field⟩ := FilterZF.source_field_exists_l (ZF.modelsKP Z) closed hDX
  have inSource : M.MemberSubset P X := fun T hT => ((hP T).mp hT).1
  obtain_dep ⟨U₀, measure, ultra⟩ :=
    ed_trace_ultrafilter_l (kp_pair_l (ZF.modelsKP Z)) Z hω emb hX hY field inSource imageD hseedD'
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π X Y := by
    obtain_dep ⟨_, _, _, _, _, _, edge⟩ := emb
    exact edge.1.1
  have same : U₀ = U := by
    apply Z.1.eq_of_same_members U₀ U
    intro A
    exact (measure A).trans ((and_congr_left fun image =>
      ⟨fun h => ((hP A).mp h).2, fun h => by
        obtain_dep ⟨A', edge, _⟩ := image
        exact (hP A).mpr ⟨map.input_mem_of_pairMember edge, h⟩⟩).trans (hSeed A).symm)
  have hRel : FilterZF.Rel_ultra_d D P U := same ▸ ultra
  have los := rs_satisfies_l Z hω hX hm theory uniform hDX hP hRel hG hModel hE
    hA henv he hv hz
  have subPos : M.MemberSubset PosTrace D := fun v hv => ((posRead v).mp hv).1
  have subNeg : M.MemberSubset NegTrace D := fun v hv => ((negRead v).mp hv).1
  have posMem : M.mem PosTrace P := (hP PosTrace).mpr ⟨posIn, subPos⟩
  have negMem : M.mem NegTrace P := (hP NegTrace).mpr ⟨negIn, subNeg⟩
  have comp : ∀ v, M.mem v NegTrace ↔ M.mem v D ∧ ¬ M.mem v PosTrace := by
    intro v
    constructor
    · intro hv
      obtain_dep ⟨hvD, f, henv, hnot⟩ := (negRead v).mp hv
      refine ⟨hvD, ?_⟩
      intro hp
      obtain_dep ⟨_, g, hg, hsat⟩ := (posRead v).mp hp
      have same := jcf_candidate_env_unique_l Z compatible henv hg
      subst g
      exact hnot hsat
    · rintro ⟨hvD, hp⟩
      obtain_dep ⟨f, _, henv⟩ := candidateTotal v hvD
      by_cases hsat : Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c z f
      · exact (hp ((posRead v).mpr ⟨hvD, f, henv, hsat⟩)).elim
      · exact (negRead v).mpr ⟨hvD, f, henv, hsat⟩
  have positive (truth : Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω o z e) : M.mem PosTrace U := by
    obtain_dep ⟨B, hB, hall⟩ := los.mp truth
    apply hRel.upward B PosTrace hB posMem
    intro v hvB
    have hvD := hRel.base.bounds B hB v hvB
    obtain_dep ⟨f, hfE, hassign, hsat⟩ := hall v hvB
    exact (posRead v).mpr ⟨hvD, f, (queryRead v f hvD hfE).mpr hassign, hsat⟩
  have negative (truth : ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω o z e) : M.mem NegTrace U := by
    have notPos : ¬ M.mem PosTrace U := by
      intro hpos
      apply truth
      apply los.mpr
      refine ⟨PosTrace, hpos, ?_⟩
      intro v hvP
      have hvD := subPos v hvP
      obtain_dep ⟨f, candidate, hsat⟩ := ((posRead v).mp hvP).2
      have hfE : M.mem f E := by
        obtain_dep ⟨_, _, _, edge⟩ := candidate
        exact (compatible.bound_l edge).2
      exact ⟨f, hfE, (queryRead v f hvD hfE).mp candidate, hsat⟩
    exact (hRel.complement_l posMem negMem comp).mpr notPos
  exact ⟨env, e, henv, he, hv, positive, negative⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
