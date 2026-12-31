import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCoverSuccessorCollapsingSource
import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.JensenNameSupport_PredicateDefinability


/-!
# 早期截段的选定编号代码

第 109 轮的 `Js_cover_early_numbering_codes_d` 对任意 `Sc_index_d` 图要求代码；
该接口允许图在指定定义域之外另有条目，因此比后继正确性实际给出的精确单射
更强。本稿保留该定义不动，另设逐 `β` 选定一张精确单射的接口。

代码生产者不假定目标图属于截段。若该图在截段上方的某个 Jensen 宏后继中
首次出现，`ra_def_of_step_l` 给出原前驱层上的内部定义；有限真值表构造随后
返回截段中的载体、参数和 `Δ₀` 公式。对 `β ≤ μ` 的低段分支则直接在截段中
构造恒等注入，并以其成员性作参数生成代码。两条分支都只生产每个 `β` 所需
的一张编号，不要求原大模型中的任意有界图进入截段。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

section CodeProducer

variable {ω A α C c X R D U : M.Domain}

/-- 固定一次内部公式求值，并把规范 Skolem 见证改写为有限环境记录。 -/
private theoremₛ js_cover_def_row_l
    {ω c X R a n F r b s u i l E H T x : M.Domain}
    (hw : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (bw : M.mem b ω) (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b X) (hu : M.mem u X)
    (hi : M.mem i ω) (lw : M.mem l ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F l)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E l X) (ev : Seval_d (kp_pair_l (ZF.modelsKP Z)) X R E F n H)
    (row : Rd_entry_d r T H) (hx : M.mem x X) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x ↔ ∃ t, M.mem t T ∧ Fw_env_d l X u b s i x t := by
  have sub := (hw.isOrdinal (ZF.modelsKP Z)).transitive l lw
  obtain_dep ⟨f, fill, fn⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hs hu
  obtain_dep ⟨g, upd, gn⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z fn hi hx
  obtainₛ W, full := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  rw [ssk_wit_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 bw hs fill upd, satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 model ha full]
  have read {t} (ht : M.mem t E) (agree : Senv_agree_d (kp_pair_l (ZF.modelsKP Z)) l g t) :=
    (ssat_spaces_l (kp_pair_l (ZF.modelsKP Z)) Z (R := R) ha.2.1 bound full space sub (fun _ h => h) ha.2.2
      ((full g).mpr gn) ht agree).trans (ssat_value_l (kp_pair_l (ZF.modelsKP Z)) Z ev row t)
  constructor
  · intro yes
    obtain_dep ⟨t, cut⟩ := ZF.exists_restriction Z (kp_pair_l (ZF.modelsKP Z)) g l
    have tf := cut.isSetFunctionFromTo gn sub
    have agree : Senv_agree_d (kp_pair_l (ZF.modelsKP Z)) l g t := fun j y hj =>
      ⟨fun p => (cut.2 j y).mpr ⟨hj, p⟩, fun p => ((cut.2 j y).mp p).2⟩
    exact ⟨t, (read ((space t).mpr tf) agree).mp yes,
      (fw_env_read_l (ZF.modelsKP Z) sub fill upd gn (fn0_of_function_l (ZF.modelsKP Z) tf)).mpr agree⟩
  · rintro ⟨t, ht, env⟩
    exact (read ((space t).mpr (fn0_function_l (ZF.modelsKP Z) env.1))
      ((fw_env_read_l (ZF.modelsKP Z) sub fill upd gn env.1).mp env)).mpr ht

/-- 把 `Ra_def_subset_d.mem_l` 的有限真值表证明加强为显式代码输出。

返回的 `Q` 就是定义域 `D`，公式在 `Q` 上逐元素刻画 `U`。这里没有使用
`U ∈ C`，也没有把目标集合作为参数；全部参数仅来自已有的有限真值表。 -/
theoremₛ js_cover_def_subset_code_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α C)
    (xc : M.mem X C) (rc : M.mem R C) (dc : M.mem D C)
    (dx : M.MemberSubset D X) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (h : Ra_def_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X D U) :
    ∃ (n : Nat) (φ : UnarySchema n) (ρ : Env M n),
      Formula.IsDelta0 φ.code.erase ∧
      (∀ i, M.mem (ρ.bound i) C) ∧
      ∀ x, M.mem x U ↔ M.mem x D ∧ φ.denote ρ x := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a, n, F, r, b, s, u, i, ha, bw, hs, hu, hi, spec⟩ := h
  obtain_dep ⟨l, lw, bound⟩ := sbound_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw ha.2.1
  obtain_dep ⟨E, ec, space⟩ := ja_finite_space_l Z hw oa lev xc lw
  obtain_dep ⟨H, hc, ev⟩ := ja_finite_eval_l Z hw oa lev xc rc ec space ha.2.1 bound lw
  obtain_dep ⟨T, row⟩ := (ev.1.2.2 r).mp ha.2.2
  have tc := (rd_entry_transitive_l (ja_value_trans_l K lev) hc row).2
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have nt j (jw : M.mem j ω) :=
    ja_natural_mem_l Z lev xc ((nat j).mp ((hw'.eq_l Z.1 hw).symm ▸ jw))
  have sc := rd_finite_seq_mem_l Z hw (ja_value_closed_l K oa lev).1 xc bw
    (hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (ja_value_trans_l K lev X xc))
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ Formula.existsMem (.bound 1) (fw_env_m (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (fw_env_delta_l ..) }
  let ρ : Env M 7 := ⟨fun j => [T, i, s, b, u, X, l].get j, fun _ => C⟩
  have par : ∀ j, M.mem (ρ.bound j) C := Fin.cases tc <| Fin.cases (nt i hi) <|
    Fin.cases sc <| Fin.cases (nt b bw) <| Fin.cases
      ((ja_value_trans_l K lev X xc) u hu) <| Fin.cases xc (Fin.cases (nt l lw) (fun j => j.elim0))
  refine ⟨7, φ.toUnarySchema, ρ, φ.delta0, par, ?_⟩
  intro x
  rw [spec x]
  refine and_congr_right fun xd => ?_
  change Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x ↔ φ.toUnarySchema.denote ρ x
  rw [js_cover_def_row_l Z hw model ha bw hs hu hi lw bound space ev row (dx x xd)]
  simp only [φ, schema_read, Formula.satisfies_existsMem_iff, fw_env_sat_l Z.1]
  rfl

end CodeProducer

/-- 一个截段上方的实际最早 Jensen 名字。

`fresh` 表示 `f` 不在宏前驱层 `X` 中；结合 `gap.level` 可证明它不在任何
更早 Jensen 层中。`value_sub` 只把图限制在真实载体 `D` 上，不假定 `f ∈ B`。 -/
def Js_cover_numbering_name_candidate_d
    (Z : M.Models ZF) (ω B f : M.Domain) : Prop :=
  M.IsOmega ω ∧
  ∃ A c R η L ξ a X Y D : M.Domain,
    Ja_value_d A η L ∧
    Ra_first_gap_d A η L a X Y ∧
    M.mem a ξ ∧ M.IsOrdinal ξ ∧ Ja_value_d A ξ B ∧
    Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R ∧
    M.mem A X ∧ M.mem R B ∧ M.mem D X ∧ M.MemberSubset D X ∧
    M.mem f Y ∧ M.MemberSubset f D ∧ ¬ M.mem f X

/-- 从最早名字恢复截段中的真实载体和 `Δ₀` 公式。 -/
theoremₛ js_cover_numbering_code_of_name_l
    {ω B f : M.Domain}
    (name : Js_cover_numbering_name_candidate_d Z ω B f) :
    ∃ (n : Nat) (φ : UnarySchema n) (ρ : Env M n) (Q : M.Domain),
      Formula.IsDelta0 φ.code.erase ∧ M.mem Q B ∧
      (∀ i, M.mem (ρ.bound i) B) ∧
      ∀ p, M.mem p f ↔ M.mem p Q ∧ φ.denote ρ p := by
  obtain_dep ⟨hω, A, c, R, η, L, ξ, a, X, Y, D, _base, gap, below,
    topOrdinal, top, predicate, predicateMem, relationMem, carrierMem,
    carrierSub, valueMem, valueSub, _fresh⟩ := name
  let K := ZF.models_kpi_l Z
  have xB : M.mem X B := ja_value_mem_l K below gap.level top
  have trB : M.TransitiveSet B := ja_value_trans_l K top
  have dB : M.mem D B := trB X xB D carrierMem
  have definable : Ra_def_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X D f :=
    ra_def_of_step_l Z hω gap.ordinal gap.level predicateMem
      gap.step predicate valueMem valueSub carrierSub
  obtain_dep ⟨n, φ, ρ, hΔ, hρ, hchar⟩ :=
    js_cover_def_subset_code_l Z hω topOrdinal top xB relationMem dB
      carrierSub predicate.1 definable
  exact ⟨n, φ, ρ, D, hΔ, dB, hρ, hchar⟩

section DirectBranch

variable {ω μ Ω K B R β : M.Domain}

/-- 精确单射图包含在真实的 `β × μ` 中。 -/
theoremₛ js_cover_injection_graph_product_l
    {Q f : M.Domain}
    (product : ∀ t, M.mem t Q ↔
      ∃ x, M.mem x β ∧ ∃ y, M.mem y μ ∧ KPair_d M t x y)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ) :
    M.MemberSubset f Q := by
  have fn := fn0_of_function_l (ZF.modelsKP Z) inj.1
  intro p hp
  obtain_dep ⟨x, xβ, y, yμ, tag⟩ := fn.1 p hp
  exact (product p).mpr ⟨x, xβ, y, yμ, tag⟩

/-- `β ≤ μ` 的低段分支直接在截段中生成恒等注入。 -/
theoremₛ js_cover_small_numbering_mem_l
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K B R)
    (oΩ : M.IsOrdinal Ω) (μΩ : M.mem μ Ω)
    (height : Ra_height_d Ω B) (βΩ : M.mem β Ω)
    (small : β = μ ∨ M.mem β μ) :
    ∃ f, M.mem f B ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ := by
  have oμ : M.IsOrdinal μ := oΩ.mem μΩ
  have βB : M.mem β B := ((height β).mp βΩ).1
  have bound : M.MemberSubset β μ := small.elim
    (fun eq => eq ▸ fun _ h => h)
    (fun h => oμ.transitive β h)
  obtain_dep ⟨c, model⟩ := segment.code
  obtain_dep ⟨f, fB, identity, diag⟩ :=
    sc_identity_l Z segment.omega segment.transitive model segment.theory βB
  exact ⟨f, fB, ⟨fn0_function_l (ZF.modelsKP Z) (identity.mono_target_l bound),
    fun x y z xz yz => ((diag x z).mp xz).2.trans ((diag y z).mp yz).2.symm⟩⟩

/-- 已在截段中的精确编号以自身为参数取得显式早期代码。 -/
theoremₛ js_cover_numbering_code_of_mem_l
    {f : M.Domain}
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K B R)
    (height : Ra_height_d Ω B) (βΩ : M.mem β Ω)
    (fB : M.mem f B) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ) :
    ∃ (n : Nat) (φ : UnarySchema n) (ρ : Env M n) (Q : M.Domain),
      Formula.IsDelta0 φ.code.erase ∧ M.mem Q B ∧
      (∀ i, M.mem (ρ.bound i) B) ∧
      ∀ p, M.mem p f ↔ M.mem p Q ∧ φ.denote ρ p := by
  have βB : M.mem β B := ((height β).mp βΩ).1
  have μB : M.mem μ B := segment.cardinal_mem
  obtain_dep ⟨Q, QB, product⟩ := (segment.algebra_l (ZF.modelsKP Z)).product β μ βB μB
  have sub := js_cover_injection_graph_product_l Z product inj
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .mem .newest (.bound 1)
    delta0 := deltaₛ .mem .. }
  let ρ : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  have read p : φ.toUnarySchema.denote ρ p ↔ M.mem p f := by
    simp only [φ, ρ, schema_read, Formula.satisfies_mem_iff]
    rfl
  refine ⟨1, φ.toUnarySchema, ρ, Q, φ.delta0, QB, fun _ => fB, ?_⟩
  intro p
  exact ⟨fun hp => ⟨sub p hp, (read p).mpr hp⟩, fun ⟨_, hp⟩ => (read p).mp hp⟩

end DirectBranch

/-- 第 109 轮接口的逐 `β` 选定版本：每个较低序数只要求一张精确单射及其代码。 -/
structure Js_cover_selected_early_numbering_codes_d
    (X B c R Ω μ : M.Domain) : Prop where
  code : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R
  subset : M.MemberSubset B X
  numbering_code : ∀ {β : M.Domain}, M.mem β Ω →
    ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ ∧
      ∃ (n : Nat) (φ : UnarySchema n) (ρ : Env M n) (Q : M.Domain),
        Formula.IsDelta0 φ.code.erase ∧ M.mem Q B ∧
        (∀ i, M.mem (ρ.bound i) B) ∧
        ∀ p, M.mem p f ↔ M.mem p Q ∧ φ.denote ρ p

/-- 低段分支直接构造；较高分支只要求一个不含目标成员性的最早名字候选。 -/
theoremₛ js_cover_selected_early_numbering_codes_of_names_l
    {ω μ Ω c K X R K' B R' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R')
    (height : Ra_height_d Ω B)
    (subset : M.MemberSubset B X)
    (named : ∀ {β : M.Domain}, M.mem β Ω → M.mem μ β →
      ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ ∧
        Js_cover_numbering_name_candidate_d Z ω B f) :
    Js_cover_selected_early_numbering_codes_d Z X B c R' Ω μ := by
  have numbering := js_phalanx_internal_successor_numbering_l Z source next
  have oΩ : M.IsOrdinal Ω := numbering.1
  have μΩ : M.mem μ Ω := numbering.2.1
  have oμ : M.IsOrdinal μ := oΩ.mem μΩ
  refine ⟨model, subset, ?_⟩
  intro β βΩ
  have oβ : M.IsOrdinal β := oΩ.mem βΩ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oβ oμ with equal | small | large
  · obtain_dep ⟨f, fB, inj⟩ :=
      js_cover_small_numbering_mem_l Z segment oΩ μΩ height βΩ (Or.inl equal)
    obtain_dep ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_numbering_code_of_mem_l Z segment height βΩ fB inj
    exact ⟨f, subset f fB, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩
  · obtain_dep ⟨f, fB, inj⟩ :=
      js_cover_small_numbering_mem_l Z segment oΩ μΩ height βΩ (Or.inr small)
    obtain_dep ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_numbering_code_of_mem_l Z segment height βΩ fB inj
    exact ⟨f, subset f fB, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩
  · obtain_dep ⟨f, fX, inj, name⟩ := named βΩ large
    obtain_dep ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_numbering_code_of_name_l Z name
    exact ⟨f, fX, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩

section Consumer

variable {ω μ Ω c K K' X B R R' : M.Domain}

/-- 逐 `β` 选中代码的实际消费者：恢复截段图并证明同一 `μ` 的最大内部基数性。 -/
theoremₛ js_cover_selected_truncation_largest_cardinal_l
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (height : Ra_height_d Ω B)
    (early : Js_cover_selected_early_numbering_codes_d Z X B c R' Ω μ)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) μ) :
    Js_internal_cardinal_d Z segment μ ∧ Js_phalanx_largest_cardinal_d Z B μ := by
  have oμ : M.IsOrdinal μ := cardμ.1
  have μB : M.mem μ B := segment.cardinal_mem
  let nonempty : Nonempty {x // M.mem x B} := ⟨⟨ω, segment.omega_mem⟩⟩
  let pairs := (segment.algebra_l (ZF.modelsKP Z)).pair
  let relative := rt_model_l B nonempty
  let pairing := rt_pair_l segment.transitive nonempty Z.1 pairs
  have internalCard : relative.IsCardinal pairing ⟨μ, μB⟩ :=
    rt_cardinal_l segment.transitive nonempty Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs ⟨μ, μB⟩ cardμ
  have internal : Js_internal_cardinal_d Z segment μ := ⟨μB, internalCard⟩
  refine ⟨internal, oμ, μB, ?_, ?_⟩
  · intro a f aμ fB bij
    have aB : M.mem a B := segment.transitive μ μB a aμ
    let aa : relative.Domain := ⟨a, aB⟩
    let ff : relative.Domain := ⟨f, fB⟩
    have internalBij : relative.IsSetBijectionFromTo pairing ff aa ⟨μ, μB⟩ :=
      (rt_bijection_l segment.transitive nonempty Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs
        ff aa ⟨μ, μB⟩).mpr bij
    exact internalCard.2 aa aμ ⟨ff, internalBij⟩
  · intro a aB oa
    have aΩ : M.mem a Ω := (height a).mpr ⟨aB, oa⟩
    obtain_dep ⟨f, fX, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ := early.numbering_code aΩ
    obtain_dep ⟨g, gB, spec⟩ :=
      sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z segment.omega segment.transitive early.code segment.theory
        φ hΔ ρ hρ QB
    have same : ∀ p, M.mem p g ↔ M.mem p f := by
      intro p
      exact (spec p).trans (hchar p).symm
    have eq : g = f := Z.1.eq_of_same_members g f same
    exact ⟨f, eq ▸ gB, Sc_index_d.of_injection_l (ZF.modelsKP Z) oμ inj⟩

/-- 将选定编号接口装入原鼠输入包；可迭代性与字面隶属证据仍由原包保留。 -/
theoremₛ js_cover_selected_successor_mouse_truncation_largest_cardinal_l
    {ω μ Ω cM c alphabet alphabet' X Y R R' : M.Domain}
    (mouse : Js_cover_successor_mouse_d Z ω μ Ω cM alphabet X R)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ alphabet' Y R')
    (height : Ra_height_d Ω Y)
    (early : Js_cover_selected_early_numbering_codes_d Z X Y c R' Ω μ)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) μ) :
    Js_internal_cardinal_d Z segment μ ∧ Js_phalanx_largest_cardinal_d Z Y μ := by
  exact js_cover_selected_truncation_largest_cardinal_l Z mouse.source mouse.successor
    segment height early cardμ

/-- 最早名字候选经过逐 `β` 代码生产后，立即进入最大内部基数消费者。 -/
theoremₛ js_cover_truncation_largest_cardinal_of_names_l
    {ω μ Ω c K X R K' B R' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R')
    (height : Ra_height_d Ω B)
    (subset : M.MemberSubset B X)
    (named : ∀ {β : M.Domain}, M.mem β Ω → M.mem μ β →
      ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ ∧
        Js_cover_numbering_name_candidate_d Z ω B f)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) μ) :
    Js_internal_cardinal_d Z segment μ ∧ Js_phalanx_largest_cardinal_d Z B μ := by
  have early := js_cover_selected_early_numbering_codes_of_names_l Z source next segment
    model height subset named
  exact js_cover_selected_truncation_largest_cardinal_l Z source next segment height early cardμ

end Consumer

section Collapse

variable (V : M.Models ZFC)

/-- 选定编号代码进入原有 stable-collapse 选择定理的真实消费者。 -/
theoremₛ js_cover_selected_successor_stable_collapse_candidate_l
    {ω Ω τ μ cM c alphabet alphabet' X Y R R' J
      allowed T D K base p C S T₀ D₀ K₀ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (mouse : Js_cover_successor_mouse_d (ZFC.models_zf_l V) ω μ Ω cM alphabet X R)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ alphabet' Y R')
    (height : Ra_height_d Ω Y)
    (early : Js_cover_selected_early_numbering_codes_d (ZFC.models_zf_l V) X Y c R' Ω μ)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) μ)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y Ω τ allowed Y) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω J Y R')
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ μ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c Y R') (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D Y)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c Y p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    Js_internal_cardinal_d (ZFC.models_zf_l V) segment μ ∧
      ∃ U Q B F j e Rout,
        (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y Ω τ allowed A) ∧
        (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Y T K U x) ∧
        M.TransitiveSet B ∧ Mc_iso_d Q B F ∧
        (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
        Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B Rout ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B Y j ∧ Ra_height_d Ω B ∧
        Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) B μ ∧ Rd_entry_d μ μ j ∧ M.mem τ B ∧
        ((∀ α, M.mem α τ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∨
          ∃ κ η image,
            M.mem κ τ ∧ M.mem κ η ∧
            Js_internal_cofinality_d Y η μ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ η ∧
            (τ = η ∨ M.mem τ η) ∧ ¬ M.mem κ Q ∧
            (∀ α, M.mem α κ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∧
            Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B j κ image ∧ M.mem κ image ∧
            ∀ s t, Rd_entry_d s t j → ∀ i y, M.mem i κ → M.mem y κ →
              (Rd_entry_d i y t ↔ Rd_entry_d i y s)) := by
  obtain_dep ⟨internal, largest⟩ :=
    js_cover_selected_successor_mouse_truncation_largest_cardinal_l (ZFC.models_zf_l V) mouse segment height early cardμ
  refine ⟨internal, ?_⟩
  exact js_local_core_stable_collapse_candidate_l V hω regularΩ regularτ ωΩ τΩ
    height top baseThick src largest cardμ ambient model graph skolem labels rows

end Collapse

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
