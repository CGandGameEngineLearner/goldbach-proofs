import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortThickRange
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.Support_CoveringTerminalWeaselHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemHullImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemTable

/-! # 指定短坍塌从原规范厚壳捕获覆盖段

沿同一短因子读取原规范表的同一公式标签。值域对原表封闭，因此原首后继
的带参数壳性质可用于该值域。由临界点以下的固定性逐点识别壳坍塌中的
子集，并沿原比较的两道包含取得原根子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在源 Jensen 层合并共尾性给出的有限个原像界，再把传递容器送到目标。 -/
private theoremₛ js_cover_short_cofinal_cover_l
    {X A Y B j : M.Domain} (f : Ra_fin_map_d (ZF.modelsKP Z) X A Y B j) (lx : Ra_level_d A X)
    (co : Ra_cofinal_d Y j) (L : List M.Domain) (hL : ∀ y ∈ L, M.mem y Y) (ne : ∃ y, M.mem y Y) :
    ∃ U V, Rd_entry_d U V j ∧ M.TransitiveSet U ∧ M.TransitiveSet V ∧ ∀ y ∈ L, M.mem y V := by
  obtain_dep ⟨a,oa,hx⟩ := lx
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa hx).1
  induction L with
  | nil =>
    obtain_dep ⟨y,yy⟩ := ne
    obtain_dep ⟨x,z,xz,_⟩ := co y yy
    obtain_dep ⟨U,ux,tu,_⟩ := ja_transitive_enclosure_l Z hx (f.inject.1.input_mem_of_pairMember xz)
    obtain_dep ⟨V,_,uv⟩ := f.inject.1.2.2 U ux
    exact ⟨U,V,uv,tu,f.transitive uv tu,fun _ h => (List.not_mem_nil h).elim⟩
  | cons y L ih =>
    obtain_dep ⟨U,V,uv,_,_,old⟩ := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    obtain_dep ⟨W,D,wd,yd⟩ := co y (hL y (List.mem_cons_self ..))
    have get x (xx : M.mem x X) := ja_transitive_enclosure_l Z hx xx
    obtain_dep ⟨B,bx,tb,ub⟩ := get U (f.inject.1.input_mem_of_pairMember uv)
    obtain_dep ⟨P,px,tp,sub,all⟩ := rd_finite_enclosed_l (ZF.modelsKP Z) cl bx tb [W] fun z hz =>
      get z ((List.mem_singleton.mp hz).symm ▸ f.inject.1.input_mem_of_pairMember wd)
    obtain_dep ⟨Q,_,pq⟩ := f.inject.1.2.2 P px
    have tq := f.transitive pq tp
    refine ⟨P,Q,pq,tp,tq,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | h
    · exact tq D ((f.member wd pq).mp (all W (List.mem_singleton.mpr rfl))) _ yd
    · exact tq V ((f.member uv pq).mp (sub U ub)) z (old z h)

private theoremₛ js_cover_short_cofinal_sigma1_l
    {X A Y B j c R d S : M.Domain} (f : Ra_fin_map_d (ZF.modelsKP Z) X A Y B j)
    (lx : Ra_level_d A X) (ty : M.TransitiveSet Y) (co : Ra_cofinal_d Y j)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S) :
    Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1 := by
  obtain_dep ⟨a, oa, hx⟩ := lx
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) hx
  have g := f.s0_l Z ⟨a, oa, hx⟩ ty sx sy
  refine ⟨f.inject, ?_⟩
  intro n p cp dp ρ η par
  refine ⟨by balance [g.sigma1_forward_l] , ?_⟩
  intro h
  let r (i : Fin n) : Fin (n+2) := i.succ.succ
  let u : Term (n+2) := .bound 0
  let t : Term (n+2) := .bound 1
  obtain ⟨q, dq, cq, read⟩ := pr_trace_sigma_l (kp_pair_l (ZF.modelsKP Z)) dp cp r u t rfl rfl
  obtain ⟨L, hit⟩ := (read (ZF.modelsKP Z) sy ty η).2 h
  let D : List {y // M.mem y Y} := List.append (List.ofFn η.bound) L
  obtain_dep ⟨U, V, uv, tu, tv, all⟩ :=
    js_cover_short_cofinal_cover_l Z f ⟨a, oa, hx⟩ co (D.map Subtype.val) (by
      intro y yy
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp yy
      exact v.property) sy.1.2.1
  have mem y (yd : y ∈ D) := all y.val (List.mem_map_of_mem yd)
  have into i := mem (η.bound i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have ux := f.inject.1.input_mem_of_pairMember uv
  have vy := f.inject.1.output_mem_of_pairMember uv
  obtain_dep ⟨P, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) A U
  obtain_dep ⟨Q, _, pq⟩ := f.inject.1.2.2 P ((ja_value_closed_l (ZF.models_kpi_l Z) oa hx).2 U ux P cut)
  let ξ : Env M (n+2) := ⟨Fin.cases U (Fin.cases P (fun i => (ρ.bound i).val)), fun _ => U⟩
  let ζ : Env M (n+2) := ⟨Fin.cases V (Fin.cases Q (fun i => (η.bound i).val)), fun _ => V⟩
  have src : Pr_trace_env_d (kp_pair_l (ZF.modelsKP Z)) (hs := sx) r u t ρ ξ :=
    ⟨tu, tx U ux, fun i => ⟨rfl, (f.member (par i) uv).mpr (into i)⟩,
      fun x hx => (((ra_cut_iff_l.mp cut) x).trans (and_iff_right hx)).symm⟩
  have dst : Pr_trace_env_d (kp_pair_l (ZF.modelsKP Z)) (hs := sy) r u t η ζ :=
    ⟨tv, ty V vy, fun i => ⟨rfl, into i⟩,
      fun x hx => (((ra_cut_iff_l.mp (f.cut uv pq cut)) x).trans (and_iff_right hx)).symm⟩
  exact (read (ZF.modelsKP Z) sx tx ρ).1 ξ src ((g.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx sy tx ty dq cq ξ ζ
    (Fin.cases uv (Fin.cases pq par))).mpr (hit ζ dst fun y hy => mem y (List.mem_append_right _ hy)))

/-- 把原比较的有界谓词截迹读法提升到指定短因子上的带谓词 Σ₁ 初等性。
    有界成员公式由因子传递，谓词截迹沿同一代表保留，共尾界反射见证。 -/
theoremₛ js_cover_short_predicate_rows_l
    {ω N Y σ c d R S pc pd P Q U V α q₀ e₀ q e : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (oα : M.IsOrdinal α) (level : Ja_value_d P α N)
    (sourcePred : Spred_d (kp_pair_l (ZF.modelsKP Z)) pc N P U) (targetPred : Spred_d (kp_pair_l (ZF.modelsKP Z)) pd Y Q V)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d N Y σ)
    (represented : ∀ x, M.mem x N → ∃ a f, Ep_value_d q₀ e₀ a f x)
    (values : ∀ a f x y, Ep_value_d q₀ e₀ a f x →
      (Rd_entry_d x y σ ↔ Ep_value_d q e a f y))
    (originalCuts : ∀ {a f x y b g P₀ Q₀},
      Ep_value_d q₀ e₀ a f x → Ep_value_d q e a f y →
      Ep_value_d q₀ e₀ b g P₀ → Ep_value_d q e b g Q₀ →
      Ra_cut_d P x P₀ → Ra_cut_d Q y Q₀)
    (cofinal : Ra_cofinal_d Y σ) : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) pc U pd V σ sourcePred.1 targetPred.1 := by
  have finiteMap : Ra_fin_map_d (ZF.modelsKP Z) N P Y Q σ := by
    refine ⟨arrow.1, fun xy uv => arrow.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw source target xy uv, ?_, ?_, ?_⟩
    · intro x y xy tx
      have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tN tY source target arrow
        (Formula.isTransitive (.newest : Term 1))
        (Formula.isTransitive_freeClosed _ rfl) (Formula.isTransitive_delta0 _)
        ⟨fun _ => x, fun _ => x⟩ ⟨fun _ => y, fun _ => y⟩ (fun _ => xy)
      exact (Formula.satisfies_isTransitive_iff ..).mp
        (move.mp ((Formula.satisfies_isTransitive_iff ..).mpr tx))
    · intro x P₀ y Q₀ xy PQ trace
      obtain_dep ⟨a, f, hx⟩ := represented x (arrow.1.1.input_mem_of_pairMember xy)
      obtain_dep ⟨b, g, hP⟩ := represented P₀ (arrow.1.1.input_mem_of_pairMember PQ)
      exact originalCuts hx ((values a f x y hx).mp xy) hP ((values b g P₀ Q₀ hP).mp PQ) trace
    · intro r x y z w x' y' z' w' xx' yy' zz' ww' graph
      let φ := rd_graph_m r (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
      let env (a b c d : M.Domain) : Env M 4 :=
        ⟨Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))), fun _ => a⟩
      have read (a b c d : M.Domain) : Formula.satisfies (env a b c d) φ ↔ Rd_fun_d r a b c d :=
        rd_graph_sat_l (ZF.modelsKP Z) ..
      have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tN tY source target arrow φ
        (rd_graph_closed_l r _ _ _ _ rfl rfl rfl rfl) (rd_graph_delta_l ..)
        (env x y z w) (env x' y' z' w') (Fin.cases xx' (Fin.cases yy' (Fin.cases zz' (fun _ => ww'))))
      exact (read x' y' z' w').mp (move.mp ((read x y z w).mpr graph))
  exact js_cover_short_cofinal_sigma1_l Z finiteMap ⟨α, oα, level⟩ tY cofinal sourcePred targetPred

/-- 指定短值域在原规范求值表下的闭包。短侧整个载体本身容纳全部规范求值。
    像定理通过同一原公式和实参的初等读回给出原首后继表的闭包。 -/
theoremₛ js_cover_short_canonical_range_closed_l
    {ω N Y σ ran pc pd P Q U V α β γ δ G H eval : M.Domain}
    (hω : M.IsOmega ω)
    (oα : M.IsOrdinal α) (sourceLevel : Ja_value_d P α N)
    (oβ : M.IsOrdinal β) (targetLevel : Ja_value_d Q β Y)
    (oγ : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d P γ N G)
    (oδ : M.IsOrdinal δ) (targetOrder : Ra_order_value_d Q δ Y H)
    (source : Spred_d (kp_pair_l (ZF.modelsKP Z)) pc N P U) (target : Spred_d (kp_pair_l (ZF.modelsKP Z)) pd Y Q V)
    (arrow : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) pc U pd V σ source.1 target.1)
    (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran σ)
    (originalEval : ∀ q x, Rd_entry_d q x eval ↔ Ra_sw_eval_d (ZF.modelsKP Z) ω Q Y H q x) :
    Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω ω eval ran := by
  have self : Ra_sw_closed_d (ZF.modelsKP Z) ω P N G N := by
    refine ⟨fun _ h => h, ?_⟩
    intro u hu a n F r code i hi b hb s fn x hx value
    exact hx
  have image y : M.mem y ran ↔ ∃ x, M.mem x N ∧ Rd_entry_d x y σ :=
    (range y).trans ⟨fun ⟨x, xy⟩ => ⟨x, arrow.inject.1.input_mem_of_pairMember xy, xy⟩,
      fun ⟨x, _, xy⟩ => ⟨x, xy⟩⟩
  have closed : Ra_sw_closed_d (ZF.modelsKP Z) ω Q Y H ran :=
    self.image_l Z hω oα sourceLevel oβ targetLevel oγ sourceOrder oδ targetOrder source target arrow image
  exact (ra_sw_table_closed_l Z hω originalEval closed.1).mpr closed

/-- 将原首后继壳坍塌所给的见证读回同一个短因子。每个低序数在两个图下
    都固定，两个图在给定子集上的原像因而由集合外延性识别。 -/
private theoremₛ js_cover_short_subset_from_collapse_l
    {ω N Y σ ran c d R S μ C F A : M.Domain}
    (hω : M.IsOmega ω) (oμ : M.IsOrdinal μ)
    (tN : M.TransitiveSet N) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d N Y σ) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran σ)
    (atμ : Rd_entry_d μ μ σ) (fixed : ∀ x, M.mem x μ → Rd_entry_d x x σ)
    (tC : M.TransitiveSet C) (collapse : Mc_iso_d ran C F)
    (hA : M.mem A C) (subset : M.MemberSubset A μ) :
    M.mem A N ∧ Rd_entry_d A A σ := by
  let foundation := ZF.models_kpi_l Z
  have low : M.MemberSubset μ ran := fun x hx => (range x).mpr ⟨x, fixed x hx⟩
  have collapseFixed x (hx : M.mem x μ) : Rd_entry_d x x F := by
    obtain_dep ⟨y, _, xy⟩ := collapse.function.2.1 x (low x hx)
    have eq := mc_fixed_transitive_l foundation oμ.transitive low hx
      (collapse.toMc_map_d.canonical_l foundation tC xy)
    exact eq.symm ▸ xy
  obtain_dep ⟨A', A'A⟩ := collapse.onto A hA
  obtain_dep ⟨B, BA'⟩ := (range A').mp (collapse.function.bound_l A'A).1
  have hB := arrow.1.1.input_mem_of_pairMember BA'
  have eq : B = A := Z.1.eq_of_same_members B A fun x => by
    constructor
    · intro hx
      obtain_dep ⟨y, _, xy⟩ := arrow.1.1.2.2 x (tN B hB x hx)
      have yA' := (arrow.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω source target xy BA').mp hx
      obtain_dep ⟨w, _, yw⟩ := collapse.function.2.1 y ((range y).mpr ⟨x, xy⟩)
      have wA := (collapse.member y A' w A yw A'A).mp yA'
      have wμ := subset w wA
      have ey := collapse.injective y w w yw (collapseFixed w wμ)
      have ex := arrow.1.2 x w w (ey ▸ xy) (fixed w wμ)
      exact ex.symm ▸ wA
    · intro hx
      have xA' := (collapse.member x A' x A (collapseFixed x (subset x hx)) A'A).mpr hx
      exact (arrow.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω source target (fixed x (subset x hx)) BA').mpr xA'
  have hAN : M.mem A N := eq ▸ hB
  exact ⟨hAN, arrow.fixed_subset_l Z hω tN tY source target atμ fixed hAN subset⟩

/-- §3.1 末比较的幂集捕获。原首后继的规范表用于带参数厚壳，给定短因子
    的规范谓词层使用同一张集合图 `σ`。捕获为两份实际载体之间的成员事实，
    并为每个原根子集保留短因子的固定图条目。 -/
theoremₛ js_cover_short_hull_capture_l
    {ω X tip N Y σ ran c d R S K pc pd P Q U V α β γ δ G H eval
      μ next v z height τ allowed : M.Domain}
    (tN : M.TransitiveSet N) (oμ : M.IsOrdinal μ) (succ : M.SuccessorOf next μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (targetSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d N Y σ) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran σ)
    (thick : Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y height τ allowed ran)
    (fixed : ∀ x, M.mem x next → Rd_entry_d x x σ)
    (parameter : Rd_entry_d v z σ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω z)
    (oα : M.IsOrdinal α) (sourceLevel : Ja_value_d P α N)
    (oβ : M.IsOrdinal β) (targetLevel : Ja_value_d Q β Y)
    (oγ : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d P γ N G)
    (oδ : M.IsOrdinal δ) (targetOrder : Ra_order_value_d Q δ Y H)
    (sourcePred : Spred_d (kp_pair_l (ZF.modelsKP Z)) pc N P U) (targetPred : Spred_d (kp_pair_l (ZF.modelsKP Z)) pd Y Q V)
    (originalRows : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) pc U pd V σ sourcePred.1 targetPred.1)
    (originalEval : ∀ q x, Rd_entry_d q x eval ↔ Ra_sw_eval_d (ZF.modelsKP Z) ω Q Y H q x)
    (hullAt : Js_weasel_parameter_hull_d Z ω Y height τ allowed ω eval μ z)
    (rootPower : ∀ B, M.mem B X → M.MemberSubset B μ → M.mem B tip)
    (firstPower : ∀ B, M.mem B tip → M.MemberSubset B μ → M.mem B Y) :
    Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y ω eval ran ran ∧
      ∀ A, M.MemberSubset A μ → (M.mem A N ↔ M.mem A Y) ∧
        (M.mem A X → M.mem A N ∧ Rd_entry_d A A σ) := by
  have hw := targetSource.omega
  have ty := targetSource.transitive
  have atμ := fixed μ succ.predecessor_mem
  have below x (hx : M.mem x μ) := fixed x ((succ x).mpr (Or.inl hx))
  have closed := js_cover_short_canonical_range_closed_l Z hw oα sourceLevel oβ targetLevel
    oγ sourceOrder oδ targetOrder sourcePred targetPred originalRows range originalEval
  have hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y ω eval ran ran :=
    ⟨fun _ hx => hx, thick.1, closed, fun _ sub _ => sub⟩
  have shortCtx := (it_source_mem_l Z target targetSource).pull_l Z source.1 target.1 arrow
  obtain_dep ⟨N', R', _, shortModel, shortSource⟩ := shortCtx.mem_l Z ⟨N, R, source, tN⟩
  obtain ⟨sameN, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) shortModel.1 source.1
  subst N' R'
  have algebra := targetSource.algebra_l (ZF.modelsKP Z)
  have elements := js_weasel_finite_parameter_range_l Z hw tN ty source target arrow
    targetSource.omega_mem algebra.pair algebra.union
    (arrow.natural_l Z hw tN ty source target shortSource.omega_mem) parameter finite
  have seed x : M.mem x ran ↔ M.mem x ran ∨ M.mem x μ ∨ M.mem x z := by
    refine ⟨Or.inl, ?_⟩
    rintro (hx | hx | hx)
    · exact hx
    · exact (range x).mpr ⟨x, below x hx⟩
    · exact (range x).mpr (elements x hx)
  obtain_dep ⟨C, F, tC, collapse, capture⟩ := hullAt ran ran ran thick seed hull
  refine ⟨hull, fun A sub => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro hA
    exact arrow.1.1.output_mem_of_pairMember
      (arrow.fixed_subset_l Z hw tN ty source target atμ below hA sub)
  · intro hA
    exact (js_cover_short_subset_from_collapse_l Z hw oμ tN ty source target arrow range
      atμ below tC collapse (capture A hA sub) sub).1
  · intro hA
    exact js_cover_short_subset_from_collapse_l Z hw oμ tN ty source target arrow range
      atμ below tC collapse (capture A (firstPower A (rootPower A hA sub) sub) sub) sub

/-- 从原长超幂和指定短坍塌的实际代表证明 §3.1 的覆盖段捕获。原厚种子、
    有界谓词截迹和带参数厚壳性均读取同一个原首后继。 -/
theoremₛ js_cover_short_hull_capture_from_comparison_l
    {ω ν K X R c L F B F₀ H J O U₀ A p T V₀ q C W b Y S d e i j
      J₀ O₀ U₁ A₀ p₀ T₀ V₁ q₀ C₀ W₀ b₀ N S₀ d₀ e₀ i₀ j₀
      θ μ n a f z Γ height τ allowed tip K' pc pd P Q U V α β γ δ G H' eval : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X F)
    (atoms : Ea_atoms_d ω ν L F) (normal : En_source_d ω ν L X F)
    (oν : M.IsOrdinal ν) (oL : M.IsOrdinal L) (oμ : M.IsOrdinal μ)
    (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ k, Rd_entry_d k x a))
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F₀ F H)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X R F J O U₀ A p T V₀)
    (limit : Di_limit_d A p T V₀ q C W) (quotient : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (collapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d C Y e)
    (oldCollapse : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (constantMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) i X C) (constants : Ep_constants_d X q i)
    (longArrow : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y) (longComp : It_comp_d i e j)
    (short : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν B X R F₀ J₀ O₀ U₁ A₀ p₀ T₀ V₁)
    (shortLimit : Di_limit_d A₀ p₀ T₀ V₁ q₀ C₀ W₀)
    (shortQuotient : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₀ C₀ W₀)
    (shortTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₀ N S₀) (shortCollapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ d₀ C₀ N e₀)
    (shortBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e₀ C₀ N)
    (shortConstants : Ep_constants_d X q₀ i₀)
    (shortArrow : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j₀ X N) (shortComp : It_comp_d i₀ e₀ j₀)
    (targetSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S) (μY : M.mem μ Y)
    (ha : Fn0_d n L a) (parameter : Ep_value_d q e a f z) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω z)
    (originalThick : Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y height τ allowed Γ)
    (originalImage : ∀ y, M.mem y Γ → ∃ x, Rd_entry_d x y j)
    (oα : M.IsOrdinal α) (sourceLevel : Ja_value_d P α N)
    (oβ : M.IsOrdinal β) (targetLevel : Ja_value_d Q β Y)
    (oγ : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d P γ N G)
    (oδ : M.IsOrdinal δ) (targetOrder : Ra_order_value_d Q δ Y H')
    (sourcePred : Spred_d (kp_pair_l (ZF.modelsKP Z)) pc N P U) (targetPred : Spred_d (kp_pair_l (ZF.modelsKP Z)) pd Y Q V)
    (originalCuts : ∀ {a f x y b g P₀ Q₀},
      Ep_value_d q₀ e₀ a f x → Ep_value_d q e a f y →
      Ep_value_d q₀ e₀ b g P₀ → Ep_value_d q e b g Q₀ →
      Ra_cut_d P x P₀ → Ra_cut_d Q y Q₀)
    (originalEval : ∀ q x, Rd_entry_d q x eval ↔ Ra_sw_eval_d (ZF.modelsKP Z) ω Q Y H' q x)
    (hullAt : Js_weasel_parameter_hull_d Z ω Y height τ allowed ω eval μ z)
    (rootPower : ∀ B, M.mem B X → M.MemberSubset B μ → M.mem B tip)
    (firstPower : ∀ B, M.mem B tip → M.MemberSubset B μ → M.mem B Y) :
    ∃ σ ran v, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d₀ d N Y σ ∧ It_comp_d j₀ σ j ∧
      M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran σ ∧ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y height τ allowed ran ∧
      (∀ x, M.mem x θ → Rd_entry_d x x σ) ∧
      Ep_value_d q₀ e₀ a f v ∧ Rd_entry_d v z σ ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y ω eval ran ran ∧
      ∀ A, M.MemberSubset A μ → (M.mem A N ↔ M.mem A Y) ∧
        (M.mem A X → M.mem A N ∧ Rd_entry_d A A σ) := by
  have tN := ja_value_trans_l (ZF.models_kpi_l Z) sourceLevel
  have tY := targetSource.transitive
  obtain_dep ⟨σ, ran, v, arrow, comp, range, thick, fixed, vValue, vz, values, represented, cofinal⟩ :=
    js_cover_short_thick_factor_l Z root rootModel family coherent atoms normal oν oL oμ succ cut
      supports restriction full limit quotient target collapse oldCollapse bij constantMap constants
      longArrow longComp short shortLimit shortQuotient shortTarget shortCollapse shortBij shortConstants
      shortArrow shortComp tN tY μY ha parameter originalThick originalImage
  have rows := js_cover_short_predicate_rows_l Z root.omega tN tY shortTarget target oα sourceLevel
    sourcePred targetPred arrow represented values originalCuts cofinal
  obtain ⟨hull, capture⟩ := js_cover_short_hull_capture_l Z tN oμ succ shortTarget target targetSource
    arrow range thick fixed vz finite oα sourceLevel oβ targetLevel oγ sourceOrder oδ targetOrder
    sourcePred targetPred rows originalEval hullAt rootPower firstPower
  exact ⟨σ, ran, v, arrow, comp, range, thick, fixed, vValue, vz, hull, capture⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
