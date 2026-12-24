import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairInternalFilter
import YesMetaZFC.Model.Forcing.Names.ActualValuation

/-! # 复合模型中的实际两层名称值

从两条原枝的茎并恢复两个实际接受集合。先用原左滤子在给定传递模型内
求值，再用同一左名称值作原右名称。规范地模型值在两层求值下沿给定原图保持。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 已进入传递模型的茎并给出实际滤子，并使该滤子的每个原名称可以
    在同一模型内按实际接受边递归求值。 -/
theoremₛ prikry_path_values_inside_l (Z : M.Models ZF) (W : N.Models ZF)
    {ω X F T P R : M.Domain} {path : M.Domain → Prop}
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (tree : Tree_d F T) (branch : PrikryPath_d F T path)
    (lengths : ∀ n, M.mem n ω → ∃ s, path s ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X)
    (pairs : ∀ p, M.mem p P → ∃ c C, KPair_d M p c C)
    (order : Cond_order_d M P R P) (generic : Generic_d M P R P (PrikryBranchFilter_d P path))
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (j : Name_quot_l M P R P (PrikryBranchFilter_d P path) → N.Domain)
    (extensionFull : ∀ a y, N.mem y (j a) ↔
      ∃ x : Name_quot_l M P R P (PrikryBranchFilter_d P path), x ∈ a ∧ j x = y)
    (wf : WellFounded M.mem) {D h : N.Domain}
    (trans : N.TransitiveSet D)
    {inh : Nonempty {a : N.Domain // N.mem a D}} (native : (rt_model_l D inh).Models ZF)
    (contained : ∀ a, N.mem (e a) D) (hD : N.mem h D)
    (reads : ∀ a, N.mem (e a) h ↔ ∃ s, path s ∧ M.mem a s) :
    let U := PrikryBranchFilter_d P path
    ∃ H : N.Domain, N.mem H D ∧
      (∀ p, U p ↔ N.mem (e p) H) ∧
      ∀ τ x, Qval_d M P R P U τ x → N.mem (j x) D ∧
        ∃ S, Supp_d M P S ∧ M.mem τ S ∧ Nv_value_d H (e S) (e τ) (j x) := by
  let Dm := rt_model_l D inh
  let eD (a : M.Domain) : Dm.Domain := ⟨e a, contained a⟩
  have ef a (y : Dm.Domain) : Dm.mem y (eD a) ↔ ∃ x, M.mem x a ∧ eD x = y := by
    constructor
    · intro hy
      obtain ⟨x, hx, xy⟩ := (full a y.val).mp hy
      exact ⟨x, hx, Subtype.ext xy⟩
    · rintro ⟨x, hx, eq⟩
      exact (full a y.val).mpr ⟨x, hx, congrArg Subtype.val eq⟩
  have ei : Function.Injective eD := fun _ _ eq => inj (congrArg Subtype.val eq)
  obtain ⟨H, hP, hits⟩ :=
    prikry_filter_from_union_l Z native eD ei ef (h := (⟨h, hD⟩ : Dm.Domain))
      space tree branch lengths pairs reads
  have bounded : N.MemberSubset H.val (e P) :=
    fun y hy => hP (⟨y, trans H.val H.property y hy⟩ : Dm.Domain) hy
  refine ⟨H.val, H.property, hits, ?_⟩
  intro τ x tx
  obtain ⟨S, τS, sup⟩ := qval_name_l tx
  obtain ⟨A, V, G, _, edge, eval, value, inside⟩ :=
    nv_generic_in_transitive_l Z W order generic e inj full j extensionFull sup τS hits bounded
      trans H.property (contained S) native (wf.apply τ) tx
  have τImage : N.mem (e τ) (e S) := (image_member_l e inj full).mpr τS
  have evaluated : Nv_value_d H.val (e S) (e τ) (j x) :=
    ⟨τImage, A, V, G, edge, eval, value⟩
  exact ⟨inside, S, sup, τS, evaluated⟩

section Composition

variable (Z : M.Models ZF)
variable {P R : M.Domain} {path : M.Domain → Prop}
variable {Q B : ((extension_l M Z P R P (PrikryBranchFilter_d P path))).Domain} {rightPath : ((extension_l M Z P R P (PrikryBranchFilter_d P path))).Domain → Prop}

/-- 入含复合枝的传递模型的一向比较。条件给出两条原茎并的实际内部值。
    首层包含性在证明中成立，随即用于第二层的支撑与原条件图。 -/
theoremₛ prikry_join_nested_values_inside_l (W : N.Models ZF)
    {ω X F T : M.Domain} {ω' X' F' T' : ((extension_l M Z P R P (PrikryBranchFilter_d P path))).Domain}
    (leftOrder : Cond_order_d M P R P) (leftGeneric : Generic_d M P R P (PrikryBranchFilter_d P path))
    (rightOrder : Cond_order_d (extension_l M Z P R P (PrikryBranchFilter_d P path)) Q B Q) (rightGeneric : Generic_d (extension_l M Z P R P (PrikryBranchFilter_d P path)) Q B Q (PrikryBranchFilter_d Q rightPath))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (tree : Tree_d F T) (branch : PrikryPath_d F T path)
    (lengths : ∀ n, M.mem n ω → ∃ s, path s ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X)
    (pairs : ∀ p, M.mem p P → ∃ c C, KPair_d M p c C)
    (space' : Fseq_space_d (kp_pair_l (ZF.modelsKP (preserves_zf_l leftOrder Z leftGeneric))) ω' X' F')
    (tree' : Tree_d F' T') (branch' : PrikryPath_d F' T' rightPath)
    (lengths' : ∀ n, ((extension_l M Z P R P (PrikryBranchFilter_d P path))).mem n ω' →
      ∃ s, rightPath s ∧ ((extension_l M Z P R P (PrikryBranchFilter_d P path))).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (preserves_zf_l leftOrder Z leftGeneric))) s n X')
    (pairs' : ∀ p, ((extension_l M Z P R P (PrikryBranchFilter_d P path))).mem p Q → ∃ c C, KPair_d (extension_l M Z P R P (PrikryBranchFilter_d P path)) p c C)
    (e : M.Domain → N.Domain) (j : ((extension_l M Z P R P (PrikryBranchFilter_d P path))).Domain → N.Domain) (k : (Name_quot_l ((extension_l M Z P R P (PrikryBranchFilter_d P path))) Q B Q (PrikryBranchFilter_d Q rightPath)) → N.Domain)
    (eInj : Function.Injective e) (jInj : Function.Injective j)
    (eFull : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (jFull : ∀ a y, N.mem y (j a) ↔ ∃ x : ((extension_l M Z P R P (PrikryBranchFilter_d P path))).Domain, x ∈ a ∧ j x = y)
    (kFull : ∀ a y, N.mem y (k a) ↔ ∃ x : (Name_quot_l ((extension_l M Z P R P (PrikryBranchFilter_d P path))) Q B Q (PrikryBranchFilter_d Q rightPath)), x ∈ a ∧ k x = y)
    (leftGround : ∀ a x, Gval_d M P R P (PrikryBranchFilter_d P path) a x → j x = e a)
    (rightGround : ∀ a x, Gval_d (extension_l M Z P R P (PrikryBranchFilter_d P path)) Q B Q (PrikryBranchFilter_d Q rightPath) a x → k x = j a)
    (wf : WellFounded M.mem) (wf' : WellFounded ((extension_l M Z P R P (PrikryBranchFilter_d P path))).mem)
    {D h h' : N.Domain} (trans : N.TransitiveSet D)
    {inh : Nonempty {a : N.Domain // N.mem a D}} (native : (rt_model_l D inh).Models ZF)
    (contained : ∀ a, N.mem (e a) D) (hD : N.mem h D) (hD' : N.mem h' D)
    (reads : ∀ a, N.mem (e a) h ↔ ∃ s, path s ∧ M.mem a s)
    (reads' : ∀ a, N.mem (j a) h' ↔ ∃ s, rightPath s ∧ ((extension_l M Z P R P (PrikryBranchFilter_d P path))).mem a s) :
    ∃ H H' : N.Domain, N.mem H D ∧ N.mem H' D ∧
      (∀ p, (PrikryBranchFilter_d P path) p ↔ N.mem (e p) H) ∧ (∀ p, (PrikryBranchFilter_d Q rightPath) p ↔ N.mem (j p) H') ∧
      (∀ x : (Name_quot_l ((extension_l M Z P R P (PrikryBranchFilter_d P path))) Q B Q (PrikryBranchFilter_d Q rightPath)), N.mem (k x) D) ∧
      (∀ τ σ x, Qval_d M P R P (PrikryBranchFilter_d P path) τ σ → Qval_d (extension_l M Z P R P (PrikryBranchFilter_d P path)) Q B Q (PrikryBranchFilter_d Q rightPath) σ x →
        ∃ S S', Nv_value_d H (e S) (e τ) (j σ) ∧ Nv_value_d H' (j S') (j σ) (k x)) ∧
      ∀ a x y, Gval_d M P R P (PrikryBranchFilter_d P path) a x → Gval_d (extension_l M Z P R P (PrikryBranchFilter_d P path)) Q B Q (PrikryBranchFilter_d Q rightPath) x y → k y = e a := by
  obtain ⟨H, inside, hits, values⟩ := prikry_path_values_inside_l Z W space tree branch lengths pairs
    leftOrder leftGeneric e eInj eFull j jFull wf trans native contained hD reads
  have midContained (x : ((extension_l M Z P R P (PrikryBranchFilter_d P path))).Domain) : N.mem (j x) D := by
    obtain ⟨t, _, tx⟩ := value_name_l x
    exact (values t x tx).1
  let ZE := preserves_zf_l leftOrder Z leftGeneric
  obtain ⟨H', inside', hits', values'⟩ := prikry_path_values_inside_l ZE W space' tree' branch' lengths' pairs'
    rightOrder rightGeneric j jInj jFull k kFull wf' trans native midContained hD' reads'
  refine ⟨H, H', inside, inside', hits, hits', ?_, ?_, ?_⟩
  · intro x
    obtain ⟨t, _, tx⟩ := value_name_l x
    exact (values' t x tx).1
  · intro τ σ x tσ σx
    obtain ⟨_, S, _, _, lvalue⟩ := values τ σ tσ
    obtain ⟨_, S', _, _, rvalue⟩ := values' σ x σx
    exact ⟨S, S', lvalue, rvalue⟩
  · intro a x y ax xy
    exact (rightGround x y xy).trans (leftGround a x ax)

end Composition
end YesMetaZFC.SetTheory.LargeCardinal
