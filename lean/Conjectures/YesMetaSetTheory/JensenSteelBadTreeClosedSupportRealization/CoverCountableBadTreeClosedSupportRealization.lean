import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverCountableBadTreeSimultaneousRealization
import YesMetaZFC.SetTheory.LargeCardinal.Extender.OmegaClosed

/-! # §5.22 闭支撑共同纤维的两侧读回

极限秩层自身对取值于该层的有界 ω 序列封闭。左右两张原支撑行与原测试行
先按内部 `ω × ω` 的零标记交错，再经可数单射的带默认值逆函数压回 `ω`。
同一次源内共同纤维实现全部左右约束；每个原支撑都精确保留为该纤维的限制，
并且落在左右支撑交中的坐标只有一个纤维坐标和一个共同输出。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 极限秩层的有界 ω 闭性直接给出该层中的共同纤维实现。 -/
private theoremₛ js_cover_countable_rank_initial_closed_joint_fiber_l
    {ω κ K V R δ L F W S P A B : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K V R)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V) (limit : M.IsLimitOrdinal δ)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω V R κ L F)
    (hW : M.mem W V) (power : FilterZF.Source_d V K W)
    (seq : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S)
    (fa : Fn0_d ω S A) (fb : Fn0_d ω P B)
    (large : ∀ i a E U, Rd_entry_d i a A → Rd_entry_d i E B →
      Rd_entry_d a U F → M.mem E U) :
    ∃ f g, M.mem f V ∧ M.mem g V ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ Fn0_d ω κ g ∧
      (∀ i a j x, Rd_entry_d i a A → Rd_entry_d j x a → ∃ n, Rd_entry_d n x f) ∧
      ∀ i a E, Rd_entry_d i a A → Rd_entry_d i E B →
        ∃ r, M.mem r E ∧ Ec_eval_d ω κ L f g a r := by
  obtain_dep ⟨c, model⟩ := owner.code
  have closed := sc_v_bounded_omega_closed_l (ZF.modelsKP Z) owner.omega limit rank owner.omega_mem model
  exact es_closed_joint_fiber_l Z owner closed loc hW power seq fa fb large

include Z in
/-- 两张 ω 行表按零标记交错；返回的每一行仍可唯一读回原来的左右行。 -/
private theoremₛ js_countable_two_sided_rows_l
    {ω z S P A₀ A₁ B₀ B₁ : M.Domain}
    (hw : M.IsOmega ω)
    (hz : ∀ x, ¬ M.mem x z) (hzω : M.mem z ω)
    (a₀ : Fn0_d ω S A₀) (a₁ : Fn0_d ω S A₁)
    (b₀ : Fn0_d ω P B₀) (b₁ : Fn0_d ω P B₁) :
    ∃ A B, Fn0_d ω S A ∧ Fn0_d ω P B ∧
      (∀ i a, Rd_entry_d i a A₀ → ∃ n, Rd_entry_d n a A) ∧
      (∀ i a, Rd_entry_d i a A₁ → ∃ n, Rd_entry_d n a A) ∧
      (∀ i a T, Rd_entry_d i a A₀ → Rd_entry_d i T B₀ →
        ∃ n, Rd_entry_d n a A ∧ Rd_entry_d n T B) ∧
      (∀ i a T, Rd_entry_d i a A₁ → Rd_entry_d i T B₁ →
        ∃ n, Rd_entry_d n a A ∧ Rd_entry_d n T B) ∧
      ∀ n a T, Rd_entry_d n a A → Rd_entry_d n T B →
        ∃ p i j, KPair_d M p i j ∧
          ((i = z ∧ Rd_entry_d j a A₀ ∧ Rd_entry_d j T B₀) ∨
            (i ≠ z ∧ Rd_entry_d j a A₁ ∧ Rd_entry_d j T B₁)) := by
  classical
  obtain_dep ⟨o, so, hoω⟩ := hw.1.2 z hzω
  have hzo : o ≠ z := fun eq => hz z (eq ▸ so.predecessor_mem)
  obtainₛ W, square := ⟪ω × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ AW, aGraph, aRead := ⟪p ∈ W ↦ a ∈ S |
    ∃ i j, kpair0_sat_l(p, i, j) ∧
      ((i = z ∧ rd_entry0_sat_l(j, a, A₀)) ∨
        (¬ (i = z) ∧ rd_entry0_sat_l(j, a, A₁)))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain_dep ⟨i, hi, j, hj, pair⟩ := (square p).mp hp
    by_cases tag : i = z
    · obtain_dep ⟨a, _, hja⟩ := a₀.2.1 j hj
      exact ⟨a, i, j, pair, Or.inl ⟨tag, hja⟩⟩
    · obtain_dep ⟨a, _, hja⟩ := a₁.2.1 j hj
      exact ⟨a, i, j, pair, Or.inr ⟨tag, hja⟩⟩
  case unique =>
    intro p _ a b ha hb
    obtain_dep ⟨i, j, pair, branchA⟩ := ha
    obtain_dep ⟨i', j', pair', branchB⟩ := hb
    obtain_dep ⟨sameTag, sameIndex⟩ := kpair_injective_l M pair' pair
    subst i' j'
    rcases branchA with ⟨tag, ha⟩ | ⟨tag, ha⟩ <;>
      rcases branchB with ⟨tag', hb⟩ | ⟨tag', hb⟩
    · exact (fn0_function_l (ZF.modelsKP Z) a₀).1.2 j a b ha hb
    · exact (tag' tag).elim
    · exact (tag tag').elim
    · exact (fn0_function_l (ZF.modelsKP Z) a₁).1.2 j a b ha hb
  case bound =>
    intro p a _ ha
    obtain_dep ⟨_, _, _, branch⟩ := ha
    exact branch.elim (fun h => (a₀.bound_l h.2).2) (fun h => (a₁.bound_l h.2).2)
  have aW : Fn0_d W S AW := fn0_of_function_l (ZF.modelsKP Z) aGraph
  obtainₛ BW, bGraph, bRead := ⟪p ∈ W ↦ T ∈ P |
    ∃ i j, kpair0_sat_l(p, i, j) ∧
      ((i = z ∧ rd_entry0_sat_l(j, T, B₀)) ∨
        (¬ (i = z) ∧ rd_entry0_sat_l(j, T, B₁)))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain_dep ⟨i, hi, j, hj, pair⟩ := (square p).mp hp
    by_cases tag : i = z
    · obtain_dep ⟨T, _, hjT⟩ := b₀.2.1 j hj
      exact ⟨T, i, j, pair, Or.inl ⟨tag, hjT⟩⟩
    · obtain_dep ⟨T, _, hjT⟩ := b₁.2.1 j hj
      exact ⟨T, i, j, pair, Or.inr ⟨tag, hjT⟩⟩
  case unique =>
    intro p _ T U hT hU
    obtain_dep ⟨i, j, pair, branchT⟩ := hT
    obtain_dep ⟨i', j', pair', branchU⟩ := hU
    obtain_dep ⟨sameTag, sameIndex⟩ := kpair_injective_l M pair' pair
    subst i' j'
    rcases branchT with ⟨tag, hT⟩ | ⟨tag, hT⟩ <;>
      rcases branchU with ⟨tag', hU⟩ | ⟨tag', hU⟩
    · exact (fn0_function_l (ZF.modelsKP Z) b₀).1.2 j T U hT hU
    · exact (tag' tag).elim
    · exact (tag tag').elim
    · exact (fn0_function_l (ZF.modelsKP Z) b₁).1.2 j T U hT hU
  case bound =>
    intro p T _ hT
    obtain_dep ⟨_, _, _, branch⟩ := hT
    exact branch.elim (fun h => (b₀.bound_l h.2).2) (fun h => (b₁.bound_l h.2).2)
  have bW : Fn0_d W P BW := fn0_of_function_l (ZF.modelsKP Z) bGraph
  obtainₛ id, hid := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨inj, hinj⟩ := ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw ⟨id, hid.1⟩ ⟨id, hid.1⟩ square
  obtain_dep ⟨p₀, p₀pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total z z
  have hp₀ : M.mem p₀ W := (square p₀).mpr ⟨z, hzω, z, hzω, p₀pair⟩
  obtain_dep ⟨Ret, retGraph, retractRead⟩ :=
    ZF.injection_retract_l (kp_pair_l (ZF.modelsKP Z)) Z hinj (fun _ h => h) hp₀
  have ret : Fn0_d ω W Ret := fn0_of_function_l (ZF.modelsKP Z) retGraph
  obtain_dep ⟨A, compA⟩ := cp0_exists_l (ZF.modelsKP Z) ret aW
  obtain_dep ⟨B, compB⟩ := cp0_exists_l (ZF.modelsKP Z) ret bW
  have aFn : Fn0_d ω S A := compA.1
  have bFn : Fn0_d ω P B := compB.1
  have leftSupport i a (hia : Rd_entry_d i a A₀) : ∃ n, Rd_entry_d n a A := by
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total z i
    have hp : M.mem p W := (square p).mpr ⟨z, hzω, i, (a₀.bound_l hia).1, pair⟩
    obtain_dep ⟨n, _, hpn⟩ := hinj.1.2.2 p hp
    have hnp : Rd_entry_d n p Ret := retractRead p n hpn
    have hpa : Rd_entry_d p a AW :=
      (aRead p a).mpr ⟨hp, z, i, pair, Or.inl ⟨rfl, hia⟩⟩
    exact ⟨n, (compA.entry_l ret aW).mpr ⟨p, hnp, hpa⟩⟩
  have rightSupport i a (hia : Rd_entry_d i a A₁) : ∃ n, Rd_entry_d n a A := by
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total o i
    have hp : M.mem p W := (square p).mpr ⟨o, hoω, i, (a₁.bound_l hia).1, pair⟩
    obtain_dep ⟨n, _, hpn⟩ := hinj.1.2.2 p hp
    have hnp : Rd_entry_d n p Ret := retractRead p n hpn
    have hpa : Rd_entry_d p a AW :=
      (aRead p a).mpr ⟨hp, o, i, pair, Or.inr ⟨hzo, hia⟩⟩
    exact ⟨n, (compA.entry_l ret aW).mpr ⟨p, hnp, hpa⟩⟩
  have leftRows i a T (hia : Rd_entry_d i a A₀) (hiT : Rd_entry_d i T B₀) :
      ∃ n, Rd_entry_d n a A ∧ Rd_entry_d n T B := by
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total z i
    have hp : M.mem p W := (square p).mpr ⟨z, hzω, i, (a₀.bound_l hia).1, pair⟩
    obtain_dep ⟨n, _, hpn⟩ := hinj.1.2.2 p hp
    have hnp : Rd_entry_d n p Ret := retractRead p n hpn
    have hpa : Rd_entry_d p a AW :=
      (aRead p a).mpr ⟨hp, z, i, pair, Or.inl ⟨rfl, hia⟩⟩
    have hpT : Rd_entry_d p T BW :=
      (bRead p T).mpr ⟨hp, z, i, pair, Or.inl ⟨rfl, hiT⟩⟩
    exact ⟨n, (compA.entry_l ret aW).mpr ⟨p, hnp, hpa⟩,
      (compB.entry_l ret bW).mpr ⟨p, hnp, hpT⟩⟩
  have rightRows i a T (hia : Rd_entry_d i a A₁) (hiT : Rd_entry_d i T B₁) :
      ∃ n, Rd_entry_d n a A ∧ Rd_entry_d n T B := by
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total o i
    have hp : M.mem p W := (square p).mpr ⟨o, hoω, i, (a₁.bound_l hia).1, pair⟩
    obtain_dep ⟨n, _, hpn⟩ := hinj.1.2.2 p hp
    have hnp : Rd_entry_d n p Ret := retractRead p n hpn
    have hpa : Rd_entry_d p a AW :=
      (aRead p a).mpr ⟨hp, o, i, pair, Or.inr ⟨hzo, hia⟩⟩
    have hpT : Rd_entry_d p T BW :=
      (bRead p T).mpr ⟨hp, o, i, pair, Or.inr ⟨hzo, hiT⟩⟩
    exact ⟨n, (compA.entry_l ret aW).mpr ⟨p, hnp, hpa⟩,
      (compB.entry_l ret bW).mpr ⟨p, hnp, hpT⟩⟩
  have pairedRead n a T (hna : Rd_entry_d n a A) (hnT : Rd_entry_d n T B) :
      ∃ p i j, KPair_d M p i j ∧
        ((i = z ∧ Rd_entry_d j a A₀ ∧ Rd_entry_d j T B₀) ∨
          (i ≠ z ∧ Rd_entry_d j a A₁ ∧ Rd_entry_d j T B₁)) := by
    obtain_dep ⟨p, hnp, hpa⟩ := (compA.entry_l ret aW).mp hna
    obtain_dep ⟨q, hnq, hqT⟩ := (compB.entry_l ret bW).mp hnT
    have same : q = p := (fn0_function_l (ZF.modelsKP Z) ret).1.2 n q p hnq hnp
    subst q
    obtain_dep ⟨_, i, j, pair, branchA⟩ := (aRead p a).mp hpa
    obtain_dep ⟨_, i', j', pair', branchT⟩ := (bRead p T).mp hqT
    obtain_dep ⟨sameTag, sameIndex⟩ := kpair_injective_l M pair' pair
    subst i' j'
    rcases branchA with ⟨tag, ha⟩ | ⟨tag, ha⟩ <;>
      rcases branchT with ⟨tag', hT⟩ | ⟨tag', hT⟩
    · exact ⟨p, i, j, pair, Or.inl ⟨tag, ha, hT⟩⟩
    · exact (tag' tag).elim
    · exact (tag tag').elim
    · exact ⟨p, i, j, pair, Or.inr ⟨tag, ha, hT⟩⟩
  exact ⟨A, B, aFn, bFn, leftSupport, rightSupport, leftRows, rightRows, pairedRead⟩

/-- 同一支撑元素经共同坐标列和共同纤维求值时，两侧输出相等。 -/
private theoremₛ js_countable_closed_support_eval_agreement_l
    {ω κ L f g a b r₀ r₁ j l x u v : M.Domain}
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) (fg : Fn0_d ω κ g)
    (hax : Rd_entry_d j x a) (hbx : Rd_entry_d l x b)
    (hr₀ : Ec_eval_d ω κ L f g a r₀) (hr₁ : Ec_eval_d ω κ L f g b r₁)
    (hru : Rd_entry_d j u r₀) (hrv : Rd_entry_d l v r₁) : u = v := by
  obtain_dep ⟨m, q, hq, hqa, hqr⟩ := hr₀
  obtain_dep ⟨n, t, ht, htb, hts⟩ := hr₁
  have fFn : Fn0_d ω L f := fn0_of_function_l (ZF.modelsKP Z) ff.1
  obtain_dep ⟨p, hjp, hpx⟩ := (hqa.entry_l hq fFn).mp hax
  obtain_dep ⟨p', hlp', hp'x⟩ := (htb.entry_l ht fFn).mp hbx
  have same : p = p' := ff.2 p p' x hpx hp'x
  subst p'
  obtain_dep ⟨p₀, hjp₀, hpu⟩ := (hqr.entry_l hq fg).mp hru
  obtain_dep ⟨p₁, hlp₁, hp₁v⟩ := (hts.entry_l ht fg).mp hrv
  have left : p = p₀ := (fn0_function_l (ZF.modelsKP Z) hq).1.2 j p p₀ hjp hjp₀
  have right : p = p₁ := (fn0_function_l (ZF.modelsKP Z) ht).1.2 l p p₁ hlp' hlp₁
  subst p₀ p₁
  exact (fn0_function_l (ZF.modelsKP Z) fg).1.2 p u v hpu hp₁v

/-- 左右原支撑与原测度一测试行由同一闭支撑纤维实现。共同坐标只产生一个纤维值。 -/
theoremₛ js_cover_countable_bad_tree_closed_cross_support_realization_l
    {ω κ K V R δ L F W S P A₀ A₁ B₀ B₁ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K V R)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V) (limit : M.IsLimitOrdinal δ)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω V R κ L F)
    (hW : M.mem W V) (power : FilterZF.Source_d V K W)
    (seq : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S)
    (a₀ : Fn0_d ω S A₀) (a₁ : Fn0_d ω S A₁)
    (b₀ : Fn0_d ω P B₀) (b₁ : Fn0_d ω P B₁)
    (large₀ : ∀ i a E U, Rd_entry_d i a A₀ → Rd_entry_d i E B₀ →
      Rd_entry_d a U F → M.mem E U)
    (large₁ : ∀ i a E U, Rd_entry_d i a A₁ → Rd_entry_d i E B₁ →
      Rd_entry_d a U F → M.mem E U) :
    ∃ f g, M.mem f V ∧ M.mem g V ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ Fn0_d ω κ g ∧
      (∀ i a j x, Rd_entry_d i a A₀ → Rd_entry_d j x a → ∃ n, Rd_entry_d n x f) ∧
      (∀ i a j x, Rd_entry_d i a A₁ → Rd_entry_d j x a → ∃ n, Rd_entry_d n x f) ∧
      (∀ i a T, Rd_entry_d i a A₀ → Rd_entry_d i T B₀ →
        ∃ r, M.mem r T ∧ Ec_eval_d ω κ L f g a r) ∧
      (∀ i a T, Rd_entry_d i a A₁ → Rd_entry_d i T B₁ →
        ∃ r, M.mem r T ∧ Ec_eval_d ω κ L f g a r) ∧
      (∀ x, (∃ i a j, Rd_entry_d i a A₀ ∧ Rd_entry_d j x a) →
        (∃ k b l, Rd_entry_d k b A₁ ∧ Rd_entry_d l x b) →
        ∃ n, Rd_entry_d n x f ∧
          ∀ s t, Rd_entry_d n s g → Rd_entry_d n t g → s = t) ∧
      ∀ x i a j k b l r₀ r₁ u v,
        Rd_entry_d i a A₀ → Rd_entry_d j x a → Rd_entry_d k b A₁ → Rd_entry_d l x b →
        Ec_eval_d ω κ L f g a r₀ → Ec_eval_d ω κ L f g b r₁ →
        Rd_entry_d j u r₀ → Rd_entry_d l v r₁ → u = v := by
  obtain_dep ⟨z, hz, hzω⟩ := owner.omega.1.1
  obtain_dep ⟨A, B, aFn, bFn, leftSupport, rightSupport, leftRows, rightRows, pairedRead⟩ :=
    js_countable_two_sided_rows_l Z owner.omega hz hzω a₀ a₁ b₀ b₁
  have large : ∀ n a T U, Rd_entry_d n a A → Rd_entry_d n T B →
      Rd_entry_d a U F → M.mem T U := by
    intro n a T U hna hnT haU
    obtain_dep ⟨p, i, j, pair, branch⟩ := pairedRead n a T hna hnT
    rcases branch with ⟨tag, ha, hT⟩ | ⟨tag, ha, hT⟩
    · exact large₀ j a T U ha hT haU
    · exact large₁ j a T U ha hT haU
  obtain_dep ⟨f, g, hfV, hgV, ff, fg, covered, realizes⟩ :=
    js_cover_countable_rank_initial_closed_joint_fiber_l Z owner rank limit loc hW power
      seq aFn bFn large
  have leftCover i a j x (hia : Rd_entry_d i a A₀) (hjx : Rd_entry_d j x a) :
      ∃ n, Rd_entry_d n x f := by
    obtain_dep ⟨n, hna⟩ := leftSupport i a hia
    exact covered n a j x hna hjx
  have rightCover i a j x (hia : Rd_entry_d i a A₁) (hjx : Rd_entry_d j x a) :
      ∃ n, Rd_entry_d n x f := by
    obtain_dep ⟨n, hna⟩ := rightSupport i a hia
    exact covered n a j x hna hjx
  have leftRealize i a T (hia : Rd_entry_d i a A₀) (hiT : Rd_entry_d i T B₀) :
      ∃ r, M.mem r T ∧ Ec_eval_d ω κ L f g a r := by
    obtain_dep ⟨n, hna, hnT⟩ := leftRows i a T hia hiT
    exact realizes n a T hna hnT
  have rightRealize i a T (hia : Rd_entry_d i a A₁) (hiT : Rd_entry_d i T B₁) :
      ∃ r, M.mem r T ∧ Ec_eval_d ω κ L f g a r := by
    obtain_dep ⟨n, hna, hnT⟩ := rightRows i a T hia hiT
    exact realizes n a T hna hnT
  refine ⟨f, g, hfV, hgV, ff, fg, leftCover, rightCover, leftRealize, rightRealize, ?_, ?_⟩
  · intro x left right
    obtain_dep ⟨i, a, j, hia, hjx⟩ := left
    obtain_dep ⟨k, b, l, hkb, hlx⟩ := right
    obtain_dep ⟨n₀, hn₀x⟩ := leftCover i a j x hia hjx
    obtain_dep ⟨n₁, hn₁x⟩ := rightCover k b l x hkb hlx
    have same : n₀ = n₁ := ff.2 n₀ n₁ x hn₀x hn₁x
    subst n₁
    refine ⟨n₀, hn₀x, ?_⟩
    intro s t hs ht
    exact (fn0_function_l (ZF.modelsKP Z) fg).1.2 n₀ s t hs ht
  · intro x i a j k b l r₀ r₁ u v hia hjx hkb hlx hr₀ hr₁ hru hrv
    exact js_countable_closed_support_eval_agreement_l Z ff fg hjx hlx hr₀ hr₁ hru hrv

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
