import Conjectures.YesMetaSetTheory.JensenSteelRound070ActiveFamily.CoverCountableTreeRepresentatives
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCountableSlotNumbering
import Conjectures.YesMetaSetTheory.JensenSteelRound070ActiveFamily.CoverCountableTestRootReadback
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # §5.22 对实际指定的测度三元组回拉

根图读遍两根的普通代表。测度类型条件只施加于被查询的支撑、测度族和
低段测试集三个位置。这使实际树行上的测度判定可以接入同一次共同回拉。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ jbs_rep_l {ω N V c R L S π a h Y : M.Domain}
    (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (mem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N R)
    (map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V) (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S)
    (aS : M.mem a S) (typed : M.mem h N ∧ ∃ D, Fn0_d D Y h) :
    ∃ n D D' h', M.mem n ω ∧ Fn0_d n L a ∧ Fn0_d D Y h ∧ Rd_entry_d D D' π ∧ Rd_entry_d h h' π := by
  obtain_dep ⟨n, hn, fa⟩ := (supports a).mp aS
  obtain_dep ⟨hN, D, fh⟩ := typed
  have dN := sc_function_domain_mem_l Z hw tn mem theory hN fh
  obtain_dep ⟨D', _, dd⟩ := map.2.2 D dN
  obtain_dep ⟨h', _, hh⟩ := map.2.2 h hN
  exact ⟨n, D, D', h', hn, fn0_of_function_l (ZF.modelsKP Z) fa, fh, dd, hh⟩

/-- 指定的三元查询在这两张实际图上的测度兑现条件。 -/
noncomputable def Js_countable_selected_measure_d (x₀ x₁ x₂ j₀ j₁ R₀ W : M.Domain)
    (upperTruth : Prop) : Prop :=
  ∀ a F x, Rd_entry_d x₀ a j₀ → Rd_entry_d x₁ F j₀ → Rd_entry_d x₂ x j₁ → Fn0_d R₀ W F →
    ∃ U, Rd_entry_d x₂ x j₀ ∧ Rd_entry_d a U F ∧ (M.mem x U ↔ upperTruth)

/-- 从同一可数坏树的两根及其普通代表构造共同回拉，兑现实际指定的一条
测度查询。三条原代表和这次查询的正负测试留在同一份记录中。 -/
theoremₛ js_cover_countable_tree_selected_test_l (CM : M.Models ZFC)
    {ω Hull β a α T Q G E Applied Degree Nu Lambda Drop cut c₀ c₁ S₀ S₁ X₀ X₁ Y₀ Y₁
      N V V₀ δ P P' π L K K' S C U A₀ B₀ G₀ A₁ B₁ G₁ c R R₀ R₁ R₂ W x₀ x₁ x₂ : M.Domain}
    (hw : M.IsOmega ω) (hull : M.TransitiveSet Hull) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Hull ω)
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degree Nu Lambda Drop) (prior : M.mem β a)
    (hQ : M.mem Q Hull) (models : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (row₀ : Rd_entry_d β c₀ Q) (row₁ : Rd_entry_d a c₁ Q)
    (model₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ X₀ S₀) (model₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ X₁ S₁)
    (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (mem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N R)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (closed : Ec_closed_d ω N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S)
    (left : Js_countable_root_names_d X₀ S C U A₀ B₀ G₀)
    (right : Js_countable_root_names_d X₁ S C U A₁ B₁ G₁)
    (hit₀ : ∀ x a T, Rd_entry_d x a A₀ → Rd_entry_d x T B₀ →
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T')
    (hit₁ : ∀ x a T, Rd_entry_d x a A₁ → Rd_entry_d x T B₁ →
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T')
    (type₀ : ∀ x T h, Rd_entry_d x T B₀ → Rd_entry_d x h G₀ → ∃ D, Fn0_d D Y₀ h ∧ M.MemberSubset T D)
    (type₁ : ∀ x T h, Rd_entry_d x T B₁ → Rd_entry_d x h G₁ → ∃ D, Fn0_d D Y₁ h ∧ M.MemberSubset T D)
    (typeShared : ∀ x T h, M.mem x cut → M.mem x X₁ → Rd_entry_d x T B₀ → Rd_entry_d x h G₀ →
      ∃ D, Fn0_d D Y₁ h ∧ M.MemberSubset T D)
    (hx₀ : M.mem x₀ X₀) (hx₁ : M.mem x₁ X₀) (hx₂ : M.mem x₂ cut ∧ M.mem x₂ X₀ ∧ M.mem x₂ X₁)
    (atom₀ : ∀ h, Rd_entry_d x₀ h G₀ → M.mem h N ∧ ∃ D, Fn0_d D R₀ h)
    (atom₁ : ∀ h, Rd_entry_d x₁ h G₀ → M.mem h N ∧ ∃ D, Fn0_d D R₁ h)
    (atom₂ : ∀ h, Rd_entry_d x₂ h G₀ → M.mem h N ∧ ∃ D, Fn0_d D R₂ h)
    (r₀N : M.mem R₀ N) (r₁N : M.mem R₁ N) (r₂N : M.mem R₂ N) (wN : M.mem W N) :
    ∃ f g j₀ j₁, ∃ (v : Fin 26 → M.Domain) (w : Fin 8 → M.Domain),
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ M.mem g N ∧ Fn0_d ω K g ∧
      (∀ i k x y s t, Rd_entry_d i x f → Rd_entry_d k y f →
        Rd_entry_d i s g → Rd_entry_d k t g → M.mem x y → M.mem s t) ∧
      Fn0_d X₀ Y₀ j₀ ∧ Fn0_d X₁ Y₁ j₁ ∧
      (∀ x, M.mem x cut → M.mem x X₀ → M.mem x X₁ → ∀ y, Rd_entry_d x y j₀ ↔ Rd_entry_d x y j₁) ∧
      Rd_entry_d x₀ (v 3) A₀ ∧ Rd_entry_d x₁ (v 4) A₀ ∧ Rd_entry_d x₂ (v 5) A₀ ∧
      Rd_entry_d x₀ (v 12) G₀ ∧ Rd_entry_d x₁ (v 14) G₀ ∧ Rd_entry_d x₂ (v 16) G₀ ∧
      v 18 = R₀ ∧ v 24 = W ∧ Js_countable_measure_record_d ω L K K' π v w ∧
      Js_countable_selected_measure_d x₀ x₁ x₂ j₀ j₁ R₀ W (Js_countable_measure_upper_d K' v w) := by
  obtain_dep ⟨Z₀, Z₁, H, E₀, E₁, roots⟩ :=
    js_cover_countable_tree_root_indices_l Z (δ := cut) hw hull small tree prior hQ models
  obtain_dep ⟨d₀, _, old₀, md₀⟩ := roots.own₀
  obtain_dep ⟨d₁, _, old₁, md₁⟩ := roots.own₁
  have eq₀ := tree.models.2 β d₀ c₀ old₀ row₀
  have eq₁ := tree.models.2 a d₁ c₁ old₁ row₁
  subst d₀ d₁
  have e₀ := (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) md₀.1 model₀.1).1
  have e₁ := (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) md₁.1 model₁.1).1
  subst Z₀ Z₁
  obtain_dep ⟨A, B, J, columns, hits, read₀, read₁⟩ :=
    js_cover_countable_tree_names_l Z roots left right hit₀ hit₁
  have fA := columns.support
  have fB := columns.test
  have fG := columns.graph
  have common := (roots.low x₂).mpr hx₂
  have leftRead x i T h (xi : Rd_entry_d x i E₀) (it : Rd_entry_d i T B) (ih : Rd_entry_d i h J) :
      Rd_entry_d x T B₀ ∧ Rd_entry_d x h G₀ := by
    obtain_dep ⟨a, _, ia⟩ := fA.2.1 i (roots.left.bound_l xi).2
    exact (read₀ x i a T h xi ia it ih).2
  have rightRead x i T h (xi : Rd_entry_d x i E₁) (it : Rd_entry_d i T B) (ih : Rd_entry_d i h J) :
      ∃ D, Fn0_d D Y₁ h ∧ M.MemberSubset T D := by
    obtain_dep ⟨a, _, ia⟩ := fA.2.1 i (roots.right.bound_l xi).2
    rcases read₁ x i a T h xi ia it ih with ⟨hx, _, xT, xh⟩ | ⟨_, _, xT, xh⟩
    · have lowCut := (roots.low x).mp hx
      exact typeShared x T h lowCut.1 lowCut.2.2 xT xh
    · exact type₁ x T h xT xh
  obtain_dep ⟨i₀, hi₀, xi₀⟩ := roots.left.2.1 x₀ hx₀
  obtain_dep ⟨i₁, hi₁, xi₁⟩ := roots.left.2.1 x₁ hx₁
  obtain_dep ⟨i₂, hi₂, xi₂⟩ := roots.right.2.1 x₂ hx₂.2.2
  obtain_dep ⟨a₀, a₀S, ia₀⟩ := fA.2.1 i₀ hi₀
  obtain_dep ⟨a₁, a₁S, ia₁⟩ := fA.2.1 i₁ hi₁
  obtain_dep ⟨a₂, a₂S, ia₂⟩ := fA.2.1 i₂ hi₂
  obtain_dep ⟨T₀, _, it₀⟩ := fB.2.1 i₀ hi₀
  obtain_dep ⟨T₁, _, it₁⟩ := fB.2.1 i₁ hi₁
  obtain_dep ⟨T₂, _, it₂⟩ := fB.2.1 i₂ hi₂
  obtain_dep ⟨h₀, _, ih₀⟩ := fG.2.1 i₀ hi₀
  obtain_dep ⟨h₁, _, ih₁⟩ := fG.2.1 i₁ hi₁
  obtain_dep ⟨h₂, _, ih₂⟩ := fG.2.1 i₂ hi₂
  obtain_dep ⟨xa₀, _, xh₀⟩ := read₀ x₀ i₀ a₀ T₀ h₀ xi₀ ia₀ it₀ ih₀
  obtain_dep ⟨xa₁, _, xh₁⟩ := read₀ x₁ i₁ a₁ T₁ h₁ xi₁ ia₁ it₁ ih₁
  have rep₂ : Rd_entry_d x₂ a₂ A₀ ∧ Rd_entry_d x₂ h₂ G₀ := by
    rcases read₁ x₂ i₂ a₂ T₂ h₂ xi₂ ia₂ it₂ ih₂ with ⟨_, xa₂, _, xh₂⟩ | ⟨no, _⟩
    · exact ⟨xa₂, xh₂⟩
    · exact (no common).elim
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  obtain_dep ⟨n₀, D₀, D₀', h₀', hn₀, fa₀, fh₀, d₀, hh₀⟩ :=
    jbs_rep_l Z hw tN mem theory map supports a₀S (atom₀ h₀ xh₀)
  obtain_dep ⟨n₁, D₁, D₁', h₁', hn₁, fa₁, fh₁, d₁, hh₁⟩ :=
    jbs_rep_l Z hw tN mem theory map supports a₁S (atom₁ h₁ xh₁)
  obtain_dep ⟨n₂, D₂, D₂', h₂', hn₂, fa₂, fh₂, d₂, hh₂⟩ :=
    jbs_rep_l Z hw tN mem theory map supports a₂S (atom₂ h₂ rep₂.2)
  obtain_dep ⟨R₀', _, rr₀⟩ := map.2.2 R₀ r₀N
  obtain_dep ⟨R₁', _, rr₁⟩ := map.2.2 R₁ r₁N
  obtain_dep ⟨R₂', _, rr₂⟩ := map.2.2 R₂ r₂N
  obtain_dep ⟨W', _, ww⟩ := map.2.2 W wN
  let v : Fin 26 → M.Domain := fun i => [n₀, n₁, n₂, a₀, a₁, a₂, D₀, D₀', D₁, D₁', D₂, D₂',
    h₀, h₀', h₁, h₁', h₂, h₂', R₀, R₀', R₁, R₁', R₂, R₂', W, W'].get i
  have atom : Js_countable_measure_atom_d ω L π v :=
    ⟨hn₀, hn₁, hn₂, fa₀, fa₁, fa₂, d₀, d₁, d₂, hh₀, hh₁, hh₂, fh₀, fh₁, fh₂, rr₀, rr₁, rr₂, ww⟩
  obtain_dep ⟨p, pack⟩ := rt_tuple_exists_l (ZF.modelsKP Z) v
  obtainₛ Atoms, atomSet := ⟪{p}⟫
  have atoms q (hq : M.mem q Atoms) : ∃ v, Rt_tuple_d v q ∧ Js_countable_measure_atom_d ω L π v :=
    ((atomSet q).mp hq).symm ▸ ⟨v, pack, atom⟩
  obtain_dep ⟨zero, _, hzero⟩ := hw.1.1
  obtainₛ Query, query := ⟪{zero}⟫
  have subQuery : M.MemberSubset Query ω := fun k hk => ((query k).mp hk).symm ▸ hzero
  obtainₛ En, en := ⟪Query ↪ ω⟫ using (kp_pair_l (ZF.modelsKP Z)) via subQuery
  have hp := (atomSet p).mpr rfl
  obtainₛ Raw, raw, readRaw := ⟪Query ↦ p⟫ using (kp_pair_l (ZF.modelsKP Z)) via hp
  obtain_dep ⟨Slots, Rows, J₀, J₁, A', B', G', Tag, Back, slots⟩ :=
    js_cover_countable_reserve_slots_l Z hw ⟨En, en⟩ (fn0_of_function_l (ZF.modelsKP Z) raw) roots.left roots.right fA fB fG
  have hits' k a T (ka : Rd_entry_d k a A') (kT : Rd_entry_d k T B') :
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T' := by
    obtain_dep ⟨i, ki, ia⟩ := (slots.supports.entry_l slots.back fA).mp ka
    obtain_dep ⟨j, kj, jT⟩ := (slots.tests.entry_l slots.back fB).mp kT
    have ij := (fn0_function_l (ZF.modelsKP Z) slots.back).1.2 k i j ki kj
    exact hits i a T ia (ij.symm ▸ jT)
  have types₀' x k T h (xk : Rd_entry_d x k J₀) (kT : Rd_entry_d k T B') (kh : Rd_entry_d k h G') :
      ∃ D, Fn0_d D Y₀ h ∧ M.MemberSubset T D := by
    obtain_dep ⟨i, xi, ki⟩ := slots.read_left x k xk
    obtain ⟨xT, xh⟩ := leftRead x i T h xi ((slots.tests.value_l slots.back fB ki).mp kT)
      ((slots.functions.value_l slots.back fG ki).mp kh)
    exact type₀ x T h xT xh
  have types₁' x k T h (xk : Rd_entry_d x k J₁) (kT : Rd_entry_d k T B') (kh : Rd_entry_d k h G') :
      ∃ D, Fn0_d D Y₁ h ∧ M.MemberSubset T D := by
    obtain_dep ⟨i, xi, ki⟩ := slots.read_right x k xk
    exact rightRead x i T h xi ((slots.tests.value_l slots.back fB ki).mp kT)
      ((slots.functions.value_l slots.back fG ki).mp kh)
  have same x (hx : M.mem x H) k l a b h e (xk : Rd_entry_d x k J₀) (xl : Rd_entry_d x l J₁)
      (ka : Rd_entry_d k a A') (lb : Rd_entry_d l b A') (kh : Rd_entry_d k h G') (le : Rd_entry_d l e G') :
      a = b ∧ h = e := by
    obtain_dep ⟨i, xi, ki⟩ := slots.read_left x k xk
    obtain_dep ⟨j, xj, lj⟩ := slots.read_right x l xl
    exact Js_countable_tree_root_indices_d.same_rows_l Z roots fA fG x hx i j a b h e xi xj ((slots.supports.value_l slots.back fA ki).mp ka)
      ((slots.supports.value_l slots.back fA lj).mp lb) ((slots.functions.value_l slots.back fG ki).mp kh)
      ((slots.functions.value_l slots.back fG lj).mp le)
  obtain_dep ⟨_, _, _, Saved, f, g, j₀, j₁, table, ff, gN, fg, order, _, fj₀, fj₁, _, _, agree, measured⟩ :=
    js_cover_countable_test_roots_l Z CM hw tN tV emb rud closed rank limit power ωL low upper fixedω fixed
      imageK spaces atoms slots.slots slots.rows supports slots.supports.1 slots.tests.1 hits' slots.functions.1
      slots.left slots.right slots.outside₀ slots.outside₁ types₀' types₁'
      (fun x hx => ((roots.low x).mp hx).2.1) (fun x hx => ((roots.low x).mp hx).2.2) same
  have zQ := (query zero).mpr rfl
  have zp := (readRaw zero p).mpr ⟨zQ, rfl⟩
  obtain_dep ⟨k, _, zk⟩ := slots.query.1.2.2 zero zQ
  have kp := (slots.query_rows k p).mpr ⟨zero, zk, zp⟩
  obtain_dep ⟨pSaved, _, saved⟩ := table.records.2.1 k (slots.rows.bound_l kp).1
  obtain_dep ⟨w, wpack, layout, _, _⟩ := table.row k p pSaved kp saved v pack
  obtain_dep ⟨k₀, xk₀, ki₀⟩ := slots.put_left x₀ i₀ xi₀
  obtain_dep ⟨k₁, xk₁, ki₁⟩ := slots.put_left x₁ i₁ xi₁
  obtain_dep ⟨k₂, xk₂, ki₂⟩ := slots.put_right x₂ i₂ xi₂
  refine ⟨f, g, j₀, j₁, v, w, ff, gN, fg, order, fj₀, fj₁,
    (fun x h₀ h₁ h₂ y => agree x ((roots.low x).mpr ⟨h₀, h₁, h₂⟩) y),
    xa₀, xa₁, rep₂.1, xh₀, xh₁, rep₂.2, rfl, rfl, layout, ?_⟩
  intro a F x va vF vx family
  obtain_dep ⟨w', U, wpack', both, comp, correct⟩ := measured k p pSaved kp saved v pack x₀ x₁ x₂ k₀ k₁ k₂ a F x
    xk₀ xk₁ xk₂ ((slots.supports.value_l slots.back fA ki₀).mpr ia₀)
    ((slots.supports.value_l slots.back fA ki₁).mpr ia₁) ((slots.supports.value_l slots.back fA ki₂).mpr ia₂)
    ((slots.functions.value_l slots.back fG ki₀).mpr ih₀) ((slots.functions.value_l slots.back fG ki₁).mpr ih₁)
    ((slots.functions.value_l slots.back fG ki₂).mpr ih₂) va vF vx common family
  exact ⟨U, both, comp, (rt_tuple_inj_l wpack' wpack) ▸ correct⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
