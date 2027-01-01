import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.StackNonuniversalBirthCoreCriticalPoint
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition


/-! # Jensen–Steel 4.24 Claim 2 的出生后继应答图 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同编号初段复制。下方的边逐点限制自上方边。 -/
structure Js_stack_initial_segment_copy_d (ω s T Q J T' Q' J' : M.Domain) : Prop where
  diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω s T Q J
  order : ∀ i j, M.mem i s → M.mem j s → (Rd_entry_d i j T ↔ Rd_entry_d i j T')
  nodes : ∀ i c X R, M.mem i s → Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R →
    ∃ d Y S, Rd_entry_d i d Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.MemberSubset X Y ∧ M.MemberSubset R S
  maps : ∀ i j f, It_map_d J i j f →
    ∃ g, It_map_d J' i j g ∧ ∀ x y, Rd_entry_d x y f → Rd_entry_d x y g

private set_predicate Js_stack_restricted_limit_leg_d / js_stack_restricted_limit_leg_m
    (Q P Y i f) in M using Z.1 :=
  ⟪∃ c X R g, rd_entry0_sat_l(i, c, Q) ∧ kpair0_sat_l(c, X, R) ∧
    rd_entry0_sat_l(i, g, P) ∧ Res0_d(f, g, X, Y)⟫

/-- 限制上方入腿并证明原枝良基。结点之间只用载体及关系包含和原图限制。 -/
theoremₛ js_stack_branch_of_initial_segment_copy_l
    {ω s T Q J T' Q' J' B Y S P : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal s)
    (copy : Js_stack_initial_segment_copy_d Z ω s T Q J T' Q' J')
    (above : It_branch_d s T' B) (upper : It_realizer_d Z B Q' J' Y S P)
    (wf : Wf_rel_d Y S) :
    It_wf_branch_d Z ω s T Q J B := by
  have branch : It_branch_d s T B := by
    refine ⟨above.subset, ?_, ?_, above.cofinal⟩
    · intro i j hi hj
      rcases above.chain i j hi hj with ij | ji
      · exact Or.inl ((copy.order i j (above.subset i hi) (above.subset j hj)).mpr ij)
      · exact Or.inr ((copy.order j i (above.subset j hj) (above.subset i hi)).mpr ji)
    · intro i j ij hj
      obtain ⟨hi, hj'⟩ := copy.diagram.order.bound i j ij
      exact above.down i j ((copy.order i j hi hj').mp ij) hj
  have upperLeg i c X R g (hi : M.mem i B) (ic : Rd_entry_d i c Q)
      (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (ig : Rd_entry_d i g P) :
      ∃ V W, M.MemberSubset X V ∧ M.MemberSubset R W ∧ Fn0_d V Y g ∧
        ∀ x y u v, Rd_entry_d x u g → Rd_entry_d y v g → Rd_entry_d x y W → Rd_entry_d u v S := by
    obtain_dep ⟨d, V, W, id, target, carriers, relations⟩ :=
      copy.nodes i c X R (above.subset i hi) ic model
    have maps := upper.maps i g d V W ig id target
    exact ⟨V, W, carriers, relations, maps.1, maps.2⟩
  obtainₛ _A, _range, F, function, read :=
    ⟪i ∈ B ↦ f | Js_stack_restricted_limit_leg_d(Q, P, Y, i, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨c, X, R, ic, model⟩ := copy.diagram.model_l Z (above.subset i hi)
    obtain_dep ⟨g, ig⟩ := (upper.domain i).mp hi
    obtain_dep ⟨f, restriction⟩ := res0_exists_l (ZF.modelsKP Z) g X Y
    exact ⟨f, c, X, R, g, ic, model.1, ig, restriction⟩
  case unique =>
    intro i hi f f' hf hf'
    obtain_dep ⟨c, X, R, g, ic, pair, ig, restriction⟩ := hf
    obtain_dep ⟨c', X', R', g', ic', pair', ig', restriction'⟩ := hf'
    have codeEq := copy.diagram.model_function.2 i c' c ic' ic
    subst c'
    obtain ⟨carrierEq, relationEq⟩ := kpair_injective_l M pair pair'
    subst X' R'
    have legEq := upper.function.2 i g' g ig' ig
    subst g'
    obtain_dep ⟨d, V, W, id, model⟩ := copy.diagram.model_l Z (above.subset i hi)
    have codeEq := copy.diagram.model_function.2 i d c id ic
    subst d
    obtain ⟨carrierEq, relationEq⟩ := kpair_injective_l M pair model.1
    subst V W
    obtain_dep ⟨_, _, _, _, fn, _⟩ := upperLeg i c X R g hi ic model ig
    exact (res0_restriction_l (ZF.modelsKP Z) fn restriction).eq Z.1 (res0_restriction_l (ZF.modelsKP Z) fn restriction')
  have leg i f c X R (hf : Rd_entry_d i f F) (ic : Rd_entry_d i c Q)
      (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) :
      ∃ g, Rd_entry_d i g P ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) f g X ∧ Fn0_d X Y f ∧
        ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → Rd_entry_d x y R → Rd_entry_d u v S := by
    obtain_dep ⟨hi, d, V, W, g, id, pair, ig, restriction⟩ := (read i f).mp hf
    have codeEq := copy.diagram.model_function.2 i d c id ic
    subst d
    obtain ⟨carrierEq, relationEq⟩ := kpair_injective_l M model.1 pair
    subst V W
    obtain_dep ⟨V, W, carriers, relations, fn, preserve⟩ := upperLeg i c X R g hi ic model ig
    have restricted := res0_restriction_l (ZF.modelsKP Z) fn restriction
    refine ⟨g, ig, restricted, fn0_of_function_l (ZF.modelsKP Z)
      (restricted.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) fn) carriers), ?_⟩
    intro x y u v xu yv xy
    obtain_dep ⟨p, hpair, hpR⟩ := xy
    exact preserve x y u v ((restricted.2 x u).mp xu).2 ((restricted.2 y v).mp yv).2
      ⟨p, hpair, relations p hpR⟩
  have actual : It_realizer_d Z B Q J Y S F := by
    refine ⟨function.1, function.2.1, ?_, ?_⟩
    · intro i f c X R hf ic model
      obtain_dep ⟨_, _, _, fn, preserve⟩ := leg i f c X R hf ic model
      exact ⟨fn, preserve⟩
    · intro i j f u v edge iu jv x y z xy yz
      have hi := ((read i u).mp iu).1
      have hj := ((read j v).mp jv).1
      obtain_dep ⟨c, X, R, ic, lower⟩ := copy.diagram.model_l Z (branch.subset i hi)
      obtain_dep ⟨d, V, W, jd, next⟩ := copy.diagram.model_l Z (branch.subset j hj)
      obtain_dep ⟨g, ig, left, _, _⟩ := leg i u c X R iu ic lower
      obtain_dep ⟨h, jh, right, _, _⟩ := leg j v d V W jv jd next
      obtain_dep ⟨e, edge', includes⟩ := copy.maps i j f edge
      have lowerMap := copy.diagram.elementary i j f c X R d V W edge ic jd lower next
      exact (left.2 x z).mpr ⟨lowerMap.1.1.input_mem_of_pairMember xy,
        upper.commute i j e g h edge' ig jh x y z (includes x y xy) ((right.2 y z).mp yz).2⟩
  obtain_dep ⟨i, hi⟩ := limit.2.1
  obtain_dep ⟨j, hj, _⟩ := branch.cofinal i hi
  exact it_realized_branch_l Z hw copy.diagram branch ⟨j, hj⟩ actual wf

/-- 按原上方应答表复制下方可数极限位置。每个位置保留实际图表。 -/
structure Js_stack_countable_position_copy_d (ω D D' A F Fresponse : M.Domain) : Prop where
  positions : Fn0_d D D' F
  responses : Fn0_d D' A Fresponse
  copy : ∀ t t', Rd_entry_d t t' F →
    ∃ s T Q J T' Q' J', Rd_quad_d t s T Q J ∧ Rd_quad_d t' s T' Q' J' ∧
      M.IsLimitOrdinal s ∧ (∃ f, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f s ω) ∧
      Js_stack_initial_segment_copy_d Z ω s T Q J T' Q' J'
  selected : ∀ t' B s T' Q' J', Rd_entry_d t' B Fresponse → Rd_quad_d t' s T' Q' J' →
    It_branch_d s T' B ∧ ∃ Y S P, It_realizer_d Z B Q' J' Y S P ∧ Wf_rel_d Y S

def Js_stack_countable_limit_responses_d (ω D A F : M.Domain) : Prop :=
  Fn0_d D A F ∧ ∀ t B, Rd_entry_d t B F →
    ∃ s T Q J, Rd_quad_d t s T Q J ∧ M.IsLimitOrdinal s ∧
      (∃ e, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e s ω) ∧ It_wf_branch_d Z ω s T Q J B

/-- 复合原位置图与原应答图，在原位置上得到同编号的良基枝。 -/
theoremₛ js_stack_countable_limit_responses_of_copy_l
    {ω D D' A F Fresponse : M.Domain} (hw : M.IsOmega ω)
    (copied : Js_stack_countable_position_copy_d Z ω D D' A F Fresponse) :
    ∃ Ψ, Js_stack_countable_limit_responses_d Z ω D A Ψ ∧
      ∀ t B, Rd_entry_d t B Ψ ↔ ∃ t', Rd_entry_d t t' F ∧ Rd_entry_d t' B Fresponse := by
  obtain_dep ⟨Ψ, comp⟩ := cp0_exists_l (ZF.modelsKP Z) copied.positions copied.responses
  have read t B : Rd_entry_d t B Ψ ↔ ∃ t', Rd_entry_d t t' F ∧ Rd_entry_d t' B Fresponse :=
    comp.entry_l copied.positions copied.responses
  refine ⟨Ψ, ⟨comp.1, ?_⟩, read⟩
  intro t B edge
  obtain_dep ⟨t', tt', tB⟩ := (read t B).mp edge
  obtain_dep ⟨s, T, Q, J, T', Q', J', lower, upper, limit, countable, copy⟩ := copied.copy t t' tt'
  obtain_dep ⟨above, Y, S, P, cone, wf⟩ := copied.selected t' B s T' Q' J' tB upper
  exact ⟨s, T, Q, J, lower, limit, countable,
    js_stack_branch_of_initial_segment_copy_l Z hw limit copy above cone wf⟩

/-- 原末序列中的第一核候选，保存载体、被动截段与主动顶行。 -/
structure Js_stack_birth_archive_candidate_d (ω Ω G N R i V r η P T : M.Domain) : Prop where
  extendsRoot : ∃ h, M.mem h i ∧ Ja_value_d G h R
  inLast : M.mem V N
  ordinal : M.IsOrdinal η
  height : Ra_height_d η V
  level : Ja_value_d P i V
  passive : Je_seq_passive_cut_d G η P
  top : Js_stack_top_rows_d G η T
  code : Rd_quad_d r V η P T
  firstCore : ∃ Q d W q j, Ra_cut_d P V Q ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d V Q W ∧
    Ra_pr1_d (ZF.modelsKP Z) ω d V Ω ∧ Ra_c1_d (ZF.modelsKP Z) ω Q i V Ω q V V Q j i

include Z in
private theoremₛ js_stack_birth_archive_code_eq_l {r r' V η P T : M.Domain}
    (old : Rd_quad_d r V η P T) (new : Rd_quad_d r' V η P T) : r = r' := by
  obtain_dep ⟨p, pair, q, tail, head⟩ := old
  obtain_dep ⟨p', pair', q', tail', head'⟩ := new
  have ep := kpair_unique_l M Z.1 pair' pair
  subst p'
  have eq := kpair_unique_l M Z.1 tail' tail
  subst q'
  exact kpair_unique_l M Z.1 head head'

/-- 对同一出生核，将覆盖原合法位置的复制应答送入原档案的满栈登记规则。
    登记返回的四元组与原缺口反证中使用的四元组具有相同坐标。 -/
theoremₛ js_stack_nonuniversal_successor_cut_of_copied_responses_l
    {ω Ω F N Rrel G n C E U b δ lam R : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω F N Rrel)
    (next : Js_internal_cardinal_successor_d Z N Ω lam)
    (on : M.IsOrdinal n) (last : Ja_value_d G n N)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) G n) (indexed : Je_seq_indexed_d G)
    (cardinalΩ : ∀ ξ f, M.mem ξ Ω → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ξ Ω)
    (base : Ra_level_d G R) (rU : M.MemberSubset R U)
    (ob : M.IsOrdinal b) (oδ : M.IsOrdinal δ)
    (stack : Ja_value_d G b U) (height : Ra_height_d δ U) (ΩU : M.mem Ω U)
    (passive : Je_seq_passive_cut_d G δ E) (bound : M.MemberSubset δ lam)
    (legal : M.Domain → M.Domain → Prop)
    (copyFromLast : ∀ {i V r η P T : M.Domain}, Js_stack_birth_archive_candidate_d Z ω Ω G N R i V r η P T →
      ∃ D D' A Fcopy Fresponse, (∀ t, M.mem t D ↔ legal r t) ∧
        Js_stack_countable_position_copy_d Z ω D D' A Fcopy Fresponse)
    (registerCandidate : ∀ {i V r η P T D A Ψ : M.Domain}, Js_stack_birth_archive_candidate_d Z ω Ω G N R i V r η P T →
      (∀ t, M.mem t D ↔ legal r t) → Js_stack_countable_limit_responses_d Z ω D A Ψ →
      ∃ r', M.mem r' C ∧ Rd_quad_d r' V η P T)
    (members : ∀ x, M.mem x U ↔
      ∃ r V η P T, M.mem r C ∧ Rd_quad_d r V η P T ∧ M.mem x V) :
    ∃ β L, M.mem β n ∧ M.mem L N ∧ M.IsLimitOrdinal β ∧
      Ja_value_d G β L ∧ Ra_height_d lam L ∧ U = L ∧ δ = lam ∧ Je_seq_passive_cut_d G lam E := by
  refine js_stack_nonuniversal_successor_cut_of_registration_l Z source next on last
    acceptable indexed cardinalΩ base rU ob oδ stack height ΩU passive bound ?_ members
  intro i V r η P T Q d W q j extendsRoot inLast ordinal vh level rows top trace pred pr1 core code
  have candidate : Js_stack_birth_archive_candidate_d Z ω Ω G N R i V r η P T :=
    ⟨extendsRoot, inLast, ordinal, vh, level, rows, top, code, Q, d, W, q, j, trace, pred, pr1, core⟩
  obtain_dep ⟨D, D', A, Fcopy, Fresponse, positions, copy⟩ := copyFromLast candidate
  obtain_dep ⟨Ψ, response, _⟩ := js_stack_countable_limit_responses_of_copy_l Z source.omega copy
  obtain_dep ⟨r', hr', archived⟩ := registerCandidate candidate positions response
  exact js_stack_birth_archive_code_eq_l Z archived code ▸ hr'

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
