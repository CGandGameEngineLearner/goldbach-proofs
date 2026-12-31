import Conjectures.YesMetaSetTheory.JensenSteelRound070ActiveFamily.CoverCountableTreeSelectedTest
import Conjectures.YesMetaSetTheory.JensenSteelPositiveSupportCanonicalFormulaTest.CoverPositiveDegreeAppliedTest
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # §5.22 原后继活动行上的测度读回

原载荷确定所属模型的局部扩张子。用原有限幂的相对幂集读取全部测度，
从其图得到确切的支撑定义域和分量值域，再兑现同一活动行的测度查询。
正度施加测试提供的真值集和测度行搬运，再由原活动测度族读回为实际
有限支撑上的 ultrafilter，并保留树中代表元行的三项真实坐标。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原活动后继的测度图定义在拥有者内的整个有限支撑空间上，其精确值域
也属于拥有者。已有相对幂集由原活动局部性构造。 -/
theoremₛ js_cover_countable_active_family_l
    {ω T Q G E i s c X R K p κ L F : M.Domain}
    (step : It_step_d Z ω T Q G E i s) (models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (ic : Rd_entry_d i c Q) (ip : Rd_entry_d i p E)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R)
    (payload : It_payload_d p κ L F) :
    ∃ k d b j S W, It_pred_d T k s ∧ Rd_entry_d k d Q ∧ Rd_entry_d s b Q ∧ It_map_d G k s j ∧
      It_active_d Z ω c d b j p ∧ It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R κ L F ∧ M.mem F X ∧
      M.mem S X ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S ∧ M.mem W X ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) W F ∧
      Em_source_d ω κ L X F ∧ Fn0_d S W F := by
  obtain_dep ⟨k, c', d, b, j, p', pred, ic', kd, sb, edge, ip', kind⟩ := step
  have eqC := models.2 i c' c ic' ic
  have eqP := moves.2 i p' p ip' ip
  subst c' p'
  have active : It_active_d Z ω c d b j p := by
    rcases kind with ⟨empty, _⟩ | active
    · obtain_dep ⟨r, pair, _⟩ := payload
      obtain_dep ⟨u, hu, _⟩ := (kpair_union_l M pair r).mpr (Or.inr rfl)
      exact (empty u hu).elim
    · exact active
  have loc := active.local_mem_l Z owner.omega owner.transitive model payload
  obtain_dep ⟨_, _, LL, fX, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨c, model⟩).mp loc
  obtain_dep ⟨S, sX, support⟩ := (owner.sequences_l (ZF.modelsKP Z)).1 L LL
  obtain_dep ⟨W, wX, range⟩ := sc_range_source_l Z owner.omega owner.transitive model owner.theory fX
  have family := loc.measures_l Z owner.omega (owner.read_source_l Z) owner.code owner.theory
    (js_phalanx_owner_finite_powers_l Z owner loc)
  have total a (ha : M.mem a S) : ∃ U, M.mem U W ∧ Rd_entry_d a U F := by
    obtain_dep ⟨n, hn, fa⟩ := (support a).mp ha
    obtain_dep ⟨U, au⟩ := family.total n a hn (fn0_of_function_l (ZF.modelsKP Z) fa)
    exact ⟨U, (range U).mpr ⟨a, au⟩, au⟩
  have domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) S F := by
    intro a
    refine ⟨fun ha => (total a ha).imp (fun _ h => h.2), ?_⟩
    rintro ⟨U, au⟩
    obtain_dep ⟨n, _, hn, fa, _, _⟩ := family.measure a U au
    exact (support a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fa⟩
  have graph := loc.function_l Z owner.transitive (owner.algebra_l (ZF.modelsKP Z)).pair owner.code
  exact ⟨k, d, b, j, S, W, pred, kd, sb, edge, active, loc, fX, sX, support, wX, range, family,
    fn0_of_function_l (ZF.modelsKP Z) ⟨graph, domain, total⟩⟩

/-- 当根图中的测度族正是原后继载荷时，支撑和值域的识别足以兑现查询。
返回同一原活动箭头上的实际分量、相对测度和由共同回拉保存的正负判定。 -/
theoremₛ js_cover_countable_active_step_test_l
    {ω T Q G E i s c X R K p κ L F S W x₀ x₁ x₂ j₀ j₁ a x : M.Domain}
    {upperTruth : Prop}
    (step : It_step_d Z ω T Q G E i s) (models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (ic : Rd_entry_d i c Q) (ip : Rd_entry_d i p E)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R)
    (payload : It_payload_d p κ L F) (support : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) W F)
    (measured : Js_countable_selected_measure_d x₀ x₁ x₂ j₀ j₁ S W upperTruth)
    (va : Rd_entry_d x₀ a j₀) (vF : Rd_entry_d x₁ F j₀) (vx : Rd_entry_d x₂ x j₁) :
    ∃ k d b j U n D, It_pred_d T k s ∧ Rd_entry_d k d Q ∧ Rd_entry_d s b Q ∧ It_map_d G k s j ∧
      It_active_d Z ω c d b j p ∧ Rd_entry_d x₂ x j₀ ∧ Rd_entry_d a U F ∧
      M.mem n ω ∧ Fn0_d n L a ∧ Ep_space_d κ n D ∧ Sf_ultra_d X D U ∧ (M.mem x U ↔ upperTruth) := by
  obtain_dep ⟨k, d, b, j, S', W', pred, kd, sb, edge, active, _, _, _, sp, _, ran, family, graph⟩ :=
    js_cover_countable_active_family_l Z step models moves ic ip model owner payload
  have eS := Z.1.eq_of_same_members S' S (fun a => (sp a).trans (support a).symm)
  have eW := ran.eq Z.1 range
  subst S' W'
  obtain_dep ⟨U, both, au, truth⟩ := measured a F x va vF vx graph
  obtain_dep ⟨n, D, hn, fa, space, ultra⟩ := family.measure a U au
  exact ⟨k, d, b, j, U, n, D, pred, kd, sb, edge, active, both, au, hn, fa, space, ultra, truth⟩

/-- 原活动载荷的任一真实测度分量都在精确支撑上，并由原测度族读回有限
支撑空间与 ultrafilter。这里不要求预先给出支撑或值域的外生识别。 -/
theoremₛ js_cover_countable_active_fiber_l
    {ω T Q G E i s c X R K p κ L F a U : M.Domain}
    (step : It_step_d Z ω T Q G E i s) (models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (ic : Rd_entry_d i c Q) (ip : Rd_entry_d i p E)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R)
    (payload : It_payload_d p κ L F) (aU : Rd_entry_d a U F) :
    ∃ k d b j S W n D, It_pred_d T k s ∧ Rd_entry_d k d Q ∧ Rd_entry_d s b Q ∧ It_map_d G k s j ∧
      It_active_d Z ω c d b j p ∧ M.mem S X ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S ∧
      M.mem W X ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) W F ∧ Em_source_d ω κ L X F ∧ Fn0_d S W F ∧
      M.mem a S ∧ Rd_entry_d a U F ∧ M.mem n ω ∧ Fn0_d n L a ∧
      Ep_space_d κ n D ∧ Sf_ultra_d X D U := by
  obtain_dep ⟨k, d, b, j, S, W, pred, kd, sb, edge, active, _, fX, sX, support, wX, range,
      family, graph⟩ :=
    js_cover_countable_active_family_l Z step models moves ic ip model owner payload
  obtain_dep ⟨n, D, hn, fa, space, ultra⟩ := family.measure a U aU
  have aS : M.mem a S :=
    (support a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fa⟩
  exact ⟨k, d, b, j, S, W, n, D, pred, kd, sb, edge, active, sX, support, wX, range, family,
    graph, aS, aU, hn, fa, space, ultra⟩

/-- 正度施加测试的真值集与原活动测度族在同一载荷分量上汇合：正度行给出
`U`，原活动树给出实际箭头、精确支撑和 ultrafilter；代表元行的三个坐标
原样保留，并在正度集合上读回 Σ₁ 真值。 -/
theoremₛ js_cover_countable_active_positive_representative_fiber_l
    {ω T Q G E i s cA X R K pA κ L F
      κ' K₀ K₁ KO KO' C C' R' c c' π A B A' B' H H' ρ p Y Qr d S α β
      O O' V V' b b' σ L' F' n D a x₀ x₁ x₂ j₀ j₁ x : M.Domain}
    (step : It_step_d Z ω T Q G E i s) (models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (ic : Rd_entry_d i cA Q) (ip : Rd_entry_d i pA E)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) cA X R) (ownerActive : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R)
    (payload : It_payload_d pA κ L F)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ C R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ C' R')
    (mc : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' C C' π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) C π κ κ')
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) H C A B) (pred' : Spred_d (kp_pair_l (ZF.modelsKP Z)) H' C' A' B')
    (lift : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) H B H' B' π pred.1 pred'.1)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α C)
    (stage : Ra_r1_d (ZF.modelsKP Z) ω A α H C ρ p β Y Qr d S)
    (closed : Ra_closed_d Qr Y) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω H C ρ)
    (pC : M.mem p C) (generated : Ra_r1_gen_d (ZF.modelsKP Z) ω H C ρ p)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ KO O V) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ KO' O' V')
    (mo : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O V) (mo' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' V')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ) (κfixed : Rd_entry_d κ κ σ)
    (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (length : Rd_entry_d L L' σ) (extender : Rd_entry_d F F' σ)
    (agree : Ea_agree_d ω κ C O) (agree' : Ea_agree_d ω κ C' O')
    (family : Em_source_d ω κ L O F) (family' : Em_source_d ω κ L' O' F')
    (nw : M.mem n ω) (space : Ep_space_d κ n D) (supportPos : Ei_d ω L a)
    (supportFn : Fn0_d n L a)
    {m : Nat} {φ : Formula 1 (m + 1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π)
    (va : Rd_entry_d x₀ a j₀) (vF : Rd_entry_d x₁ F j₀) (vx : Rd_entry_d x₂ x j₁) :
    ∃ dC' : M.MemberSubset D C', ∃ k d b j Sactive Wactive nf Df a' U U' Tpos,
      It_pred_d T k s ∧ Rd_entry_d k d Q ∧ Rd_entry_d s b Q ∧ It_map_d G k s j ∧
      It_active_d Z ω cA d b j pA ∧
      M.mem Sactive X ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L Sactive ∧ M.mem Wactive X ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) Wactive F ∧
      Em_source_d ω κ L X F ∧ Fn0_d Sactive Wactive F ∧
      Rd_entry_d a a' σ ∧ Ei_d ω L' a' ∧
      Rd_entry_d a U F ∧ Rd_entry_d a' U' F' ∧
      M.mem a Sactive ∧ M.mem nf ω ∧ Fn0_d nf L a ∧ Ep_space_d κ nf Df ∧ Sf_ultra_d X Df U ∧
      M.mem Tpos Y ∧ M.mem Tpos C ∧ M.mem Tpos C' ∧ M.MemberSubset Tpos D ∧
      Rd_entry_d Tpos Tpos σ ∧ (M.mem Tpos U ↔ M.mem Tpos U') ∧
      (∀ y, M.mem y Tpos → Rd_entry_d y y π) ∧
      (∀ y, M.mem y Tpos ↔ ∃ hx : M.mem y D,
        Formula.satisfies (η'.push ⟨y, dC' y hx⟩) φ) ∧
      (M.mem Tpos U → M.mem Tpos U' ∧ ∀ y, M.mem y Tpos →
        ∃ hx : M.mem y D, Formula.satisfies (η'.push ⟨y, dC' y hx⟩) φ) ∧
      Rd_entry_d x₀ a j₀ ∧ Rd_entry_d x₁ F j₀ ∧ Rd_entry_d x₂ x j₁ := by
  obtain_dep ⟨dC', a', U, U', Tpos, aa', support', aU, aU', tY, tC, tC', sub, tt,
      measure, fixed, read⟩ :=
    js_cover_positive_degree_applied_test_l Z source target mc mc' root critical pred pred' lift oa
      level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low length
      extender agree agree' family family' nw space supportPos supportFn hφ cφ η η' parameters
  obtain_dep ⟨k, d, b, j, Sactive, Wactive, nf, Df, predTree, kd, sb, edge, active, sX, supportActive,
      wX, range, familyActive, graph, aS, aUfiber, hn, fa, spaceFiber, ultra⟩ :=
    js_cover_countable_active_fiber_l Z step models moves ic ip model ownerActive payload aU
  have measureOne : M.mem Tpos U → M.mem Tpos U' ∧ ∀ y, M.mem y Tpos →
      ∃ hx : M.mem y D, Formula.satisfies (η'.push ⟨y, dC' y hx⟩) φ := by
    intro h
    exact ⟨measure.mp h, fun y hy => (read y).mp hy⟩
  exact ⟨dC', k, d, b, j, Sactive, Wactive, nf, Df, a', U, U', Tpos, predTree, kd, sb, edge, active, sX,
    supportActive, wX, range, familyActive, graph, aa', support', aUfiber, aU', aS, hn, fa,
    spaceFiber, ultra, tY, tC, tC', sub, tt, measure, fixed, read, measureOne, va, vF, vx⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
