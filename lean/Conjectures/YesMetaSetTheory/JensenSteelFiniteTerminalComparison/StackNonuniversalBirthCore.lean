import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.StackNonuniversalBirthMouse
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.Support_PredicateCoreSoundness
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # Jensen–Steel 4.24 中实际出生后继的编号与第一核 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_stack_numbered_hull_predecessor_l
    {ω A s c Y R β L H p Ω X f : M.Domain}
    (hw : M.IsOmega ω) (os : M.IsOrdinal s) (level : Ja_value_d A s Y)
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y A R)
    (ob : M.IsOrdinal β) (order : Ra_order_value_d A β Y L)
    (hull : Ra_sw_closed_d (ZF.modelsKP Z) ω A Y L H) (pH : M.mem p H)
    (low : M.MemberSubset Ω H) (xY : M.mem X Y) (fH : M.mem f H)
    (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω) :
    M.mem X H ∧ M.MemberSubset X H := by
  have trY := ja_value_trans_l (ZF.models_kpi_l Z) level
  have closed := hull.rud_l Z hw os level ob order pred pH
  obtain_dep ⟨V, vH, range⟩ := closed.exists_l (ZF.modelsKP Z) .range fH fH fH
  let F := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) pred.1.2.1
  let v : F.Domain := ⟨V, hull.1 V vH⟩
  let g : F.Domain := ⟨f, hull.1 f fH⟩
  let ρ : Env F 2 := ⟨Fin.cases v (fun _ => g), fun _ => g⟩
  let matrix : Formula 1 3 := fn0_m .newest (.bound 1) (.bound 2)
  have dmatrix : matrix.IsDelta0 := fn0_delta_l ..
  have cmatrix : matrix.FreeClosed :=
    fn0_m_freeClosed .newest (.bound 1) (.bound 2) rfl rfl rfl
  have read (U : F.Domain) :
      Formula.satisfies (ρ.push U) (pr_base_m matrix) ↔ Fn0_d U.val V f :=
    (pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred trY (ρ.push U) matrix dmatrix).trans
      (fn0_sat_l Z.1 (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := pred) (ρ.push U)) .newest (.bound 1) (.bound 2))
  have bounded : Fn0_d X V f :=
    (fn0_of_function_l (ZF.modelsKP Z) numbering.1).retarget_l (C := V)
      (fun x y edge => (range y).mpr ⟨x, edge⟩)
  obtain_dep ⟨U, uH, sat⟩ := hull.host_witness_l Z hw os level ob order pred
    (fun _ _ => Iff.rfl) pH (.bounded (.pure dmatrix)) (pr_base_closed_l _ cmatrix) ρ
    (Fin.cases vH (fun _ => fH)) ⟨⟨X, xY⟩, (read ⟨X, xY⟩).mpr bounded⟩
  have domain {B T : M.Domain} (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f B T) (x : M.Domain) :
      M.mem x B ↔ ∃ y, Rd_entry_d x y f :=
    ⟨fun hx => (fn.2.2 x hx).imp (fun _ h => h.2),
      fun ⟨_, edge⟩ => fn.input_mem_of_pairMember edge⟩
  have equal := Z.1.eq_of_same_members U.val X (fun x =>
    (domain (fn0_function_l (ZF.modelsKP Z) ((read U).mp sat)) x).trans (domain numbering.1 x).symm)
  refine ⟨equal ▸ uH, ?_⟩
  intro x hx
  obtain_dep ⟨i, iΩ, xi⟩ := numbering.1.2.2 x hx
  have iH := low i iΩ
  obtain_dep ⟨B, bH, fiber⟩ := closed.exists_l (ZF.modelsKP Z) .fiber fH iH iH
  have one y : M.mem y B ↔ y = x := by
    refine ⟨fun hy => numbering.2 y x i ((fiber y).mp hy) xi, ?_⟩
    intro equal
    exact equal.symm ▸ (fiber x).mpr xi
  have joined : Rd_fun_d .union B B B x := fun y =>
    ⟨fun hy => ⟨x, (one x).mpr rfl, hy⟩,
      fun ⟨z, hz, hy⟩ => (one z).mp hz ▸ hy⟩
  exact closed .union B B B bH bH bH x joined

private theoremₛ js_stack_birth_numbering_of_hull_parameters_l
    {ω A s c Y R β L H p Ω X f : M.Domain}
    (hw : M.IsOmega ω) (os : M.IsOrdinal s) (level : Ja_value_d A s Y) (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y A R)
    (ob : M.IsOrdinal β) (order : Ra_order_value_d A β Y L)
    (hull : Ra_sw_closed_d (ZF.modelsKP Z) ω A Y L H) (pH : M.mem p H)
    (xH : M.mem X H) (ΩH : M.mem Ω H) (fY : M.mem f Y)
    (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω) :
    ∃ g, M.mem g H ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g X Ω := by
  let F := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) pred.1.2.1
  let x : F.Domain := ⟨X, hull.1 X xH⟩
  let κ : F.Domain := ⟨Ω, hull.1 Ω ΩH⟩
  let ρ : Env F 2 := ⟨Fin.cases x (fun _ => κ), fun _ => x⟩
  let matrix : Formula 1 3 := co_inj0_m (.bound 1) (.bound 2) .newest
  have dmatrix : matrix.IsDelta0 := co_inj0_delta_l ..
  have cmatrix : matrix.FreeClosed := co_inj0_m_freeClosed (.bound 1) (.bound 2) .newest rfl rfl rfl
  have read (g : F.Domain) : Formula.satisfies (ρ.push g) (pr_base_m matrix) ↔
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g.val X Ω :=
    (pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred (ja_value_trans_l (ZF.models_kpi_l Z) level) (ρ.push g) matrix dmatrix).trans
      ((co_inj0_sat_l Z.1 (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := pred) (ρ.push g)) (.bound 1) (.bound 2) .newest).trans
        (co_inj0_iff_l (ZF.modelsKP Z)))
  obtain_dep ⟨g, gH, sat⟩ := hull.host_witness_l Z hw os level ob order pred
    (fun _ _ => Iff.rfl) pH (.bounded (.pure dmatrix)) (pr_base_closed_l _ cmatrix) ρ
    (Fin.cases xH (fun _ => ΩH)) ⟨⟨f, fY⟩, (read ⟨f, fY⟩).mpr numbering⟩
  exact ⟨g.val, gH, (read g).mp sat⟩

/-- 第一壳若取到实际前驱的编号，低序数纤维读回前驱的所有元素。
    编号的定义域读回前驱本身，谓词截取和有限基闭性随即读回整个后继。 -/
theoremₛ js_stack_birth_core_of_hull_numbering_l
    {ω A s c Y R Ω p H B E j i X f : M.Domain}
    (hw : M.IsOmega ω) (os : M.IsOrdinal s) (level : Ja_value_d A s Y)
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y A R) (param : Ra_p1_d (ZF.modelsKP Z) ω c Y Ω p)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A s Y Ω p H B E j i)
    (step : Ja_step_d A X Y)
    (fH : M.mem f H) (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω) :
    i = s ∧ B = Y ∧ E = A ∧ Rd_entry_d p p j ∧ H = Y ∧
      ∀ x, M.mem x Y → Rd_entry_d x x j := by
  obtain_dep ⟨T, β, L, seed, ob, order, hull⟩ := core.hull
  have pH := hull.1 p ((seed p).mpr (.inr rfl))
  have low : M.MemberSubset Ω H := fun x hx => hull.1 x ((seed x).mpr (.inl hx))
  obtain ⟨xH, members⟩ := js_stack_numbered_hull_predecessor_l Z hw os level pred ob order
    hull.2.1 pH low (ja_step_spec_l (ZF.models_kpi_l Z) step).2.2 fH numbering
  have trY := ja_value_trans_l (ZF.models_kpi_l Z) level
  have closedY := ja_value_closed_l (ZF.models_kpi_l Z) os level
  have closedH : Ra_closed_d A H := by
    refine ⟨hull.2.1.rud_l Z hw os level ob order pred pH, ?_⟩
    intro x hx P cut
    let F := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) pred.1.2.1
    let u : F.Domain := ⟨x, hull.2.1.1 x hx⟩
    let ρ : Env F 1 := ⟨fun _ => u, fun _ => u⟩
    have read (V : F.Domain) :
        Formula.satisfies (ρ.push V) (pr_cut_m (.bound 1) .newest) ↔ Ra_cut_d A x V.val :=
      pr_cut_term_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred trY (ρ.push V) (.bound 1) .newest
    let v : F.Domain := ⟨P, closedY.2 x u.property P cut⟩
    obtain_dep ⟨V, vH, sat⟩ := hull.2.1.host_witness_l Z hw os level ob order pred
      (fun _ _ => Iff.rfl) pH (.bounded (.cut ..)) (pr_cut_closed_l _ _ rfl rfl) ρ
      (fun _ => hx) ⟨v, (read v).mpr cut⟩
    exact ra_cut_unique_l Z.1 ((read V).mp sat) cut ▸ vH
  have covered := ja_step_le_l (ZF.models_kpi_l Z) members xH closedH step
  obtain_dep ⟨F, iso, inverse, _⟩ := core.collapse
  have fixed x (hx : M.mem x Y) : Rd_entry_d x x j := by
    obtain_dep ⟨y, _, xy⟩ := iso.function.2.1 x (covered x hx)
    have canonical := iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) (ja_value_trans_l (ZF.models_kpi_l Z) core.level.2.1) xy
    have same := mc_fixed_transitive_l (ZF.models_kpi_l Z) trY covered hx canonical
    exact (inverse x x).mpr (same.symm ▸ xy)
  exact core.sound_of_fixed_mark_l Z hw os level pred param (fun x hx => fixed x (pred.2.1 x hx))

/-- 从同一编号的规范选值，或前驱与 Ω 的实际原像，读回同一个出生的遗漏集。
    载体、谓词和宏索引均保持原比较的出生后继。 -/
theoremₛ js_stack_birth_core_readback_l
    {ω G U Ω b β D a X Y s A c R p H B E j i f : M.Domain}
    (hw : M.IsOmega ω) (os : M.IsOrdinal s)
    (birth : Js_stack_subset_birth_d G U Ω b β D a X Y)
    (level : Ja_value_d G s Y) (trace : Ra_cut_d G Y A)
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y A R) (param : Ra_p1_d (ZF.modelsKP Z) ω c Y Ω p)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A s Y Ω p H B E j i)
    (fY : M.mem f Y) (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω)
    (available : (∀ β L, M.IsOrdinal β → Ra_order_value_d A β Y L →
      ∃ q n F r m e σ, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω q n F r ∧ M.mem m ω ∧ M.mem e ω ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) σ e Ω ∧ Ra_sw_val_d (ZF.modelsKP Z) A Y L p q m σ f) ∨
      (M.mem X H ∧ M.mem Ω H)) :
    i = s ∧ B = Y ∧ E = A ∧ H = Y ∧ M.mem D B := by
  obtain_dep ⟨T, γ, L, seed, og, order, hull⟩ := core.hull
  have low : M.MemberSubset Ω H := fun x hx => hull.1 x ((seed x).mpr (.inl hx))
  have pH := hull.1 p ((seed p).mpr (.inr rfl))
  have traceLevel := ja_value_trace_l (ZF.models_kpi_l Z) os level trace
  have existsNumbering : ∃ g, M.mem g H ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g X Ω := by
    rcases available with chosen | ⟨xH, ΩH⟩
    · obtain_dep ⟨q, n, F, r, m, e, σ, program, mw, ew, fn, value⟩ := chosen γ L og order
      exact ⟨f, hull.2.1.2 p pH q n F r program m mw e ew σ (fn.mono_target_l (kp_pair_l (ZF.modelsKP Z)) low) f fY value,
        numbering⟩
    · exact js_stack_birth_numbering_of_hull_parameters_l Z hw os traceLevel pred og order
        hull.2.1 pH xH ΩH fY numbering
  obtain_dep ⟨g, gH, injective⟩ := existsNumbering
  have step : Ja_step_d A X Y := ja_step_congr_l (ZF.models_kpi_l Z) birth.step
    (fun x hx y hy => ⟨trace.2 y ((ja_value_trans_l (ZF.models_kpi_l Z) level) x hx y hy),
      fun h => (trace.1 y h).2⟩)
  obtain ⟨ei, eb, ee, _, eh, _⟩ := js_stack_birth_core_of_hull_numbering_l Z hw os traceLevel
    pred param core step gH injective
  exact ⟨ei, eb, ee, eh, eb.symm ▸ birth.new_member⟩

/-- 用实际末序列造出出生后继的原候选四元组。定义 4.10 的登记只读取原初段、
    健全性和第一投影。登记后，原并栈的成员等式把同一个遗漏集读回原栈。 -/
theoremₛ js_stack_short_contradiction_of_birth_numbering_l
    {ω G R N n U Ω b β D a X Y s A c S p f C : M.Domain}
    (hw : M.IsOmega ω) (on : M.IsOrdinal n)
    (last : Ja_value_d G n N) (indexed : Je_seq_indexed_d G)
    (base : Ra_level_d G R) (rU : M.MemberSubset R U) (ΩU : M.mem Ω U)
    (stack : Ja_value_d G b U)
    (βn : M.mem β n) (limβ : M.IsLimitOrdinal β) (sβ : M.mem s β)
    (birth : Js_stack_subset_birth_d G U Ω b β D a X Y)
    (level : Ja_value_d G s Y) (trace : Ra_cut_d G Y A)
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y A S) (param : Ra_p1_d (ZF.modelsKP Z) ω c Y Ω p)
    (fY : M.mem f Y) (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω)
    (available : ∀ {H B E j i : M.Domain}, Ra_c1_d (ZF.modelsKP Z) ω A s Y Ω p H B E j i →
      (∀ γ L, M.IsOrdinal γ → Ra_order_value_d A γ Y L →
      ∃ q m F r k e σ, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω q m F r ∧ M.mem k ω ∧ M.mem e ω ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) σ e Ω ∧ Ra_sw_val_d (ZF.modelsKP Z) A Y L p q k σ f) ∨
      (M.mem X H ∧ M.mem Ω H))
    (register : ∀ {i V r η P T E d W q j : M.Domain},
      (∃ h, M.mem h i ∧ Ja_value_d G h R) → M.mem V N →
      M.IsOrdinal η → Ra_height_d η V → Ja_value_d P i V →
      Je_seq_passive_cut_d G η P → Js_stack_top_rows_d G η T →
      Ra_cut_d P V E → Spred_d (kp_pair_l (ZF.modelsKP Z)) d V E W → Ra_pr1_d (ZF.modelsKP Z) ω d V Ω →
      Ra_c1_d (ZF.modelsKP Z) ω E i V Ω q V V E j i →
      Rd_quad_d r V η P T → M.mem r C)
    (members : ∀ x, M.mem x U ↔
      ∃ r V η P T, M.mem r C ∧ Rd_quad_d r V η P T ∧ M.mem x V) :
    False := by
  have os := limβ.1.mem sβ
  have sn := on.transitive β βn s sβ
  have yN := ja_value_mem_l (ZF.models_kpi_l Z) sn level last
  have uY : M.MemberSubset U Y := fun x hx => (ja_step_spec_l (ZF.models_kpi_l Z) birth.step).2.1 x
    (ja_value_mono_l (ZF.models_kpi_l Z) birth.after_stack stack birth.predecessor x hx)
  obtain_dep ⟨h, oh, baseLevel⟩ := base
  have indexBelow := ja_index_le_of_ordinals_l Z hw oh os baseLevel level
    (fun x hx _ => uY x (rU x hx))
  have hlt : M.mem h s := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oh os with eq | lt | gt
    · have rY := ja_value_unique_l (ZF.models_kpi_l Z) (eq ▸ baseLevel) level
      exact (birth.absent (rU D (rY.symm ▸ birth.new_member))).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s (indexBelow s gt)).elim
  have traceLevel := ja_value_trace_l (ZF.models_kpi_l Z) os level trace
  have low := (ja_value_trans_l (ZF.models_kpi_l Z) level) Ω (uY Ω ΩU)
  obtain_dep ⟨H, B, E, j, i, core⟩ := param.core_l Z hw os traceLevel pred low
  obtain ⟨ei, eb, ee, eh, dB⟩ := js_stack_birth_core_readback_l Z hw os birth level trace
    pred param core fY numbering (available core)
  subst i
  subst B
  subst E
  subst H
  obtain_dep ⟨η, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω os
  have oη := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) (hw.isOrdinal (ZF.modelsKP Z)) os mul
  have height := ja_height_l Z hw os mul level
  obtain_dep ⟨P, E, passive, _, cutP, cutG, _, pLevel, _⟩ :=
    stacking_shared_passive_prefix_l Z (E₁ := G) (lam := η) os level height
      (fun _ hx => hx) indexed indexed (fun _ _ _ _ _ _ => Iff.rfl)
  have cut : Ra_cut_d P Y A := ra_cut_unique_l Z.1 cutG trace ▸ cutP
  obtainₛ T, readTop := ⟪r ∈ G | ∃ κ ext, Rd_triple_d(r, η, κ, ext)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have top : Js_stack_top_rows_d G η T := readTop
  obtain ⟨r, row⟩ := rd_quad_exists_l (ZF.modelsKP Z) Y η P T
  have rC := register ⟨h, hlt, baseLevel⟩ yN oη height pLevel passive top cut pred param.1 core row
  exact birth.absent ((members D).mpr ⟨r, Y, η, P, T, rC, row, dB⟩)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
