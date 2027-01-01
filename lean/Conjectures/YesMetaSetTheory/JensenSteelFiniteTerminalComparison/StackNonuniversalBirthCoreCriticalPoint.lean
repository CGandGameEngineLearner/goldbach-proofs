import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.StackNonuniversalBirthCore
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_FineStructure_PredicateCoreHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInitialAgreement
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # Jensen–Steel 4.24 中实际出生后继第一核的最小移动序数 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 后继宏层的极限序数至多等于前驱的序数高度。 -/
private theoremₛ js_stack_birth_limit_subset_predecessor_l
    {ω G a X Y ν : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (predecessor : Ja_value_d G a X)
    (step : Ja_step_d G X Y) (lim : M.IsLimitOrdinal ν) (νY : M.mem ν Y) :
    M.MemberSubset ν X := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨s, os, successor⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain_dep ⟨W, level⟩ := ja_value_exists_l (ZF.models_kpi_l Z) G s
  have equal := ja_step_unique_l (ZF.models_kpi_l Z) (ja_successor_l (ZF.models_kpi_l Z) oa successor predecessor level) step
  have yLevel : Ja_value_d G s Y := equal ▸ level
  obtain_dep ⟨heightY, product, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω os
  obtain_dep ⟨heightX, previous, addition⟩ :=
    (ZF.ordinalMultiplication_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) ow oa successor).mp product
  have hx := ja_height_l Z hw oa previous predecessor
  have hy := ja_height_l Z hw os product yLevel
  have νheight := (hy ν).mpr ⟨νY, lim.1⟩
  rcases (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow addition).mp νheight with below | ⟨n, nw, tail⟩
  · have oh := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow oa previous
    exact fun x xν => ((hx x).mp (oh.transitive ν below x xν)).1
  · have empty : ∀ x, ¬ M.mem x n := by
      intro x xn
      obtain_dep ⟨m, mw, sn⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ⟨x, xn⟩
      obtain_dep ⟨v, _, sv⟩ := (ZF.ordinalAddition_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) (ow.mem mw) sn).mp tail
      obtain_dep ⟨w, wν, vw⟩ := lim.2.2 v sv.predecessor_mem
      rcases (sv w).mp wν with wv | same
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) v ((lim.1.mem sv.predecessor_mem).transitive w wv v vw)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) v (Z.1.eq_of_same_members w v same ▸ vw)
    have equal := (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) empty).mp tail
    exact fun x xν => ((hx x).mp (equal ▸ xν)).1

/-- 反射一个目标层内的实际短编号。陪域见证由定义域这个参数有界。 -/
private theoremₛ js_stack_birth_reflect_short_injection_l
    {B E d S Y A c R j κ ν Ω f : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B E S) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y A R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) d S c R j src.1 dst.1)
    (trB : M.TransitiveSet B) (trY : M.TransitiveSet Y)
    (κν : Rd_entry_d κ ν j) (Ων : M.mem Ω ν) (fY : M.mem f Y)
    (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ν Ω) :
    ∃ g ξ, M.mem g B ∧ M.mem ξ κ ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g κ ξ := by
  let x : {a // M.mem a B} := ⟨κ, map.inject.1.input_mem_of_pairMember κν⟩
  let y : {a // M.mem a Y} := ⟨ν, map.inject.1.output_mem_of_pairMember κν⟩
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) src.1.2.1) 1 := ⟨fun _ => x, fun _ => x⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) dst.1.2.1) 1 := ⟨fun _ => y, fun _ => y⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ (Formula.existsMem (.bound 1) (co_inj0_m (.bound 2) .newest (.bound 1)))
    delta0 := deltaₛ .existsMem _ (co_inj0_delta_l ..) }
  have read (τ : Env M 1) g : φ.toUnarySchema.denote τ g ↔
      ∃ ξ, M.mem ξ (τ.bound 0) ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g (τ.bound 0) ξ := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, co_inj0_sat_l Z.1]
    change (∃ ξ, M.mem ξ (τ.bound 0) ∧ Co_inj0_d (τ.bound 0) ξ g) ↔ _
    exact exists_congr fun _ => and_congr_right fun _ => co_inj0_iff_l (ZF.modelsKP Z)
  have transfer := map.source (.existsE (pr_base_m φ.code.erase))
    (pr_base_closed_l _ φ.code.closed) (.existsE (.bounded (.pure φ.delta0))) ρ η (fun _ => κν)
  have target := (pr_exists_base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) dst trY η φ).mpr
    ⟨f, fY, (read _ f).mpr ⟨Ω, Ων, numbering⟩⟩
  obtain_dep ⟨g, gB, value⟩ := (pr_exists_base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src trB ρ φ).mp (transfer.mpr target)
  obtain_dep ⟨ξ, ξκ, injection⟩ := (read _ g).mp value
  exact ⟨g, ξ, gB, ξκ, injection⟩

/-- 较短编号经逆坍塌搬运后，新增点的标签已有一个固定原像。 -/
private theoremₛ js_stack_birth_short_injection_precludes_move_l
    {B E d S Y A c R j κ ν ξ g : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B E S) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y A R)
    (map : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) d S c R j src.1 dst.1)
    (trB : M.TransitiveSet B) (trY : M.TransitiveSet Y)
    (oκ : M.IsOrdinal κ) (κν : Rd_entry_d κ ν j) (newPoint : M.mem κ ν)
    (fixed : ∀ x, M.mem x κ → Rd_entry_d x x j)
    (ξκ : M.mem ξ κ) (gB : M.mem g B) (injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g κ ξ) :
    False := by
  obtain_dep ⟨h, _, gh⟩ := map.inject.1.2.2 g gB
  let env (D E F : M.Domain) : Env M 3 := ⟨fun i => [D, E, F].get i, fun _ => D⟩
  let φ : Formula 1 3 := co_inj0_m (.bound 0) (.bound 1) (.bound 2)
  have read D E F : Formula.satisfies (env D E F) φ ↔ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F D E :=
    (co_inj0_sat_l Z.1 (env D E F) (.bound 0) (.bound 1) (.bound 2)).trans (co_inj0_iff_l (ZF.modelsKP Z))
  have move := map.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst trB trY
    (show φ.IsDelta0 from co_inj0_delta_l ..)
    (show φ.FreeClosed from co_inj0_m_freeClosed _ _ _ rfl rfl rfl)
    (env κ ξ g) (env ν ξ h) (Fin.cases κν (Fin.cases (fixed ξ ξκ) (Fin.cases gh (fun u => u.elim0))))
  have hInj := (read ν ξ h).mp (move.mp ((read κ ξ g).mpr injection))
  obtain_dep ⟨i, iξ, κi⟩ := hInj.1.2.2 κ newPoint
  have ii := fixed i (oκ.transitive ξ ξκ i iξ)
  let hit : Formula 1 3 := Formula.existsMem (.bound 0) (rd_entry0_m .newest (.bound 2) (.bound 3))
  have hitRead D i F : Formula.satisfies (env D i F) hit ↔ ∃ x, M.mem x D ∧ Rd_entry_d x i F := by
    simp only [hit, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  have reflect := map.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst trB trY
    (show hit.IsDelta0 from .existsMem _ (rd_entry0_delta_l ..))
    (show hit.FreeClosed from ⟨⟨rfl, rfl⟩, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩)
    (env κ i g) (env ν i h) (Fin.cases κν (Fin.cases ii (Fin.cases gh (fun u => u.elim0))))
  obtain_dep ⟨x, xκ, xi⟩ := (hitRead κ i g).mp (reflect.mpr ((hitRead ν i h).mpr ⟨κ, newPoint, κi⟩))
  have xi' := (map.entry_l (ZF.modelsKP Z) src dst trB trY (fixed x xκ) ii gh).mp xi
  exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (hInj.2 x κ i xi' κi ▸ xκ)

private theoremₛ js_stack_birth_core_fixes_ordinals_l
    {ω G U Ω b β D a X Y s A c p H B E j i f : M.Domain}
    (hw : M.IsOmega ω) (os : M.IsOrdinal s)
    (birth : Js_stack_subset_birth_d G U Ω b β D a X Y)
    (level : Ja_value_d A s Y) (param : Ra_p1_d (ZF.modelsKP Z) ω c Y Ω p)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A s Y Ω p H B E j i)
    (fY : M.mem f Y) (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω) :
    ∀ τ, M.mem τ B → M.IsOrdinal τ → Rd_entry_d τ τ j := by
  have trB := ja_value_trans_l (ZF.models_kpi_l Z) core.level.2.1
  have trY := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain_dep ⟨_, _, _, _, src, dst, embed⟩ := core.embedding
  have map := embed.s0_l (kp_pair_l (ZF.modelsKP Z))
  intro τ τB oτ
  apply Classical.byContradiction
  intro movesτ
  let φ : UnarySchema 1 := ⟨closedₛ .neg (rd_entry0_m .newest .newest (.bound 1))⟩
  let ρ : Env M 1 := ⟨fun _ => j, fun _ => j⟩
  have read x : φ.denote ρ x ↔ ¬ Rd_entry_d x x j := by
    simp only [φ, schema_eval, Formula.satisfies_neg_iff, rd_entry0_sat_l Z.1] <;> rfl
  obtain_dep ⟨κ, oκ, moves, least⟩ := ZF.ordinal_min_l Z φ ρ oτ ((read τ).mpr movesτ)
  have movesκ := (read κ).mp moves
  have fixed x (xκ : M.mem x κ) : Rd_entry_d x x j :=
    Classical.byContradiction fun no => least x xκ ((read x).mpr no)
  have κB : M.mem κ B := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oκ oτ with eq | lt | gt
    · exact eq.symm ▸ τB
    · exact trB τ τB κ lt
    · exact (movesτ (fixed τ gt)).elim
  obtain_dep ⟨ν, νY, κν⟩ := embed.inject.1.2.2 κ κB
  have oν := (map.ordinal_l (ZF.modelsKP Z) src dst trB trY κν).mp oκ
  have newPoint : M.mem κ ν := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oκ oν with eq | lt | gt
    · exact (movesκ (eq.symm ▸ κν)).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ν ((map.mem_l (ZF.modelsKP Z) src dst (fixed ν gt) κν).mp gt)).elim
  have limκ : M.IsLimitOrdinal κ := by
    rcases oκ.classify Z.1 with empty | successor | limit
    · obtain ⟨e, he, ew⟩ := hw.1.1
      have eq := Z.1.eq_of_empty_l empty he
      have eΩ := ja_pr1_omega_l Z hw os level param.1 e ew
      exact (movesκ (eq.symm ▸ core.fixed e eΩ)).elim
    · obtain_dep ⟨m, _, sm⟩ := successor
      let ψ := KP.succ0_m (.bound 0 : Term 2) (.bound 1)
      let η (x : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => m), fun _ => m⟩
      have sat x : Formula.satisfies (η x) ψ ↔ M.SuccessorOf x m :=
        KP.succ0_sat_l Z.1 (η x) (.bound 0) (.bound 1)
      have transfer := map.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst trB trY
        (show ψ.IsDelta0 from KP.succ0_delta_l ..)
        (show ψ.FreeClosed from KP.succ0_m_freeClosed _ _ rfl rfl)
        (η κ) (η ν) (Fin.cases κν (fun _ => fixed m sm.predecessor_mem))
      have eq := Structure.SuccessorOf.eq Z.1 ((sat ν).mp (transfer.mp ((sat κ).mpr sm))) sm
      exact (movesκ (eq ▸ κν)).elim
    · exact limit
  have limν : M.IsLimitOrdinal ν := by
    let η (x : M.Domain) : Env M 1 := ⟨fun _ => x, fun _ => x⟩
    have transfer := map.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst trB trY (KP.limit0_delta_l (.newest : Term 1))
      (KP.limit0_m_freeClosed .newest rfl) (η κ) (η ν) (fun _ => κν)
    exact (KP.limit0_sat_l (ZF.modelsKP Z) (η ν) .newest).mp (transfer.mp ((KP.limit0_sat_l (ZF.modelsKP Z) (η κ) .newest).mpr limκ))
  have Ων : M.mem Ω ν := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) param.1.1 oκ with eq | lt | gt
    · exact eq.symm ▸ newPoint
    · exact oν.transitive κ newPoint Ω lt
    · exact (movesκ (core.fixed κ gt)).elim
  have sub := js_stack_birth_limit_subset_predecessor_l Z hw birth.ordinal birth.predecessor birth.step limν νY
  obtain_dep ⟨h, hY, short⟩ := ja_restrict_injection_l Z os level fY νY (trY ν νY Ω Ων) numbering sub
  obtain_dep ⟨g, ξ, gB, ξκ, small⟩ :=
    js_stack_birth_reflect_short_injection_l Z src dst embed trB trY κν Ων hY short
  exact js_stack_birth_short_injection_precludes_move_l Z src dst map trB trY oκ κν newPoint fixed ξκ gB small

/-- 实际编号固定第一核的所有序数，初段一致性识别载体、谓词和逆坍塌。 -/
theoremₛ js_stack_birth_core_of_numbering_l
    {ω G U Ω b β D a X Y s A c R p H B E j i f : M.Domain}
    (hw : M.IsOmega ω) (os : M.IsOrdinal s)
    (birth : Js_stack_subset_birth_d G U Ω b β D a X Y)
    (level : Ja_value_d A s Y) (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y A R) (param : Ra_p1_d (ZF.modelsKP Z) ω c Y Ω p)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A s Y Ω p H B E j i)
    (fY : M.mem f Y) (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω) :
    i = s ∧ B = Y ∧ E = A ∧ H = Y ∧ (∀ x, M.mem x Y → Rd_entry_d x x j) := by
  have fixed := js_stack_birth_core_fixes_ordinals_l Z hw os birth level param core fY numbering
  have trY := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain_dep ⟨_, _, _, _, src, dst, embed⟩ := core.embedding
  obtain_dep ⟨g, ig, identity⟩ := spred_s1_identity_l (ZF.modelsKP Z) dst
  have ord x y (ox : M.IsOrdinal x) (xy : Rd_entry_d x y j) : Rd_entry_d x y g := by
    have xx := fixed x (embed.inject.1.input_mem_of_pairMember xy) ox
    exact (identity x y).mpr
      ⟨embed.inject.1.output_mem_of_pairMember xx, embed.inject.1.1.2 x x y xx xy⟩
  obtain_dep ⟨_, agrees, same⟩ := (embed.s0_l (kp_pair_l (ZF.modelsKP Z))).agrees_on_initial_l Z hw core.level.1 os
    core.level.2.1 level src dst dst (ig.s0_l (kp_pair_l (ZF.modelsKP Z))) trY ord
  have cut : Ra_cut_d A B E := ra_cut_iff_l.mpr fun x => ⟨fun ex =>
    let xb := src.2.1 x ex
    ⟨xb, (same x xb).mp ex⟩, fun ⟨xb, ax⟩ => (same x xb).mpr ax⟩
  obtain ⟨ei, eb⟩ := core.height_of_trace_l Z hw os level pred param cut
  have fix x (xB : M.mem x B) : Rd_entry_d x x j := by
    obtain_dep ⟨y, _, xy⟩ := core.range.1.1.2.2 x xB
    exact ((identity x y).mp (agrees x y xy)).2.symm ▸ xy
  have ee := Z.1.eq_of_same_members E A fun x => ((ra_cut_iff_l.mp cut) x).trans
    ⟨And.right, fun ax => ⟨eb.symm ▸ pred.2.1 x ax, ax⟩⟩
  have eh : H = Y := by
    refine Z.1.eq_of_same_members H Y fun x => ⟨?_, ?_⟩
    · intro hx
      obtain_dep ⟨y, _, yx⟩ := core.range.2 x hx
      exact embed.inject.1.output_mem_of_pairMember yx
    · intro hx
      exact core.range.1.1.output_mem_of_pairMember (fix x (eb.symm ▸ hx))
  exact ⟨ei, eb, ee, eh, fun x hx => fix x (eb.symm ▸ hx)⟩

/-- 原比较的严格缺口分支产生实际编号和第一投影。原档案登记该出生后继时，
    同一遗漏集给出矛盾，因而并栈达到原末模型的后继基数截点。 -/
theoremₛ js_stack_nonuniversal_successor_cut_of_registration_l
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
    (register : ∀ {i V r η P T Q d W q j : M.Domain},
      (∃ h, M.mem h i ∧ Ja_value_d G h R) → M.mem V N →
      M.IsOrdinal η → Ra_height_d η V → Ja_value_d P i V →
      Je_seq_passive_cut_d G η P → Js_stack_top_rows_d G η T →
      Ra_cut_d P V Q → Spred_d (kp_pair_l (ZF.modelsKP Z)) d V Q W → Ra_pr1_d (ZF.modelsKP Z) ω d V Ω →
      Ra_c1_d (ZF.modelsKP Z) ω Q i V Ω q V V Q j i →
      Rd_quad_d r V η P T → M.mem r C)
    (members : ∀ x, M.mem x U ↔
      ∃ r V η P T, M.mem r C ∧ Rd_quad_d r V η P T ∧ M.mem x V) :
    ∃ β L, M.mem β n ∧ M.mem L N ∧ M.IsLimitOrdinal β ∧
      Ja_value_d G β L ∧ Ra_height_d lam L ∧ U = L ∧ δ = lam ∧ Je_seq_passive_cut_d G lam E := by
  rcases js_stack_nonuniversal_successor_cut_or_omitted_birth_l Z source next on last
    acceptable cardinalΩ ob oδ stack height ΩU passive bound members with same | gap
  · exact same
  · obtain_dep ⟨β, L, D, a, X, Y, f, _, βn, limβ, cutLevel, _, _, _, _, birth, fY, numbering, low, _⟩ := gap
    obtain ⟨oLam, Ωlam, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z source next
    have oΩ := oLam.mem Ωlam
    obtain_dep ⟨s, _, _, _, _, A, c, S, p, _, _, _, _, _, sβ, _, level,
      _, _, ΩY, _, _, _, _, _, trace, pred, _, param, _, _, _⟩ :=
      js_stack_subset_birth_projectum_l Z source.omega oΩ ΩU on stack last acceptable βn limβ
        cutLevel birth fY numbering low
    have os := limβ.1.mem sβ
    have traceLevel := ja_value_trace_l (ZF.models_kpi_l Z) os level trace
    have xY : M.mem X Y := (ja_step_spec_l (ZF.models_kpi_l Z) birth.step).2.2
    refine (js_stack_short_contradiction_of_birth_numbering_l Z source.omega on last indexed
      base rU ΩU stack βn limβ sβ birth level trace pred param fY numbering ?_ register members).elim
    intro H B E j i core
    obtain ⟨_, _, _, hY, _⟩ :=
      js_stack_birth_core_of_numbering_l Z source.omega os birth traceLevel pred param core fY numbering
    exact Or.inr ⟨hY.symm ▸ xY, hY.symm ▸ ΩY⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
