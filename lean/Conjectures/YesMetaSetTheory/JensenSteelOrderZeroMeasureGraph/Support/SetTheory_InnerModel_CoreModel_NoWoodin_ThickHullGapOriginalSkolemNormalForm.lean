import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapSuccessorClosure
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.ComparisonSupport_ThickHullGapFiniteParameterShift
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapParameterizedFormula

/-! # 4.31. Actual Skolem rows at a Mitchell closure point -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Extract the original output row at the first internal finite stage where `value`
appears. Its arguments are in the actual previous stage. -/
private theoremₛ js_gap_first_hull_output_row_l
    {ω X T D K seed hull value : M.Domain}
    (hω : M.IsOmega ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (hullRel : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull) (hValue : M.mem value hull)
    (hNotSeed : ¬ M.mem value seed) :
    ∃ P n s term p, M.MemberSubset P hull ∧ ¬ M.mem value P ∧
      M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n P ∧ M.mem term T ∧
      KPair_d M p term s ∧ Rd_entry_d p value K := by
  classical
  obtain_dep ⟨_, trace, actual, _, traceFn, traceZero, traceStep, traceUnion, actualHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph (fun x hx => hullRel.2.1 x (hullRel.1 x hx))
  have same := fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 actualHull hullRel
  subst actual
  obtainₛ stages, read := ⟪i ∈ ω | ∃ B, rd_entry0_sat_l(i, B, trace) ∧ value ∈ B⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have inhabited : ∃ i, M.mem i stages := by
    obtain_dep ⟨i, B, row, hB⟩ := (traceUnion value).mp hValue
    exact ⟨i, (read i).mpr ⟨traceFn.input_mem_of_pairMember row, B, row, hB⟩⟩
  obtain_dep ⟨i, hStage, first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V)) inhabited
  obtain_dep ⟨hi, B, iB, hB⟩ := (read i).mp hStage
  have iNonempty : ∃ j, M.mem j i := by
    apply Classical.byContradiction
    intro empty
    have none : ∀ x, ¬ M.mem x i := fun x hx => empty ⟨x, hx⟩
    have sameB := traceFn.1.2 i B seed iB (traceZero i none)
    exact hNotSeed (sameB ▸ hB)
  obtain_dep ⟨j, hj, succ⟩ := hω.exists_predecessor_of_mem_of_nonempty (ZFC.models_zf_l V) hi iNonempty
  obtain_dep ⟨P, _, jP⟩ := traceFn.2.2 j hj
  have absent : ¬ M.mem value P := fun hit =>
    first j ((read j).mpr ⟨hj, P, jP, hit⟩) succ.predecessor_mem
  obtain_dep ⟨n, s, term, p, hn, hs, ht, hp, row⟩ :=
    ((traceStep j i P B succ jP iB value).mp hB).resolve_left absent
  exact ⟨P, n, s, term, p, fun x hx => (traceUnion x).mpr ⟨j, P, jP, hx⟩,
    absent, hn, hs, ht, hp, row⟩

/-- Read the tail of the original argument graph on predecessor coordinates. -/
private theoremₛ js_gap_original_seed_row_normal_form_l
    {ω T K P A n s term p zero c value : M.Domain}
    (hω : M.IsOmega ω) (hn : M.mem n ω) (zeroEmpty : ∀ x, ¬ M.mem x zero)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n P) (ht : M.mem term T)
    (hp : KPair_d M p term s) (row : Rd_entry_d p value K)
    (head : Rd_entry_d zero c s)
    (tail : ∀ i x, i ≠ zero → Rd_entry_d i x s → M.mem x A) :
    ∃ k d, M.mem k ω ∧ Fn0_d k A d ∧ Js_gap_term_value_d V ω T K term c d value := by
  classical
  have zeroNum : Num_d 0 zero := zeroEmpty
  have zeroN := hs.input_mem_of_pairMember head
  obtain_dep ⟨k, hk, hnSucc⟩ := hω.exists_predecessor_of_mem_of_nonempty (ZFC.models_zf_l V) hn ⟨zero, zeroN⟩
  have ext : Extensional M := (ZFC.models_zf_l V).1
  obtainₛ d, fd, readD :=
    ⟪j ∈ k ↦ x ∈ A | ∃ i, KP.succ0_sat_l(i, j) ∧ rd_entry0_sat_l(i, x, s)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro j hj
    obtain_dep ⟨i, iSucc, _⟩ := hω.1.2 j ((hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive k hk j hj)
    have hi := js_gap_nat_successor_mem_successor_l V hω hk hnSucc hj iSucc
    obtain_dep ⟨x, _, ix⟩ := hs.2.2 i hi
    exact ⟨x, i, iSucc, ix⟩
  case unique =>
    intro j _ x y hx hy
    obtain_dep ⟨i, hi, ix⟩ := hx
    obtain_dep ⟨i', hi', iy⟩ := hy
    have same := Structure.SuccessorOf.eq (ZFC.models_zf_l V).1 hi hi'
    exact hs.1.2 i x y ix (same.symm ▸ iy)
  case bound =>
    intro j x _ rel
    obtain_dep ⟨i, hi, ix⟩ := rel
    have succ : M.SuccessorOf i j := hi
    exact tail i x (fun eq => zeroEmpty j (eq ▸ succ.predecessor_mem)) ix
  refine ⟨k, d, hk, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fd,
    n, P, s, p, zero, hn, hs, zeroEmpty, ?_, ht, hp, row⟩
  intro i x
  constructor
  · intro ix
    rcases js_gap_nat_successor_cases_l V hω hk hnSucc zeroNum
        (hs.input_mem_of_pairMember ix) with rfl | ⟨j, hj, iSucc⟩
    · exact Or.inl ⟨rfl, hs.1.2 i x c ix head⟩
    · exact Or.inr ⟨j, iSucc, (readD j x).mpr ⟨hj, i, iSucc, ix⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨j, iSucc, jd⟩)
    · exact head
    · obtain_dep ⟨_, i', iSucc', ix⟩ := (readD j x).mp jd
      have same := Structure.SuccessorOf.eq (ZFC.models_zf_l V).1 iSucc' iSucc
      exact same ▸ ix

/-- Use the bounded set as a fixed parameter of an atomic query. Both directions
read the actual selection graph, including its default-output branch. -/
private theoremₛ js_gap_original_bounded_set_witness_l
    {ω source X R point C S T D K Aold J A n c d term lower upper value : M.Domain}
    (hω : M.IsOmega ω) (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (oldHull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Aold J) (seedDecrease : M.MemberSubset A Aold)
    (hn : M.mem n ω) (params : Fn0_d n A d)
    (termAt : Js_gap_term_value_d V ω T K term c d value)
    (hcX : M.mem c X) (hcLower : M.mem c lower)
    (hLowerValue : M.mem lower value) (hValueUpper : M.mem value upper)
    (hUpperJ : M.mem upper J)
    (localSet : M.mem (Js_gap_single_rule_bounded_set V
      ω source X point K T term d lower upper) J) :
    ∃ e y, M.mem e J ∧ M.mem e lower ∧ M.mem lower y ∧ M.mem y upper ∧
      Js_gap_term_value_d V ω T K term e d y := by
  let bounded := Js_gap_single_rule_bounded_set V ω source X point K T term d lower upper
  have boundedRead (x : M.Domain) : M.mem x bounded ↔
      Js_gap_skolem_relation_d V ω T K term d lower upper x :=
    (js_gap_single_rule_bounded_set_read_l V (ω := ω) (source := source) (X := X)
      (u := point) (K₀ := K) (T := T) (term := term) (d := d)
      (lower := lower) (upper := upper) x).trans
      (js_gap_single_rule_relation_iff_l V skolem)
  have valuesJ : ∀ i x, Rd_entry_d i x d → M.mem x J := fun _ _ row =>
    js_finite_params_values_mem_hull_l V oldHull params seedDecrease row
  obtain_dep ⟨s, bound, index, f, layout, _, fresh, indexω, hf, agree⟩ :=
    js_gap_formula_assignment_l V hω hn params valuesJ localSet hUpperJ
  have sub := oldHull.2.1
  obtain_dep ⟨⟨formula, formulaC, denotes⟩, _⟩ :=
    js_gap_formula_bounds_member_code_l V hω model skolem.codes sub hn layout fresh indexω
  obtain_dep ⟨g, update, _⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sub) indexω hcX
  have sat := (denotes f agree hf c g hcX update).mpr
    ((boundedRead c).mpr ⟨hcLower, value, termAt, hLowerValue, hValueUpper⟩)
  have tv := js_fc_hull_tv_of_skolem_l V hω model skolem (fun _ h => h)
    (fun _ _ row => row) oldHull
  obtain_dep ⟨e, h, he, upd, reflected⟩ :=
    tv formula index f formulaC indexω hf ⟨c, g, hcX, update, sat⟩
  obtain_dep ⟨eLower, y, yTerm, lowerY, yUpper⟩ :=
    (boundedRead e).mp ((denotes f agree hf e h (sub e he) upd).mp reflected)
  exact ⟨e, y, he, eLower, lowerY, yUpper, yTerm⟩

/-- At the actual closed point a first-stage output with a head below `ν` and
remaining inputs in `A` gives the Mitchell contradiction. A surviving first
output row must have a different argument layout. -/
theoremₛ js_thick_gap_closure_point_first_output_obstruction_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B U zero b₀ source R point C S ν ν₁ A seed hull : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (νΩ : M.mem ν Ω) (hν₁ : M.SuccessorOf ν₁ ν) (ν₁Length : M.mem ν₁ length)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G → Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (hA : Rd_entry_d ν₁ A G)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (hullRelation : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull)
    (localSetInOldHull : ∀ {ξ Jξ lower upper c n d term : M.Domain},
      M.mem ξ ν → Rd_entry_d ξ Jξ H → Rd_entry_d ξ lower B → Rd_entry_d ν₁ upper B →
      M.mem c lower → M.mem n ω → Fn0_d n A d → Js_gap_term_value_d V ω T K term c d ν →
      M.mem (Js_gap_single_rule_bounded_set V ω source X point K T term d lower upper) Jξ)
    (νHull : M.mem ν hull) :
    ∃ P n s term p, M.MemberSubset P hull ∧ ¬ M.mem ν P ∧
      M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n P ∧ M.mem term T ∧
      KPair_d M p term s ∧ Rd_entry_d p ν K ∧
      (∃ i x, Rd_entry_d i x s ∧ ¬ M.mem x A) ∧
      ((∀ c, Rd_entry_d zero c s → ¬ M.mem c ν) ∨
        ∃ i x, i ≠ zero ∧ Rd_entry_d i x s ∧ ¬ M.mem x A) := by
  classical
  have νν₁ := hν₁.predecessor_mem
  have νLength := history.lengthOrdinal.transitive ν₁ ν₁Length ν νν₁
  obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ν₁ ν₁Length
  obtain_dep ⟨upper, _, hUpper⟩ := history.gaps.2.1 ν₁ ν₁Length
  have nextHull := history.oldHulls ν₁ A J hA hJ
  have nextFirst := history.firstGaps ν₁ J upper hJ hUpper
  obtain_dep ⟨bν, _, hbν⟩ := history.gaps.2.1 ν νLength
  have bνUpper := history.increasing ν ν₁ bν upper νν₁ hbν hUpper
  have νUpper : M.mem ν upper := by
    rcases js_thick_gap_index_le_gap_l V history hΩ ν bν hbν with eq | lt
    · exact eq.symm ▸ bνUpper
    · exact (hΩ.mem nextFirst.1).transitive bν bνUpper ν lt
  have zeroν : M.mem zero ν := by
    obtain_dep ⟨β, hβ⟩ := hν.2.1
    have oz : M.IsOrdinal zero := Structure.IsOrdinal.of_no_members zeroEmpty
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oz (hν.1.mem hβ) with eq | lt | gt
    · exact eq ▸ hβ
    · exact hν.1.transitive β hβ zero lt
    · exact (zeroEmpty β gt).elim
  have νNotJ : ¬ M.mem ν J := by
    intro inJ
    have νQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ hUpper inJ νUpper
    have νb₀ := defBelowZeroGap ν νΩ νQ
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) ν (hν.1.transitive b₀ (closed zero b₀ zeroν zeroRow) ν νb₀)
  have νNotSeed : ¬ M.mem ν seed := by
    intro inSeed
    rcases (seedUnion ν).mp inSeed with self | inA
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) ν self
    · exact νNotJ (nextHull.1 ν inA)
  obtain_dep ⟨P, n, s, term, p, pSub, pAbsent, hn, hs, ht, hp, row⟩ :=
    js_gap_first_hull_output_row_l V hω skolem.graph hullRelation νHull νNotSeed
  have outsideA : ∃ i x, Rd_entry_d i x s ∧ ¬ M.mem x A := by
    apply Classical.byContradiction
    intro allInA
    have argsJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n J := by
      refine ⟨hs.1, hs.2.1, fun i hi => ?_⟩
      obtain_dep ⟨x, _, ix⟩ := hs.2.2 i hi
      have xA : M.mem x A := Classical.byContradiction fun hx => allInA ⟨i, x, ix, hx⟩
      exact ⟨x, nextHull.1 x xA, ix⟩
    exact νNotJ (nextHull.2.2.1 ν ⟨n, s, term, p, hn, argsJ, ht, hp, row⟩)
  refine ⟨P, n, s, term, p, pSub, pAbsent, hn, hs, ht, hp, row, outsideA, ?_⟩
  by_cases head : ∃ c, Rd_entry_d zero c s ∧ M.mem c ν
  · obtain_dep ⟨c, hc, hcν⟩ := head
    by_cases tail : ∀ i x, i ≠ zero → Rd_entry_d i x s → M.mem x A
    · obtain_dep ⟨k, d, hk, hd, termAt⟩ :=
        js_gap_original_seed_row_normal_form_l V hω hn zeroEmpty hs ht hp row hc tail
      obtain_dep ⟨ξ, lower, hξν, hLower, hcLower, _⟩ :=
        js_thick_gap_first_crossing_l V history hΩ hν νLength hcν
      have hξν₁ := (history.lengthOrdinal.mem ν₁Length).transitive ν νν₁ ξ hξν
      have hξLength := history.lengthOrdinal.transitive ν₁ ν₁Length ξ hξν₁
      obtain_dep ⟨Aξ, _, hAξ⟩ := history.seeds.2.1 ξ hξLength
      obtain_dep ⟨Jξ, _, hJξ⟩ := history.hulls.2.1 ξ hξLength
      have oldHull := history.oldHulls ξ Aξ Jξ hAξ hJξ
      have smaller := decreasing ξ ν₁ Aξ A hξν₁ hAξ hA
      have hullSub := nextHull.2.2.2 Jξ
        (fun x hx => oldHull.1 x (smaller x hx)) oldHull.2.2.1
      have oldFirst := history.firstGaps ξ Jξ lower hJξ hLower
      have hcX := ΩX c (hΩ.transitive ν νΩ c hcν)
      obtain_dep ⟨e, y, he, heLower, lowerY, yUpper, eyTerm⟩ :=
        js_gap_original_bounded_set_witness_l V hω model skolem oldHull smaller hk hd
          termAt hcX hcLower (closed ξ lower hξν hLower) νUpper
          (hullSub upper nextFirst.2.1)
          (localSetInOldHull hξν hJξ hLower hUpper hcLower hk hd termAt)
      have eQ := js_gap_old_hull_below_mem_def_l V hΩ history hJξ hLower he heLower
      have eJ := js_gap_def_mem_history_hull_l V δX thickSpec defSpec history hA hJ eQ
      have yJ : M.mem y J := by
        obtain_dep ⟨m, _, args, code, _, hm, argFn, _, read, hterm, hpair, hy⟩ := eyTerm
        have argsJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args m J := by
          refine ⟨argFn.1, argFn.2.1, fun i hi => ?_⟩
          obtain_dep ⟨x, _, ix⟩ := argFn.2.2 i hi
          refine ⟨x, ?_, ix⟩
          rcases (read i x).mp ix with ⟨_, rfl⟩ | ⟨j, _, jx⟩
          · exact eJ
          · exact js_finite_params_values_mem_hull_l V nextHull hd (fun _ hx => hx) jx
        exact nextHull.2.2.1 y ⟨m, args, term, code, hm, argsJ, hterm, hpair, hy⟩
      have yQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ hUpper yJ yUpper
      have yb₀ := defBelowZeroGap y (hΩ.transitive upper nextFirst.1 y yUpper) yQ
      have yLower : M.mem y lower := by
        have oz : M.IsOrdinal zero := Structure.IsOrdinal.of_no_members zeroEmpty
        rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oz (hν.1.mem hξν) with eq | lt | gt
        · have same := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.gaps).1.2 ξ b₀ lower (eq ▸ zeroRow) hLower
          exact same ▸ yb₀
        · exact (hΩ.mem oldFirst.1).transitive b₀
            (history.increasing zero ξ b₀ lower lt zeroRow hLower) y yb₀
        · exact (zeroEmpty ξ gt).elim
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) lower ((hΩ.mem oldFirst.1).transitive y yLower lower lowerY)).elim
    · exact Or.inr (by
        apply Classical.byContradiction
        intro absent
        apply tail
        intro i x hi ix
        exact Classical.byContradiction fun hx => absent ⟨i, x, hi, ix, hx⟩)
  · exact Or.inl (fun c hc hcν => head ⟨c, hc, hcν⟩)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
