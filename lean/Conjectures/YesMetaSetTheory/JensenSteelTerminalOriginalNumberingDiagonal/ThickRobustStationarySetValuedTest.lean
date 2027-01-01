import YesMetaZFC.Model.SetTheory.Source.Elementary
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.ThickRobustTypicalStationaryDefColourFromOriginalRows


/-! # Lemma 4.31, membership in the actual set-valued Skolem output

At a fixed original key, the colour tests membership in the set returned by
the Skolem term. The same test in the source structure quantifies the output
of the original functional matrix. The earlier thick hull reflects a
disagreement and the common colour rules it out.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Separate the membership relation on original keys and source elements. -/
theoremₛ js_robust_set_value_test_graph_exists_l
    {D₀ X K : M.Domain} (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D₀ X) :
    ∃ P, ∀ key θ, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key θ P ↔
      M.mem θ X ∧ ∃ Y, Rd_entry_d key Y K ∧ M.mem θ Y := by
  obtainₛ product, hProduct := ⟪D₀ × X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ P, hP := ⟪a ∈ product | ∃ key ∈ D₀, ∃ θ ∈ X, ∃ Y ∈ X,
    kpair0_sat_l(a, key, θ) ∧ rd_entry0_sat_l(key, Y, K) ∧ θ ∈ Y⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  refine ⟨P, fun key θ => ?_⟩
  constructor
  · rintro ⟨a, hKey, ha⟩
    obtain_dep ⟨_, p, _, z, hzX, Y, _, hPair, hRow, hz⟩ := (hP a).mp ha
    obtain ⟨hp, hzθ⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hPair hKey
    exact ⟨hzθ ▸ hzX, Y, hp ▸ hRow, hzθ ▸ hz⟩
  · rintro ⟨hθ, Y, hRow, hMem⟩
    obtain ⟨a, hKey⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total key θ
    have hp := graph.input_mem_of_pairMember hRow
    have hProductMem := (hProduct a).mpr ⟨key, hp, θ, hθ, hKey⟩
    exact ⟨a, hKey, (hP a).mpr ⟨hProductMem, key, hp, θ, hθ,
      Y, graph.output_mem_of_pairMember hRow, hKey, hRow, hMem⟩⟩

/-- The projected row tests membership in the original term output at the
same key and with the same assignment. -/
theoremₛ js_robust_set_value_test_iff_l
    {ω X T K P term μ d θ : M.Domain}
    (readP : ∀ key z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key z P ↔
      M.mem z X ∧ ∃ Y, Rd_entry_d key Y K ∧ M.mem z Y)
    (hθ : M.mem θ X) :
    Js_gap_term_value_d V ω T P term μ d θ ↔
      ∃ Y, (∃ key, Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term μ d Y key) ∧ M.mem θ Y := by
  constructor
  · intro h
    obtain_dep ⟨key, n, A, args, zero, hn, hArgs, hZero, hRows, hTerm, hKey, hTest⟩ :=
      (js_gap_term_value_iff_row_l V).mp h
    obtain_dep ⟨_, Y, hRow, hMem⟩ := (readP key θ).mp hTest
    exact ⟨Y, ⟨key, n, A, args, zero, hn, hArgs, hZero, hRows, hTerm, hKey, hRow⟩, hMem⟩
  · rintro ⟨Y, ⟨key, n, A, args, zero, hn, hArgs, hZero, hRows, hTerm, hKey, hRow⟩, hMem⟩
    exact (js_gap_term_value_iff_row_l V).mpr
      ⟨key, n, A, args, zero, hn, hArgs, hZero, hRows, hTerm, hKey,
        (readP key θ).mpr ⟨hθ, Y, hRow, hMem⟩⟩

/-- Two rows of the original term at one input and one parameter graph
use the same key. Functionality then identifies the two entire outputs. -/
private theoremₛ js_robust_set_value_output_unique_l
    {ω T K term μ d Y Y' p p' : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K)
    (row : Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term μ d Y p)
    (row' : Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term μ d Y' p') :
    Y = Y' := by
  obtain_dep ⟨_, _, args, zero, _, f, empty, rows, _, key, value⟩ := row
  obtain_dep ⟨_, _, args', zero', _, f', empty', rows', _, key', value'⟩ := row'
  have hz : zero = zero' := (ZFC.models_zf_l V).1.eq_of_same_members zero zero'
    (fun x => ⟨fun hx => (empty x hx).elim, fun hx => (empty' x hx).elim⟩)
  subst zero'
  have ha : args = args' := f.1.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1 f'.1.1
    (fun i x => (rows i x).trans (rows' i x).symm)
  subst args'
  have hp : p = p' := kpair_unique_l M (ZFC.models_zf_l V).1 key key'
  subst p'
  exact fn.2 p Y Y' value value'

theoremₛ js_robust_set_value_test_of_output_l
    {ω X T K P term μ d Y θ : M.Domain}
    (readP : ∀ key z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key z P ↔
      M.mem z X ∧ ∃ A, Rd_entry_d key A K ∧ M.mem z A)
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K) (hθ : M.mem θ X)
    (output : Js_gap_term_value_d V ω T K term μ d Y) :
    Js_gap_term_value_d V ω T P term μ d θ ↔ M.mem θ Y := by
  obtain_dep ⟨p, hRow⟩ := (js_gap_term_value_iff_row_l V).mp output
  refine (js_robust_set_value_test_iff_l V readP hθ).trans ?_
  constructor
  · rintro ⟨Y', ⟨p', hRow'⟩, hMem⟩
    exact (js_robust_set_value_output_unique_l V fn hRow' hRow) ▸ hMem
  · intro hMem
    exact ⟨Y, ⟨p, hRow⟩, hMem⟩

/-- Slot zero of the body is the quantified whole set. The remaining
coordinates refer to the original term input, test and finite parameters. -/
private def setValueMemberFormula {k n : Nat} (matrix : Formula 1 (k + 2))
    (input test : Fin n) (params : Fin k → Fin n) : Formula 1 n :=
  .existsE (.conj
    (matrix.rename (Fin.cases 0 (Fin.cases input.succ (fun j => (params j).succ))))
    (.mem (.bound test.succ) .newest))

private theorem setValueMemberFormula_closed {k n : Nat} {matrix : Formula 1 (k + 2)}
    (closed : matrix.FreeClosed) (input test : Fin n) (params : Fin k → Fin n) :
    (setValueMemberFormula matrix input test params).FreeClosed := by
  let slots : Fin (k + 2) → Fin (n + 1) :=
    Fin.cases 0 (Fin.cases input.succ (fun j => (params j).succ))
  change (matrix.rename slots).FreeClosed ∧ _
  exact ⟨(Definitional.Formula.freeClosed_rename slots matrix).mpr closed, rfl, rfl⟩

private theoremₛ setValueMemberFormula_read
    {ω source X R u C S T₀ D₀ K T term d P : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel.1)
    (termMem : M.mem term T)
    (readP : ∀ key z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key z P ↔
      M.mem z X ∧ ∃ Y, Rd_entry_d key Y K ∧ M.mem z Y)
    {n : Nat} (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) sourceModel.1.2.1) n)
    (input test : Fin n) (params : Fin matrix.arity → Fin n)
    (hParams : ∀ j, (ρ.bound (params j)).val = matrix.q j) :
    Formula.satisfies ρ (setValueMemberFormula matrix.formula input test params) ↔
      Js_gap_term_value_d V ω T P term (ρ.bound input).val d (ρ.bound test).val := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) sourceModel.1.2.1
  let x := ρ.bound input
  let θ := ρ.bound test
  let slots : Fin (matrix.arity + 2) → Fin (n + 1) :=
    Fin.cases 0 (Fin.cases input.succ (fun j => (params j).succ))
  have readMatrix (Y : L.Domain) :
      Formula.satisfies (ρ.push Y) (matrix.formula.rename slots) ↔
        ∃ key, Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x.val d Y.val key := by
    apply (Formula.satisfies_rename ..).trans
    apply Iff.trans _ (js_gap_functional_term_row_iff_l V hω sourceModel.1
      skolem matrix termMem x.property Y.property).symm
    apply Formula.closed_env_l matrix.formula matrix.closed
    apply funext
    refine Fin.cases rfl (Fin.cases rfl (fun j => ?_))
    exact Subtype.ext (hParams j)
  have readBody (Y : L.Domain) :
      (Formula.satisfies (ρ.push Y) (matrix.formula.rename slots) ∧ L.mem θ Y) ↔
        (∃ key, Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x.val d Y.val key) ∧ M.mem θ.val Y.val :=
    and_congr (readMatrix Y) (smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceModel.1 sourceModel.2 θ Y)
  refine Iff.trans ?_ (js_robust_set_value_test_iff_l V readP θ.property).symm
  change (∃ Y : L.Domain, Formula.satisfies (ρ.push Y) (matrix.formula.rename slots) ∧ L.mem θ Y) ↔
    (∃ Y, (∃ key, Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x.val d Y key) ∧ M.mem θ.val Y)
  constructor
  · rintro ⟨Y, hY⟩
    exact ⟨Y.val, (readBody Y).mp hY⟩
  · rintro ⟨Y, ⟨key, hRow⟩, hMem⟩
    have hYX := skolem.graph.output_mem_of_pairMember (js_gap_term_row_output_l V hRow)
    exact ⟨⟨Y, hYX⟩, (readBody ⟨Y, hYX⟩).mpr ⟨⟨key, hRow⟩, hMem⟩⟩

/-- Reflect an actual positive and negative set-membership test together.
Both matrices are interpreted at their original parameter values in the
earlier hull. -/
theoremₛ js_robust_set_value_disagreement_reflect_l
    {ω source X R u C S T₀ D₀ K T term d₀ d₁ P J b θ μ : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix₀ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₀ sourceModel.1)
    (matrix₁ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₁ sourceModel.1)
    (termMem : M.mem term T)
    (readP : ∀ key z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key z P ↔
      M.mem z X ∧ ∃ Y, Rd_entry_d key Y K ∧ M.mem z Y)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J) (hullSubset : M.MemberSubset J X)
    (hbJ : M.mem b J) (hbX : M.MemberSubset b X)
    (params₀J : ∀ j, M.mem (matrix₀.q j) J)
    (params₁J : ∀ j, M.mem (matrix₁.q j) J)
    (dis : Js_robust_disagreement_d V ω T P term d₀ d₁ b θ μ) :
    ∃ θ' μ', M.mem θ' J ∧ M.mem μ' J ∧
      Js_robust_disagreement_d V ω T P term d₀ d₁ b θ' μ' := by
  obtain_dep ⟨_, R', sub⟩ := smdl_substructure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) sourceModel.1 hullSubset ⟨b, hbJ⟩
  have elem := selem_of_tv_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) sub skolem.codes tv
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) sourceModel.1.2.1
  let LJ := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R') sub.target.2.1
  let n := matrix₀.arity + matrix₁.arity + 1
  let vals : Fin n → M.Domain := Fin.cases b (Fin.addCases matrix₀.q matrix₁.q)
  have valsJ : ∀ j, M.mem (vals j) J := by
    intro j
    refine Fin.cases hbJ (fun i => ?_) j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [vals, Fin.cases_succ, Fin.addCases_left] using params₀J k
    · simpa only [vals, Fin.cases_succ, Fin.addCases_right] using params₁J k
  let ρ : Env L n :=
    ⟨fun j => ⟨vals j, hullSubset _ (valsJ j)⟩, fun _ => ⟨b, hullSubset b hbJ⟩⟩
  let ρJ : Env LJ n := ⟨fun j => ⟨vals j, valsJ j⟩, fun _ => ⟨b, hbJ⟩⟩
  let left (j : Fin matrix₀.arity) : Fin (n + 2) :=
    (Fin.castAdd matrix₁.arity j).succ.succ.succ
  let right (j : Fin matrix₁.arity) : Fin (n + 2) :=
    (Fin.natAdd matrix₀.arity j).succ.succ.succ
  let lhs := setValueMemberFormula matrix₀.formula 1 0 left
  let rhs := setValueMemberFormula matrix₁.formula 1 0 right
  let body : Formula 1 (n + 2) :=
    .conj (.mem .newest (.bound 2)) (.conj (.mem (.bound 1) (.bound 2)) (.conj lhs (.neg rhs)))
  have closed : body.FreeClosed :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, setValueMemberFormula_closed matrix₀.closed 1 0 left,
      setValueMemberFormula_closed matrix₁.closed 1 0 right⟩
  let ψ : BinarySchema n := {code := closedₛ[closed] body}
  have read (x y : L.Domain) :
      ψ.denote ρ x y ↔ Js_robust_disagreement_d V ω T P term d₀ d₁ b y.val x.val := by
    have erase : ψ.code.erase = body := Definitional.ClosedFormula.erase_of_open body closed
    rw [BinarySchema.denote_iff, erase]
    let η := (ρ.push x).push y
    have hLeft (j : Fin matrix₀.arity) : (η.bound (left j)).val = matrix₀.q j := by
      change vals (Fin.castAdd matrix₁.arity j).succ = _
      simp only [vals, Fin.cases_succ, Fin.addCases_left]
    have hRight (j : Fin matrix₁.arity) : (η.bound (right j)).val = matrix₁.q j := by
      change vals (Fin.natAdd matrix₀.arity j).succ = _
      simp only [vals, Fin.cases_succ, Fin.addCases_right]
    have readLeft := setValueMemberFormula_read V hω sourceModel skolem matrix₀ termMem readP η 1 0 left hLeft
    have readRight := setValueMemberFormula_read V hω sourceModel skolem matrix₁ termMem readP η 1 0 right hRight
    let bound : L.Domain := ⟨b, hullSubset b hbJ⟩
    change (L.mem y bound ∧ L.mem x bound ∧ Formula.satisfies η lhs ∧
      ¬ Formula.satisfies η rhs) ↔ _
    exact and_congr (smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceModel.1 sourceModel.2 y bound)
      (and_congr (smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceModel.1 sourceModel.2 x bound)
        (and_congr readLeft (not_congr readRight)))
  let x : L.Domain := ⟨μ, hbX μ dis.2.1⟩
  let y : L.Domain := ⟨θ, hbX θ dis.1⟩
  obtain_dep ⟨x', y', hSat⟩ := selem_binary_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sub elem ψ ρ ρJ
    (fun _ => rfl) ⟨x, y, (read x y).mpr dis⟩
  exact ⟨y'.val, x'.val, y'.property, x'.property, (read _ _).mp hSat⟩

/-- A reflected disagreement is visible in two entries of the common
colour. Both coordinates lie in the original `Def^W ∩ Ω`. -/
private theoremₛ js_robust_set_value_common_colour_no_disagreement_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B
      source R u C S T₀ D₀ term P J b hIndex D pairSpace base S₃ terms params parameterPool
      stage₀ stage₁ w₀ w₁ d₀ d₁ n colour θ μ : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hHull : Rd_entry_d hIndex J H) (hGap : Rd_entry_d hIndex b B)
    (hD : ∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (readP : ∀ key z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key z P ↔
      M.mem z X ∧ ∃ Y, Rd_entry_d key Y K ∧ M.mem z Y)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J) (hHullX : M.MemberSubset J X) (hbX : M.MemberSubset b X)
    (matrix₀ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₀ sourceModel.1)
    (matrix₁ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₁ sourceModel.1)
    (params₀J : ∀ j, M.mem (matrix₀.q j) J) (params₁J : ∀ j, M.mem (matrix₁.q j) J)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S₃ parameterPool params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D) (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (colour₀ : Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω D T P terms params base stage₀ colour)
    (colour₁ : Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω D T P terms params base stage₁ colour)
    (termRow : Rd_entry_d n term terms)
    (assignment₀ : Rd_entry_d stage₀ w₀ params) (assignment₁ : Rd_entry_d stage₁ w₁ params)
    (function₀ : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) w₀) (function₁ : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) w₁)
    (row₀ : Rd_entry_d n d₀ w₀) (row₁ : Rd_entry_d n d₁ w₁)
    (dis : Js_robust_disagreement_d V ω T P term d₀ d₁ b θ μ) : False := by
  have first := history.firstGaps hIndex J b hHull hGap
  have termMem := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hTerms).output_mem_of_pairMember termRow
  obtain_dep ⟨θ', μ', hθ'J, hμ'J, dis'⟩ := js_robust_set_value_disagreement_reflect_l V
    hω sourceModel skolem matrix₀ matrix₁ termMem readP tv hHullX first.2.1 hbX params₀J params₁J dis
  have toDef (x : M.Domain) (hxJ : M.mem x J) (hxb : M.mem x b) : M.mem x D :=
    (hD x).mpr ⟨hΩ.transitive b first.1 x hxb,
      js_gap_old_hull_below_mem_def_l V hΩ history hHull hGap hxJ hxb⟩
  have hθ'D := toDef θ' hθ'J dis'.1
  have hμ'D := toDef μ' hμ'J dis'.2.1
  obtain ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total θ' μ'
  obtain ⟨code, hCode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total n p
  have positive := (js_robust_typical_def_colour_original_row_read_l V hTerms hParams hPair hBase
    colour₀ hθ'D hμ'D hp hCode termRow assignment₀ function₀ row₀).mpr dis'.2.2.1
  exact dis'.2.2.2 ((js_robust_typical_def_colour_original_row_read_l V hTerms hParams hPair hBase
    colour₁ hθ'D hμ'D hp hCode termRow assignment₁ function₁ row₁).mp positive)

/-- Successor history rows and the actual uncollapse on its transitive domain.
The earlier thick hull is contained in the actual range. -/
structure Js_robust_set_value_stage_d
    (ω source X C G H B params stage : M.Domain) : Type u where
  successor : M.Domain
  successorSpec : M.SuccessorOf successor stage
  seed : M.Domain
  hull : M.Domain
  b : M.Domain
  seedRow : Rd_entry_d successor seed G
  hullRow : Rd_entry_d successor hull H
  gapRow : Rd_entry_d successor b B
  tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C hull
  domain : M.Domain
  domainTransitive : M.TransitiveSet domain
  stageMem : M.mem stage domain
  stageOrdinal : M.IsOrdinal stage
  sigma : M.Domain → M.Domain
  sigmaStageOrdinal : M.IsOrdinal (sigma stage)
  bOrdinal : M.IsOrdinal b
  stageBelowB : M.mem stage b
  liftsOldHull : ∀ x, M.mem x hull → ∃ a, M.mem a domain ∧ sigma a = x
  fixesBelow : ∀ x, M.mem x stage → sigma x = x
  reflectsMem : ∀ x y, M.mem x domain → M.mem y domain →
    (M.mem (sigma x) (sigma y) ↔ M.mem x y)
  argument : M.Domain → M.Domain
  argumentMem : ∀ n, M.mem n ω → M.mem (argument n) domain
  low : M.Domain
  lowEnum : M.Domain
  lowEnumFn : Fn0_d ω low lowEnum
  lowBelowSigma : M.MemberSubset low (sigma stage)
  assignment : M.Domain
  assignmentRow : Rd_entry_d stage assignment params
  assignmentFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment

/-- The value in the original graph is the actual whole image of the collapse
argument. The original finite assignment provides each fixed matrix slot. -/
structure Js_robust_set_value_stage_description_d
    (ω source X R T₀ T K term n seed assignment α Y : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  d : M.Domain
  matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel
  paramsInSeed : ∀ j, M.mem (matrix.q j) seed
  parameterRow : Rd_entry_d n d assignment
  output : Js_gap_term_value_d V ω T K term α d Y

private theoremₛ js_robust_set_value_sigma_gap_l
    {ω source X C G H B params stage : M.Domain}
    (data : Js_robust_set_value_stage_d V ω source X C G H B params stage)
    (hbHull : M.mem data.b data.hull) :
    data.sigma stage = data.b ∨ M.mem (data.sigma stage) data.b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) data.bOrdinal data.sigmaStageOrdinal with same | lt | gt
  · exact Or.inl same.symm
  · obtain_dep ⟨a, ha, hImage⟩ := data.liftsOldHull data.b hbHull
    have haStage := (data.reflectsMem a stage ha data.stageMem).mp (hImage.symm ▸ lt)
    have hab : a = data.b := (data.fixesBelow a haStage).symm.trans hImage
    have hStageA : M.mem stage a := hab.symm ▸ data.stageBelowB
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) stage (data.stageOrdinal.transitive a haStage stage hStageA)).elim
  · exact Or.inr gt

/-- One pair of stages in the produced stationary colour class works for
every term row. Bounded agreement compares the earlier image with the
original later argument. The common S3 pattern then gives the typical-object
membership test along the two low enumerations. -/
theoremₛ js_robust_typical_actual_low_agreement_of_set_values_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B
      source R u C S T₀ D₀ S₃ params parameterPool terms : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωτ : M.mem ω τ)
    (hS₃ : Oc_stationary_d Ω S₃) (hΩX : M.MemberSubset Ω X)
    (defOrderBound : ∀ D relation β,
      (∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q) →
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y relation ↔ M.mem x D ∧ M.mem y D ∧ M.mem x y) →
      M.IsWellOrderType (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) relation D β → M.mem β τ)
    (smallPowers : ∀ α, M.mem α τ → ∃ κ, M.mem κ Ω ∧
      ∀ power, M.IsPowerSetOf power α → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ power)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (stages : ∀ stage, M.mem stage S₃ → Js_robust_set_value_stage_d V ω source X C G H B params stage)
    (alpha pattern : M.Domain → M.Domain)
    (alphaBelow : ∀ stage, M.mem stage S₃ → ∀ n, M.mem n ω → M.mem (alpha n) stage)
    (describe : ∀ stage hStage n term, Rd_entry_d n term terms →
      Js_robust_set_value_stage_description_d V ω source X R T₀ T K term n
        (stages stage hStage).seed (stages stage hStage).assignment (alpha n)
        ((stages stage hStage).sigma ((stages stage hStage).argument n)) sourceModel.1)
    (stagePattern : ∀ stage hStage n index θ,
      Rd_entry_d index θ (stages stage hStage).lowEnum →
      (M.mem θ ((stages stage hStage).sigma ((stages stage hStage).argument n)) ↔
        M.mem index (pattern n)))
    (seedNested : ∀ ξ ν hξ hν, M.mem ξ ν → M.MemberSubset (stages ν hν).seed (stages ξ hξ).seed)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S₃ parameterPool params) :
    ∃ (ξ ν : M.Domain) (hξ : M.mem ξ S₃) (hν : M.mem ν S₃),
      M.mem ξ ν ∧ M.mem ((stages ξ hξ).sigma ξ) ν ∧
      ∀ n term, Rd_entry_d n term terms →
        (∀ θ, M.mem θ ((stages ξ hξ).sigma ξ) →
          (M.mem θ ((stages ξ hξ).sigma ((stages ξ hξ).argument n)) ↔
            M.mem θ ((stages ν hν).argument n))) ∧
        ∀ index θξ θν,
          Rd_entry_d index θξ (stages ξ hξ).lowEnum → Rd_entry_d index θν (stages ν hν).lowEnum →
          (M.mem θν ((stages ν hν).sigma ((stages ν hν).argument n)) ↔
            M.mem θξ ((stages ν hν).argument n)) := by
  obtain_dep ⟨P, readP⟩ := js_robust_set_value_test_graph_exists_l V skolem.graph
  obtain_dep ⟨D, pairSpace, base, _, colours, _, S₄, colour, hD, hPair, hBase,
    _, _, _, _, readColours, hS₄, hS₄S₃, _, hConstant⟩ :=
    js_robust_typical_stationary_def_colour_of_original_rows_l V
      (Q := Q) (T := T) (K := P) (terms := terms) (params := params)
      hω hΩ ωΩ hτ ωτ hS₃ defOrderBound smallPowers
  obtain_dep ⟨ξ, hξ, _⟩ := hS₄.2 Ω (oc_self_club_l hΩ.isLimitOrdinal)
  have hξS₃ := hS₄S₃ ξ hξ
  let earlier := stages ξ hξS₃
  have first := history.firstGaps earlier.successor earlier.hull earlier.b earlier.hullRow earlier.gapRow
  have gapBound := js_robust_set_value_sigma_gap_l V earlier first.2.1
  have hσΩ : M.mem (earlier.sigma ξ) Ω := by
    rcases gapBound with heq | hlt
    · exact heq.symm ▸ first.1
    · exact hΩ.isCardinal.1.transitive earlier.b first.1 _ hlt
  obtain_dep ⟨ν, hν, hξν, hσν⟩ :=
    js_robust_stationary_above_pair_l V hΩ hS₄ (hS₄.1 ξ hξ) hσΩ
  have hνS₃ := hS₄S₃ ν hν
  let later := stages ν hνS₃
  have oldHull := history.oldHulls earlier.successor earlier.seed earlier.hull earlier.seedRow earlier.hullRow
  have bX : M.MemberSubset earlier.b X :=
    fun x hx => hΩX x (hΩ.isCardinal.1.transitive earlier.b first.1 x hx)
  have earlierColour := ((readColours ξ colour).mp (hConstant ξ hξ)).2
  have laterColour := ((readColours ν colour).mp (hConstant ν hν)).2
  refine ⟨ξ, ν, hξS₃, hνS₃, hξν, hσν, ?_⟩
  intro n term termRow
  have hn := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hTerms).input_mem_of_pairMember termRow
  let earlierDesc := describe ξ hξS₃ n term termRow
  let laterDesc := describe ν hνS₃ n term termRow
  have hAlphaB : M.mem (alpha n) earlier.b :=
    earlier.bOrdinal.transitive ξ earlier.stageBelowB _ (alphaBelow ξ hξS₃ n hn)
  have paramsEarlier (j : Fin earlierDesc.matrix.arity) : M.mem (earlierDesc.matrix.q j) earlier.hull :=
    oldHull.1 _ (earlierDesc.paramsInSeed j)
  have paramsLater (j : Fin laterDesc.matrix.arity) : M.mem (laterDesc.matrix.q j) earlier.hull :=
    oldHull.1 _ (seedNested ξ ν hξS₃ hνS₃ hξν _ (laterDesc.paramsInSeed j))
  have agree (θ : M.Domain) (hθ : M.mem θ (earlier.sigma ξ)) :
      M.mem θ (earlier.sigma (earlier.argument n)) ↔ M.mem θ (later.argument n) := by
    have hθB : M.mem θ earlier.b := by
      rcases gapBound with eq | lt
      · exact eq ▸ hθ
      · exact earlier.bOrdinal.transitive _ lt θ hθ
    have hθν := later.stageOrdinal.transitive _ hσν θ hθ
    have hθDom := later.domainTransitive ν later.stageMem θ hθν
    have reflects : M.mem θ (later.sigma (later.argument n)) ↔ M.mem θ (later.argument n) := by
      simpa only [later.fixesBelow θ hθν] using later.reflectsMem θ (later.argument n)
        hθDom (later.argumentMem n hn)
    have readEarlier := js_robust_set_value_test_of_output_l V readP skolem.graph.1 (bX θ hθB) earlierDesc.output
    have readLater := js_robust_set_value_test_of_output_l V readP skolem.graph.1 (bX θ hθB) laterDesc.output
    refine readEarlier.symm.trans (Iff.trans ?_ (readLater.trans reflects))
    constructor
    · intro yes
      exact Classical.byContradiction fun no =>
        js_robust_set_value_common_colour_no_disagreement_l V hω hΩ.isCardinal.1
          history earlier.hullRow earlier.gapRow hD sourceModel skolem readP earlier.tv oldHull.2.1 bX
          earlierDesc.matrix laterDesc.matrix paramsEarlier paramsLater hTerms hParams hPair hBase
          earlierColour laterColour termRow earlier.assignmentRow later.assignmentRow
          earlier.assignmentFunction later.assignmentFunction earlierDesc.parameterRow laterDesc.parameterRow
          ⟨hθB, hAlphaB, yes, no⟩
    · intro yes
      exact Classical.byContradiction fun no =>
        js_robust_set_value_common_colour_no_disagreement_l V hω hΩ.isCardinal.1
          history earlier.hullRow earlier.gapRow hD sourceModel skolem readP earlier.tv oldHull.2.1 bX
          laterDesc.matrix earlierDesc.matrix paramsLater paramsEarlier hTerms hParams hPair hBase
          laterColour earlierColour termRow later.assignmentRow earlier.assignmentRow
          later.assignmentFunction earlier.assignmentFunction laterDesc.parameterRow earlierDesc.parameterRow
          ⟨hθB, hAlphaB, yes, no⟩
  refine ⟨agree, fun index θξ θν hθξ hθν => ?_⟩
  have θξLow := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) earlier.lowEnumFn).output_mem_of_pairMember hθξ
  have paired := (stagePattern ν hνS₃ n index θν hθν).trans (stagePattern ξ hξS₃ n index θξ hθξ).symm
  exact paired.trans (agree θξ (earlier.lowBelowSigma θξ θξLow))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
