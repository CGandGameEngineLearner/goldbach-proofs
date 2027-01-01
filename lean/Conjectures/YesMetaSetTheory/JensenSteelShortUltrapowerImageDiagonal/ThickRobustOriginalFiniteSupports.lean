import YesMetaZFC.Model.SetTheory.Internal.FunctionCode
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.FunctionRetraction


/-! # Lemma 4.31, finite supports of the original witness

The support family at `ν` consists of the actual finite subsets of
`Uν ∩ β(ν)`. An internal enumeration of `Uν` suffices to construct an
internal enumeration of its support family.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

section

variable (Jp : kpair_convention_l.Interpretation M)

set_predicate Js_robust_finite_support_d / js_robust_finite_support_m
    (ω U β a) in M using Jp :=
  ⟪Finite_d(ω,a) ∧ ∀ x ∈ a, x ∈ U ∧ x ∈ β⟫

private set_predicate Js_robust_finite_support_enum_at_d / js_robust_finite_support_enum_at_m
    (e stage witnesses cutoffs ω) bound in M using Jp :=
  ⟪∃ U β family, rd_entry0_sat_l(stage,U,witnesses) ∧ rd_entry0_sat_l(stage,β,cutoffs) ∧
    (∀ a, a ∈ family ↔ Js_robust_finite_support_d(ω,U,β,a)) ∧
    fn0_sat_l(ω,family,e) ∧ (∀ a ∈ family, ∃ i ∈ ω, rd_entry0_sat_l(i,a,e))⟫

end

section

variable (Z : M.Models ZF)

/-- The range characterization includes the empty support for every cutoff. -/
theoremₛ js_robust_original_finite_support_enum_l
    {ω U β z : M.Domain} (hω : M.IsOmega ω)
    (hZ : Fn0_d ω U z) (hOnto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) z ω U) :
    ∃ family e, (∀ a, M.mem a family ↔ Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP Z)) ω U β a) ∧
      Fn0_d ω family e ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e ω family := by
  obtainₛ cut, hCut := ⟪x ∈ U | x ∈ β⟫
  have hCutU : M.MemberSubset cut U := fun x hx => ((hCut x).mp hx).1
  obtain_dep ⟨inverse, hInverse, _⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal
    Z (kp_pair_l (ZF.modelsKP Z)) (hω.isOrdinal (ZF.modelsKP Z)) (fn0_function_l (ZF.modelsKP Z) hZ) hOnto
  obtain_dep ⟨_, hIncl⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) hCutU
  have hCutSize := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) hIncl hInverse
  obtain_dep ⟨identity, hIdentity⟩ := Structure.Equinumerous.refl Z (kp_pair_l (ZF.modelsKP Z)) ω
  have hωInfinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ω :=
    ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hω, identity, hIdentity.1⟩
  obtain_dep ⟨family, hFamily, f, hf⟩ := ZF.finite_family_space_l (kp_pair_l (ZF.modelsKP Z)) Z hω hωInfinite hCutSize
  obtain_dep ⟨empty, hEmpty, _⟩ := hω.1.1
  have hEmptyFamily : M.mem empty family := (hFamily empty).mpr
    ⟨fun x hx => (hEmpty x hx).elim, ZF.finite_empty_l (kp_pair_l (ZF.modelsKP Z)) Z hω hEmpty⟩
  obtain_dep ⟨e, he, back⟩ := ZF.injection_retract_l (kp_pair_l (ZF.modelsKP Z)) Z hf (fun _ ha => ha) hEmptyFamily
  refine ⟨family, e, fun a => (hFamily a).trans ?_, fn0_of_function_l (ZF.modelsKP Z) he, ?_⟩
  · exact ⟨fun ⟨sub, finite⟩ => ⟨finite, fun x hx => (hCut x).mp (sub x hx)⟩,
      fun ⟨finite, sub⟩ => ⟨fun x hx => (hCut x).mpr (sub x hx), finite⟩⟩
  · intro a ha
    obtain_dep ⟨i, hi, row⟩ := hf.1.2.2 a ha
    exact ⟨i, hi, back a i row⟩

end

section

variable (V : M.Models ZFC)

/-- Choose the support enumerations together, using each original witness and
cutoff row. The whole enumerated set is retained at each index. -/
theoremₛ js_robust_original_finite_support_enum_graph_l
    {ω S witnesses witnessPool cutoffs cutoffPool enums : M.Domain}
    (hω : M.IsOmega ω) (hWitnesses : Fn0_d S witnessPool witnesses)
    (hCutoffs : Fn0_d S cutoffPool cutoffs)
    (hEnumerated : ∀ stage U, Rd_entry_d stage U witnesses →
      ∃ z, Rd_entry_d stage z enums ∧ Fn0_d ω U z ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z ω U) :
    ∃ enumPool supportEnums, Fn0_d S enumPool supportEnums ∧
      ∀ stage U β e, Rd_entry_d stage U witnesses → Rd_entry_d stage β cutoffs →
        Rd_entry_d stage e supportEnums →
        ∃ family, Fn0_d ω family e ∧ (∀ a, M.mem a family ↔ Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω U β a) ∧
          ∀ a, Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω U β a ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i a e := by
  let φ : BinarySchema 3 := {code := closedₛ js_robust_finite_support_enum_at_m}
  let ρ : Env M 3 := ⟨Fin.cases witnesses (Fin.cases cutoffs (fun _ => ω)), fun _ => ω⟩
  have sat (stage e : M.Domain) : φ.denote ρ stage e ↔
      Js_robust_finite_support_enum_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e stage witnesses cutoffs ω := by
    dsimp only [φ]
    exact readₛ js_robust_finite_support_enum_at_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 ((ρ.push stage).push e)
  have total (stage : M.Domain) (hs : M.mem stage S) : ∃ e, φ.denote ρ stage e := by
    obtain_dep ⟨U, _, hU⟩ := hWitnesses.2.1 stage hs
    obtain_dep ⟨β, _, hβ⟩ := hCutoffs.2.1 stage hs
    obtain_dep ⟨z, _, hz, hOnto⟩ := hEnumerated stage U hU
    obtain_dep ⟨family, e, readFamily, he, onto⟩ :=
      js_robust_original_finite_support_enum_l (ZFC.models_zf_l V) (β := β) hω hz hOnto
    exact ⟨e, (sat stage e).mpr ⟨U, β, family, hU, hβ, readFamily, he, onto⟩⟩
  obtain_dep ⟨enumPool, collect⟩ := ZF.collection_exists_d (ZFC.models_zf_l V) φ ρ S total
  obtain_dep ⟨supportEnums, hSupportEnums, readEnums⟩ :=
    ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V φ ρ (X := S) (Y := enumPool) collect
  refine ⟨enumPool, supportEnums, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hSupportEnums, ?_⟩
  intro stage U β e hU hβ he
  obtain_dep ⟨U', β', family, hU', hβ', readFamily, fn, onto⟩ :=
    (sat stage e).mp (readEnums stage e he)
  have hUeq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hWitnesses).1.2 stage U' U hU' hU
  have hβeq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hCutoffs).1.2 stage β' β hβ' hβ
  subst U'
  subst β'
  exact ⟨family, fn, readFamily, fun a => (readFamily a).symm.trans
    ⟨onto a, fun ⟨_, _, row⟩ => (fn.bound_l row).2⟩⟩

end

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
