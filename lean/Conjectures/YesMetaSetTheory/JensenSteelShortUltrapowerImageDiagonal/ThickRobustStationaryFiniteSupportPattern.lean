import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.ThickRobustOriginalFiniteSupports
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalTraceStationaryBound


/-! # Lemma 4.31, the stationary finite-support pattern

The first index names the measured set `Xₙ`. The second names the actual
finite subset of `Uν ∩ β(ν)`. The collapse graph gives the whole output set
in which the membership test is made.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private set_predicate Js_robust_finite_support_cell_d / js_robust_finite_support_cell_m
    (ω supportEnums measureEnums collapses stage code) in M :=
  ⟪∃ n ∈ ω, ∃ i ∈ ω, ∃ e m σ a x Y,
    kpair0_sat_l(code,n,i) ∧
    rd_entry0_sat_l(stage,e,supportEnums) ∧ rd_entry0_sat_l(i,a,e) ∧
    rd_entry0_sat_l(stage,m,measureEnums) ∧ rd_entry0_sat_l(n,x,m) ∧
    rd_entry0_sat_l(stage,σ,collapses) ∧ rd_entry0_sat_l(x,Y,σ) ∧ a ∈ Y⟫

private set_predicate Js_robust_finite_support_colour_at_d / js_robust_finite_support_colour_at_m
    (ω supportEnums measureEnums collapses base stage colour) in M :=
  ⟪∀ code, code ∈ colour ↔ code ∈ base ∧
    Js_robust_finite_support_cell_d(ω,supportEnums,measureEnums,collapses,stage,code)⟫

private theoremₛ js_robust_finite_support_colour_graph_l
    {ω S supportEnums measureEnums collapses base pool : M.Domain}
    (hPool : M.IsPowerSetOf pool base) :
    ∃ colours, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colours S pool ∧
      ∀ stage colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage colour colours ↔ M.mem stage S ∧
        Js_robust_finite_support_colour_at_d ω supportEnums measureEnums collapses base stage colour := by
  obtainₛ colours, hColours, readColours :=
    ⟪stage ∈ S ↦ colour ∈ pool |
      Js_robust_finite_support_colour_at_d(ω,supportEnums,measureEnums,collapses,base,stage,colour)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro stage _
    obtainₛ colour, readColour := ⟪code ∈ base |
      Js_robust_finite_support_cell_d(ω,supportEnums,measureEnums,collapses,stage,code)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    exact ⟨colour, readColour⟩
  case unique =>
    intro stage _ colour other hColour hOther
    exact (ZFC.models_zf_l V).1.eq_of_same_members colour other fun code => (hColour code).trans (hOther code).symm
  case bound =>
    intro stage colour _ spec
    exact (hPool colour).mpr fun code hc => ((spec code).mp hc).1
  exact ⟨colours, hColours, readColours⟩

private theoremₛ js_robust_finite_support_colour_read_l
    {ω supportEnums measureEnums collapses base stage colour e m σ n i a x Y : M.Domain}
    (supportGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) supportEnums) (measureGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) measureEnums)
    (collapseGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) collapses)
    (eFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e) (mFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) m) (σFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) σ)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω ω)
    (hColour : Js_robust_finite_support_colour_at_d ω supportEnums measureEnums collapses base stage colour)
    (hn : M.mem n ω) (hi : M.mem i ω)
    (he : Rd_entry_d stage e supportEnums) (ha : Rd_entry_d i a e)
    (hm : Rd_entry_d stage m measureEnums) (hx : Rd_entry_d n x m)
    (hσ : Rd_entry_d stage σ collapses) (hY : Rd_entry_d x Y σ) :
    M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n i colour ↔ M.mem a Y := by
  constructor
  · rintro ⟨code, hCode, hMem⟩
    obtain_dep ⟨n', _, i', _, e', m', σ', a', x', Y', code', he', ha', hm', hx', hσ', hY', hMember⟩ :=
      ((hColour code).mp hMem).2
    obtain ⟨hnEq, hiEq⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code' hCode
    subst n'
    subst i'
    have heEq := supportGraph.2 stage e' e he' he
    have hmEq := measureGraph.2 stage m' m hm' hm
    have hσEq := collapseGraph.2 stage σ' σ hσ' hσ
    subst e'
    subst m'
    subst σ'
    have haEq := eFn.2 i a' a ha' ha
    have hxEq := mFn.2 n x' x hx' hx
    subst a'
    subst x'
    have hYEq := σFn.2 x Y' Y hY' hY
    exact hYEq ▸ hMember
  · intro hMember
    obtain ⟨code, hCode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total n i
    refine ⟨code, hCode, (hColour code).mpr ⟨(hBase code).mpr ⟨n, hn, i, hi, hCode⟩, ?_⟩⟩
    exact ⟨n, hn, i, hi, e, m, σ, a, x, Y, hCode, he, ha, hm, hx, hσ, hY, hMember⟩

/-- Read one common internal pattern on a stationary subset of `S₂`.
The same proof works with the support graphs named by the Chang expansion. -/
theoremₛ js_robust_stationary_finite_support_pattern_l
    {ω Ω S₂ supportEnums measureEnums collapses : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hS₂ : Oc_stationary_d Ω S₂)
    (powerBound : ∃ κ, M.mem κ Ω ∧
      ∀ power, M.IsPowerSetOf power ω → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ power)
    (supportGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) supportEnums)
    (measureGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) measureEnums) (collapseGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) collapses)
    (supportFn : ∀ stage e, Rd_entry_d stage e supportEnums → M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e)
    (measureFn : ∀ stage m, Rd_entry_d stage m measureEnums → M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) m)
    (collapseFn : ∀ stage σ, Rd_entry_d stage σ collapses → M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) σ) :
    ∃ S₃ pattern, Oc_stationary_d Ω S₃ ∧ M.MemberSubset S₃ S₂ ∧
      ∀ stage, M.mem stage S₃ → ∀ n i e m σ a x Y, M.mem n ω → M.mem i ω →
        Rd_entry_d stage e supportEnums → Rd_entry_d i a e →
        Rd_entry_d stage m measureEnums → Rd_entry_d n x m →
        Rd_entry_d stage σ collapses → Rd_entry_d x Y σ →
        (M.mem a Y ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n i pattern) := by
  obtain_dep ⟨identity, hIdentity⟩ := Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω
  have hωInfinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω := ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω, identity, hIdentity.1⟩
  obtain_dep ⟨base, hBase, hCard⟩ := infinite_cardinal_multiplication_omega_l V hω hωInfinite
  obtainₛ pool, hPool := ⟪𝒫(base)⟫ via (ZFC.models_zf_l V)
  obtainₛ power, hPower := ⟪𝒫(ω)⟫ via (ZFC.models_zf_l V)
  obtain_dep ⟨κ, hκ, hκPower⟩ := powerBound
  obtain_dep ⟨_, hToBase⟩ := hCard.2
  obtain_dep ⟨_, hToOmega⟩ := hCard.2.symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hPowerEq : M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) power pool :=
    ZF.equinumerous_of_cardinalLessOrEqual (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (ZF.power_injection_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hPower hPool hToBase.1)
      (ZF.power_injection_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hPool hPower hToOmega.1)
  have hκPool : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ pool :=
    ⟨(hκPower power hPower).1, (hκPower power hPower).2.trans (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hPowerEq⟩
  obtain_dep ⟨colours, hColours, readColours⟩ := js_robust_finite_support_colour_graph_l V
    (ω := ω) (S := S₂) (supportEnums := supportEnums) (measureEnums := measureEnums)
    (collapses := collapses) hPool
  obtain_dep ⟨pattern, S₃, _, hS₃, sub, constant⟩ :=
    js_robust_stationary_same_colour_l V hω ωΩ hΩ hS₂ hκPool hκ hColours
  refine ⟨S₃, pattern, hS₃, sub, ?_⟩
  intro stage hs n i e m σ a x Y hn hi he ha hm hx hσ hY
  have hColour := ((readColours stage pattern).mp (constant stage hs)).2
  exact (js_robust_finite_support_colour_read_l V supportGraph measureGraph collapseGraph
    (supportFn stage e he) (measureFn stage m hm) (collapseFn stage σ hσ)
    hBase hColour hn hi he ha hm hx hσ hY).symm

/-- Produce the original support family on `S₂` and feed its enumerations to
the stationary pattern. The witness and cutoff graphs determine the full
range of every stage enumeration. -/
theoremₛ js_robust_stationary_finite_support_pattern_from_witnesses_l
    {ω Ω S₂ witnesses witnessPool cutoffs cutoffPool enums measureEnums collapses : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hS₂ : Oc_stationary_d Ω S₂)
    (powerBound : ∃ κ, M.mem κ Ω ∧
      ∀ power, M.IsPowerSetOf power ω → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ power)
    (hWitnesses : Fn0_d S₂ witnessPool witnesses) (hCutoffs : Fn0_d S₂ cutoffPool cutoffs)
    (hEnumerated : ∀ stage U, Rd_entry_d stage U witnesses →
      ∃ z, Rd_entry_d stage z enums ∧ Fn0_d ω U z ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z ω U)
    (measureGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) measureEnums) (collapseGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) collapses)
    (measureFn : ∀ stage m, Rd_entry_d stage m measureEnums → M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) m)
    (collapseFn : ∀ stage σ, Rd_entry_d stage σ collapses → M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) σ) :
    ∃ enumPool supportEnums S₃ pattern, Fn0_d S₂ enumPool supportEnums ∧
      (∀ stage U β e, Rd_entry_d stage U witnesses → Rd_entry_d stage β cutoffs →
        Rd_entry_d stage e supportEnums →
        ∃ family, Fn0_d ω family e ∧ (∀ a, M.mem a family ↔ Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω U β a) ∧
          ∀ a, Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω U β a ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i a e) ∧
      Oc_stationary_d Ω S₃ ∧ M.MemberSubset S₃ S₂ ∧
      ∀ stage, M.mem stage S₃ → ∀ n i e m σ a x Y, M.mem n ω → M.mem i ω →
        Rd_entry_d stage e supportEnums → Rd_entry_d i a e →
        Rd_entry_d stage m measureEnums → Rd_entry_d n x m →
        Rd_entry_d stage σ collapses → Rd_entry_d x Y σ →
        (M.mem a Y ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n i pattern) := by
  obtain_dep ⟨enumPool, supportEnums, hSupportEnums, readSupport⟩ :=
    js_robust_original_finite_support_enum_graph_l V hω hWitnesses hCutoffs hEnumerated
  have supportFn (stage e : M.Domain) (he : Rd_entry_d stage e supportEnums) :
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e := by
    have hs := (hSupportEnums.bound_l he).1
    obtain_dep ⟨U, _, hU⟩ := hWitnesses.2.1 stage hs
    obtain_dep ⟨β, _, hβ⟩ := hCutoffs.2.1 stage hs
    obtain_dep ⟨family, hf, _, _⟩ := readSupport stage U β e hU hβ he
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hf).1
  obtain_dep ⟨S₃, pattern, hS₃, sub, readPattern⟩ :=
    js_robust_stationary_finite_support_pattern_l V hω hΩ ωΩ hS₂ powerBound
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hSupportEnums).1 measureGraph collapseGraph supportFn measureFn collapseFn
  exact ⟨enumPool, supportEnums, S₃, pattern, hSupportEnums, readSupport, hS₃, sub, readPattern⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
