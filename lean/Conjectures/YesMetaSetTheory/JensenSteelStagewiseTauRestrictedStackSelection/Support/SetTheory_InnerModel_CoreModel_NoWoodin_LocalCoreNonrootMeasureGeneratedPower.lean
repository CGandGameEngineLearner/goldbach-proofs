import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonNonrootMeasureAbsorption


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Close the same measure under complements in the earlier source. Only the
decisions on pairs of actual source subsets enter the fiber construction. -/
theoremₛ js_local_core_nonroot_power_of_measure_decisions_l
    {ω κ K P R U : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K P R)
    (hU : M.mem U P)
    (bounds : ∀ A, M.mem A U → M.MemberSubset A κ)
    (decides : ∀ A C, M.mem A P → M.MemberSubset A κ → M.mem C P →
      (∀ x, M.mem x C ↔ M.mem x κ ∧ ¬ M.mem x A) → M.mem A U ∨ M.mem C U) :
    ∃ Q, M.mem Q P ∧ Source_d P κ Q := by
  obtain_dep ⟨c, model⟩ := source.code
  let ht := source.transitive
  let a := source.algebra_l (ZF.modelsKP Z)
  let φ : BinarySchema 0 := { code := closedₛ .neg (.mem (.bound 1) .newest) }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  have read x B : φ.denote ρ x B ↔ ¬ M.mem x B := by
    rw [BinarySchema.denote_iff]
    rfl
  obtain_dep ⟨G, hG, _, graph⟩ := sc_relation_source_l Z source.omega ht model source.theory φ
    (by simp only [schema_read, φ]; exact .neg (.mem ..)) ρ (fun i => Fin.elim0 i) source.cardinal_mem hU
  have entry x B : Rd_entry_d x B G ↔ M.mem x κ ∧ M.mem B U ∧ ¬ M.mem x B :=
    (graph x B).trans (and_congr_right fun _ => and_congr_right fun _ => read x B)
  obtain_dep ⟨C, hC, fibers⟩ := a.fibers G U hG hU
  obtain_dep ⟨S, hS, pair⟩ := a.pair U C hU hC
  obtain_dep ⟨Q, hQ, union⟩ := a.union S hS
  have members B : M.mem B Q ↔ M.mem B U ∨ M.mem B C := by
    refine (union B).trans ⟨?_, ?_⟩
    · rintro ⟨A, hA, hB⟩
      rcases (pair A).mp hA with rfl | rfl
      · exact Or.inl hB
      · exact Or.inr hB
    · rintro (hB | hB)
      · exact ⟨U, (pair U).mpr (Or.inl rfl), hB⟩
      · exact ⟨C, (pair C).mpr (Or.inr rfl), hB⟩
  refine ⟨Q, hQ, fun B => ⟨?_, ?_⟩⟩
  · intro hB
    refine ⟨ht Q hQ B hB, ?_⟩
    rcases (members B).mp hB with h | h
    · exact bounds B h
    · obtain_dep ⟨A, _, fiber⟩ := (fibers B).mp h
      exact fun x hx => ((entry x A).mp ((fiber x).mp hx)).1
  · rintro ⟨hB, sub⟩
    let ψ : UnarySchema 1 := { code := closedₛ .neg (.mem .newest (.bound 1)) }
    let η : Env M 1 := ⟨fun _ => B, fun _ => κ⟩
    have test x : ψ.denote η x ↔ ¬ M.mem x B := by
      simp only [ψ, schema_eval, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff] <;> rfl
    obtain_dep ⟨A, hA, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega ht model source.theory ψ
      (by simp only [schema_read, ψ]; exact .neg (.mem ..)) η (fun _ => hB) source.cardinal_mem
    have comp x : M.mem x A ↔ M.mem x κ ∧ ¬ M.mem x B :=
      (spec x).trans (and_congr_right fun _ => test x)
    rcases decides B A hB sub hA comp with hBU | hAU
    · exact (members B).mpr (Or.inl hBU)
    · refine (members B).mpr (Or.inr ((fibers B).mpr ⟨A, hAU, fun x => ⟨?_, ?_⟩⟩))
      · intro hx
        exact (entry x A).mpr ⟨sub x hx, hAU, fun h => ((comp x).mp h).2 hx⟩
      · intro hx
        obtain ⟨hxκ, _, notA⟩ := (entry x A).mp hx
        exact Classical.byContradiction (fun no => notA ((comp x).mpr ⟨hxκ, no⟩))

/-- Apply the decisions of the original owner to the earlier source by
finite-power agreement, then read back the unchanged coordinate measure. -/
theoremₛ js_local_core_nonroot_owner_measure_generated_power_l
    (ambient : M.Models ZFC)
    {ω κ ℓ F H U O R P W K K₀ K₁ : M.Domain}
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω ω K O R)
    (ownerκ : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω κ K₁ O R)
    (earlyκ : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω κ K₀ P W)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω O R κ ℓ F)
    (agree : Ea_agree_d ω κ O P)
    (ownerMeasure : Js_owner_measure_d (ZFC.models_zf_l ambient) ω O κ ℓ F H U)
    (measureP : Js_phalanx_normal_measure_d P κ U) :
    Em_source_d ω κ ℓ P F ∧ Js_owner_measure_d (ZFC.models_zf_l ambient) ω P κ ℓ F H U := by
  let zf := ZFC.models_zf_l ambient
  obtain_dep ⟨c, model⟩ := ownerκ.code
  obtain_dep ⟨kh, uh, normal⟩ := ownerMeasure.2.2.2
  let nx : Nonempty {x // M.mem x O} := ⟨⟨κ, kh⟩⟩
  have ultra := sf_maximal_relative_l zf ownerκ.omega ownerκ.transitive model ownerκ.theory
    nx ⟨κ, kh⟩ ⟨U, uh⟩ ⟨H, ownerMeasure.1⟩ ownerMeasure.2.1 normal.ultra
  have reverse : Ea_subset_d ω κ P O :=
    fun n D A hn hD sub hA => (agree n D A hn hD sub).mpr hA
  have decisions A C (aP : M.mem A P) (aκ : M.MemberSubset A κ) (cP : M.mem C P)
      (comp : ∀ x, M.mem x C ↔ M.mem x κ ∧ ¬ M.mem x A) :
      M.mem A U ∨ M.mem C U :=
    ultra.decides A C (reverse.set_l zf earlyκ ownerκ aP aκ) aκ
      (reverse.set_l zf earlyκ ownerκ cP (fun x hx => ((comp x).mp hx).1)) comp
  have uP : M.mem U P := by
    obtain_dep ⟨_, hU, _⟩ := measureP
    exact hU
  have power := js_local_core_nonroot_power_of_measure_decisions_l zf earlyκ uP ultra.base.bounds decisions
  exact js_local_core_nonroot_owner_measure_readback_l ambient
    ownerSource ownerκ earlyκ loc agree ownerMeasure measureP power

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
