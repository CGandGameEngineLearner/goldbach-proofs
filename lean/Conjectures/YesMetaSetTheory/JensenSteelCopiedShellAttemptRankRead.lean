import Conjectures.YesMetaSetTheory.SharpDevlinEmPresentationWellFounded.RelationRankCertificate
import YesMetaZFC.SetTheory.HereditaryAlgebra
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.LongStrategyAttemptWellFoundedBranch

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

variable (Kp : M.Models KP) in
/-- A decreasing rank with its exact range and the predecessor coverage that
forces the minimal rank at every node. -/
private set_predicate Js_attempt_exact_rank_d / js_attempt_exact_rank_m
    (A R β F) in M using Kp, Kp.1 :=
  ⟪Wf_rank0_d(A, R, β, F) ∧
    (∀ δ ∈ β, ∃ a ∈ A, rd_entry0_sat_l(a, δ, F)) ∧
    (∀ a ∈ A, ∀ δ ∈ β, rd_entry0_sat_l(a, δ, F) →
      ∀ γ ∈ δ, ∃ b ∈ A, ∃ ε ∈ β,
        rd_entry0_sat_l(b, a, R) ∧ rd_entry0_sat_l(b, ε, F) ∧
        (Formula.satisfies_extensionalEq_iff_eq(γ, ε) ∨ γ ∈ ε))⟫

private theoremₛ js_attempt_exact_rank_delta_l {n : Nat} (A R β F : Term n) :
    (js_attempt_exact_rank_m A R β F).IsDelta0 := by
  unfold js_attempt_exact_rank_m
  refine .conj (wf_rank0_delta_l ..) (.conj ?_ ?_)
  · exact .forallMem _ (.existsMem _ (rd_entry0_delta_l ..))
  · refine .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) ?_))
    refine .forallMem _ (.existsMem _ (.existsMem _ ?_))
    exact .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.disj (.atom ..) (.mem ..)))

section CopiedRank

variable (ZC : M.Models ZFC)

private theoremₛ js_attempt_exact_rank_of_wr_l
    {A R β F : M.Domain} (ord : M.IsOrdinal β)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F A β) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F A β)
    (rank : Wr_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A R F) : Js_attempt_exact_rank_d A R β F := by
  have graph := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fn
  refine ⟨⟨ord, graph, ?_⟩, onto, ?_⟩
  · intro b hb a _ ε _ δ _ ba bε aδ
    exact ((rank.2.2 a δ aδ).2 ε).mpr ⟨b, ε, hb, ba, bε, Or.inl rfl⟩
  · intro a _ δ _ aδ γ hγ
    obtain_dep ⟨b, ε, hb, ba, bε, hγε⟩ := ((rank.2.2 a δ aδ).2 γ).mp hγ
    exact ⟨b, hb, ε, (graph.bound_l bε).2, ba, bε, hγε⟩

private theoremₛ js_attempt_exact_rank_wr_l {A R β F : M.Domain}
    (rank : Js_attempt_exact_rank_d A R β F) : Wr_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A R F := by
  obtain_dep ⟨drop, _, cover⟩ := rank
  have graph := drop.2.1
  have fn := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) graph
  refine ⟨fn.1, fn.2.1, fun a δ aδ => ?_⟩
  obtain_dep ⟨ha, hδ⟩ := graph.bound_l aδ
  have ord := drop.1.mem hδ
  refine ⟨ord, fun γ => ⟨?_, ?_⟩⟩
  · intro hγ
    obtain_dep ⟨b, hb, ε, _, ba, bε, hγε⟩ := cover a ha δ hδ aδ γ hγ
    exact ⟨b, ε, hb, ba, bε, hγε⟩
  · rintro ⟨b, ε, hb, ba, bε, hγε⟩
    have hεδ := drop.2.2 b hb a ha ε (graph.bound_l bε).2 δ hδ ba bε aδ
    rcases hγε with same | below
    · exact same.symm ▸ hεδ
    · exact ord.transitive ε hεδ γ below

private noncomputable def js_attempt_exact_rank_exists_m : Formula 1 2 :=
  .existsE (.existsE (js_attempt_exact_rank_m (.bound 2) (.bound 3) (.bound 1) .newest))

include ZC in
private theoremₛ js_attempt_exact_rank_exists_relative_l
    {X : M.Domain} (trans : M.TransitiveSet X) (nx : Nonempty {x // M.mem x X})
    (ρ : Env (rt_model_l X nx) 2) :
    Formula.satisfies ρ js_attempt_exact_rank_exists_m ↔
      ∃ β F, M.mem β X ∧ M.mem F X ∧
        Js_attempt_exact_rank_d (ρ.bound 0).val (ρ.bound 1).val β F := by
  have read (β F : (rt_model_l X nx).Domain) :
      Formula.satisfies ((ρ.push β).push F)
        (js_attempt_exact_rank_m (.bound 2) (.bound 3) (.bound 1) .newest) ↔
        Js_attempt_exact_rank_d (ρ.bound 0).val (ρ.bound 1).val β.val F.val := by
    have abs := (rt_model_delta_l trans nx
      (js_attempt_exact_rank_delta_l (n := 4) (.bound 2) (.bound 3) (.bound 1) .newest)
      ((ρ.push β).push F)).trans (js_attempt_exact_rank_sat_l (ZF.modelsKP (ZFC.models_zf_l ZC)) ..)
    have baseA : ((ρ.push β).push F).bound 2 = ρ.bound 0 := rfl
    have baseR : ((ρ.push β).push F).bound 3 = ρ.bound 1 := rfl
    have boundRank : ((ρ.push β).push F).bound 1 = β := rfl
    simpa only [eval_image_env_l (M := rt_model_l X nx) (N := M) Subtype.val,
      Definitional.Term.eval_newest, Term.eval_bound, baseA, baseR, boundRank] using abs
  simp only [js_attempt_exact_rank_exists_m, Formula.satisfies_exists_iff]
  exact ⟨fun ⟨β, F, rank⟩ => ⟨β.val, F.val, β.property, F.property, (read β F).mp rank⟩,
    fun ⟨β, F, hβ, hF, rank⟩ => ⟨⟨β, hβ⟩, ⟨F, hF⟩, (read ⟨β, hβ⟩ ⟨F, hF⟩).mpr rank⟩⟩

include ZC in
private theoremₛ js_attempt_rank_sigma_relative_l
    {X β F : M.Domain} (trans : M.TransitiveSet X) (nx : Nonempty {x // M.mem x X})
    (ρ : Env (rt_model_l X nx) 2) (hβ : M.mem β X) (hF : M.mem F X)
    (rank : Wf_rank0_d (ρ.bound 0).val (ρ.bound 1).val β F) :
    Formula.satisfies ρ (wf_rank_sigma_m (.bound 0) (.bound 1)) := by
  simp only [wf_rank_sigma_m, Formula.satisfies_exists_iff]
  let b : (rt_model_l X nx).Domain := ⟨β, hβ⟩
  let f : (rt_model_l X nx).Domain := ⟨F, hF⟩
  refine ⟨b, f, ?_⟩
  have read : Formula.satisfies ((ρ.push b).push f)
      (wf_rank0_m (.bound 2) (.bound 3) (.bound 1) .newest) ↔
      Wf_rank0_d (ρ.bound 0).val (ρ.bound 1).val β F := by
    have abs := (rt_model_delta_l trans nx
      (wf_rank0_delta_l (n := 4) (.bound 2) (.bound 3) (.bound 1) .newest)
      ((ρ.push b).push f)).trans (wf_rank0_sat_l (ZF.modelsKP (ZFC.models_zf_l ZC)) ..)
    have baseA : ((ρ.push b).push f).bound 2 = ρ.bound 0 := rfl
    have baseR : ((ρ.push b).push f).bound 3 = ρ.bound 1 := rfl
    have boundRank : ((ρ.push b).push f).bound 1 = b := rfl
    simpa only [eval_image_env_l (M := rt_model_l X nx) (N := M) Subtype.val,
      Definitional.Term.eval_newest, Term.eval_bound, baseA, baseR, boundRank] using abs
  exact read.mpr rank

private theoremₛ js_attempt_exact_rank_in_h_l
    {ω χ U A R : M.Domain} (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) χ)
    (hωχ : M.mem ω χ) (hU : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) χ U) (hA : M.mem A U) (wf : Wf_rel_d A R) :
    ∃ β F, M.mem β U ∧ M.mem F U ∧ Js_attempt_exact_rank_d A R β F := by
  obtain_dep ⟨β, F, ord, fn, onto, rank⟩ := wr_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) wf
  obtain_dep ⟨μ, hμ, hAμ⟩ := ZF.hmem_size_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) ((hU A).mp hA)
  have hβμ := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) (hχ.isCardinal.1.mem hμ) hAμ fn onto
  have hβχ : M.mem β χ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) ord hχ.isCardinal.1 with eq | below | above
    · subst β
      exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hχ.isCardinal hμ hβμ).elim
    · exact below
    · obtain_dep ⟨e, he⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
        (ord.transitive.memberSubset above)
      obtain_dep ⟨f, hf⟩ := hβμ
      exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hχ.isCardinal hμ
        (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) he hf)).elim
  have hβU := ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hχ.isLimitOrdinal hU hβχ
  have hFU := ZFC.h_relation_l ZC hω hχ hωχ hU hA hβU (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fn).1
  exact ⟨β, F, hβU, hFU, js_attempt_exact_rank_of_wr_l ZC ord fn onto rank⟩

private theoremₛ js_attempt_exact_rank_reflect_l
    {ω X Y c d S T j A₀ R₀ A₁ R₁ : M.Domain} (hω : M.IsOmega ω)
    (transX : M.TransitiveSet X) (transY : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X S) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y T) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d X Y j)
    (aImage : Rd_entry_d A₀ A₁ j) (rImage : Rd_entry_d R₀ R₁ j)
    (rank : ∃ β F, M.mem β Y ∧ M.mem F Y ∧ Js_attempt_exact_rank_d A₁ R₁ β F) :
    ∃ β F, M.mem β X ∧ M.mem F X ∧ Js_attempt_exact_rank_d A₀ R₀ β F := by
  let a₀ : {x // M.mem x X} := ⟨A₀, map.1.1.input_mem_of_pairMember aImage⟩
  let r₀ : {x // M.mem x X} := ⟨R₀, map.1.1.input_mem_of_pairMember rImage⟩
  let a₁ : {x // M.mem x Y} := ⟨A₁, map.1.1.output_mem_of_pairMember aImage⟩
  let r₁ : {x // M.mem x Y} := ⟨R₁, map.1.1.output_mem_of_pairMember rImage⟩
  let nx : Nonempty {x // M.mem x X} := ⟨a₀⟩
  let ny : Nonempty {x // M.mem x Y} := ⟨a₁⟩
  let ρ : Env (rt_model_l X nx) 2 := ⟨Fin.cases a₀ (fun _ => r₀), fun _ => a₀⟩
  let η : Env (rt_model_l Y ny) 2 := ⟨Fin.cases a₁ (fun _ => r₁), fun _ => a₁⟩
  have closed : js_attempt_exact_rank_exists_m.FreeClosed := by
    change (js_attempt_exact_rank_m (d := 4) (.bound 2) (.bound 3) (.bound 1) .newest).FreeClosed
    exact js_attempt_exact_rank_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  obtainₛ z, hz := ⟪∅[M]⟫
  have move := spred_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hω
    ⟨c, S, d, T, mx.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hz, my.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hz, map⟩
    nx ny js_attempt_exact_rank_exists_m closed ρ η (Fin.cases aImage (fun _ => rImage))
  exact (js_attempt_exact_rank_exists_relative_l ZC transX nx ρ).mp
    (move.mpr ((js_attempt_exact_rank_exists_relative_l ZC transY ny η).mpr rank))

/-- A bad tree gives the canonical search rank inside the selected collapsed
shell when the original parameters lie in a regular hereditary-size level.
The final clause identifies the witnesses with any exact-range `wr_exists_l`
certificate on the same copied search. -/
theoremₛ js_bad_tree_copied_shell_attempt_rank_read_l
    {ω κ K χ c U R params tables T Q G E Y W z π tests α O V enumeration
      A₁ R₁ d : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R) (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (hχ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) χ) (hωχ : M.mem ω χ) (hU : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) χ U)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G) (en : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables T Q G E Y W z π tests α O V enumeration)
    (hA₁ : M.mem A₁ tables) (hR₁ : M.mem R₁ tables)
    (target : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y W) (targetWf : Wf_rel_d Y W)
    (bad : ¬ ∃ B, It_wf_branch_d (ZFC.models_zf_l ZC) ω ω T Q G B) :
    ∃ A₀ R₀ β F,
      Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
        hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
        T Q G E Y W z π A₁ R₁ hull.j ∧
      M.mem β hull.B ∧ M.mem F hull.B ∧ Wf_rank0_d A₀ R₀ β F ∧ Wr_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A₀ R₀ F ∧
      M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F A₀ β ∧
      (∀ (nx : Nonempty {x // M.mem x hull.B}) (ρ : Env (rt_model_l hull.B nx) 2),
        (ρ.bound 0).val = A₀ → (ρ.bound 1).val = R₀ →
        Formula.satisfies ρ (wf_rank_sigma_m (.bound 0) (.bound 1))) ∧
      ∀ γ D, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) D A₀ γ → M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) D A₀ γ →
        Wr_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A₀ R₀ D → γ = β ∧ D = F := by
  obtain_dep ⟨A₀, R₀, _, _, _, _, hA₁U, _, aImage, rImage, _, _, copied⟩ :=
    js_bad_tree_copied_shell_attempt_space_of_hull_l ZC source mh
      diagram en space hull hA₁ hR₁
  have wf := js_attempt_wf_of_no_wf_branch_l (ZFC.models_zf_l ZC) source.omega (ZFC.dc_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC source.omega)
    diagram en space target targetWf bad
  obtain_dep ⟨β, F, hβ, hF, rank⟩ := js_attempt_exact_rank_reflect_l ZC source.omega
    hull.transitive source.transitive hull.model mh hull.map aImage rImage
    (js_attempt_exact_rank_in_h_l ZC source.omega hχ hωχ hU hA₁U wf)
  have wr := js_attempt_exact_rank_wr_l ZC rank
  refine ⟨A₀, R₀, β, F, copied, hβ, hF, rank.1, wr, rank.2.1, ?_, ?_⟩
  · intro nx ρ ha hr
    apply js_attempt_rank_sigma_relative_l ZC hull.transitive nx ρ hβ hF
    rw [ha, hr]
    exact rank.1
  · intro γ D fn onto other
    have shellWf := (wf_rank_exists_iff_l (ZFC.models_zf_l ZC) A₀ R₀).mpr ⟨β, F, rank.1⟩
    have same := wr_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) shellWf other wr
    subst D
    have graph := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fn
    refine ⟨(ZFC.models_zf_l ZC).1.eq_of_same_members γ β (fun δ => ⟨?_, ?_⟩), rfl⟩
    · intro hδ
      obtain_dep ⟨a, _, haδ⟩ := onto δ hδ
      exact (rank.1.2.1.bound_l haδ).2
    · intro hδ
      obtain_dep ⟨a, _, haδ⟩ := rank.2.1 δ hδ
      exact (graph.bound_l haδ).2

end CopiedRank

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

theorem Conjectures.YesMetaSetTheory.JensenSteelCopiedShellAttemptRankRead : (∀ {M : YesMetaZFC.SetTheory.Structure}
    (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω κ K χ c U R params tables T Q G E Y W z π tests α O V enumeration
      A₁ R₁ d : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K U R) (mh : YesMetaZFC.SetTheory.Internal.Smem_d I c U R)
    (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hU : YesMetaZFC.SetTheory.H_d I χ U)
    (diagram : YesMetaZFC.SetTheory.LargeCardinal.It_diagram_d I ω ω T Q G) (en : YesMetaZFC.SetTheory.LargeCardinal.Ja_enum_d I ω ω Q E)
    (space : YesMetaZFC.SetTheory.LargeCardinal.Ja_space_d I ω T Q G E Y W z π A₁ R₁)
    (hull : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_bad_tree_parameter_hull_d
      I ω c U R params tables T Q G E Y W z π tests α O V enumeration)
    (hA₁ : M.mem A₁ tables) (hR₁ : M.mem R₁ tables)
    (target : YesMetaZFC.SetTheory.Internal.Smdl_d I d Y W) (targetWf : YesMetaZFC.SetTheory.Wf_rel_d Y W)
    (bad : ¬ ∃ B, YesMetaZFC.SetTheory.LargeCardinal.It_wf_branch_d Z ω ω T Q G B),
    ∃ A₀ R₀ β F,
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Ja_collapsed_attempt_relation_d I ω
        hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
        T Q G E Y W z π A₁ R₁ hull.j ∧
      M.mem β hull.B ∧ M.mem F hull.B ∧ YesMetaZFC.SetTheory.Wf_rank0_d A₀ R₀ β F ∧ YesMetaZFC.SetTheory.Wr_d I A₀ R₀ F ∧
      M.IsSetSurjectiveOnto I F A₀ β ∧
      (∀ (nx : Nonempty {x // M.mem x hull.B}) (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l hull.B nx) 2),
        (ρ.bound 0).val = A₀ → (ρ.bound 1).val = R₀ →
        YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ (YesMetaZFC.SetTheory.wf_rank_sigma_m (.bound 0) (.bound 1))) ∧
      ∀ γ D, M.IsSetFunctionFromTo I D A₀ γ → M.IsSetSurjectiveOnto I D A₀ γ →
        YesMetaZFC.SetTheory.Wr_d I A₀ R₀ D → γ = β ∧ D = F) := by
  intro M ZC Z I
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_bad_tree_copied_shell_attempt_rank_read_l M ZC
