import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyHighBranchAttempts
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapsedAttemptRelation
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import YesMetaZFC.SetTheory.Card.FiniteParameters
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

/-- A single countable elementary hull of the original bad-tree tables and its
collapsed copy.  The copies are data fields, so later transport theorems consume
the same shell instead of choosing or projecting its fields independently. -/
structure Js_bad_tree_parameter_hull_d
    (I : kpair_convention_l.Interpretation M)
    (ω c U R params tables T Q G E Y W z π tests α O V enumeration : M.Domain) where
  X : M.Domain
  d : M.Domain
  S : M.Domain
  B : M.Domain
  F : M.Domain
  j : M.Domain
  e : M.Domain
  S₀ : M.Domain
  K₀ : M.Domain
  T' : M.Domain
  Q' : M.Domain
  G' : M.Domain
  E' : M.Domain
  Y' : M.Domain
  W' : M.Domain
  z' : M.Domain
  π' : M.Domain
  tests' : M.Domain
  α' : M.Domain
  O' : M.Domain
  V' : M.Domain
  enumeration' : M.Domain
  sub : Ssub_d I c d U R X S
  params_mem : M.MemberSubset params X
  tables_mem : M.MemberSubset tables X
  countable : M.CardinalLessOrEqual I X ω
  elementary : Selem_d I ω c d
  transitive : M.TransitiveSet B
  iso : Mc_iso_d X B F
  countableB : M.CardinalLessOrEqual I B ω
  collapse_read : ∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F
  model : Smem_d I e B S₀
  map : Smap_d I ω e c B U j
  target : Ep_source_d I ω ω K₀ B S₀
  omega_mem : M.mem ω B
  omega_image : Rd_entry_d ω ω j
  T_image : Rd_entry_d T' T j
  Q_image : Rd_entry_d Q' Q j
  G_image : Rd_entry_d G' G j
  E_image : Rd_entry_d E' E j
  Y_image : Rd_entry_d Y' Y j
  W_image : Rd_entry_d W' W j
  z_image : Rd_entry_d z' z j
  π_image : Rd_entry_d π' π j
  tests_image : Rd_entry_d tests' tests j
  α_image : Rd_entry_d α' α j
  O_image : Rd_entry_d O' O j
  V_image : Rd_entry_d V' V j
  enumeration_image : Rd_entry_d enumeration' enumeration j

section ReadReflection

variable (Z : M.Models ZF)

/-- An actual entry in the copied test table reads back against the
original ordinal-label predicate at the image of its row. -/
theoremₛ js_long_ordinal_label_tests_map_l
    {ω c d X R Y S j testsB tests α O V enumeration : M.Domain}
    (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (mhY : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (hωX : M.mem ω X)
    (hTests : Rd_entry_d testsB tests j)
    (hRead : ∀ n row, Rd_entry_d n row tests ↔
      M.mem n ω ∧ Js_long_ordinal_label_row_d α O V enumeration n row)
    {n row row' : M.Domain}
    (hn : M.mem n ω) (image : Rd_entry_d row row' j) :
    Rd_entry_d n row testsB ↔ Js_long_ordinal_label_row_d α O V enumeration n row' := by
  have fixed := map.natural_l Z hω hX hY mh mhY hωX n hn
  exact (map.entry_l Z hω hX hY mh mhY fixed image hTests).trans
    ((hRead n row').trans ⟨And.right, fun label => ⟨hn, label⟩⟩)

end ReadReflection

section Hull

variable (ZC : M.Models ZFC)

/-- Construct one real countable elementary hull containing the original
parameter set, the original table set, and omega.  The collapsed shell is an
actual `Ep_source_d` at parameter omega, and every original table has its copy
in the same shell.  No branch through the bad tree is assumed or produced. -/
theoremₛ js_bad_tree_countable_parameter_hull_l
    {ω κ K c U R params tables T Q G E Y W z π tests α O V enumeration : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (hparamsU : M.MemberSubset params U)
    (htablesU : M.MemberSubset tables U)
    (hparamsCount : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) params ω)
    (htablesCount : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) tables ω)
    (hT : M.mem T tables) (hQ : M.mem Q tables) (hG : M.mem G tables)
    (hE : M.mem E tables) (hY : M.mem Y tables) (hW : M.mem W tables)
    (hz : M.mem z tables) (hπ : M.mem π tables)
    (htests : M.mem tests tables) (hα : M.mem α tables)
    (hO : M.mem O tables) (hV : M.mem V tables)
    (henumeration : M.mem enumeration tables) :
    Nonempty (Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables T Q G E Y W z π tests α O V enumeration) := by
  obtain_dep ⟨Ωseed, hΩfinite, hΩread⟩ :=
    ZF.finite_params_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega (fun _ : Fin 1 => ω)
  obtainₛ PT, ptUnion := ⟪params ∪ tables⟫
  obtainₛ ΩParams, omegaUnion := ⟪ω ∪ Ωseed⟫
  obtainₛ Seed, seedUnion := ⟪PT ∪ ΩParams⟫
  obtainₛ Id, omegaId := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
  have countΩ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ⟨Id, omegaId.1⟩
  have countΩParams := ZF.countable_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega countΩ
    (ZF.finite_countable_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega hΩfinite) omegaUnion
  have countPT := ZF.countable_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega
    hparamsCount htablesCount ptUnion
  have countSeed := ZF.countable_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega countPT countΩParams seedUnion
  have seedU x (hx : M.mem x Seed) : M.mem x U := by
    rcases (seedUnion x).mp hx with hx | hx
    · rcases (ptUnion x).mp hx with hx | hx
      · exact hparamsU x hx
      · exact htablesU x hx
    · rcases (omegaUnion x).mp hx with natural | singleton
      · exact source.transitive ω source.omega_mem x natural
      · obtain_dep ⟨i, hi⟩ := (hΩread x).mp singleton
        exact hi ▸ source.omega_mem
  obtain_dep ⟨X, d, S, B, F, j, e, S₀, hsub, hSeedX, hcountX, helem,
      hB, iso, hcountB, hread, hmodel, hmap⟩ :=
    selem_hull_collapse_l ZC source.omega source.transitive mh seedU countSeed
  have paramsX : M.MemberSubset params X := fun x hx =>
    hSeedX x ((seedUnion x).mpr (Or.inl ((ptUnion x).mpr (Or.inl hx))))
  have tablesX : M.MemberSubset tables X := fun x hx =>
    hSeedX x ((seedUnion x).mpr (Or.inl ((ptUnion x).mpr (Or.inr hx))))
  have omegaX : M.mem ω X :=
    hSeedX ω ((seedUnion ω).mpr (Or.inr ((omegaUnion ω).mpr
      (Or.inr ((hΩread ω).mpr ⟨0, rfl⟩)))))
  have naturalsX : M.MemberSubset ω X := fun x hx =>
    hSeedX x ((seedUnion x).mpr (Or.inr ((omegaUnion x).mpr (Or.inl hx))))
  have image {a : M.Domain} (ha : M.mem a X) :
      ∃ b, M.mem b B ∧ Rd_entry_d b a j := by
    obtain_dep ⟨b, hb, hba⟩ := iso.function.2.1 a ha
    exact ⟨b, hb, (hread a b).mpr hba⟩
  obtain_dep ⟨T', _, hTT'⟩ := image (tablesX T hT)
  obtain_dep ⟨Q', _, hQQ'⟩ := image (tablesX Q hQ)
  obtain_dep ⟨G', _, hGG'⟩ := image (tablesX G hG)
  obtain_dep ⟨E', _, hEE'⟩ := image (tablesX E hE)
  obtain_dep ⟨Y', _, hYY'⟩ := image (tablesX Y hY)
  obtain_dep ⟨W', _, hWW'⟩ := image (tablesX W hW)
  obtain_dep ⟨z', _, hzz'⟩ := image (tablesX z hz)
  obtain_dep ⟨π', _, hππ'⟩ := image (tablesX π hπ)
  obtain_dep ⟨tests', _, htests'tests⟩ := image (tablesX tests htests)
  obtain_dep ⟨α', _, hα'α⟩ := image (tablesX α hα)
  obtain_dep ⟨O', _, hO'O⟩ := image (tablesX O hO)
  obtain_dep ⟨V', _, hV'V⟩ := image (tablesX V hV)
  obtain_dep ⟨enumeration', _, henum⟩ := image (tablesX enumeration henumeration)
  obtain_dep ⟨bω, hbω, hωb⟩ := iso.function.2.1 ω omegaX
  have hωeq : ω = bω := mc_fixed_subset_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))
    (source.omega.transitive (ZF.modelsKP (ZFC.models_zf_l ZC))) naturalsX (fun _ hx => hx)
    (iso.toMc_map_d.canonical_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hB hωb)
  have hωB : M.mem ω B := hωeq.symm ▸ hbω
  have hωj : Rd_entry_d ω ω j := (hread ω ω).mpr (hωeq.symm ▸ hωb)
  obtain_dep ⟨K₀, target⟩ :=
    source.pull_l (ZFC.models_zf_l ZC) hB hωB hmodel mh hmap hωB
      (source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
  refine ⟨⟨X, d, S, B, F, j, e, S₀, K₀, T', Q', G', E', Y', W', z', π',
    tests', α', O', V', enumeration', hsub, paramsX, tablesX, hcountX,
    helem, hB, iso, hcountB, hread, hmodel, hmap, target, hωB, hωj,
    hTT', hQQ', hGG', hEE', hYY', hWW', hzz', hππ',
    htests'tests, hα'α, hO'O, hV'V, henum⟩⟩

/-- The same countable hull reads each copied test entry using the actual
image of the row, preserving its finite index. -/
theoremₛ js_bad_tree_parameter_hull_tests_read_l
    {ω κ K c U R params tables T Q G E Y W z π tests α O V enumeration : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables T Q G E Y W z π tests α O V enumeration)
    (hRead : ∀ n row, Rd_entry_d n row tests ↔
      M.mem n ω ∧ Js_long_ordinal_label_row_d α O V enumeration n row)
    {n row row' : M.Domain}
    (hn : M.mem n ω) (image : Rd_entry_d row row' hull.j) :
    Rd_entry_d n row hull.tests' ↔ Js_long_ordinal_label_row_d α O V enumeration n row' :=
  js_long_ordinal_label_tests_map_l (ZFC.models_zf_l ZC) source.omega hull.transitive source.transitive
    hull.model mh hull.map hull.omega_mem hull.tests_image hRead hn image

/-- Exact Round-105 consumer.  The shell copy of the diagram and enumeration,
and closure of the canonical finite attempt carriers, remain explicit inputs;
the hull itself supplies the real elementary map and all table images. -/
theoremₛ js_bad_tree_parameter_hull_attempt_relation_l
    {ω κ K c U R params tables T Q G E Y W z π tests α O V enumeration : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables T Q G E Y W z π tests α O V enumeration)
    (shellDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω hull.T' hull.Q' hull.G')
    (shellEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω hull.Q' hull.E')
    (payloadClosed : ∀ A R,
      Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A R →
        M.mem A hull.B ∧ M.mem R hull.B) :
    ∃ A R A' R',
      Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
        hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A R
        T Q G E Y W z π A' R' hull.j := by
  exact ja_collapsed_attempt_relation_of_shell_l (ZFC.models_zf_l ZC) hull.target source
    hull.model mh hull.map shellDiagram shellEnum sourceDiagram sourceEnum
    payloadClosed hull.T_image hull.Q_image hull.G_image hull.E_image
    hull.Y_image hull.W_image hull.z_image hull.π_image

/-- If the original attempt tree has no internal descending branch, the shell
copy has none either.  This consumes the relation produced by the preceding
theorem and does not assume a branch through the original bad tree. -/
theoremₛ js_bad_tree_parameter_hull_attempt_no_branch_l
    {ω κ K c U R params tables T Q G E Y W z π tests α O V enumeration
     A₀ R₀ A₁ R₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables T Q G E Y W z π tests α O V enumeration)
    (relation : Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
      hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
      T Q G E Y W z π A₁ R₁ hull.j)
    (bad : ¬ ∃ rows, Ja_attempt_branch_d ω A₁ R₁ rows) :
    ¬ ∃ rows, Ja_attempt_branch_d ω A₀ R₀ rows := by
  exact ja_collapsed_attempt_no_branch_reflection_l (ZFC.models_zf_l ZC) hull.target source
    hull.model mh hull.map relation bad

end Hull

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
