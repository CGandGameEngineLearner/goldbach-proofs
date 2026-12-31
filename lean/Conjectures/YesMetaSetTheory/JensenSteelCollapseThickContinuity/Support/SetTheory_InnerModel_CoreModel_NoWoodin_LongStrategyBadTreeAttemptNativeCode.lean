import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyBadTreeAttemptEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapsedAttemptRelation
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyBadTreeCountableParameterHull


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

private theoremₛ js_bad_tree_attempt_entry_pairMember_l
    (Z : M.Models ZF) (x y f : M.Domain) :
    Rd_entry_d x y f ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y f := by
  let ρ : Env M 3 := ⟨fun i => [x, y, f].get i, fun _ => x⟩
  exact (rd_entry_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    (Formula.satisfies_orderedPairMem_iff (kp_pair_l (ZF.modelsKP Z)) ρ
      (.bound 0) (.bound 1) (.bound 2))

section AttemptDiagramReflection

variable (Z : M.Models ZF)

private theoremₛ js_bad_tree_attempt_function_preimage_l
    {ω κ K X R₀ μ K' V S₀ c d j A A' F F' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (hA : Rd_entry_d A A' j) (hF : Rd_entry_d F F' j)
    (hF' : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F')
    (hdom' : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) A' F') :
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) A F := by
  have entryP {x y f : M.Domain} (h : Rd_entry_d x y f) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y f :=
    (js_bad_tree_attempt_entry_pairMember_l Z x y f).mp h
  have entryR {x y f : M.Domain} (h : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y f) : Rd_entry_d x y f :=
    (js_bad_tree_attempt_entry_pairMember_l Z x y f).mpr h
  have ownF := map.1.1.input_mem_of_pairMember (entryP hF)
  have ownF' := map.1.1.output_mem_of_pairMember (entryP hF)
  have image {x : M.Domain} (hx : M.mem x X) :
      ∃ y, M.mem y V ∧ Rd_entry_d x y j := by
    obtain ⟨y, hy, hxy⟩ := map.1.1.2.2 x hx
    exact ⟨y, hy, entryR hxy⟩
  have entry_image {i x : M.Domain} (hi : M.mem i X) (hx : M.mem x X)
      (hix : Rd_entry_d i x F) :
      ∃ i' x', Rd_entry_d i i' j ∧ Rd_entry_d x x' j ∧ Rd_entry_d i' x' F' := by
    obtain ⟨i', _, hii'⟩ := image hi
    obtain ⟨x', _, hxx'⟩ := image hx
    exact ⟨i', x', hii', hxx',
      (map.entry_l Z source.omega source.transitive target.transitive
        mh mv (entryP hii') (entryP hxx') hF).mp hix⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨p', _, hpp'⟩ := image (source.transitive F ownF p hp)
    have hp' : M.mem p' F' :=
      (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mh mv (entryP hpp') (entryP hF)).mp hp
    obtain ⟨a', b', pair'⟩ := hF'.1 p' hp'
    obtain ⟨a, b, _, _, pair, _, _⟩ :=
      map.kpair_preimage_l Z source.omega source.transitive target.transitive
        mh mv hpp' pair'
    exact ⟨a, b, pair⟩
  · intro i x y hix hiy
    have hixmem := rd_entry_transitive_l source.transitive ownF hix
    have hiymem := rd_entry_transitive_l source.transitive ownF hiy
    obtain ⟨i', x', hii', hxx', hix'⟩ := entry_image hixmem.1 hixmem.2 hix
    obtain ⟨i'', y', hii'', hy', hiy'⟩ := entry_image hiymem.1 hiymem.2 hiy
    have sameIndex : i'' = i' :=
      map.1.1.1.2 i i'' i' (entryP hii'') (entryP hii')
    have hother : Rd_entry_d i' y' F' := sameIndex ▸ hiy'
    have hxy' : x' = y' := hF'.2 i' x' y' (entryP hix') (entryP hother)
    exact map.1.2 x y y' (entryP (hxy' ▸ hxx')) (entryP hy')
  · intro i
    change M.mem i A ↔ ∃ y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) i y F
    constructor
    · intro hi
      obtain ⟨i', _, hii'⟩ := image
        (source.transitive A (map.1.1.input_mem_of_pairMember (entryP hA)) i hi)
      have hi' : M.mem i' A' :=
        (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mh mv (entryP hii') (entryP hA)).mp hi
      have hd : M.mem i' A' ↔ ∃ y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) i' y F' := hdom' i'
      obtain ⟨x', hix'⟩ := hd.mp hi'
      have hix'' : Rd_entry_d i' x' F' := entryR hix'
      have hx' : M.mem x' V :=
        (rd_entry_transitive_l target.transitive ownF' hix'').2
      let φ : Formula 1 3 := rd_entry0_m (.bound 1) .newest (.bound 2)
      let ρ : Env M 2 := ⟨Fin.cases i (fun _ => F), fun _ => i⟩
      let η : Env M 2 := ⟨Fin.cases i' (fun _ => F'), fun _ => i'⟩
      have back := map.exists_delta_l Z source.omega source.transitive target.transitive
        mh mv φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (rd_entry0_delta_l ..)
        ρ η (Fin.cases hii' (fun _ => hF))
      obtain ⟨x, _, hx⟩ := back.mpr
        ⟨x', hx', (rd_entry0_sat_l Z.1 ..).mpr hix''⟩
      exact ⟨x, (rd_entry0_sat_l Z.1 ..).mp hx⟩
    · rintro ⟨x, hix⟩
      have hixmem := rd_entry_transitive_l source.transitive ownF hix
      obtain ⟨i', x', hii', _, hix'⟩ := entry_image hixmem.1 hixmem.2 hix
      have hd : M.mem i' A' ↔ ∃ y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) i' y F' := hdom' i'
      have hi' := hd.mpr ⟨x', entryP hix'⟩
      exact (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mh mv (entryP hii') (entryP hA)).mpr hi'

/-- 同一实际初等坍塌把完整迭代图从原模型读回副本；这里证明的是全部
`It_diagram_d` 字段，不把图式当作新的数据字段。 -/
theoremₛ js_bad_tree_attempt_diagram_reflect_l
    {ω κ K X R₀ μ K' V S₀ c d j T Q G T' Q' G' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (hω : Rd_entry_d ω ω j)
    (hT : Rd_entry_d T T' j) (hQ : Rd_entry_d Q Q' j) (hG : Rd_entry_d G G' j) :
    It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω ω T' Q' G' → It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω ω T Q G := by
  intro diagram
  have entryP {x y f : M.Domain} (h : Rd_entry_d x y f) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y f :=
    (js_bad_tree_attempt_entry_pairMember_l Z x y f).mp h
  have entryR {x y f : M.Domain} (h : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y f) : Rd_entry_d x y f :=
    (js_bad_tree_attempt_entry_pairMember_l Z x y f).mpr h
  have image {x : M.Domain} (hx : M.mem x X) :
      ∃ y, M.mem y V ∧ Rd_entry_d x y j := by
    obtain ⟨y, hy, hxy⟩ := map.1.1.2.2 x hx
    exact ⟨y, hy, entryR hxy⟩
  have natural := map.natural_l Z source.omega source.transitive target.transitive
    mh mv source.omega_mem
  have hTT : T = T' :=
    map.relation_preimage_l Z source.omega source.transitive target.transitive
      mh mv (entryP hω) natural hT ⟨diagram.order.relation, diagram.order.bound⟩
  subst T'
  have qf := js_bad_tree_attempt_function_preimage_l Z source target mh mv map
    hω hQ diagram.model_function diagram.model_domain
  have gf := js_bad_tree_attempt_function_preimage_l Z source target mh mv map
    hT hG diagram.map_function diagram.map_domain
  have modelPull {i a} (ha : Rd_entry_d i a Q) :
      ∃ a' X R X' R', Rd_entry_d i a' Q' ∧ Rd_entry_d a a' j ∧
        Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X R ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) a' X' R' ∧
        Rd_entry_d X X' j ∧ Rd_entry_d R R' j := by
    have hiω : M.mem i ω := (qf.2 i).mpr ⟨a, ha⟩
    have haX := (rd_entry_transitive_l source.transitive
      (map.1.1.input_mem_of_pairMember hQ) ha).2
    obtain ⟨a', _, haa'⟩ := map.1.1.2.2 a haX
    have haa'_entry : Rd_entry_d a a' j := entryR haa'
    have ha' : Rd_entry_d i a' Q' :=
      (map.entry_l Z source.omega source.transitive target.transitive
        mh mv (natural i hiω) haa' hQ).mp ha
    obtain ⟨X', R', ma'⟩ := diagram.models i a' ha'
    obtain ⟨X, R, ma, hXX, hRR⟩ :=
      ep_set_model_pull_l Z source.omega source.transitive target.transitive
        mh mv map haa'_entry ma'
    exact ⟨a', X, R, X', R', ha', haa'_entry, ma, ma', hXX, hRR⟩
  have edge {i n f} (hf : It_map_d G i n f) :
      ∃ g, It_map_d G' i n g ∧ Rd_entry_d f g j := by
    obtain ⟨r, pair, hrf⟩ := hf
    have hrfmem := rd_entry_transitive_l source.transitive
      (map.1.1.input_mem_of_pairMember (entryP hG)) hrf
    have hiX := (pair.mem_l M source.transitive hrfmem.1).1
    have hjX := (pair.mem_l M source.transitive hrfmem.1).2
    obtain ⟨r', _, hrr'⟩ := map.1.1.2.2 r hrfmem.1
    obtain ⟨f', _, hff'⟩ := map.1.1.2.2 f hrfmem.2
    obtain ⟨i', _, hii'⟩ := map.1.1.2.2 i hiX
    obtain ⟨n', _, hnn'⟩ := map.1.1.2.2 n hjX
    have pair' : KPair_d M r' i' n' :=
      (map.kpair_l Z source.omega source.transitive target.transitive
        mh mv hrr' hii' hnn').mp pair
    have hrf' : Rd_entry_d r' f' G' :=
      (map.entry_l Z source.omega source.transitive target.transitive
        mh mv hrr' hff' hG).mp hrf
    have hg' : It_map_d G' i' n' f' := ⟨r', pair', hrf'⟩
    have hij' := diagram.map_bound_l Z hg'
    have hi'ω := (diagram.order.bound i' n' hij').1
    have hn'ω := (diagram.order.bound i' n' hij').2
    have hiω : M.mem i ω :=
      (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mh mv hii' (entryP hω)).mpr hi'ω
    have hnω : M.mem n ω :=
      (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mh mv hnn' (entryP hω)).mpr hn'ω
    have hieq : i' = i := map.1.1.1.2 i i' i hii' (natural i hiω)
    have hneq : n' = n := map.1.1.1.2 n n' n hnn' (natural n hnω)
    subst i'
    subst n'
    exact ⟨f', ⟨r', pair', hrf'⟩, entryR hff'⟩
  have value {i n f x y} (hf : It_map_d G i n f) (hxy : Rd_entry_d x y f) :
      M.mem x X ∧ M.mem y X := by
    obtain ⟨r, _, hrf⟩ := hf
    have hfX := (rd_entry_transitive_l source.transitive
      (map.1.1.input_mem_of_pairMember (entryP hG)) hrf).2
    have hxyX := rd_entry_transitive_l source.transitive hfX hxy
    exact ⟨hxyX.1, hxyX.2⟩
  have entry {x x' y y' f g} (hx : Rd_entry_d x x' j)
      (hy : Rd_entry_d y y' j) (hfg : Rd_entry_d f g j) :
      Rd_entry_d x y f ↔ Rd_entry_d x' y' g :=
    map.entry_l Z source.omega source.transitive target.transitive
      mh mv (entryP hx) (entryP hy) hfg
  refine ⟨diagram.order, qf.1, qf.2, ?_, gf.1, gf.2, ?_, ?_, ?_⟩
  · intro i a ha
    obtain ⟨a', X, R, _, _, _, _, ma, _, _, _⟩ := modelPull ha
    exact ⟨X, R, ma⟩
  · intro i n f a X P d Y S hf ha hd mx my
    obtain ⟨a', X₀, P₀, X', P', ha', _, ma, ma', hXX, hPP⟩ := modelPull ha
    obtain ⟨d', Y₀, S₀, Y', S', hd', _, md, md', hYY, hSS⟩ := modelPull hd
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) ma mx
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) md my
    obtain ⟨g, hg, hfg⟩ := edge hf
    exact ep_set_map_pull_l Z source target mh mv map mx ma' my md'
      hXX hPP hYY hSS hfg
      (diagram.elementary i n g a' X' P' d' Y' S' hg ha' hd' ma' md')
  · intro i f hf x y hxy
    obtain ⟨g, hg, hfg⟩ := edge hf
    obtain ⟨x', _, hx⟩ := image (value hf hxy).1
    obtain ⟨y', _, hy⟩ := image (value hf hxy).2
    have eq := diagram.identity i g hg x' y' ((entry hx hy hfg).mp hxy)
    exact map.1.2 x y y' (entryP (eq ▸ hx)) (entryP hy)
  · intro i n k f g h hf hg hh x y z hxy hyz
    obtain ⟨f', hf', hff⟩ := edge hf
    obtain ⟨g', hg', hgg⟩ := edge hg
    obtain ⟨h', hh', hhh⟩ := edge hh
    obtain ⟨x', _, hx⟩ := image (value hf hxy).1
    obtain ⟨y', _, hy⟩ := image (value hf hxy).2
    obtain ⟨z', _, hz⟩ := image (value hg hyz).2
    exact (entry hx hz hhh).mpr
      (diagram.comp i n k f' g' h' hf' hg' hh' x' y' z'
        ((entry hx hy hff).mp hxy) ((entry hy hz hgg).mp hyz))

end AttemptDiagramReflection

section AttemptNativeProduction

variable (ZC : M.Models ZFC)

theoremₛ js_bad_tree_attempt_copied_protocol_native_l
    {ω κ K c U R params T Q G E Y W z π tests α O V enumeration tables' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration) :
    It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω hull.T' hull.Q' hull.G' ∧
      Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω hull.Q' hull.E' := by
  refine ⟨?_, js_bad_tree_attempt_enum_shell_l (ZFC.models_zf_l ZC) source mh hull sourceEnum⟩
  exact js_bad_tree_attempt_diagram_reflect_l (ZFC.models_zf_l ZC) hull.target source hull.model mh hull.map
    hull.omega_image hull.T_image hull.Q_image hull.G_image sourceDiagram

theoremₛ js_bad_tree_attempt_carrier_production_native_l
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
    (henumeration : M.mem enumeration tables)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (carrierClosure : ∀ A edges, Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A edges →
      M.mem A U ∧ M.mem edges U) :
    ∃ (tables' A₁ R₁ : M.Domain)
      (hull : Js_bad_tree_parameter_hull_d
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration)
      (A₀ R₀ : M.Domain),
      M.MemberSubset tables tables' ∧ M.mem A₁ tables' ∧ M.mem R₁ tables' ∧
      Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁ ∧
      Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
        hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
        T Q G E Y W z π A₁ R₁ hull.j ∧
      ((¬ ∃ rows, Ja_attempt_branch_d ω A₁ R₁ rows) →
        ¬ ∃ rows, Ja_attempt_branch_d ω A₀ R₀ rows) := by
  refine js_bad_tree_attempt_carrier_production_of_enum_l ZC source mh
    hparamsU htablesU hparamsCount htablesCount hT hQ hG hE hY hW hz hπ
    htests hα hO hV henumeration sourceDiagram sourceEnum carrierClosure ?_
  intro tables' hull
  exact (js_bad_tree_attempt_copied_protocol_native_l ZC source mh sourceDiagram sourceEnum hull).1

theoremₛ js_bad_tree_attempt_space_unique_l
    {ω T Q G E Y W z π A R B S : M.Domain}
    (left : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A R)
    (right : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π B S) :
    A = B ∧ R = S := by
  have hAB : A = B := (ZFC.models_zf_l ZC).1.eq_of_same_members A B
    (fun s => (left.nodes s).trans (right.nodes s).symm)
  subst B
  refine ⟨rfl, ?_⟩
  exact Structure.IsSetRelation.eq_of_pairMember_iff (ZFC.models_zf_l ZC).1 left.relation right.relation
    (fun t s => (left.edges s t).trans (right.edges s t).symm)

theoremₛ js_bad_tree_attempt_source_carriers_of_collapse_l
    {ω κ K X R μ K' V S c d j
     T Q G E Y W z π T' Q' G' E' Y' W' z' π' A₀ R₀ A₁ R₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ K' V S)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (mv : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d V S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω d c V X j)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (targetSpace : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T' Q' G' E' Y' W' z' π' A₀ R₀)
    (hω : Rd_entry_d ω ω j)
    (hT : Rd_entry_d T' T j) (hQ : Rd_entry_d Q' Q j) (hG : Rd_entry_d G' G j)
    (hE : Rd_entry_d E' E j) (hY : Rd_entry_d Y' Y j) (hW : Rd_entry_d W' W j)
    (hz : Rd_entry_d z' z j) (hπ : Rd_entry_d π' π j)
    (hA : Rd_entry_d A₀ A₁ j) (hR : Rd_entry_d R₀ R₁ j) :
    Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁ ∧ M.mem A₁ X ∧ M.mem R₁ X := by
  let ρ : Env M 11 := ⟨fun i => match i with
    | 0 => ω | 1 => T' | 2 => Q' | 3 => G'
    | 4 => E' | 5 => Y' | 6 => W' | 7 => z'
    | 8 => π' | 9 => A₀ | 10 => R₀, fun _ => ω⟩
  let η : Env M 11 := ⟨fun i => match i with
    | 0 => ω | 1 => T | 2 => Q | 3 => G
    | 4 => E | 5 => Y | 6 => W | 7 => z
    | 8 => π | 9 => A₁ | 10 => R₁, fun _ => ω⟩
  have images : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j :=
    Fin.cases hω
      (Fin.cases hT
        (Fin.cases hQ
          (Fin.cases hG
            (Fin.cases hE
              (Fin.cases hY
                (Fin.cases hW
                  (Fin.cases hz
                    (Fin.cases hπ
                      (Fin.cases hA
                        (Fin.cases hR (fun i => Fin.elim0 i)))))))))))
  have sourceSpace := targetSpace.full_image_l (ZFC.models_zf_l ZC) target source mv mh map
    ρ η rfl images sourceDiagram sourceEnum
  exact ⟨sourceSpace, map.1.1.output_mem_of_pairMember hA,
    map.1.1.output_mem_of_pairMember hR⟩

theoremₛ js_bad_tree_attempt_carrier_production_of_collapse_l
    {ω κ K c U R params tables T Q G E Y W z π tests α O V enumeration
     μ K' B S d j T' Q' G' E' Y' W' z' π' Aₛ Rₛ Aₜ Rₜ : M.Domain}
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
    (henumeration : M.mem enumeration tables)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (shell : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ K' B S)
    (shellModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d B S)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω d c B U j)
    (shellSpace : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T' Q' G' E' Y' W' z' π' Aₛ Rₛ)
    (hω : Rd_entry_d ω ω j)
    (hT' : Rd_entry_d T' T j) (hQ' : Rd_entry_d Q' Q j) (hG' : Rd_entry_d G' G j)
    (hE' : Rd_entry_d E' E j) (hY' : Rd_entry_d Y' Y j) (hW' : Rd_entry_d W' W j)
    (hz' : Rd_entry_d z' z j) (hπ' : Rd_entry_d π' π j)
    (hA₀ : Rd_entry_d Aₛ Aₜ j) (hR₀ : Rd_entry_d Rₛ Rₜ j) :
    ∃ (tables' A₁ R₁ : M.Domain)
      (hull : Js_bad_tree_parameter_hull_d
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration)
      (A₀ R₀ : M.Domain),
      M.MemberSubset tables tables' ∧ M.mem A₁ tables' ∧ M.mem R₁ tables' ∧
      Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁ ∧
      Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
        hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
        T Q G E Y W z π A₁ R₁ hull.j ∧
      ((¬ ∃ rows, Ja_attempt_branch_d ω A₁ R₁ rows) →
        ¬ ∃ rows, Ja_attempt_branch_d ω A₀ R₀ rows) := by
  have owned := js_bad_tree_attempt_source_carriers_of_collapse_l ZC
    source shell mh shellModel collapse sourceDiagram sourceEnum shellSpace
    hω hT' hQ' hG' hE' hY' hW' hz' hπ' hA₀ hR₀
  have carrierClosure : ∀ A edges, Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A edges →
      M.mem A U ∧ M.mem edges U := by
    intro A edges space
    rcases js_bad_tree_attempt_space_unique_l ZC space owned.1 with ⟨rfl, rfl⟩
    exact owned.2
  exact js_bad_tree_attempt_carrier_production_native_l ZC source mh
    hparamsU htablesU hparamsCount htablesCount hT hQ hG hE hY hW hz hπ
    htests hα hO hV henumeration sourceDiagram sourceEnum carrierClosure

end AttemptNativeProduction

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
