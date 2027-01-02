import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortPrefixCodes
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortOwnerEvaluation
import YesMetaZFC.SetTheory.CumulativeRelativeClosure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint

/-! # 实际短超幂的同种子前缀求值

在全支撑分支取单元素支撑 {ν}。临界点以下的常值代表固定，
而零坐标代表取值 ν。于是每个前缀尾部包含测度一集。
拥有者用原码的有界呈示构造相对幂集到实际临界点像的单射。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (AM : M.Models ZFC)

private set_predicate Js_short_prefix_eval_d / js_short_prefix_eval_m (a G A codes eval U y) in M :=
  ⟪∃ f ∈ G, ∃ w ∈ A, rd_entry0_sat_l(U, f, codes) ∧ kpair0_sat_l(w, a, f) ∧
    rd_entry0_sat_l(w, y, eval)⟫

private theoremₛ js_short_prefix_eval_delta_l {n} (a G A codes eval U y : Term n) :
    (js_short_prefix_eval_m a G A codes eval U y).IsDelta0 :=
  .existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))

private theoremₛ js_cover_short_prefix_value_kernel_l
    {ω ν K X R B F₀ J O₀ U₀ A₀ p₀ t V q P₀ Q₀ N e i₀ j₀ δ
      n D a p powerν G codes U V' f g y : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R)
    (family : Em_source_d ω ν B X F₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R F₀ J O₀ U₀ A₀ p₀ t V)
    (limit : Di_limit_d A₀ p₀ t V q P₀ Q₀)
    (collapse : Wc_graph_d P₀ Q₀ e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) e P₀ N)
    (constants : Ep_constants_d X q i₀) (comp : It_comp_d i₀ e j₀)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) X j₀ ν δ)
    (hn : M.mem n ω) (haJ : M.mem a J) (ha : Fn0_d n B a) (space : Ep_space_d ν n D)
    (pValue : Ep_value_d q e a p ν)
    (power : Source_d X ν powerν) (code : Js_short_prefix_codes_d ν D p powerν G codes)
    (hUf : Rd_entry_d U f codes) (hVg : Rd_entry_d V' g codes)
    (fValue : Ep_value_d q e a f y) (gValue : Ep_value_d q e a g y) : U = V' := by
  obtain_dep ⟨P, pRep, Pν⟩ := pValue
  obtain_dep ⟨E, fRep, Ey⟩ := fValue
  obtain_dep ⟨H, gRep, Hy⟩ := gValue
  obtain_dep ⟨L, haL⟩ := family.total n a hn ha
  obtain_dep ⟨A, hAL, agrees⟩ :=
    (ep_repr_atoms_l (ZFC.models_zf_l AM) family system limit haL fRep gRep).1.mp (bij.1.2 E H y Ey Hy)
  have ultra := family.at_l (ZFC.models_zf_l AM).1 haL ha space
  have prefixes ξ (hξ : M.mem ξ ν) : M.mem ξ U ↔ M.mem ξ V' := by
    obtain_dep ⟨k, _, kFn, constant, C, kRep, Cξ⟩ :=
      ep_value_constant_l (ZFC.models_zf_l AM) root family system limit constants comp hn haJ ha space
        (root.transitive ν root.cardinal_mem ξ hξ) (critical.fixed ξ hξ)
    have hCP := (collapse.member_l (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) bij.1.1) bij.1.2 Cξ Pν).mpr hξ
    obtain_dep ⟨T, hTL, tail⟩ := (ep_repr_atoms_l (ZFC.models_zf_l AM) family system limit haL kRep pRep).2.mp hCP
    obtain_dep ⟨W, hWL, hWA, hWT⟩ := ultra.base.meet A T hAL hTL
    obtain_dep ⟨s, hs⟩ := ultra.proper W hWL
    obtain_dep ⟨z, _, v, _, hsz, hsv, hzv⟩ := tail s (hWT s hs)
    obtain_dep ⟨x, _, hsx, hsx'⟩ := agrees s (hWA s hs)
    have hsD := ultra.base.bounds W hWL s hs
    have ez := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) kFn).1.2 s z ξ hsz (constant s hsD)
    obtain_dep ⟨_, model⟩ := root.code
    exact code.agreement U V' f g s v x ξ hUf hVg hsv hsx hsx' (ez ▸ ((model.2 z v).mp hzv).2.2)
  have subU := ((power U).mp (code.function.bound_l hUf).1).2
  have subV := ((power V').mp (code.function.bound_l hVg).1).2
  exact (ZFC.models_zf_l AM).1.eq_of_same_members U V' fun ξ =>
    ⟨fun h => (prefixes ξ (subU ξ h)).mp h, fun h => (prefixes ξ (subV ξ h)).mpr h⟩

private theoremₛ js_cover_short_prefix_value_bound_l
    {ω ν K X R B F₀ J O₀ U₀ A₀ p₀ t V q P₀ Q₀ N e i₀ j₀ δ n D a f y : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R)
    (family : Em_source_d ω ν B X F₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R F₀ J O₀ U₀ A₀ p₀ t V)
    (limit : Di_limit_d A₀ p₀ t V q P₀ Q₀)
    (collapse : Wc_graph_d P₀ Q₀ e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) e P₀ N)
    (constants : Ep_constants_d X q i₀) (comp : It_comp_d i₀ e j₀)
    (image : Rd_entry_d ν δ j₀)
    (hn : M.mem n ω) (haJ : M.mem a J) (ha : Fn0_d n B a) (space : Ep_space_d ν n D)
    (fn : Fn0_d D ν f) (value : Ep_value_d q e a f y) : M.mem y δ := by
  obtain_dep ⟨E, rep, Ey⟩ := value
  obtain_dep ⟨k, _, kFn, constant, P, kRep, Pδ⟩ :=
    ep_value_constant_l (ZFC.models_zf_l AM) root family system limit constants comp hn haJ ha space root.cardinal_mem image
  exact (collapse.member_l (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) bij.1.1) bij.1.2 Ey Pδ).mp
    (ep_repr_bound_mem_l (ZFC.models_zf_l AM) root family system limit kFn constant kRep root.cardinal_mem hn ha space fn rep)

private theoremₛ js_cover_short_prefix_index_of_evaluation_l
    {ω ν K X R κO KO O RO B F₀ J O₀ U₀ A₀ p₀ t V q P₀ Q₀ N e i₀ j₀ δ
      n D a p powerν G codes A₁ V₁ eval : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (family : Em_source_d ω ν B X F₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R F₀ J O₀ U₀ A₀ p₀ t V)
    (limit : Di_limit_d A₀ p₀ t V q P₀ Q₀)
    (collapse : Wc_graph_d P₀ Q₀ e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) e P₀ N)
    (constants : Ep_constants_d X q i₀) (comp : It_comp_d i₀ e j₀)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) X j₀ ν δ)
    (hn : M.mem n ω) (haJ : M.mem a J) (ha : Fn0_d n B a) (space : Ep_space_d ν n D)
    (pValue : Ep_value_d q e a p ν)
    (hδO : M.mem δ O) (haO : M.mem a O) (hGO : M.mem G O) (hpowerO : M.mem powerν O)
    (hcodesO : M.mem codes O) (hA₁O : M.mem A₁ O) (hevalO : M.mem eval O)
    (power : Source_d X ν powerν) (code : Js_short_prefix_codes_d ν D p powerν G codes)
    (evalFn : Fn0_d A₁ V₁ eval)
    (nodes : ∀ w, M.mem w A₁ ↔ ∃ b f n D, M.mem b J ∧ M.mem f G ∧ KPair_d M w b f ∧
      M.mem n ω ∧ Fn0_d n B b ∧ Ep_space_d ν n D ∧ Fn0_d D powerν f)
    (evaluated : ∀ w y, Rd_entry_d w y eval ↔ M.mem w A₁ ∧
      ∃ b f, KPair_d M w b f ∧ Ep_value_d q e b f y) :
    ∃ index, M.mem index O ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) index powerν δ ∧
      ∀ U y, Rd_entry_d U y index → ∃ f, Rd_entry_d U f codes ∧ Ep_value_d q e a f y := by
  obtain_dep ⟨_, model⟩ := owner.code
  let ρ : Env M 5 := ⟨Fin.cases eval (Fin.cases codes (Fin.cases A₁ (Fin.cases G (fun _ => a)))),
    fun _ => a⟩
  let φ : BinarySchema 5 := { code := closedₛ (js_short_prefix_eval_m (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat U y : φ.denote ρ U y ↔ Js_short_prefix_eval_d a G A₁ codes eval U y :=
    readₛ js_short_prefix_eval_sat_l (ZFC.models_zf_l AM).1 ..
  have evals f w y (pair : KPair_d M w a f) (entry : Rd_entry_d w y eval) :
      Ep_value_d q e a f y := by
    obtain_dep ⟨_, b, g, pair', value⟩ := (evaluated w y).mp entry
    obtain ⟨sameA, sameF⟩ := kpair_injective_l M pair' pair
    subst b g
    exact value
  have total U (hU : M.mem U powerν) : ∃ y, M.mem y δ ∧ φ.denote ρ U y := by
    obtain_dep ⟨f, hfG, hUf⟩ := code.function.2.1 U hU
    obtain_dep ⟨w, pair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))).total a f
    have fn := code.row U f hUf
    have fnPower := fn.retarget_l fun s x entry => by
      have hx := (fn.bound_l entry).2
      exact (power x).mpr ⟨root.transitive ν root.cardinal_mem x hx, critical.ordinal.transitive x hx⟩
    have hw := (nodes w).mpr ⟨a, f, n, D, haJ, hfG, pair, hn, ha, space, fnPower⟩
    obtain_dep ⟨y, _, entry⟩ := evalFn.2.1 w hw
    exact ⟨y, js_cover_short_prefix_value_bound_l AM root family system limit collapse bij constants comp
      critical.image hn haJ ha space fn (evals f w y pair entry),
      (sat U y).mpr ⟨f, hfG, w, hw, hUf, pair, entry⟩⟩
  obtain_dep ⟨index, hindexO, indexFn, select⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l AM) owner.omega owner.transitive model owner.theory φ
      (by
        simp only [schema_read, φ]
        exact js_short_prefix_eval_delta_l ..)
      ρ (Fin.cases hevalO (Fin.cases hcodesO (Fin.cases hA₁O (Fin.cases hGO (fun _ => haO)))))
      hpowerO hδO total
  have reads U y (h : Rd_entry_d U y index) :
      ∃ f, Rd_entry_d U f codes ∧ Ep_value_d q e a f y := by
    obtain_dep ⟨f, _, w, _, hUf, pair, entry⟩ := (sat U y).mp (select U y h)
    exact ⟨f, hUf, evals f w y pair entry⟩
  refine ⟨index, hindexO, ⟨fn0_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) indexFn, ?_⟩, reads⟩
  intro U W y hU hW
  obtain_dep ⟨f, hUf, fValue⟩ := reads U y hU
  obtain_dep ⟨g, hWg, gValue⟩ := reads W y hW
  exact js_cover_short_prefix_value_kernel_l AM root family system limit collapse bij constants comp
    critical hn haJ ha space pValue power code hUf hWg fValue gValue

/-- 对原全支撑短超幂，在同一个拥有者中用实际前缀值给原相对幂集编号。 -/
theoremₛ js_cover_short_power_index_at_image_l
    {ω ν K X R μ κO KO O RO B F F₀ J O₀ U₀ A₀ p₀ t V q P₀ Q₀ c d N S e
      i₀ j₀ δ H A G T D number C repIndex powerν Q α U : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (family : Em_source_d ω ν B X F₀) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X F₀)
    (atoms : Ea_atoms_d ω ν B F₀) (normal : En_source_d ω ν B X F₀)
    (oB : M.IsOrdinal B) (hνB : M.mem ν B)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R F₀ J O₀ U₀ A₀ p₀ t V)
    (limit : Di_limit_d A₀ p₀ t V q P₀ Q₀)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c P₀ Q₀) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω c d P₀ N e) (wc : Wc_graph_d P₀ Q₀ e)
    (trans : M.TransitiveSet N) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) e P₀ N)
    (constants : Ep_constants_d X q i₀) (comp : It_comp_d i₀ e j₀)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) X j₀ ν δ)
    (oμ : M.IsOrdinal μ) (hδμ : M.mem δ μ) (hδN : M.mem δ N)
    (hUX : M.mem U X) (hUO : M.mem U O) (rank : Vr_d X α U) (limRank : M.IsLimitOrdinal α)
    (hpowerU : M.mem powerν U) (hGU : M.mem G U)
    (power : Source_d X ν powerν) (productQ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Q K powerν) (pool : Source_d X Q G)
    (localSmall : Js_short_prefix_small_d (ZFC.models_zf_l AM) X ν)
    (boundedPool : ∀ n E f, M.mem n ω → Ep_space_d ν n E → M.mem f X → Fn0_d E powerν f → M.mem f G)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) F₀ F H) (tests : Source_d X K T)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D H T) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) number D μ)
    (decode : ∀ i, M.mem i C ↔ M.mem i μ ∧
      ∃ z row s U, M.mem z D ∧ KPair_d M z row s ∧ M.mem row H ∧ M.mem s T ∧
        Rd_entry_d row U F ∧ M.mem s U ∧ Rd_entry_d z i number)
    (productA : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) A J G) (repNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) repIndex A μ)
    (hμO : M.mem μ O) (hνO : M.mem ν O) (hKO : M.mem K O)
    (hBO : M.mem B O) (hJO : M.mem J O) (hAO : M.mem A O) (hTO : M.mem T O)
    (hDO : M.mem D O) (hnumberO : M.mem number O) (hrepO : M.mem repIndex O) (hCO : M.mem C O) :
    ∃ index a codes, M.mem index O ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) index powerν δ ∧
      M.mem a J ∧ M.mem codes X ∧ M.mem codes O ∧
      ∀ U y, Rd_entry_d U y index → ∃ f, Rd_entry_d U f codes ∧ Ep_value_d q e a f y := by
  have hpowerX := root.transitive U hUX powerν hpowerU
  have hpowerO := owner.transitive U hUO powerν hpowerU
  have hGX := root.transitive U hUX G hGU
  have hGO := owner.transitive U hUO G hGU
  obtain_dep ⟨A₁, V₁, eval, hA₁O, _, _, hevalO, _, _, evalFn, _, nodes, evaluated⟩ :=
    js_cover_short_owner_evaluation_l AM root owner family coherent system limit model target collapse
      trans bij constants comp critical.image oμ critical.ordinal_image hδN hpowerX power hGX boundedPool
      supports restriction tests product index decode productA repNumber hμO hνO hKO hBO hJO hAO hGO hTO
      hDO hnumberO hrepO hCO hpowerO
  obtain_dep ⟨one, ⟨zero, hz, hs⟩, h1ω⟩ := root.omega.exists_ordinalOne_mem
  have h0one := hs.predecessor_mem
  have singleton i (hi : M.mem i one) : i = zero :=
    ((hs i).mp hi).elim (fun h => (hz i h).elim) ((ZFC.models_zf_l AM).1.eq_of_same_members i zero)
  obtain_dep ⟨E, _, space⟩ := root.space_l (ZFC.models_zf_l AM) h1ω
  obtain_dep ⟨p, hpX, coord⟩ := root.coordinate_l (ZFC.models_zf_l AM) h1ω space h0one
  have injective : M.IsSetInjective (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) p := by
    intro s w x hsx hwx
    obtain ⟨hsE, hzs⟩ := (coord.2 s x).mp hsx
    obtain ⟨hwE, hzw⟩ := (coord.2 w x).mp hwx
    exact ((space s).mp hsE).ext_l (ZFC.models_zf_l AM).1 ((space w).mp hwE)
      (fun i hi => ⟨x, (singleton i hi).symm ▸ hzs, (singleton i hi).symm ▸ hzw⟩)
  have onto x (hx : M.mem x ν) : ∃ s, M.mem s E ∧ Rd_entry_d s x p := by
    obtainₛ s, fn, graph := ⟪one ↦ x⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) via hx
    have hsE := (space s).mpr (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) fn)
    exact ⟨s, hsE, (coord.2 s x).mpr ⟨hsE, (graph zero x).mpr ⟨h0one, rfl⟩⟩⟩
  obtain_dep ⟨codes, hcodesX, code⟩ := js_cover_short_prefix_codes_l (ZFC.models_zf_l AM) root h1ω space hpX
    coord.1 injective critical.ordinal.transitive onto hpowerX power hGX productQ pool localSmall
  have hcodesU := rank.relation_mem_l root.transitive hUX limRank hpowerU hGU hcodesX code.function.1
  have hcodesO := owner.transitive U hUO codes hcodesU
  obtainₛ a, afn, agraph := ⟪one ↦ ν⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) via hνB
  have ha := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) afn
  have haJ := (system.indices a).mpr ⟨one, h1ω, ha, fun i j x hi hj =>
    (singleton i (ha.bound_l hi).1).trans (singleton j (ha.bound_l hj).1).symm⟩
  obtain_dep ⟨F, _, pRep⟩ := ep_repr_exists_l (ZFC.models_zf_l AM) family system limit haJ ha space hpX
    (coord.1.mono_target_l (root.transitive ν root.cardinal_mem))
  have fixed := (ep_seed_collapse_l (ZFC.models_zf_l AM) root critical.ordinal.transitive oB.transitive family coherent atoms
    normal system limit wc (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) bij.1.1)).2
  have pValue : Ep_value_d q e a p ν := ⟨F, pRep, fixed ν F
    ⟨one, a, zero, E, p, ha, (agraph zero ν).mpr ⟨h0one, rfl⟩, space, coord, pRep⟩⟩
  obtain_dep ⟨numberν, hnumberνO, injection, values⟩ :=
    js_cover_short_prefix_index_of_evaluation_l AM root owner family system limit wc bij constants comp
      critical h1ω haJ ha space pValue (owner.transitive μ hμO δ hδμ) (owner.transitive J hJO a haJ)
      hGO hpowerO hcodesO hA₁O hevalO power code evalFn nodes evaluated
  exact ⟨numberν, a, codes, hnumberνO, injection, haJ, hcodesX, hcodesO, values⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
