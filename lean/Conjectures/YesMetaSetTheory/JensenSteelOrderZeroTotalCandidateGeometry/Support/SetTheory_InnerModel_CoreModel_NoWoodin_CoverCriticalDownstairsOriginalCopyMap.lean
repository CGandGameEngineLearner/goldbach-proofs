import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsShiftedRepresentative
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.ComparisonSupport_SpecialPhalanxCopySuccessorRows
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationNormalize
import YesMetaZFC.Model.SetTheory.ReducedPower.Restriction
import YesMetaZFC.SetTheory.Card.FiniteChoice

/-! # Claim 5.23 的同临界点后继复制图 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对内部有限赋值选取同一分量的代表，并用该分量的一个代表补全赋值。 -/
private theoremₛ js_downstairs_original_representatives_l
    {ω t G C v q a : M.Domain}
    (hω : M.IsOmega ω) (ht : M.mem t ω) (vFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v ω C)
    (nonempty : ∃ f, M.mem f G)
    (values : ∀ i, M.mem i t → ∃ f, M.mem f G ∧
      ∃ B, Rd_entry_d i B v ∧ Ep_repr_d q a f B) :
    ∃ d, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) d ω G ∧
      ∀ i B f, M.mem i t → Rd_entry_d i B v → Rd_entry_d i f d → Ep_repr_d q a f B := by
  obtain_dep ⟨fill, hFill⟩ := nonempty
  obtainₛ V, union := ⟪t ∪ G⟫
  obtainₛ P, _rel, read := ⟪i, f ∈ V |
    ∃ B, Rd_entry_d(i, B, v) ∧ Ep_repr_d(q, a, f, B)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨p, pFn, sub⟩ := ZF.finite_choice_l (kp_pair_l (ZF.modelsKP Z)) Z hω ht (R := P) (Y := G) (by
    intro i hi
    obtain_dep ⟨f, hf, B, iB, rep⟩ := values i hi
    exact ⟨f, hf, (read i f).mpr ⟨(union i).mpr (.inl hi), (union f).mpr (.inr hf), B, iB, rep⟩⟩)
  obtainₛ d, dFn, spec := ⟪i ∈ ω ↦ f ∈ G |
    (i ∈ t ∧ Rd_entry_d(i, f, p)) ∨ (i ∉ t ∧ f = fill)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i _
    classical
    by_cases hi : M.mem i t
    · obtain_dep ⟨f, hf, iF⟩ := pFn.2.2 i hi
      exact ⟨f, Or.inl ⟨hi, iF⟩⟩
    · exact ⟨fill, Or.inr ⟨hi, rfl⟩⟩
  case unique =>
    intro i _ f g hf hg
    rcases hf with ⟨hi, iF⟩ | ⟨hi, eq⟩
    · exact pFn.1.2 i f g iF (hg.resolve_right (fun h => h.1 hi)).2
    · exact eq.trans (hg.resolve_left (fun h => hi h.1)).2.symm
  case bound =>
    intro i f _ hf
    rcases hf with ⟨_, iF⟩ | ⟨_, eq⟩
    · exact pFn.output_mem_of_pairMember iF
    · exact eq.symm ▸ hFill
  refine ⟨d, dFn, fun i B f hi iB iF => ?_⟩
  obtain ⟨r, ir, hr⟩ := (((spec i f).mp iF).2.resolve_right (fun h => h.1 hi)).2
  obtain_dep ⟨_, _, B₀, iB₀, rep⟩ := (read i f).mp ⟨r, ir, sub r hr⟩
  exact vFn.1.2 i B₀ B iB₀ iB ▸ rep

private theoremₛ js_downstairs_original_cut_unique_l
    {ω c d X Y π D f g h : M.Domain} (trans : M.TransitiveSet Y)
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (copy : Js_early_root_rep_d π D Y f g) (copy' : Js_early_root_rep_d π D Y f h) : g = h := by
  obtain_dep ⟨_, fn, F, entry, res⟩ := copy.read_l Z trans
  obtain_dep ⟨_, fn', F', entry', res'⟩ := copy'.read_l Z trans
  have eq := root.1.1.1.2 f F' F entry' entry
  subst F'
  exact fn.ext_l Z.1 fn' (fun s hs => by
    obtain_dep ⟨y, _, sy⟩ := fn.2.1 s hs
    exact ⟨y, sy, (res'.2 s y).mpr ((res.2 s y).mp sy)⟩)

/-- 复制赋值的每一项使用原代表的同一限制图。 -/
private theoremₛ js_downstairs_original_cut_assignment_l
    {ω κ κ' K K' X R Y S c d π n D G u : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (uFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) u ω G)
    (functions : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f) :
    ∃ v, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v ω Y ∧
      ∀ i f g, Rd_entry_d i f u → Rd_entry_d i g v → Js_early_root_rep_d π D Y f g := by
  obtainₛ v, vFn, read := ⟪i ∈ ω ↦ g ∈ Y |
    ∃ f, Rd_entry_d(i, f, u) ∧ Js_early_root_rep_d(π, D, Y, f, g)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨f, hf, iF⟩ := uFn.2.2 i hi
    obtain ⟨fX, fn⟩ := (functions f).mp hf
    obtain_dep ⟨g, cut⟩ :=
      js_cover_early_root_representative_l Z source target mx my root crit hn space fX fn
    exact ⟨g, f, iF, cut⟩
  case unique =>
    intro i _ g g₁ left right
    obtain_dep ⟨f, iF, cut⟩ := left
    obtain_dep ⟨f₁, iF₁, cut₁⟩ := right
    have eq := uFn.1.2 i f₁ f iF₁ iF
    exact js_downstairs_original_cut_unique_l Z target.transitive root cut (eq ▸ cut₁)
  case bound =>
    intro i g _ witness
    obtain_dep ⟨f, _, cut⟩ := witness
    exact (cut.read_l Z target.transitive).1
  refine ⟨v, vFn, fun i f g iF iG => ?_⟩
  obtain_dep ⟨f₁, iF₁, cut⟩ := ((read i g).mp iG).2
  exact uFn.1.2 i f₁ f iF₁ iF ▸ cut

/-- 在原有限幂的一点，两份求值赋值在程序坐标界内沿原根图对应。 -/
private theoremₛ js_downstairs_original_point_l
    {ω κ κ' K K' X R Y S c d π n D E E' m F r t u v : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (e : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X) (e' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E' ω Y)
    (ha : M.mem u E) (ha' : M.mem v E')
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω m F) (hr : M.mem r m) (ht : M.mem t ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F t)
    (repr : Pe_repr_d (kp_pair_l (ZF.modelsKP Z)) t D X R u)
    (copy : ∀ i f g, Rd_entry_d i f u → Rd_entry_d i g v → Js_early_root_rep_d π D Y f g) :
    ∀ s, M.mem s D →
      (Pe_sat_d (kp_pair_l (ZF.modelsKP Z)) t D X R E F m r u s ↔ Pe_sat_d (kp_pair_l (ZF.modelsKP Z)) t D Y S E' F m r v s) := by
  intro s hs
  have hX := source.transitive D (source.space_mem_l Z hn space) s hs
  have ext := rf_ext_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 source.transitive mx
  have ext' := rf_ext_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 target.transitive my
  have inside := source.omega.transitive (ZF.modelsKP Z) t ht
  obtain_dep ⟨a, ka, eval⟩ := pe_value_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ext e ha inside hX
    ((mx.2 s D).mpr ⟨hX, source.space_mem_l Z hn space, hs⟩) repr
  obtain_dep ⟨a', fa', image⟩ := smap_assign_exists_l (kp_pair_l (ZF.modelsKP Z)) Z root.1.1 ((e a).mp ka)
  have eval' : Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) t D Y S v a' s := by
    intro i hi
    obtain_dep ⟨f, x, iF, fFun, value, ix⟩ := eval i hi
    obtain_dep ⟨y, _, xy⟩ := root.1.1.2.2 x (((e a).mp ka).output_mem_of_pairMember ix)
    obtain_dep ⟨g, _, iG⟩ := ((e' v).mp ha').2.2 i (inside i hi)
    have cut := copy i f g iF iG
    have gFn := cut.read_l Z target.transitive
    have sx := (rf_val_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 source.transitive mx (fFun.mem_l (kp_pair_l (ZF.modelsKP Z)))).mp value
    have sy := (cut.value_l Z source target mx my root crit hn space s x y hs xy).mp sx
    have native := (rf_fun_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 target.transitive my (target.space_mem_l Z hn space)).mpr
      (target.function_l Z gFn.1 gFn.2.1)
    exact ⟨g, y, iG, native, (rf_val_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 target.transitive my gFn.1).mpr sy,
      image i (inside i hi) x y ix xy⟩
  have ka' := (e' a').mpr fa'
  exact (pe_sat_value_l (kp_pair_l (ZF.modelsKP Z)) Z ext program bound hr e ha ka eval).trans
    ((root.ssat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 mx.1 my.1 program hr e e' ka ka' image).trans
      (pe_sat_value_l (kp_pair_l (ZF.modelsKP Z)) Z ext' program bound hr e' ha' ka' eval').symm)

/-- 读回实际规范商的内部程序行，真值由原测度对同一个源内集合的判定给出。 -/
private theoremₛ js_downstairs_original_quotient_l
    {ω κ K L X R c F J O B A p H V q C W e n D a U m P r z t E u v B₀ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O B A p H V) (limit : Di_limit_d A p H V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C W) (haJ : M.mem a J) (ha : Fn0_d n L a)
    (hn : M.mem n ω) (space : Ep_space_d κ n D) (row : Rd_entry_d a U F)
    (code : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω z m P r) (ht : M.mem t ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) P t)
    (env : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X) (hu : M.mem u E) (vFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v ω C)
    (repr : Pe_repr_d (kp_pair_l (ZF.modelsKP Z)) ω D X R u)
    (values : ∀ i f B, M.mem i t → Rd_entry_d i f u → Rd_entry_d i B v → Ep_repr_d q a f B)
    (own : M.mem B₀ X)
    (truth : ∀ s, M.mem s B₀ ↔ M.mem s D ∧ Pe_sat_d (kp_pair_l (ZF.modelsKP Z)) t D X R E P m r u s) :
    Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω e z v ↔ M.mem B₀ U := by
  obtain_dep ⟨_, codes⟩ := system.codes
  obtain_dep ⟨o, _, ao⟩ := codes.2.1 a haJ
  obtain_dep ⟨n₀, D₀, U₀, G, proj, H₀, V₀, _, ha₀, space₀, row₀, hG, md⟩ :=
    system.components a o ao
  have sameN := ha₀.domain_eq_l Z.1 ha
  subst n₀
  have sameD := Z.1.eq_of_same_members D₀ D (fun s => (space₀ s).trans (space s).symm)
  subst D₀
  have sameU := family.function a U₀ U row₀ row
  subst U₀
  have dX := source.space_mem_l Z hn space
  have ultra := family.at_l Z.1 row ha space
  obtain_dep ⟨Allowed, Trace, allowed, measure, read, restricted⟩ :=
    rs_restrict_model_l Z source.omega source.transitive mx source.theory dX ultra hG md
  obtain_dep ⟨k, kMap, stage⟩ := ep_stage_embedding_l Z source.omega system.toEg_graph_d
    system.diagram limit (system.toEp_graph_d.elementary_l Z source family coherent) model ao md.code
  obtain_dep ⟨component, compFn, eval⟩ := rs_eval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
    (fun f hf => (hG f).mpr ⟨hf.mem_l (kp_pair_l (ZF.modelsKP Z)),
      ((rf_fun_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 source.transitive mx dX).mp hf).function_l source.transitive⟩)
    md.map.projection env hu repr
  obtain_dep ⟨out, outFn, mapped⟩ := smap_assign_exists_l (kp_pair_l (ZF.modelsKP Z)) Z kMap.1.1 compFn
  have inside := source.omega.transitive (ZF.modelsKP Z) t ht
  have forward i B (hi : M.mem i t) (iB : Rd_entry_d i B v) : Rd_entry_d i B out := by
    obtain_dep ⟨f, C₀, iF, _, fC, iC⟩ := eval i (inside i hi)
    obtain_dep ⟨w, C₁, tag, member, projB⟩ := values i f B hi iF iB
    have memC := (ep_at_read_l codes ao md.code.1).mp
      (system.toEp_graph_d.at_l (limit.projection.bound_l projB).1 tag)
    have fC' := md.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ultra.base memC member
    have first := (stage C₁ B).mpr ⟨memC, w, tag, projB⟩
    have eq := md.map.projection.1.2 f C₁ C₀ fC' fC
    exact mapped i (inside i hi) C₀ B iC (eq ▸ first)
  have agree : Senv_agree_d (kp_pair_l (ZF.modelsKP Z)) t v out := by
    intro i B hi
    refine ⟨forward i B hi, fun iB => ?_⟩
    obtain_dep ⟨B₁, _, iB₁⟩ := vFn.2.2 i (inside i hi)
    exact outFn.1.2 i B₁ B (forward i B₁ hi iB₁) iB ▸ iB₁
  obtainₛ K, hK := ⟪ω ⟶ H₀⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ K', hK' := ⟪ω ⟶ C⟫ using (kp_pair_l (ZF.modelsKP Z))
  have hc := (hK component).mpr compFn
  have hOut := (hK' out).mpr outFn
  have sat := (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 model code hK').trans
    ((ssat_agree_l (kp_pair_l (ZF.modelsKP Z)) Z code.2.1 bound hK' code.2.2 ((hK' v).mpr vFn) hOut agree).trans
      (kMap.ssat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 md.code model code.2.1 code.2.2 hK hK' hc hOut mapped).symm)
  have los := rs_los_l Z source.omega source.transitive mx source.theory
    (source.uniform_l Z hn space) dX allowed measure hG restricted env hK code.2.1 ht bound
    code.2.2 u component hu hc (fun i hi => eval i (inside i hi))
  have ad := (allowed B₀).mpr ⟨own, fun s hs => ((truth s).mp hs).1⟩
  exact sat.trans (los.symm.trans ((pe_holds_member_l (kp_pair_l (ZF.modelsKP Z)) measure ad truth).symm.trans
    ((read B₀).trans ⟨And.right, fun h => ⟨ad, h⟩⟩)))

/-- 第 118 轮的同一代表复制图满足全部内部程序码的初等性。 -/
theoremₛ js_cover_downstairs_original_copy_map_l
    {ω κ κ' KX KY KN KN' X R Y S N T N' T' c d b b' π σ
      L L' F F' p₀ p₁ e e' j j' : M.Domain}
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KX X R) (parent' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (length : Rd_entry_d L L' σ) (extender : Rd_entry_d F F' σ)
    (payload : It_payload_d p₀ κ L F) (payload' : It_payload_d p₁ κ L' F')
    (active : It_active_d Z ω b c e j p₀) (active' : It_active_d Z ω b' d e' j' p₁) :
    ∃ q q' C W C' W' k, Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C W ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' C' W' ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X C j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e' Y C' j' ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e e' C C' k ∧
      (∀ E E', Rd_entry_d E E' k ↔ M.mem E C ∧
        ∃ a f, Ep_repr_d q a f E ∧ Js_early_root_value_d ω κ L X Y π σ q' a f E') ∧
      (∀ x x' E E', Rd_entry_d x x' π → Rd_entry_d x E j → Rd_entry_d x' E' j' →
        Rd_entry_d E E' k) ∧ (Wf_rel_d C' W' → Wf_rel_d C W) := by
  obtain_dep ⟨J, O, B, A, p, V, H, q, C, W, J', O', B', A', p', V', H', q', C', W', k,
    system, limit, system', limit', model, model', arrow, arrow', injection, _, read, lifted, square, wf⟩ :=
    js_cover_downstairs_shifted_active_successor_l Z parent parent' owner owner' mx my mn mn'
      root critical map κfixed low length extender payload payload' active active'
  obtain_dep ⟨loc, agree, _, _, _, _, _, _, _, _, _, _, _, source, _⟩ :=
    active.system_l Z owner parent mn mx payload
  obtain_dep ⟨loc', agree', _, _, _, _, _, _, _, _, _, _, _, target, _⟩ :=
    active'.system_l Z owner' parent' mn' my payload'
  have native := loc.measures_l Z owner.omega (owner.read_source_l Z) owner.code owner.theory
    (js_phalanx_owner_finite_powers_l Z owner loc)
  have native' := loc'.measures_l Z owner'.omega (owner'.read_source_l Z) owner'.code owner'.theory
    (js_phalanx_owner_finite_powers_l Z owner' loc')
  have family := native.transfer_l agree
  have family' := native'.transfer_l agree'
  have coherent := (loc.coherent_l Z (owner.read_source_l Z) owner.code).transfer_l Z agree
  have coherent' := (loc'.coherent_l Z (owner'.read_source_l Z) owner'.code).transfer_l Z agree'
  have hκ := map.1.1.input_mem_of_pairMember κfixed
  have hκ' := map.1.1.output_mem_of_pairMember κfixed
  have ord := (loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code).1
  have ord' := (loc'.ordinals_l (ZF.modelsKP Z) owner'.transitive owner'.code).1
  obtain_dep ⟨_, sourceOwner⟩ := owner.rebase_l hκ source.below
    (sc_ordinal_small_l Z owner.omega owner.transitive mn owner.theory hκ ord)
  obtain_dep ⟨_, targetOwner⟩ := owner'.rebase_l hκ' target.below
    (sc_ordinal_small_l Z owner'.omega owner'.transitive mn' owner'.theory hκ' ord')
  obtain_dep ⟨Codes, codeSet⟩ := scode_exists_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ E', hE' := ⟪ω ⟶ Y⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨q, q', C, W, C', W', k, model, model', arrow, arrow',
    ⟨injection, Codes, codeSet, ?_⟩, read, square, wf⟩
  intro z v v' hz vFn vFn' assign
  obtain_dep ⟨m, P, r, code⟩ := (codeSet z).mp hz
  obtain_dep ⟨t, ht, bound⟩ := sbound_exists_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega code.2.1
  obtain_dep ⟨a, d₀, D₀, R₀, f₀, stage, f₀Fn, cover⟩ :=
    di_finite_cover_l Z source.omega system.diagram limit ht (fn0_of_function_l (ZF.modelsKP Z) vFn)
  obtain_dep ⟨x₀, hx₀⟩ := stage.1.2.1
  have haJ := (system.projection.bound_l ((stage.2.1 x₀).mp hx₀).2).2
  obtain_dep ⟨_, codes⟩ := system.codes
  obtain_dep ⟨o, _, ao⟩ := codes.2.1 a haJ
  obtain_dep ⟨n, D, U, G, proj, C₀, W₀, hn, ha, space, row, hG, md⟩ :=
    system.components a o ao
  have dX := source.space_mem_l Z hn space
  have dY := target.space_mem_l Z hn space
  have ultra := family.at_l Z.1 row ha space
  obtain_dep ⟨c₀, hc₀⟩ := md.code.2.1
  obtain_dep ⟨g₀, gProj⟩ := (md.map.range c₀).mp hc₀
  have nonempty : ∃ g, M.mem g G := ⟨g₀, md.map.projection.input_mem_of_pairMember gProj⟩
  have values i (hi : M.mem i t) :
      ∃ f, M.mem f G ∧ ∃ B, Rd_entry_d i B v ∧ Ep_repr_d q a f B := by
    have iω := source.omega.transitive (ZF.modelsKP Z) t ht i hi
    obtain_dep ⟨B, _, iB⟩ := vFn.2.2 i iω
    obtain_dep ⟨x, hx, ix⟩ := f₀Fn.2.1 i iω
    obtain_dep ⟨C₁, tag, has⟩ := system.toEg_graph_d.label_l ((stage.2.1 x).mp hx).2
    have hC := (ep_at_read_l codes ao md.code.1).mp has
    obtain_dep ⟨f, fProj⟩ := (md.map.range C₁).mp hC
    exact ⟨f, md.map.projection.input_mem_of_pairMember fProj, B, iB,
      x, C₁, tag, md.map.representative_l (kp_pair_l (ZF.modelsKP Z)) ultra.base fProj, cover i x B hi ix iB⟩
  obtain_dep ⟨u, uFn, uValues⟩ :=
    js_downstairs_original_representatives_l Z source.omega ht vFn nonempty values
  obtain_dep ⟨u', uFn', copy⟩ := js_downstairs_original_cut_assignment_l Z source target mx my root critical
    hn space uFn hG
  have uFnX := uFn.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (fun f hf => ((hG f).mp hf).1)
  have uE := (hE u).mpr uFnX
  have uE' := (hE' u').mpr uFn'
  have repr : Pe_repr_d (kp_pair_l (ZF.modelsKP Z)) ω D X R u := fun i f _ iF => by
    obtain ⟨hf, fn⟩ := (hG f).mp (uFn.output_mem_of_pairMember iF)
    exact (rf_fun_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 source.transitive mx dX).mpr (source.function_l Z hf fn)
  have repr' : Pe_repr_d (kp_pair_l (ZF.modelsKP Z)) ω D Y S u' := fun i g hi iG => by
    obtain_dep ⟨f, _, iF⟩ := uFn.2.2 i hi
    obtain_dep ⟨hg, fn, _⟩ := (copy i f g iF iG).read_l Z target.transitive
    exact (rf_fun_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 target.transitive my dY).mpr (target.function_l Z hg fn)
  have aU := rd_entry_transitive_l owner.transitive (map.1.1.input_mem_of_pairMember extender) row
  obtain_dep ⟨a', _, aa'⟩ := map.1.1.2.2 a aU.1
  obtain_dep ⟨U', _, UU'⟩ := map.1.1.2.2 U aU.2
  have row' := (map.entry_l Z owner.omega owner.transitive owner'.transitive mn mn' aa' UU' extender).mp row
  have nat := map.natural_l Z owner.omega owner.transitive owner'.transitive mn mn' owner.omega_mem n hn
  have ha' := (map.function_l Z owner.omega owner.transitive owner'.transitive mn mn' nat length aa').mp ha
  have ha'J := (system'.indices a').mpr (ec_support_image_l Z owner.omega owner.transitive
    owner'.transitive mn mn' map owner.omega_mem length aa' ((system.indices a).mp haJ))
  have uValues' i g B' (hi : M.mem i t) (iG : Rd_entry_d i g u') (iB' : Rd_entry_d i B' v') :
      Ep_repr_d q' a' g B' := by
    have iω := source.omega.transitive (ZF.modelsKP Z) t ht i hi
    obtain_dep ⟨f, fG, iF⟩ := uFn.2.2 i iω
    obtain_dep ⟨B, _, iB⟩ := vFn.2.2 i iω
    obtain_dep ⟨a₀, g₁, B₁, aa₀, cut₁, rep₁, edge₁⟩ :=
      lifted n D a f B hn ha space ((hG f).mp fG).2 (uValues i B f hi iB iF)
    have ea := map.1.1.1.2 a a₀ a' aa₀ aa'
    subst a₀
    have eB := vFn'.1.2 i B₁ B' (assign i iω B B₁ iB edge₁) iB'
    subst B₁
    have eg := js_downstairs_original_cut_unique_l Z target.transitive root cut₁ (copy i f g iF iG)
    exact eg ▸ rep₁
  obtain_dep ⟨B₀, own, truth⟩ := sc_pe_trace_l Z source.omega source.transitive mx source.theory dX
    hE code.2.1 code.2.2 ht bound uE (fun i f hi => repr i f (source.omega.transitive (ZF.modelsKP Z) t ht i hi))
  have sub : M.MemberSubset B₀ D := fun s hs => ((truth s).mp hs).1
  have ownerB := (agree n D B₀ hn space sub).mpr own
  obtain_dep ⟨fixed, measure⟩ := js_cover_early_root_measure_l Z sourceOwner targetOwner mn mn' map
    κfixed low hn space extender aa' native' row row' ownerB sub
  have own' := (agree' n D B₀ hn space sub).mp (map.1.1.output_mem_of_pairMember fixed)
  have point := js_downstairs_original_point_l Z source target mx my root critical
    hn space hE hE' uE uE' code.2.1 code.2.2 ht bound
    (fun i f hi => repr i f (source.omega.transitive (ZF.modelsKP Z) t ht i hi)) copy
  have truth' s := (truth s).trans (and_congr_right fun hs => point s hs)
  have left := js_downstairs_original_quotient_l Z source mx family coherent system limit model
    haJ ha hn space row code ht bound hE uE vFn repr
    (fun i f B hi iF iB => uValues i B f hi iB iF) own truth
  have right := js_downstairs_original_quotient_l Z target my family' coherent' system' limit' model'
    ha'J ha' hn space row' code ht bound hE' uE' vFn' repr' uValues' own' truth'
  exact left.trans (measure.trans right.symm)

/-- 用实际树表的两个活动箭头追加同一个复制图，读取新结点到上方极限的复合腿。 -/
theoremₛ js_cover_downstairs_original_copy_limit_leg_l
    {ω κ κ' KX KY KN KN' X R Y S N T N' T' c d b b' π σ
      L L' F F' p₀ p₁ e e' j j'
      a s β i τ Q G E Applied Degree Nu Lam Drops
      τ' Q' G' E' Applied' Degree' Nu' Lam' Drops' Fcopy v
      τ₁ Q₁ G₁ Q₂ G₂ Drops₁ Id Id' C W C' W' B B' endCode End EndRel P : M.Domain}
    (lowerTree : Js_phalanx_tables_d Z a s τ Q G E Applied Degree Nu Lam Drops)
    (upperTree : Js_phalanx_tables_d Z a s τ' Q' G' E' Applied' Degree' Nu' Lam' Drops')
    (oldCopy : Js_cover_copy_rows_d Z ω s Q G Q' G' Fcopy) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) s Fcopy)
    (lowerRoot : Rd_entry_d β c Q) (upperRoot : Rd_entry_d β d Q')
    (lowerOwner : Rd_entry_d i b Q) (upperOwner : Rd_entry_d i b' Q')
    (rootCopy : Rd_entry_d β π Fcopy) (ownerCopy : Rd_entry_d i σ Fcopy)
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KX X R) (parent' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (length : Rd_entry_d L L' σ) (extender : Rd_entry_d F F' σ)
    (payload : It_payload_d p₀ κ L F) (payload' : It_payload_d p₁ κ L' F')
    (active : It_active_d Z ω b c e j p₀) (active' : It_active_d Z ω b' d e' j' p₁)
    (next : M.SuccessorOf v s)
    (leftTarget : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C W) (rightTarget : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' C' W')
    (readQ₁ : ∀ h x, Rd_entry_d h x Q₁ ↔ Rd_entry_d h x Q ∨ h = s ∧ x = e)
    (readQ₂ : ∀ h x, Rd_entry_d h x Q₂ ↔ Rd_entry_d h x Q' ∨ h = s ∧ x = e')
    (readG₁ : ∀ h l f, It_map_d G₁ h l f ↔ It_map_d G h l f ∨
      l = s ∧ ((h = s ∧ f = Id) ∨ (h = β ∧ f = j)))
    (readG₂ : ∀ h l f, It_map_d G₂ h l f ↔ It_map_d G' h l f ∨
      l = s ∧ ((h = s ∧ f = Id') ∨ (h = β ∧ f = j')))
    (readId : ∀ x y, Rd_entry_d x y Id ↔ M.mem x C ∧ x = y)
    (readId' : ∀ x y, Rd_entry_d x y Id' ↔ M.mem x C' ∧ x = y)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a τ₁ Q₁ G₁ Drops₁)
    (inBranch : M.MemberSubset B v) (inUpper : M.MemberSubset B B') (tip : M.mem s B)
    (lowerRows : ∀ h, M.mem h B → ∃ b X R, Rd_entry_d h b Q₁ ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X R)
    (upperRows : ∀ h, M.mem h B' → ∃ b X R, Rd_entry_d h b Q₂ ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X R)
    (upper : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q₂ G₂ endCode End EndRel P) :
    ∃ k Fnew P₀ u h, Js_cover_copy_rows_d Z ω v Q₁ G₁ Q₂ G₂ Fnew ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e e' C C' k ∧ Rd_entry_d s k Fnew ∧
      It_map_d G₁ β s j ∧ It_map_d G₂ β s j' ∧
      It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q₁ G₁ endCode End EndRel P₀ ∧
      Rd_entry_d s u P ∧ Rd_entry_d s h P₀ ∧ It_comp_d k u h := by
  have root := oldCopy.typed β π c X R d Y S rootCopy lowerRoot upperRoot mx.1 my.1
  have map := oldCopy.typed i σ b N T b' N' T' ownerCopy lowerOwner upperOwner mn.1 mn'.1
  obtain_dep ⟨_, _, C₀, W₀, C₁, W₁, k, model, model', _, arrow', factor, _, square, _⟩ :=
    js_cover_downstairs_original_copy_map_l Z parent parent' owner owner' mx my mn mn' root critical
      map κfixed low length extender payload payload' active active'
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) model leftTarget
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) model' rightTarget
  obtain_dep ⟨Fnew, _, copy, readCopy⟩ := js_cover_copy_append_root_successor_rows_l Z
    (R := R) (S := S) lowerTree upperTree next oldCopy domain rootCopy root
    leftTarget rightTarget arrow' factor readQ₁ readQ₂ readG₁ readG₂ readId readId' square
  have sk := (readCopy s k).mpr (Or.inr ⟨rfl, rfl⟩)
  have edge := (readG₁ β s j).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
  have edge' := (readG₂ β s j').mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
  obtain_dep ⟨P₀, composed, readLeg⟩ :=
    copy.limit_legs_l Z inBranch inUpper lowerRows upperRows lowerMaps.typed upper
  obtain_dep ⟨h, sh⟩ := (composed.domain s).mp tip
  obtain_dep ⟨_, k₀, u, sk₀, su, comp⟩ := (readLeg s h).mp sh
  exact ⟨k, Fnew, P₀, u, h, copy, factor, sk, edge, edge', composed, su, sh,
    copy.function.2 s k₀ k sk₀ sk ▸ comp⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

