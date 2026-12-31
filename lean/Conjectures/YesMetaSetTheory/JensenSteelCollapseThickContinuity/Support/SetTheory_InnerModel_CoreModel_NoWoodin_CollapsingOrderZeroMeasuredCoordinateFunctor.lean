import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredRepresentationLinearity
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredTargetTuple
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroActualQuotientCollapse
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredCoordinateNormalization
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationApplication
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism
import YesMetaZFC.Model.SetTheory.Internal.Quotient


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A restricted coordinate representative has the same actual quotient class
and collapsed value as the corresponding entries of the target finite tuple. -/
theoremₛ js_order_zero_measured_coordinate_quotient_readback_l
    {μ X U Y μ' n a γ zero : M.Domain}
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U cert.p cert.F cert.C n a γ zero)
    {i g : M.Domain} (hi : M.mem i n) (hig : Rd_entry_d i g data.restricted) :
    ∃ β y full, Rd_entry_d i β a ∧ Rd_entry_d i y γ ∧
      Rd_entry_d full β cert.p ∧ Rd_entry_d β y cert.F ∧
      ∀ ξ x, Rd_entry_d ξ x g ↔ M.mem ξ data.common ∧ Rd_entry_d ξ x full := by
  obtain_dep ⟨β, A, f₀, r, y, hib, hiA, hif₀, hir, hy, hiy, hby,
    hdata, hgFn, hgRead, hagree⟩ := data.coordinate i hi g hig
  rcases hdata with ⟨hAU, hzeroμ, hrX, hrFn, hf₀X, hf₀Fn, hf₀b, hread, heq, hrb⟩
  exact ⟨β, y, r, hib, hiy, hrb, hby, hgRead⟩

/-- Every entry of the given target finite tuple is realized by an actual
restricted coordinate, with the same quotient projection and collapse. -/
theoremₛ js_order_zero_measured_coordinate_target_realized_l
    {μ X U Y μ' n a γ zero : M.Domain}
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U cert.p cert.F cert.C n a γ zero)
    (ha : Fn0_d n cert.C a) (hγ : Fn0_d n μ' γ)
    {i b y : M.Domain} (hi : M.mem i n)
    (hib : Rd_entry_d i b a) (hiy : Rd_entry_d i y γ) :
    ∃ g full, Rd_entry_d i g data.restricted ∧
      Rd_entry_d full b cert.p ∧ Rd_entry_d b y cert.F ∧
      ∀ ξ x, Rd_entry_d ξ x g ↔ M.mem ξ data.common ∧ Rd_entry_d ξ x full := by
  obtain_dep ⟨g, _hgRange, hg⟩ := data.restricted_fn.2.1 i hi
  obtain_dep ⟨β, y', full, hβ, hy', hgβ, hβy', restrict⟩ :=
    js_order_zero_measured_coordinate_quotient_readback_l Z cert data hi hg
  have hbβ : b = β := (fn0_function_l (ZF.modelsKP Z) ha).1.2 i b β hib hβ
  have hyy' : y = y' := (fn0_function_l (ZF.modelsKP Z) hγ).1.2 i y y' hiy hy'
  subst b
  subst y
  exact ⟨g, full, hg, hgβ, hβy', restrict⟩

/-- The actual bounded collapse is an elementary map for the internal
membership language.  No conjugation equation for a comparison graph is
assumed: elementarity is derived from the bounded isomorphism itself. -/
theoremₛ js_order_zero_measured_collapse_smap_l
    {ω C T Y F c d S : M.Domain}
    (hω : M.IsOmega ω)
    (source : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C T)
    (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (readS : ∀ x y, Rd_entry_d x y S ↔ M.mem x Y ∧ M.mem y Y ∧ M.mem x y)
    (iso : Wc_iso_d C T Y F) :
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d C Y F := by
  apply smap_of_iso_l (kp_pair_l (ZF.modelsKP Z)) Z hω source target (iso.bijection_l (ZF.modelsKP Z))
  intro x y x' y' hx hy
  have hxY : M.mem x' Y := (iso.function.bound_l hx).2
  have hyY : M.mem y' Y := (iso.function.bound_l hy).2
  refine (iso.member x (iso.function.bound_l hx).1 y (iso.function.bound_l hy).1
    x' hxY y' hyY hx hy).trans ?_
  constructor
  · intro hxy
    exact (readS x' y').mpr ⟨hxY, hyY, hxy⟩
  · intro hxy
    exact ((readS x' y').mp hxy).2.2

/-- Compose the finite-support coordinate tuple with an actual total source
function, then read the value in the collapsed target.  The restricted
ultrapower and its bounded collapse are explicit inputs; their production from
the original selected ultrapower is a separate obligation. -/
theoremₛ js_order_zero_measured_coordinate_functor_l
    {ω μ K X R U Y j μ' n a γ E h zero : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U cert.p cert.F cert.C n a γ zero)
    (hn : M.mem n ω)
    (target : Ep_space_d μ n E)
    (hhX : M.mem h X) (hh : Fn0_d E X h)
    {P U₀ G p C₀ T₀ c₀ F A B r k : M.Domain}
    (hrX : M.mem r X) (hr : Fn0_d data.common E r)
    (hkX : M.mem k X) (hk : Fn0_d data.common X k)
    (hcomp : Cp0_d data.common E X r h k)
    (uniform : Sc_uniform_d (kp_pair_l (ZF.modelsKP Z)) ω X R E)
    (hP : Rt_source_d (kp_pair_l (ZF.modelsKP Z)) X R data.common r P)
    (hU₀ : Rel_ultra_d data.common P U₀)
    (family : Rc_family_d (kp_pair_l (ZF.modelsKP Z)) X R data.common E r G)
    (model : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) data.common X U₀ R c₀ G p C₀ T₀)
    (collapse : Wc_iso_d C₀ T₀ Y F)
    (hrA : Rd_entry_d r A p)
    (hAγ : Rd_entry_d A γ F)
    (hkB : Rd_entry_d k B p)
    (hconst : ∃ f Kc, M.mem f X ∧ Fn0_d data.common X f ∧
      Rs_const_d data.common h f ∧ Rd_entry_d f Kc p ∧
      ∀ H, Rd_entry_d h H j → Rd_entry_d Kc H F) :
    ∃ z H, Rd_entry_d h H j ∧ M.mem z Y ∧ Rd_entry_d γ z H := by
  obtain_dep ⟨c, sourceMem⟩ := owner.code
  have hEX : M.mem E X := owner.space_mem_l Z hn target
  obtain_dep ⟨fμ, hfμ⟩ :=
    js_order_zero_const_exists_l Z owner owner.cardinal_mem hhX
  have hfμG : M.mem fμ.graph cert.G :=
    (cert.stage.functions fμ.graph).mpr ⟨fμ.member, fμ.function⟩
  obtain_dep ⟨b, hb, hfμb⟩ := cert.stage.model.map.projection.2.2 fμ.graph hfμG
  obtain_dep ⟨H, hHY, hbH⟩ := cert.collapse_function.2.1 b hb
  have hHj : Rd_entry_d h H j :=
    (realizer h H).mpr ⟨hhX, b, ⟨fμ.graph, hfμb, hfμ⟩, hbH⟩
  obtain_dep ⟨f, Kc, hfX, hfFn, hfconst, hfK, hcollapse⟩ := hconst
  have hKH : Rd_entry_d Kc H F := hcollapse H hHj
  have hBC₀ : M.mem B C₀ := model.map.projection.output_mem_of_pairMember hkB
  obtain_dep ⟨z, hzY, hBz⟩ := (fn0_function_l (ZF.modelsKP Z) collapse.function).2.2 B hBC₀
  obtain_dep ⟨d, S, targetModel, readS⟩ :=
    smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨μ, (cert.collapse_function.bound_l cert.identity_value).2⟩
  have collapseMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ d C₀ Y F :=
    js_order_zero_measured_collapse_smap_l Z owner.omega model.code targetModel readS collapse
  have domain s x (hsx : Rd_entry_d s x r) : Rd_entry_d x E R := by
    have hxE : M.mem x E := (hr.bound_l hsx).2
    exact (sourceMem.2 x E).mpr ⟨owner.transitive E hEX x hxE, hEX, hxE⟩
  obtain_dep ⟨B₀, hB₀X, boundB₀⟩ := js_source_value_envelope_l Z owner hhX
  have hhB₀ : Fn0_d E B₀ h := hh.retarget_l boundB₀
  have ff : Rf_fun_d (kp_pair_l (ZF.modelsKP Z)) X R E h :=
    (rf_fun_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 owner.transitive sourceMem hEX).mpr ⟨hhX, B₀, hB₀X, hhB₀⟩
  have graph : Rc_graph_d (kp_pair_l (ZF.modelsKP Z)) X R r h k := by
    intro s x y hsx
    constructor
    · intro hky
      obtain_dep ⟨u, hsu, huy⟩ := (hcomp.entry_l hr hh).mp hky
      have hux : u = x := (fn0_function_l (ZF.modelsKP Z) hr).1.2 s u x hsu hsx
      subst u
      exact (rf_val_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 owner.transitive sourceMem hhX).mpr huy
    · intro hval
      have hxy := (rf_val_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 owner.transitive sourceMem hhX).mp hval
      exact (hcomp.entry_l hr hh).mpr ⟨x, hsx, hxy⟩
  have hrTarget : Fn0_d data.common X r := hr.mono_target_l (owner.transitive E hEX)
  have applied := rc_application_l Z owner.omega sourceMem.1
    (rf_ext_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 owner.transitive sourceMem) owner.theory
    ⟨E, hEX⟩ uniform hrTarget domain hP hU₀ family model targetModel collapseMap
    ff graph hfconst hrA hkB hfK hAγ hBz hKH
  have targetMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S := ⟨targetModel, readS⟩
  have hγz : Rd_entry_d γ z H :=
    (rf_val_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 cert.transitive targetMem hHY).mp applied
  exact ⟨z, H, hHj, hzY, hγz⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
