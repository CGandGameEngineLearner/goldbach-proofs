import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CollapsingOrderZeroBoundedRepresentativePool
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CollapsingOrderZeroOmegaPrefixLargestCardinal
import YesMetaZFC.Model.SetTheory.Source.Presentation


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_order_zero_retained_patch_d / js_order_zero_retained_patch_m
    (f U₀ z i x) in M :=
  ⟪(i ∈ U₀ ∧ rd_entry0_sat_l(i, x, f)) ∨ (i ∉ U₀ ∧ esp_eq(x, z))⟫

/-- Below a constant image, change a representative off its measure-one
set. The new graph belongs to the old source and has the same quotient class. -/
private theoremₛ js_order_zero_retained_patch_l
    {ω μ K X R U Y a f q : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (hU : M.mem U X) (aX : M.mem a X)
    (fq : Rd_entry_d f q cert.p)
    (large : ∃ V, M.mem V U ∧ ∀ i, M.mem i V → ∃ x, M.mem x a ∧ Rd_entry_d i x f) :
    ∃ g, M.mem g X ∧ Fn0_d μ a g ∧ Rd_entry_d g q cert.p := by
  obtain_dep ⟨m, model⟩ := owner.code
  obtain_dep ⟨V, hV, points⟩ := large
  obtain_dep ⟨i, iV⟩ := cert.ultra.proper V hV
  obtain_dep ⟨z, za, _⟩ := points i iV
  have VX := owner.transitive U hU V hV
  have zX := owner.transitive a aX z za
  have fX := ((cert.stage.functions f).mp
    (cert.stage.model.map.projection.input_mem_of_pairMember fq)).1
  let φ : BinarySchema 3 := {
    code := closedₛ (js_order_zero_retained_patch_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest) }
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases V (fun _ => z)), fun _ => z⟩
  have sat x y : φ.denote ρ x y ↔ Js_order_zero_retained_patch_d f V z x y :=
    readₛ js_order_zero_retained_patch_sat_l Z.1 ..
  obtain_dep ⟨g, gX, gg, read⟩ := sc_uniform_source_l Z owner.omega owner.transitive model
    owner.theory φ (by
      simp only [schema_read, φ, js_order_zero_retained_patch_m]
      exact .disj (.conj (.mem ..) (rd_entry0_delta_l ..)) (.conj (.neg (.mem ..)) (.atom ..)))
    ρ (Fin.cases fX (Fin.cases VX (fun _ => zX))) owner.cardinal_mem aX (by
      intro ξ _
      by_cases ξV : M.mem ξ V
      · obtain_dep ⟨x, xa, ξx⟩ := points ξ ξV
        exact ⟨x, xa, (sat ξ x).mpr (Or.inl ⟨ξV, ξx⟩)⟩
      · exact ⟨z, za, (sat ξ z).mpr (Or.inr ⟨ξV, rfl⟩)⟩)
  have gG := (cert.stage.functions g).mpr ⟨gX, gg.mono_target_l (owner.transitive a aX)⟩
  obtain_dep ⟨r, _, gr⟩ := cert.stage.model.map.projection.2.2 g gG
  have eqRep : Rp_eq_d X U g f := by
    refine ⟨V, hV, fun ξ ξV => ?_⟩
    obtain_dep ⟨x, xa, ξx⟩ := gg.2.1 ξ (cert.ultra.base.bounds V hV ξ ξV)
    rcases (sat ξ x).mp (read ξ x ξx) with agree | outside
    · exact ⟨x, owner.transitive a aX x xa, ξx, agree.2⟩
    · exact (outside.1 ξV).elim
  have rq := (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 cert.ultra.base cert.stage.model.map gr fq).mpr eqRep
  exact ⟨g, gX, gg, rq ▸ gr⟩

private set_predicate Js_order_zero_retained_eval_d / js_order_zero_retained_eval_m
    (p F f x) in M :=
  ⟪∃ q, rd_entry0_sat_l(f, q, p) ∧ rd_entry0_sat_l(q, x, F)⟫

private set_predicate Js_order_zero_retained_order_d / js_order_zero_retained_order_m
    (a U f g) in M :=
  ⟪∃ V ∈ U, ∀ i ∈ V, ∃ x ∈ a, ∃ y ∈ a,
    rd_entry0_sat_l(i, x, f) ∧ rd_entry0_sat_l(i, y, g) ∧ x ∈ y⟫

/-- Recover the actual image of an ordinal and its evaluation graph in the
old source. The source pool can be any numbered set of old representatives
that covers the old functions from the measure domain into that ordinal. -/
theoremₛ js_order_zero_ordinal_image_presentation_l
    {ω μ K X R U Y j a v H θ h : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X) (av : Rd_entry_d a v j) (ov : M.IsOrdinal v)
    (hH : M.mem H X) (hθ : M.mem θ X) (hh : M.mem h X)
    (idx : Sc_index_d θ H h)
    (pool : ∀ f, M.mem f H ↔ M.mem f X ∧ Fn0_d μ a f) :
    M.mem v X ∧ ∃ e g, M.mem e X ∧ Fn0_d H v e ∧
      (∀ f x, Rd_entry_d f x e ↔ M.mem f H ∧
        ∃ q, Rd_entry_d f q cert.p ∧ Rd_entry_d q x cert.F) ∧
      M.mem g X ∧ Sc_index_d θ v g := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨aX, q, ⟨s, sq, constant⟩, qv⟩ := (realizer a v).mp av
  have sCode := (cert.stage.functions s).mp
    (cert.stage.model.map.projection.input_mem_of_pairMember sq)
  let sRep : Js_order_zero_rep_m X μ := ⟨s, sCode.1, sCode.2⟩
  have vY := (collapse.function.bound_l qv).2
  have compare {r t x y : M.Domain} (rx : Rd_entry_d r x cert.F)
      (ty : Rd_entry_d t y cert.F) : Rd_entry_d r t cert.T ↔ M.mem x y :=
    collapse.member r (collapse.function.bound_l rx).1 t (collapse.function.bound_l ty).1
      x (collapse.function.bound_l rx).2 y (collapse.function.bound_l ty).2 rx ty
  let rep (f : M.Domain) (fH : M.mem f H) : Js_order_zero_rep_m X μ :=
    ⟨f, ((pool f).mp fH).1, ((pool f).mp fH).2.mono_target_l (owner.transitive a aX)⟩
  have bound f x (fH : M.mem f H) (ev : Js_order_zero_retained_eval_d cert.p cert.F f x) :
      M.mem x v := by
    obtain_dep ⟨r, fr, rx⟩ := ev
    apply (compare rx qv).mp
    apply (cert.stage.entry_mem_l Z (f := rep f fH) (g := sRep) fr sq).mpr
    refine ⟨μ, cert.ultra.base.top, fun i iμ => ?_⟩
    obtain_dep ⟨y, ya, iy⟩ := ((pool f).mp fH).2.2.1 i iμ
    exact ⟨y, a, iy, constant i iμ, ya⟩
  obtainₛ e, eFn, read := ⟪f ∈ H ↦ x ∈ v |
    Js_order_zero_retained_eval_d(cert.p, cert.F, f, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro f fH
    let r := rep f fH
    have fG := (cert.stage.functions f).mpr ⟨r.member, r.function⟩
    obtain_dep ⟨q', q'C, fq'⟩ := cert.stage.model.map.projection.2.2 f fG
    obtain_dep ⟨x, _, q'x⟩ := collapse.function.2.1 q' q'C
    exact ⟨x, q', fq', q'x⟩
  case unique =>
    intro f _ x y hx hy
    obtain_dep ⟨r, fr, rx⟩ := hx
    obtain_dep ⟨t, ft, ty⟩ := hy
    have eq := cert.stage.model.map.projection.1.2 f r t fr ft
    exact (fn0_function_l (ZF.modelsKP Z) collapse.function).1.2 t x y (eq ▸ rx) ty
  try (case bound => exact bound)
  have onto x (xv : M.mem x v) : ∃ f, M.mem f H ∧ Rd_entry_d f x e := by
    obtain_dep ⟨r, rC, rx⟩ := collapse.onto x (collapse.transitive v vY x xv)
    obtain_dep ⟨f, fr⟩ := (cert.stage.model.map.range r).mp rC
    obtain_dep ⟨fX, ff⟩ := (cert.stage.functions f).mp
      (cert.stage.model.map.projection.input_mem_of_pairMember fr)
    let fRep : Js_order_zero_rep_m X μ := ⟨f, fX, ff⟩
    have edge := (cert.stage.entry_mem_l Z (f := fRep) (g := sRep) fr sq).mp
      ((compare rx qv).mpr xv)
    obtain_dep ⟨V, hV, points⟩ := edge
    have large : ∃ W, M.mem W U ∧ ∀ i, M.mem i W → ∃ y, M.mem y a ∧ Rd_entry_d i y f := by
      refine ⟨V, hV, fun i iV => ?_⟩
      obtain_dep ⟨y, z, iy, iz, yz⟩ := points i iV
      have za := (fn0_function_l (ZF.modelsKP Z) sCode.2).1.2 i z a iz
        (constant i (cert.ultra.base.bounds V hV i iV))
      exact ⟨y, za ▸ yz, iy⟩
    obtain_dep ⟨g, gX, gg, gr⟩ := js_order_zero_retained_patch_l Z owner cert hU aX fr large
    have gH := (pool g).mpr ⟨gX, gg⟩
    exact ⟨g, gH, (read g x).mpr ⟨gH, r, gr, rx⟩⟩
  let φ : BinarySchema 2 := {
    code := closedₛ (js_order_zero_retained_order_m (.bound 2) (.bound 3) (.bound 1) .newest) }
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => U), fun _ => U⟩
  have sat f g : φ.denote ρ f g ↔ Js_order_zero_retained_order_d a U f g :=
    readₛ js_order_zero_retained_order_sat_l Z.1 ..
  obtain_dep ⟨D, DX, relation, order⟩ := sc_relation_source_l Z owner.omega owner.transitive
    model owner.theory φ (by
      simp only [schema_read, φ, js_order_zero_retained_order_m]
      exact .existsMem _ (.forallMem _ (.existsMem _ (.existsMem _
        (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))))))
    ρ (Fin.cases aX (fun _ => hU)) hH hH
  have orderImage f g x y (fx : Rd_entry_d f x e) (gy : Rd_entry_d g y e) :
      Rd_entry_d f g D ↔ M.mem x y := by
    obtain_dep ⟨fH, r, fr, rx⟩ := (read f x).mp fx
    obtain_dep ⟨gH, t, gt, ty⟩ := (read g y).mp gy
    have measured := cert.stage.entry_mem_l Z (f := rep f fH) (g := rep g gH) fr gt
    rw [order f g, sat f g, ← compare rx ty, measured]
    refine ⟨fun ⟨_, _, V, hV, points⟩ => ⟨V, hV, fun i hi => ?_⟩, ?_⟩
    · obtain_dep ⟨z, _, w, _, iz, iw, zw⟩ := points i hi
      exact ⟨z, w, iz, iw, zw⟩
    · rintro ⟨V, hV, points⟩
      refine ⟨fH, gH, V, hV, fun i hi => ?_⟩
      obtain_dep ⟨z, w, iz, iw, zw⟩ := points i hi
      exact ⟨z, (((pool f).mp fH).2.bound_l iz).2, w, (((pool g).mp gH).2.bound_l iw).2,
        iz, iw, zw⟩
  have onD : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) D H :=
    ⟨relation, fun f g fg => ⟨((order f g).mp fg).1, ((order f g).mp fg).2.1⟩⟩
  have ef := fn0_of_function_l (ZF.modelsKP Z) eFn
  obtain_dep ⟨vX, eX⟩ := sc_presentation_l Z owner.omega owner.transitive model owner.theory
    owner.collapse hH DX ⟨θ, h, hθ, hh, idx⟩ onD ov.transitive ef onto orderImage
  obtain_dep ⟨g, gX, numbered⟩ := sc_index_image_l Z owner.omega owner.transitive model
    owner.theory hH vX eX hθ hh idx ef onto
  exact ⟨vX, e, g, eX, ef, read, gX, numbered⟩

/-- Rule out a first crossing of the old largest cardinal by an actual
ordinal image whose bounded representatives have an old small numbering. -/
theoremₛ js_order_zero_ordinal_image_lt_l
    {ω μ K X R U Y S c d j L F γ a v H θ h : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j) (hU : M.mem U X)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (aγ : M.mem a γ) (av : Rd_entry_d a v j)
    (hH : M.mem H X) (θγ : M.mem θ γ) (hh : M.mem h X) (idx : Sc_index_d θ H h)
    (pool : ∀ f, M.mem f H ↔ M.mem f X ∧ Fn0_d μ a f) :
    M.mem v γ := by
  have map := actual.elementary_l Z mx.1 my.1
  have ov := map.ordinal_l Z owner.omega owner.transitive collapse.transitive mx my av (largest.1.mem aγ)
  have θX := owner.transitive γ largest.2.1 θ θγ
  obtain_dep ⟨_, _, g, _, _, _, gX, numbered⟩ := js_order_zero_ordinal_image_presentation_l Z
    owner cert collapse realizer hU av ov hH θX hh idx pool
  have forbidden := js_phalanx_no_small_injection_l Z owner largest.1 largest.2.1 largest.2.2.1 θ θγ
  have contradict (sub : M.MemberSubset γ v) : False := by
    obtain_dep ⟨q, qX, inj⟩ := (numbered.mono_l sub).restrict_l Z owner.omega owner.transitive
      mx owner.theory largest.2.1 θX gX
    exact forbidden q qX inj
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ov largest.1 with eq | lt | gt
  · exact (contradict (fun x hx => eq.symm ▸ hx)).elim
  · exact lt
  · exact (contradict (ov.transitive γ gt)).elim

/-- The actual selected ultrapower sends each ordinal below the old
largest cardinal to an ordinal below it. -/
theoremₛ js_order_zero_low_ordinal_images_l
    {ω μ K X R U Y S c d j L F γ E₀ β : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j) (hU : M.mem U X)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (sourceAcc : Ra_acceptable_d (ZF.modelsKP Z) E₀ β)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (inside : Js_internal_cofinality_d X μ γ) (μγ : M.mem μ γ) :
    ∀ a v, M.mem a γ → Rd_entry_d a v j → M.mem v γ := by
  intro a v aγ av
  obtain_dep ⟨H, θ, h, hH, θγ, hh, idx, pool⟩ :=
    js_order_zero_bounded_representative_pool_l Z owner oβ sourceLevel sourceAcc largest inside μγ aγ
  exact js_order_zero_ordinal_image_lt_l Z owner cert collapse realizer mx my actual hU
    largest aγ av hH θγ hh idx pool

/-- Feed the low images of this selected ultrapower into the original
stabilization result for its actual passive cut and registered row. -/
theoremₛ js_order_zero_omega_prefix_stabilizes_from_source_l
    {ω Ω μ K K' Kcut X R U Y S E₀ E₁ A B Rcut j k β α b P
      c d Lext Fext γ Γ τ a ξ T Q G E Applied Degrees N L D Seq i ccut : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (hU : M.mem U X) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (sourceAcc : Ra_acceptable_d (ZF.modelsKP Z) E₀ β)
    (oα : M.IsOrdinal α) (full : Ja_value_d E₁ α Y) (indexed : Je_seq_indexed_d E₁)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (ωΩ : M.mem ω Ω)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α) (ΩY : M.mem Ω Y)
    (ba : M.mem b α) (level : Ja_value_d E₁ b B) (height : Ra_height_d Ω B)
    (cut : Je_seq_passive_cut_d E₁ Ω A)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω E₀)
    (hP : M.mem P X) (power : FilterZF.Source_d X μ P)
    (orderZero : Js_order_zero_mitchell_zero_d Z cert)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ Lext Fext c d j) (image : Rd_entry_d γ Γ j)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (inside : Js_internal_cofinality_d X μ γ) (μγ : M.mem μ γ) (γΩ : M.mem γ Ω)
    (retained : M.MemberSubset B X) (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ γ)
    (cutSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kcut B Rcut)
    (tree : Js_phalanx_tables_d Z a ξ T Q G E Applied Degrees N L D)
    (sequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Seq)
    (iRow : Rd_entry_d i ccut Q) (code : KPair_d M ccut B Rcut) (seqRow : Rd_entry_d i A Seq) :
    Js_phalanx_largest_cardinal_d Z B γ ∧ Js_internal_cofinality_d B μ γ ∧
      M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ ∧ Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq i := by
  have lowImages := js_order_zero_low_ordinal_images_l Z owner cert collapse realizer mx my actual hU
    oβ sourceLevel sourceAcc largest inside μγ
  exact js_order_zero_omega_prefix_stabilizes_l Z owner cert collapse realizer emb crit hU target
    oβ sourceLevel oα full indexed reg ωΩ acc ΩY ba level height cut sourceGeometry hP power
    orderZero mx my actual image largest inside μγ γΩ lowImages retained ambient cutSource
    tree sequences iRow code seqRow

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
