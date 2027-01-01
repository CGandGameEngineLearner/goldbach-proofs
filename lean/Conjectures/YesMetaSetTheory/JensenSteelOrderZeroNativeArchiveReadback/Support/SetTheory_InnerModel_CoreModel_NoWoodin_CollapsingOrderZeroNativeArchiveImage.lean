import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSourceFamilyReadback


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel Stacking ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A source archive that belongs to the source carrier has an image through
the existing order-zero quotient. In the predicate ultrapower that image is
the full target predicate, including rows outside the range of constants. -/
theoremₛ js_order_zero_native_archive_image_l
    {ω μ K X R U Y A₀ B₀ j : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j)
    (hA₀X : M.mem A₀ X) : Rd_entry_d A₀ B₀ j := by
  obtain ⟨constant, hconstant⟩ := js_order_zero_const_exists_l Z owner owner.cardinal_mem hA₀X
  have hconstantG : M.mem constant.graph cert.G :=
    (cert.stage.functions constant.graph).mpr ⟨constant.member, constant.function⟩
  obtain_dep ⟨a, ha, hclass⟩ := cert.stage.model.map.projection.2.2 constant.graph hconstantG
  obtain_dep ⟨imageArchive, hImageY, hvalue⟩ := cert.collapse_function.2.1 a ha
  have imageEdge : Rd_entry_d A₀ imageArchive j := (realizer A₀ imageArchive).mpr
    ⟨hA₀X, a, ⟨constant.graph, hclass, hconstant⟩, hvalue⟩
  obtain_dep ⟨c, R₀, d, S, source, target, map⟩ := emb
  let φ : Formula 1 1 := .forallE (.iff
    (.conj (.mem .newest (.bound 1)) (.neg (.mem (.bound 1) .newest)))
    (.mem .newest .newest))
  let sourceArchive : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) source.1.2.1).Domain := ⟨A₀, hA₀X⟩
  let targetArchive : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) target.1.2.1).Domain := ⟨imageArchive, hImageY⟩
  have transfer := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega source.1 target.1 map φ
    (by simp [φ, Definitional.Formula.FreeClosed])
    ⟨fun _ => sourceArchive, fun _ => sourceArchive⟩
    ⟨fun _ => targetArchive, fun _ => targetArchive⟩ (fun _ => imageEdge)
  simp only [schema_read, φ, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff] at transfer
  have sourceReads (x : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) source.1.2.1).Domain) :=
    (spred_mem_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) source x.property sourceArchive.property).trans
      (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) source x.val x.val).1.symm
  have targetReads := transfer.mp sourceReads
  have members (y : M.Domain) (hy : M.mem y Y) : M.mem y imageArchive ↔ M.mem y B₀ := by
    let element : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) target.1.2.1).Domain := ⟨y, hy⟩
    exact (spred_mem_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) target element.property targetArchive.property).symm.trans
      ((targetReads element).trans (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) target y y).1)
  have imageEq : imageArchive = B₀ := Z.1.eq_of_same_members imageArchive B₀ fun y =>
    ⟨fun h => (members y (cert.transitive imageArchive hImageY y h)).mp h,
      fun h => (members y (target.2.1 y h)).mpr h⟩
  exact imageEq ▸ imageEdge

/-- Cut the actual image at the Jensen index bound Ω and apply the original
source-family readback to a retained total row. -/
theoremₛ js_order_zero_total_row_native_archive_readback_l
    {ω Ω μ K X R U Y A₀ B₀ j frow fν fF row ν F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j)
    (hA₀X : M.mem A₀ X) (hU : M.mem U X)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ b, Rd_entry_d frow b cert.p ∧ Rd_entry_d b row cert.F)
    (νValue : ∃ b, Rd_entry_d fν b cert.p ∧ Rd_entry_d b ν cert.F)
    (FValue : ∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F)
    (rowInArchive : M.mem row B₀) (hνΩ : M.mem ν Ω) (targetTag : Rd_triple_d row ν μ F)
    (hℓY : M.mem ℓ Y) (hμℓ : M.mem μ ℓ)
    (family : Em_source_d ω μ ℓ Y F) :
    ∃ D zero graph, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      (∀ z, ¬ M.mem z zero) ∧
      Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph ∧
      ∀ ξ G, M.mem ξ D → Rd_entry_d ξ G fF →
        ∃ L, M.mem L X ∧ M.mem ξ L ∧ Js_archive_column_length_d G L := by
  have archiveEdge := js_order_zero_native_archive_image_l Z owner cert realizer emb hA₀X
  obtainₛ A, read := ⟪p ∈ B₀ | Je_seq_index_below_d(p, Ω)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have cut : Je_seq_passive_cut_d B₀ Ω A := read
  have rowMem : M.mem row A := (cut row).mpr ⟨rowInArchive, ν, hνΩ, μ, F, targetTag⟩
  exact js_order_zero_total_row_source_family_readback_l Z owner cert collapse realizer hU
    archiveEdge cut hrowG hνG hFG rowValue νValue FValue rowMem targetTag hℓY hμℓ family

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
