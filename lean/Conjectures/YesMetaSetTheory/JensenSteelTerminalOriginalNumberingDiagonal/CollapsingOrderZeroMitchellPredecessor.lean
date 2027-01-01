import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasureGraphObstruction
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroOldMeasureResidency
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.CollapsingOrderZeroTargetRegressiveNormality


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel Stacking ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Separating the image of a source set on a pointwise fixed target set
recovers the source set when it lies in that fixed region. -/
private theoremₛ js_order_zero_fixed_trace_owned_l
    {ω μ K K' X R Y S E₀ E₁ j D B : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' Y S)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (hDY : M.mem D Y)
    (fixed : ∀ x, M.mem x D → Rd_entry_d x x j)
    (hBX : M.mem B X) (sub : M.MemberSubset B D) : M.mem B Y := by
  have hj : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1
  obtain_dep ⟨B', hB'Y, image⟩ := hj.2.2 B hBX
  obtain_dep ⟨_, code⟩ := target.code
  let ρ : Env M 1 := ⟨fun _ => B', fun _ => B'⟩
  let φ : UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1) }
  have read (x : M.Domain) : φ.denote ρ x ↔ M.mem x B' := by
    simp only [φ, schema_eval, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨C, hCY, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega target.transitive
    code target.theory φ (by simp only [schema_read, φ]; exact .mem _ _)
    ρ (fun _ => hB'Y) hDY
  have compare (x : M.Domain) (hx : M.mem x D) : M.mem x B ↔ M.mem x B' :=
    ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive (fixed x hx) image
  have same : C = B := Z.1.eq_of_same_members C B fun x => by
    rw [spec x, read x]
    exact ⟨fun ⟨hx, hx'⟩ => (compare x hx).mpr hx',
      fun hx => ⟨sub x hx, (compare x (sub x hx)).mp hx⟩⟩
  exact same ▸ hCY

/-- The selected ultrapower and its source have precisely the same subsets of
each finite critical-point power. The source-to-target direction uses the
pointwise fixed tuples. The reverse direction uses ordinal subset readback
through the actual collapse and transports a finite-power numbering. -/
theoremₛ js_order_zero_selected_critical_agreement_l
    {ω μ K K' X R U Y S E₀ E₁ j k : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' Y S)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k) (hU : M.mem U X) :
    Ea_agree_d ω μ X Y := by
  have hj : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1
  have forward : Ea_subset_d ω μ X Y := by
    intro n D B hn space sub hBX
    have hDX := owner.space_mem_l Z hn space
    have fixed (s : M.Domain) (hs : M.mem s D) : Rd_entry_d s s j := by
      obtain_dep ⟨t, _, edge⟩ := hj.2.2 s (owner.transitive D hDX s hs)
      have fs := (space s).mp hs
      have ft := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive
        (crit.fixed n (owner.below n hn)) crit.image edge).mp fs
      have same : t = s := ft.ext_l Z.1 fs fun i hi => by
        obtain_dep ⟨x, hx, ix⟩ := fs.2.1 i hi
        have hiμ := owner.below i (owner.omega.transitive (ZF.modelsKP Z) n hn i hi)
        exact ⟨x, (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive
          (crit.fixed i hiμ) (crit.fixed x hx) edge).mp ix, ix⟩
      exact same ▸ edge
    exact js_order_zero_fixed_trace_owned_l Z owner target emb
      (target.space_mem_l Z hn space) fixed hBX sub
  have backward : Ea_subset_d ω μ Y X := ea_subset_cover_l Z target owner crit.ordinal
    (fun B hBY sub => js_order_zero_selected_seed_subset_source_l Z owner cert collapse
      realizer crit hU hBY sub) forward
  intro n D B hn space sub
  exact ⟨forward n D B hn space sub, backward n D B hn space sub⟩

/-- Project the actual retained row and recover that very measure in the
old source. Its representative is read in the selected collapse. The two
relative powers of the critical point are equal by finite-power agreement. -/
theoremₛ js_order_zero_native_total_row_mitchell_predecessor_l
    {ω Ω μ K K' X R U Y S E₀ E₁ A j k β α P row ν F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (hU : M.mem U X)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (cut : Je_seq_passive_cut_d E₁ Ω A) (oα : M.IsOrdinal α) (level : Ja_value_d A α Y)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω E₀)
    (hPX : M.mem P X) (powerP : Source_d X μ P)
    (rowMem : M.mem row A) (tag : Rd_triple_d row ν μ F) (family : Em_source_d ω μ ℓ Y F) :
    ∃ graph imageGraph Q, ∃ data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F,
      ∃ W b, Rd_entry_d graph imageGraph j ∧ Rd_entry_d μ data.V imageGraph ∧
        M.mem Q Y ∧ Source_d Y μ Q ∧ P = Q ∧ Ed_push_d data.D μ data.V data.π W ∧
        Js_phalanx_normal_measure_d X μ W ∧ Js_phalanx_normal_measure_d Y μ W ∧
        M.mem b cert.C ∧ Rd_entry_d b W cert.F := by
  obtain_dep ⟨graph, imageGraph, Q, data, W, hμ, hWY, image, value, hQY, powerQ, push, normal⟩ :=
    js_order_zero_native_total_row_projected_normal_l Z owner cert collapse realizer emb hU
      target crit oβ sourceLevel cut oα level sourceGeometry rowMem tag family
  obtain_dep ⟨_, code⟩ := target.code
  have hωμ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive crit
  obtain_dep ⟨_, ownerμ⟩ := target.rebase_l hμ (crit.ordinal.transitive ω hωμ)
    (sc_ordinal_small_l Z target.omega target.transitive code target.theory hμ crit.ordinal)
  have agree := js_order_zero_selected_critical_agreement_l Z owner ownerμ cert collapse
    realizer emb crit hU
  have forward := agree.subset_l
  have backward : Ea_subset_d ω μ Y X := fun n D B hn space sub => (agree n D B hn space sub).mpr
  have samePower : P = Q := Z.1.eq_of_same_members P Q fun B => by
    constructor
    · intro hBP
      obtain ⟨hBX, sub⟩ := (powerP B).mp hBP
      exact (powerQ B).mpr ⟨forward.set_l Z owner ownerμ hBX sub, sub⟩
    · intro hBQ
      obtain ⟨hBY, sub⟩ := (powerQ B).mp hBQ
      exact (powerP B).mpr ⟨backward.set_l Z ownerμ owner hBY sub, sub⟩
  have normalY : Js_phalanx_normal_measure_d Y μ W := ⟨hμ, hWY, normal⟩
  have hQX : M.mem Q X := samePower ▸ hPX
  have powerOld : Source_d X μ Q := samePower ▸ powerP
  have normalX := js_order_zero_selected_measure_tests_old_source_l Z owner ownerμ cert collapse
    realizer emb crit hU hQX powerOld hQY powerQ normalY
  obtain_dep ⟨b, hb, entry⟩ := collapse.onto W hWY
  exact ⟨graph, imageGraph, Q, data, W, b, image, value, hQY, powerQ, samePower, push,
    normalX, normalY, hb, entry⟩

/-- A total row at the old cofinality contradicts Mitchell order zero.
The Jensen levels, the passive cut and the original archive geometry supply
the projected row consumed by the contradiction. -/
theoremₛ js_order_zero_native_projected_cut_excludes_total_l
    {ω Ω μ K K' X R U Y S E₀ E₁ A j k β α P : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (hU : M.mem U X)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (cut : Je_seq_passive_cut_d E₁ Ω A) (oα : M.IsOrdinal α) (level : Ja_value_d A α Y)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω E₀)
    (hPX : M.mem P X) (powerP : Source_d X μ P)
    (orderZero : Js_order_zero_mitchell_zero_d Z cert) :
    ¬ Js_phalanx_sequence_total_d ω Y A μ := by
  rintro ⟨ν, row, ℓ, F, rowMem, tag, family⟩
  obtain_dep ⟨_, _, _, _, W, b, _, _, _, _, _, _, normalX, _, _, entry⟩ :=
    js_order_zero_native_total_row_mitchell_predecessor_l Z owner cert collapse realizer emb hU
      target crit oβ sourceLevel cut oα level sourceGeometry hPX powerP rowMem tag family
  exact orderZero W normalX ⟨b, entry⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
