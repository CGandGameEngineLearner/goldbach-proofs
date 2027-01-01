import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CollapsingOrderZeroPrefixCofinality
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CollapsingOrderZeroMitchellPredecessor
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.Support_PredicateFiniteNumber


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The numbering in the retained Jensen layer encodes a subset of a finite
power of the critical point. Form the code in the full target and recover
the same subset in the retained layer. -/
private theoremₛ js_order_zero_prefix_preimage_mem_l (Z : M.Models ZF) {A α C f E D : M.Domain} (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (fC : M.mem f C) (eC : M.mem E C)
    (dec : ∀ x, M.mem x D ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y f) : M.mem D C := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨T, tC, tt, ft⟩ := ja_transitive_enclosure_l Z hC fC
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases E (fun _ => f), fun _ => f⟩
  have cut x : ψ.toUnarySchema.denote η x ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y f := by
    simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨U, hU, us⟩ := ja_separation_l Z oa hC tC ψ η (Fin.cases eC (fun _ => fC))
  have eq : U = D := by
    apply Z.1.eq_of_same_members
    intro x
    rw [us x,cut x,dec x]
    exact and_iff_right_of_imp fun ⟨_,_,xy⟩ => (rd_entry_transitive_l tt ft xy).1
  exact eq ▸ hU

private theoremₛ js_order_zero_omega_prefix_finite_power_subset_l
    {ω Ω E₁ α Y b B μ n D C : M.Domain}
    (hω : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (oα : M.IsOrdinal α)
    (full : Ja_value_d E₁ α Y) (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α)
    (ΩY : M.mem Ω Y) (ba : M.mem b α) (level : Ja_value_d E₁ b B)
    (height : Ra_height_d Ω B) (μΩ : M.mem μ Ω) (limμ : M.IsLimitOrdinal μ)
    (hn : M.mem n ω) (space : Ep_space_d μ n D)
    (CY : M.mem C Y) (sub : M.MemberSubset C D) : M.mem C B := by
  have ob := oα.mem ba
  have μB := ((height μ).mp μΩ).1
  have included := ja_value_mono_l (ZF.models_kpi_l Z) (oα.transitive b ba) level full
  obtain_dep ⟨S, e, _, eB, tuples, index⟩ :=
    ja_finite_into_l Z ob level hω limμ μB μB (fun _ h => h) hn
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases e (fun _ => C), fun _ => μ⟩
  have encode i : φ.toUnarySchema.denote ρ i ↔ ∃ s, M.mem s C ∧ Rd_entry_d s i e := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨Q, QY, spec⟩ := ja_separation_l Z oα full (included μ μB) φ ρ
    (Fin.cases (included e eB) (fun _ => CY))
  have read i : M.mem i Q ↔ M.mem i μ ∧ ∃ s, M.mem s C ∧ Rd_entry_d s i e :=
    (spec i).trans (and_congr_right fun _ => encode i)
  have QB := js_order_zero_omega_prefix_subset_l Z card oα full acc ΩY
    ba level height μΩ QY (fun i hi => ((read i).mp hi).1)
  apply js_order_zero_prefix_preimage_mem_l Z ob level eB QB
  intro s
  constructor
  · intro sC
    have sS := (tuples s).mpr (fn0_function_l (ZF.modelsKP Z) ((space s).mp (sub s sC)))
    obtain_dep ⟨i, iμ, si⟩ := index.1.2.2 s sS
    exact ⟨i, (read i).mpr ⟨iμ, s, sC, si⟩, si⟩
  · rintro ⟨i, iQ, si⟩
    obtain_dep ⟨_, t, tC, ti⟩ := (read i).mp iQ
    exact index.2 t s i ti si ▸ tC

/-- A row total over the actual passive cut would be total over the full
order-zero ultrapower. Agreement on finite powers uses the same cut's
numberings. The full target excludes the row by Mitchell order zero. -/
theoremₛ js_order_zero_omega_prefix_excludes_total_l
    {ω Ω μ K K' X R U Y S E₀ E₁ A B j k β α b P : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (hU : M.mem U X) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (oα : M.IsOrdinal α) (full : Ja_value_d E₁ α Y) (indexed : Je_seq_indexed_d E₁)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α) (ΩY : M.mem Ω Y)
    (ba : M.mem b α) (level : Ja_value_d E₁ b B) (height : Ra_height_d Ω B)
    (cut : Je_seq_passive_cut_d E₁ Ω A) (μΩ : M.mem μ Ω) (limμ : M.IsLimitOrdinal μ)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω E₀)
    (hP : M.mem P X) (power : Source_d X μ P)
    (orderZero : Js_order_zero_mitchell_zero_d Z cert) :
    ¬ Js_phalanx_sequence_total_d ω B A μ := by
  have included := ja_value_mono_l (ZF.models_kpi_l Z) (oα.transitive b ba) level full
  have agree : Ea_agree_d ω μ B Y := by
    intro n D C hn space sub
    refine ⟨included C, fun CY => ?_⟩
    exact js_order_zero_omega_prefix_finite_power_subset_l Z owner.omega
      card oα full acc ΩY ba level height μΩ limμ hn space CY sub
  have resident : M.MemberSubset E₁ Y := by
    obtain_dep ⟨_, _, _, _, _, pred, _⟩ := emb
    exact pred.2.1
  obtain_dep ⟨δ, _, ordinals⟩ := KP.ordinal_part_l (ZF.modelsKP Z) target.transitive
  have fullCut : Je_seq_passive_cut_d E₁ δ E₁ := by
    intro row
    refine ⟨fun rowMem => ⟨rowMem, ?_⟩, And.left⟩
    obtain_dep ⟨ν, κ, F, oν, tag⟩ := indexed row rowMem
    have νY := (rd_triple_mem_l tag target.transitive (resident row rowMem)).1
    exact ⟨ν, (ordinals ν).mpr ⟨νY, oν⟩, κ, F, tag⟩
  have excluded := js_order_zero_native_projected_cut_excludes_total_l Z owner cert collapse
    realizer emb hU target crit oβ sourceLevel fullCut oα full sourceGeometry hP power orderZero
  rintro ⟨ν, row, ℓ, F, rowMem, tag, total⟩
  exact excluded ⟨ν, row, ℓ, F, ((cut row).mp rowMem).1, tag, total.transfer_l agree⟩

/-- The same carrier, passive sequence, and original ultrapower give the
internal cofinality and the sequence-stability clause used in the phalanx
tables. -/
theoremₛ js_order_zero_omega_prefix_stable_at_l
    {ω Ω μ K K' Kcut X R U Y S E₀ E₁ A B Rcut j k β α b P
      c d Lext Fext γ Γ τ a ξ T Q G E Applied Degrees N L D Seq i ccut : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (hU : M.mem U X) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (oα : M.IsOrdinal α) (full : Ja_value_d E₁ α Y) (indexed : Je_seq_indexed_d E₁)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α) (ΩY : M.mem Ω Y)
    (ba : M.mem b α) (level : Ja_value_d E₁ b B) (height : Ra_height_d Ω B)
    (cut : Je_seq_passive_cut_d E₁ Ω A)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω E₀)
    (hP : M.mem P X) (power : Source_d X μ P)
    (orderZero : Js_order_zero_mitchell_zero_d Z cert)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ Lext Fext c d j) (image : Rd_entry_d γ Γ j)
    (inside : Js_internal_cofinality_d X μ γ) (μγ : M.mem μ γ) (γΩ : M.mem γ Ω)
    (lowImages : ∀ x y, M.mem x γ → Rd_entry_d x y j → M.mem y γ)
    (retained : M.MemberSubset B X) (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ γ)
    (cutSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kcut B Rcut)
    (largest : Js_phalanx_largest_cardinal_d Z B γ)
    (tree : Js_phalanx_tables_d Z a ξ T Q G E Applied Degrees N L D)
    (sequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Seq)
    (iRow : Rd_entry_d i ccut Q) (code : KPair_d M ccut B Rcut) (seqRow : Rd_entry_d i A Seq) :
    Js_internal_cofinality_d B μ γ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ ∧
      Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq i := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, cutInside, ambientμ⟩ :=
    js_order_zero_omega_prefix_internal_cofinality_l Z owner.omega card oα full acc ΩY
      ba level height owner.transitive mx my owner.theory target.theory
      actual crit image inside μγ γΩ lowImages retained ambient
  have μΩ := card.1.transitive γ γΩ μ μγ
  have map := actual.elementary_l Z mx.1 my.1
  have γX := map.1.1.input_mem_of_pairMember image
  have limμ := js_source_shortest_domain_limit_l Z owner.omega owner.transitive mx
    owner.theory γX inside
  have excluded := js_order_zero_omega_prefix_excludes_total_l Z owner cert collapse realizer
    emb crit hU target oβ sourceLevel oα full indexed card acc ΩY ba level height cut μΩ limμ
    sourceGeometry hP power orderZero
  refine ⟨cutInside, ambientμ, ?_⟩
  intro c' X' R' A' γ' μ' iRow' code' seqRow' _ largest' inside'
  have sameModel := tree.models.2 i c' ccut iRow' iRow
  subst c'
  obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M code' code
  have sameSequence := sequences.2 i A' A seqRow' seqRow
  subst A'
  have sameCardinal := Js_phalanx_largest_cardinal_d.unique_l Z cutSource largest' largest
  subst γ'
  have sameCofinality := Js_internal_cofinality_d.unique_l Z inside' cutInside
  subst μ'
  exact excluded

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
