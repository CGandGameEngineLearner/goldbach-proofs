import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedGap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumCardinal


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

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

include Z in
/-- The carrier is the slice of the full target's own hierarchy of height `Ω`.
The retained sequence and its actual trace are determined by that carrier. -/
theoremₛ js_order_zero_omega_prefix_l
    {ω Ω E₁ α Y : M.Domain}
    (hω : M.IsOmega ω) (lim : M.IsLimitOrdinal Ω)
    (oα : M.IsOrdinal α) (full : Ja_value_d E₁ α Y) (ΩY : M.mem Ω Y)
    (indexed : Je_seq_indexed_d E₁) :
    ∃ b B A T, M.mem b α ∧ M.mem B Y ∧ Ra_height_d Ω B ∧
      Ja_value_d E₁ b B ∧ Je_seq_passive_cut_d E₁ Ω A ∧
      Ja_value_d A b B ∧ Ra_cut_d E₁ B T ∧ Ra_cut_d A B T := by
  obtain_dep ⟨b, B, ba, bY, level, height⟩ :=
    ja_en_prefix_layer_l Z hω oα full lim ΩY
  obtain_dep ⟨A, T, cut, _, trace, fullTrace, _, cutLevel, _⟩ :=
    stacking_shared_passive_prefix_l Z (oα.mem ba) level height
      (show M.MemberSubset Ω Ω from fun _ h => h) indexed indexed
      (fun _ _ _ _ _ _ => Iff.rfl)
  exact ⟨b, B, A, T, ba, bY, height, level, cut, cutLevel, fullTrace, trace⟩

/-- A new subset of an ordinal below `Ω` cannot first appear at or above the
cut. Acceptability there would give an ambient injection from `Ω` to a
smaller ordinal. -/
theoremₛ js_order_zero_omega_prefix_subset_l
    {Ω E₁ α Y b B d C : M.Domain}
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (oα : M.IsOrdinal α)
    (full : Ja_value_d E₁ α Y) (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α)
    (ΩY : M.mem Ω Y) (ba : M.mem b α)
    (level : Ja_value_d E₁ b B) (height : Ra_height_d Ω B)
    (dΩ : M.mem d Ω) (CY : M.mem C Y) (sub : M.MemberSubset C d) : M.mem C B := by
  exact ra_acceptable_initial_subset_l Z oα full acc ba level (card.1.mem dΩ)
    ((height d).mp dΩ).1 ΩY (fun x hx => ((height x).mp hx).1)
    (fun f _ inj => ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card dΩ ⟨f, inj⟩) CY sub

/-- Use a square numbering formed inside the initial segment to encode the
original relation in the full model. Return its bounded code by acceptability
and decode it on the same square inside the segment. -/
theoremₛ js_order_zero_omega_prefix_graph_l
    {ω Ω E₁ α Y b B d F : M.Domain}
    (hω : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (oα : M.IsOrdinal α)
    (full : Ja_value_d E₁ α Y) (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α)
    (ΩY : M.mem Ω Y) (ba : M.mem b α)
    (level : Ja_value_d E₁ b B) (height : Ra_height_d Ω B)
    (dΩ : M.mem d Ω) (lim : M.IsLimitOrdinal d)
    (FY : M.mem F Y) (low : Ra_bounded_d d F) : M.mem F B := by
  rcases low with low | low
  · exact js_order_zero_omega_prefix_subset_l Z card oα full acc ΩY ba level height dΩ FY low
  have ob := oα.mem ba
  have dB := ((height d).mp dΩ).1
  have sub := ja_value_mono_l (ZF.models_kpi_l Z) (oα.transitive b ba) level full
  obtain_dep ⟨D, e, DB, eB, square, index⟩ := ja_square_into_l Z hω ob level lim dB
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases e (fun _ => F), fun _ => d⟩
  have encode i : φ.toUnarySchema.denote ρ i ↔ ∃ p, M.mem p F ∧ Rd_entry_d p i e := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨C, CY, code⟩ := ja_separation_l Z oα full (sub d dB) φ ρ
    (Fin.cases (sub e eB) (fun _ => FY))
  have read i : M.mem i C ↔ M.mem i d ∧ ∃ p, M.mem p F ∧ Rd_entry_d p i e :=
    (code i).trans (and_congr_right fun _ => encode i)
  have CB := js_order_zero_omega_prefix_subset_l Z card oα full acc ΩY ba level height dΩ CY
    (fun i hi => ((read i).mp hi).1)
  apply js_order_zero_prefix_preimage_mem_l Z ob level eB CB
  intro p
  constructor
  · intro hp
    obtain_dep ⟨x, xd, y, yd, tag⟩ := low p hp
    obtain_dep ⟨i, id, pi⟩ := index.1.2.2 p ((square p).mpr ⟨x, xd, y, yd, tag⟩)
    exact ⟨i, (read i).mpr ⟨id, p, hp, pi⟩, pi⟩
  · rintro ⟨i, iC, pi⟩
    obtain_dep ⟨_, q, qF, qi⟩ := (read i).mp iC
    exact index.2 q p i qi pi ▸ qF

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
