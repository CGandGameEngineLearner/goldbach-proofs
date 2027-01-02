import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CollapsingOrderZeroSourceOrdinalObstruction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CollapsingOrderZeroOmegaPrefixOrdinalNumbering
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CollapsingOrderZeroRetainedOrdinalImages
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Any injection in the full target between the displayed ordinal images
reflects to a source injection between the original ordinals. -/
private theoremₛ js_order_zero_reflect_injection_l
    {ω X R Y S c d j a a' b b' g : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (aImage : Rd_entry_d a a' j) (bImage : Rd_entry_d b b' j) (gY : M.mem g Y)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g a' b') :
    ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a b := by
  let φ : Formula 1 3 := co_inj0_m (.bound 1) (.bound 2) .newest
  let ρ (D E : M.Domain) : Env M 2 := ⟨Fin.cases D (fun _ => E), fun _ => E⟩
  have read D E f : Formula.satisfies ((ρ D E).push f) φ ↔ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D E :=
    (co_inj0_sat_l Z.1 ((ρ D E).push f) (.bound 1) (.bound 2) .newest).trans (co_inj0_iff_l (ZF.modelsKP Z))
  have moved := map.exists_delta_l Z hw trX trY mx my φ
    (co_inj0_m_freeClosed _ _ _ rfl rfl rfl) (co_inj0_delta_l ..)
    (ρ a b) (ρ a' b') (Fin.cases aImage (fun _ => bImage))
  obtain_dep ⟨f, fX, sat⟩ := moved.mpr ⟨g, gY, (read a' b' g).mpr inj⟩
  exact ⟨f, fX, (read a b f).mp sat⟩

/-- A target injection from the old largest cardinal into `a < γ` would
restrict to an injection between the images of an old obstructing pair. -/
private theoremₛ js_order_zero_full_target_no_small_injection_l
    {ω μ K X R Y S c d j γ a F β E α : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d F β X) (sourceAcc : Ra_acceptable_d (ZF.modelsKP Z) F β)
    (oα : M.IsOrdinal α) (full : Ja_value_d E α Y)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (inside : Js_internal_cofinality_d X μ γ) (μγ : M.mem μ γ) (aγ : M.mem a γ)
    (lowImages : ∀ x y, M.mem x γ → Rd_entry_d x y j → M.mem y γ) :
    ∀ g, M.mem g Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g γ a := by
  intro g gY inj
  have trX := owner.transitive
  have trY := ja_value_trans_l (ZF.models_kpi_l Z) full
  have hw := owner.omega
  obtain_dep ⟨ρ, ργ, forbidden⟩ :=
    js_order_zero_source_ordinal_obstruction_l Z owner oβ sourceLevel sourceAcc largest inside μγ aγ
  obtain_dep ⟨ρ', ρ'Y, ρImage⟩ := map.1.1.2.2 ρ (trX γ largest.2.1 ρ ργ)
  obtain_dep ⟨a', a'Y, aImage⟩ := map.1.1.2.2 a (trX γ largest.2.1 a aγ)
  have ρ'γ := lowImages ρ ρ' ργ ρImage
  have aa' := map.ordinal_le_l Z hw trX trY mx my aImage (largest.1.mem aγ)
  have widened : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g γ a' := ⟨inj.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) aa', inj.2⟩
  obtain_dep ⟨h, hY, restricted⟩ := ja_restrict_injection_l Z oα full gY ρ'Y a'Y widened
    (largest.1.transitive ρ' ρ'γ)
  obtain_dep ⟨f, fX, reflected⟩ := js_order_zero_reflect_injection_l Z hw trX trY mx my map
    ρImage aImage hY restricted
  exact forbidden f fX reflected

/-- The largest cardinal of the old collapsing weasel is the largest
cardinal of the actual Ω-cut of its selected order-zero ultrapower. -/
theoremₛ js_order_zero_omega_prefix_largest_cardinal_from_source_l
    {ω Ω μ K K' X R U Y S c d Lext Fext j γ Γ E₀ β E₁ α b B : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j) (hU : M.mem U X)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ Lext Fext c d j)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X) (sourceAcc : Ra_acceptable_d (ZF.modelsKP Z) E₀ β)
    (sourceHeight : Ra_height_d Ω X) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (ωΩ : M.mem ω Ω)
    (oα : M.IsOrdinal α) (full : Ja_value_d E₁ α Y) (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α)
    (ΩY : M.mem Ω Y) (ba : M.mem b α) (level : Ja_value_d E₁ b B) (height : Ra_height_d Ω B)
    (largest : Js_phalanx_largest_cardinal_d Z X γ) (inside : Js_internal_cofinality_d X μ γ)
    (μγ : M.mem μ γ) (γΩ : M.mem γ Ω) (image : Rd_entry_d γ Γ j) :
    Js_phalanx_largest_cardinal_d Z B γ := by
  have map := actual.elementary_l Z mx.1 my.1
  have lowImages := js_order_zero_low_ordinal_images_l Z owner cert collapse realizer mx my actual hU
    oβ sourceLevel sourceAcc largest inside μγ
  have γB := ((height γ).mp γΩ).1
  have included := ja_value_mono_l (ZF.models_kpi_l Z) (oα.transitive b ba) level full
  refine ⟨largest.1, γB, ?_, js_order_zero_omega_prefix_ordinal_numbering_l Z owner target mx my map
    reg ωΩ oα full acc ΩY ba level height sourceHeight largest γΩ image lowImages⟩
  intro a f aγ fB bij
  have aB := ja_value_trans_l (ZF.models_kpi_l Z) level γ γB a aγ
  obtain_dep ⟨g, gB, reverse, _⟩ := ja_inverse_bij_l Z (oα.mem ba) level aB γB fB bij
  exact js_order_zero_full_target_no_small_injection_l Z owner mx my map oβ sourceLevel sourceAcc
    oα full largest inside μγ aγ lowImages g (included g gB) reverse.1

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
