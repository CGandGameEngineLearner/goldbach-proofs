import YesMetaZFC.SetTheory.FunctionImage
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.ThickRobustStationaryFiniteSupportPattern


/-! # Lemma 4.31, membership transfer for finite sets

Truth of the named membership atoms identifies the image of the original
support under the witness bijection. The common `S₃` pattern and agreement
on finite subsets of the earlier collapse bound then give clause (iii) at
the same support and measured-set indices.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The image of the literal later support is the same-index earlier
support. Membership in both supports is read using the named `z` values. -/
theoremₛ js_robust_original_finite_support_image_l
    {ω Uν Uξ βν βξ zν zξ aν aξ ψ : M.Domain}
    (hZν : Fn0_d ω Uν zν) (hZξ : Fn0_d ω Uξ zξ)
    (ontoν : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) zν ω Uν) (ontoξ : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) zξ ω Uξ)
    (haν : Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP Z)) ω Uν βν aν)
    (haξ : Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP Z)) ω Uξ βξ aξ)
    (hψ : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) ψ)
    (row : ∀ j u v, Rd_entry_d j u zν → Rd_entry_d j v zξ → Rd_entry_d u v ψ)
    (atom : ∀ j u v, Rd_entry_d j u zν → Rd_entry_d j v zξ → (M.mem u aν ↔ M.mem v aξ)) :
    Ev_image_d (kp_pair_l (ZF.modelsKP Z)) ψ aν aξ := by
  intro v
  constructor
  · intro hv
    obtain_dep ⟨j, hj, hjv⟩ := ontoξ v (haξ.2 v hv).1
    obtain_dep ⟨u, _, hju⟩ := hZν.2.1 j hj
    exact ⟨u, (atom j u v hju hjv).mpr hv, row j u v hju hjv⟩
  · rintro ⟨u, hu, huv⟩
    obtain_dep ⟨j, hj, hju⟩ := ontoν u (haν.2 u hu).1
    obtain_dep ⟨v', _, hjv'⟩ := hZξ.2.1 j hj
    have hEq := hψ.2 u v' v (row j u v' hju hjv') huv
    exact hEq ▸ (atom j u v' hju hjv').mp hu

/-- Read the common `S₃` bits at the two actual whole-set evaluations.
The subsequent agreement is on finite subsets of the earlier bound. -/
theoremₛ js_robust_original_finite_support_membership_transfer_l
    {ω Uξ βξ aξ aν cutoff Yξ Yν Xν n i pattern : M.Domain}
    (haξ : Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP Z)) ω Uξ βξ aξ)
    (cutoffBound : M.MemberSubset βξ cutoff)
    (earlierPattern : M.mem aξ Yξ ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) n i pattern)
    (laterPattern : M.mem aν Yν ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) n i pattern)
    (agree : ∀ a, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω a → M.MemberSubset a cutoff → (M.mem a Yξ ↔ M.mem a Xν)) :
    M.mem aν Yν ↔ M.mem aξ Xν := by
  have sub : M.MemberSubset aξ cutoff := fun x hx => cutoffBound x (haξ.2 x hx).2
  exact laterPattern.trans (earlierPattern.symm.trans (agree aξ haξ.1 sub))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
