import Mathlib
import Conjectures.Bsd.ClosureUpperPorEchoV1

open Conjectures.Bsd.UpperPorEchoV1.Por

theorem Conjectures.Bsd.UpperPorRefundAlgebra : (Conjectures.Bsd.UpperPorEchoV1.Por.PePorRefundDiamond) := by
  constructor
  · intro L M N _ _ _ dimL dimM dimN hL hM hN hmod f g Kcomp hKcomp U V K₁ K₂
    have hinf_uv : f.img (U ⊓ V) ≤ f.img U ⊓ f.img V :=
      le_inf (f.mono inf_le_left) (f.mono inf_le_right)
    have h1 : latRefund dimL f.ker U V = latRefund dimL f.ker U (V ⊓ f.ker) := by
      unfold latRefund latLeak
      have hEq : (U ⊓ f.ker) ⊓ V = (U ⊓ f.ker) ⊓ (V ⊓ f.ker) := by
        apply le_antisymm
        · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))
        · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
      rw [hEq]
    have h2 : latLeak dimL U V - latRefund dimL f.ker U V =
        dimM (f.img U) - dimM (f.img (U ⊓ V)) := by
      unfold latRefund latLeak
      have hcomm : (U ⊓ f.ker) ⊓ V = (U ⊓ V) ⊓ f.ker := inf_right_comm U f.ker V
      rw [hcomm]
      have hU := f.dim_eq U
      have hUV := f.dim_eq (U ⊓ V)
      linarith
    have h4 : latLeak dimM (f.img U) (f.img V) + latRefund dimL f.ker U V ≤ latLeak dimL U V := by
      have hle : dimM (f.img (U ⊓ V)) ≤ dimM (f.img U ⊓ f.img V) := hM hinf_uv
      unfold latLeak at h2 ⊢
      linarith
    have h5 : latLeak dimM (f.img U) (f.img V) - latRefund dimM g.ker (f.img U) (f.img V) ≤
        latLeak dimL U V - latRefund dimL Kcomp U V := by
      unfold latRefund latLeak
      have hcommM : (f.img U ⊓ g.ker) ⊓ f.img V = (f.img U ⊓ f.img V) ⊓ g.ker :=
        inf_right_comm (f.img U) g.ker (f.img V)
      have hcommL : (U ⊓ Kcomp) ⊓ V = (U ⊓ V) ⊓ Kcomp := inf_right_comm U Kcomp V
      rw [hcommM, hcommL]
      have hgU := g.dim_eq (f.img U)
      have hgUV := g.dim_eq (f.img U ⊓ f.img V)
      have hKU := hKcomp U
      have hKUV := hKcomp (U ⊓ V)
      have hNle : dimN (g.img (f.img (U ⊓ V))) ≤ dimN (g.img (f.img U ⊓ f.img V)) :=
        hN (g.mono hinf_uv)
      linarith
    have h6 : latRefund dimL f.ker U V + latRefund dimM g.ker (f.img U) (f.img V) ≤
        latRefund dimL Kcomp U V := by
      unfold latRefund latLeak
      have hcomm1 : (U ⊓ f.ker) ⊓ V = (U ⊓ V) ⊓ f.ker := inf_right_comm U f.ker V
      have hcomm2 : (f.img U ⊓ g.ker) ⊓ f.img V = (f.img U ⊓ f.img V) ⊓ g.ker :=
        inf_right_comm (f.img U) g.ker (f.img V)
      have hcomm3 : (U ⊓ Kcomp) ⊓ V = (U ⊓ V) ⊓ Kcomp := inf_right_comm U Kcomp V
      rw [hcomm1, hcomm2, hcomm3]
      have hfU := f.dim_eq U
      have hfUV := f.dim_eq (U ⊓ V)
      have hgU := g.dim_eq (f.img U)
      have hgUV := g.dim_eq (f.img (U ⊓ V))
      have hKU := hKcomp U
      have hKUV := hKcomp (U ⊓ V)
      have hMle : dimM (f.img (U ⊓ V) ⊓ g.ker) ≤ dimM ((f.img U ⊓ f.img V) ⊓ g.ker) :=
        hM (inf_le_inf_right g.ker hinf_uv)
      linarith
    have h7 : K₁ ≤ K₂ → latRefund dimL K₁ U V ≤ latRefund dimL K₂ U V := by
      intro hK
      unfold latRefund latLeak
      have hleK : U ⊓ K₁ ≤ U ⊓ K₂ := inf_le_inf_left U hK
      have hsup : (U ⊓ K₁) ⊔ ((U ⊓ K₂) ⊓ V) ≤ U ⊓ K₂ := sup_le hleK inf_le_left
      have hinf : (U ⊓ K₁) ⊓ ((U ⊓ K₂) ⊓ V) = (U ⊓ K₁) ⊓ V := by
        apply le_antisymm
        · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
        · exact le_inf inf_le_left (le_inf (inf_le_left.trans hleK) inf_le_right)
      have hm := hmod (U ⊓ K₁) ((U ⊓ K₂) ⊓ V)
      rw [hinf] at hm
      have hdim_sup : dimL ((U ⊓ K₁) ⊔ ((U ⊓ K₂) ⊓ V)) ≤ dimL (U ⊓ K₂) := hL hsup
      linarith
    exact ⟨h1, h2, hinf_uv, h4, h5, h6, h7⟩
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2
    linarith [h2 h1]
