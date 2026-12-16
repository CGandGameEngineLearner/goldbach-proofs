module

public import EHP.HorizontalArgumentLoss
public import EHP.PhaseRootCount

@[expose] public section

noncomputable section

open Complex Polynomial Real Set
open scoped BigOperators

namespace EHP

theorem finite_product_norm_phase {ι:Type*} [Fintype ι] (z:ι→ℂ) :
    (∏ i,z i) = ((∏ i,‖z i‖:ℝ):ℂ)*
      Complex.exp (((∑ i,(z i).arg:ℝ):ℂ)*I) := by
  classical
  calc
    _ = ∏ i,((‖z i‖:ℝ):ℂ)*Complex.exp (((z i).arg:ℂ)*I) := by
      apply Finset.prod_congr rfl
      intro i _
      exact (Complex.norm_mul_exp_arg_mul_I (z i)).symm
    _ = (∏ i,((‖z i‖:ℝ):ℂ))*(∏ i,Complex.exp (((z i).arg:ℂ)*I)) :=
      Finset.prod_mul_distrib
    _ = _ := by
      rw [← Complex.exp_sum]
      push_cast
      rw [Finset.sum_mul]

theorem finite_product_im_phase {ι:Type*} [Fintype ι] (a:ℂ) (z:ι→ℂ) :
    (a*∏ i,z i).im=(‖a‖*∏ i,‖z i‖)*
      Real.sin (a.arg+∑ i,(z i).arg) := by
  have he : a*(∏ i,z i)=((‖a‖*(∏ i,‖z i‖):ℝ):ℂ)*
      Complex.exp (((a.arg+∑ i,(z i).arg:ℝ):ℂ)*I) := by
    rw [finite_product_norm_phase]
    conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I a]
    push_cast
    rw [add_mul,Complex.exp_add]
    ring
  rw [he]
  simp only [Complex.mul_im,ofReal_im,zero_mul,ofReal_re,add_zero,
    Complex.exp_ofReal_mul_I_im]

def horizontalProductPhase {ι:Type*} [Fintype ι] (a:ℂ) (ζ:ι→ℂ) (h x:ℝ) : ℝ :=
  a.arg+∑ i,horizontalRootArgument (ζ i) h x

theorem horizontalProductPhase_continuous {ι:Type*} [Fintype ι]
    (a:ℂ) (ζ:ι→ℂ) (h:ℝ) (hζ:∀ i,(ζ i).im≠h) :
    Continuous (horizontalProductPhase a ζ h) := by
  unfold horizontalProductPhase
  apply continuous_const.add
  exact continuous_finsetSum _ (fun i _ => horizontalRootArgument_continuous (ζ i) h (hζ i))

theorem horizontal_product_real_root_count {ι:Type*} [Fintype ι]
    (p:ℝ[X]) (hp:p≠0) (a:ℂ) (ζ:ι→ℂ) (h s:ℝ)
    (hs:0<s) (hh:0<h) (hζ:∀ i,(ζ i).im≠h)
    (heval:∀ x:ℝ,p.eval x=(a*∏ i,((x:ℂ)+(h:ℂ)*I-ζ i)).im) :
    (Fintype.card ι:ℝ)*(2/Real.pi)*Real.arctan (s/h)-
      (∑ i,‖ζ i‖)/s-2*(Finset.univ.filter (fun i => h<(ζ i).im)).card-1 ≤
      (realRootCountIn p (Icc (-s) s):ℝ) := by
  classical
  have hzeros (x:ℝ) (_hx:x∈Icc (-s) s)
      (hx:Real.sin (horizontalProductPhase a ζ h x)=0) : p.eval x=0 := by
    rw [heval,finite_product_im_phase]
    change (‖a‖*∏ i,‖(x:ℂ)+(h:ℂ)*I-ζ i‖)*
      Real.sin (horizontalProductPhase a ζ h x)=0
    rw [hx,mul_zero]
  have hcount:=real_root_count_of_phase p hp (horizontalProductPhase a ζ h)
    (-s) s (by linarith) (horizontalProductPhase_continuous a ζ h hζ).continuousOn hzeros
  have hloss:=Finset.sum_le_sum (fun i (_:i∈Finset.univ) =>
    horizontalRootArgument_loss (ζ i) s h hs hh (hζ i))
  have hind : (∑ i,(if h<(ζ i).im then 2*Real.pi else 0))=
      2*Real.pi*(Finset.univ.filter (fun i => h<(ζ i).im)).card := by
    rw [← Finset.sum_filter]
    simp
    ring
  have hnormsum : (∑ i,Real.pi*‖ζ i‖/s)=Real.pi*(∑ i,‖ζ i‖)/s := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hnormsum,hind] at hloss
  simp only [horizontalProductPhase,add_sub_add_left_eq_sub] at hcount
  have hh' : Real.pi*((Fintype.card ι:ℝ)*(2/Real.pi)*Real.arctan (s/h)-
      (∑ i,‖ζ i‖)/s-2*(Finset.univ.filter (fun i => h<(ζ i).im)).card-1) ≤
      Real.pi*(realRootCountIn p (Icc (-s) s):ℝ) := by
    have he : Real.pi*((Fintype.card ι:ℝ)*(2/Real.pi)*Real.arctan (s/h)-
        (∑ i,‖ζ i‖)/s-2*(Finset.univ.filter (fun i => h<(ζ i).im)).card-1) =
        (Fintype.card ι:ℝ)*(2*Real.arctan (s/h))-
          Real.pi*(∑ i,‖ζ i‖)/s-
          2*Real.pi*(Finset.univ.filter (fun i => h<(ζ i).im)).card-Real.pi := by
      field_simp [Real.pi_ne_zero]
    rw [he]
    nlinarith only [hloss,hcount]
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp hh'

end EHP
