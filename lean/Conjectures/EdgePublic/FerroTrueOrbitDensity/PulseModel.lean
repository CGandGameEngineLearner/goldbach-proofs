import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseMove
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseGrowth

noncomputable section
namespace FTOD.Pulse
open NormedSpace
open scoped Matrix.Norms.L2Operator Classical

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem exp_left (U v : A) : exp (ContinuousLinearMap.mul ℝ A U) v = exp U * v := by
  let L := ContinuousLinearMap.mul ℝ A U
  have h (j : ℕ) : (L^j) v = U^j*v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_assoc]
      rfl
  have hs := (ContinuousLinearMap.apply ℝ A v).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) L)
  apply hs.unique
  apply ((exp_series_hasSum_exp' (𝕂 := ℝ) U).mul_right v).congr_fun
  intro j
  rw [ContinuousLinearMap.apply_apply,smul_apply,h,smul_mul_assoc]

theorem exp_right (W v : A) : exp ((ContinuousLinearMap.mul ℝ A).flip W) v = v * exp W := by
  let L := (ContinuousLinearMap.mul ℝ A).flip W
  have h (j : ℕ) : (L^j) v = v*W^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,pow_succ,← mul_assoc]
      rfl
  have hs := (ContinuousLinearMap.apply ℝ A v).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) L)
  apply hs.unique
  apply ((exp_series_hasSum_exp' (𝕂 := ℝ) W).mul_left v).congr_fun
  intro j
  rw [ContinuousLinearMap.apply_apply,smul_apply,h,mul_smul_comm]

def both (U W : A) := ContinuousLinearMap.mul ℝ A U + (ContinuousLinearMap.mul ℝ A).flip W

theorem exp_both (U W v : A) (s : ℝ) :
    HasSum (fun j : ℕ => (s^j*((j.factorial:ℝ)⁻¹)) • ((both U W)^j) v)
      (exp (s • U) * v * exp (s • W)) := by
  have hc : Commute (ContinuousLinearMap.mul ℝ A (s • U))
      ((ContinuousLinearMap.mul ℝ A).flip (s • W)) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (mul_assoc _ x _).symm
  have ha := exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)
  have he : exp (s • both U W) v = exp (s • U) * v * exp (s • W) := by
    rw [both,smul_add,← map_smul,← map_smul,ha,mul_apply_eq_comp,
      exp_left,exp_right,mul_assoc]
  rw [← he]
  apply ((ContinuousLinearMap.apply ℝ A v).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) (s • both U W))).congr_fun
  intro j
  rw [ContinuousLinearMap.apply_apply,smul_pow,smul_apply,
    smul_apply,smul_smul,mul_comm]

end

variable {r : ℕ} {P Q : Op (Loc r)} {U W A B : Fam r}
  {F : Obs r (Box r)} {s : ℝ}

def Split (P : Op (Loc r)) (U W : Fam r) : Prop :=
  ∀ v : Loc r, (P v).val = U * v.val + v.val * W

def Model (F : Obs r (Box r)) (A B : Fam r) : Prop :=
  ∀ (v : Loc r) (l : ℕ), read r l (F v) = A l * v.val l * B l

theorem Split.pow (h : Split P U W) (v : Loc r) (l j : ℕ) :
    ((P^j) v).val l = ((both (U l) (W l))^j) (v.val l) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h,
      Pi.add_apply,Pi.mul_apply,Pi.mul_apply,ih]
    rfl

def heat (s : ℝ) (U : Fam r) : Fam r := fun l => exp (s • U l)

theorem Model.shift (hm : Model F A B) (hs : Split P U W) (hg : Good F P s) :
    Model (move F P s) (A * heat s U) (heat s W * B) := by
  intro v l
  have he := (((exp_both (U l) (W l) (v.val l) s).mul_left (A l)).mul_right (B l))
  apply ((read r l).hasSum (hg.sum v)).unique
  simp only [Pi.mul_apply,heat,mul_assoc] at he ⊢
  apply he.congr_fun
  intro j
  rw [item,map_smul,hm _ _,hs.pow]
  simp only [mul_smul_comm,smul_mul_assoc,mul_assoc]

theorem embed_model : Model (embed r) 1 1 := by
  intro v l
  simp [read_embed]

theorem split_ad (g : ℝ) : Split (ad g) (hh r g) (-(hh r g)) := by
  intro v
  change hh r g * v.val - v.val * hh r g = _
  rw [mul_neg,sub_eq_add_neg]

theorem split_left (p : Pair r) : Split (left p) (sw p) 0 := by
  intro v
  rw [mul_zero,add_zero]
  rfl

theorem Split.add (h : Split P U W) (k : Split Q A B) : Split (P+Q) (U+A) (W+B) := by
  intro v
  rw [LinearMap.add_apply,Subalgebra.coe_add,h,k,add_mul,mul_add]
  abel

theorem Split.neg (h : Split P U W) : Split (-P) (-U) (-W) := by
  intro v
  rw [LinearMap.neg_apply,Subalgebra.coe_neg,h,neg_mul,mul_neg,neg_add]

set_option synthInstance.maxHeartbeats 100000 in
theorem Split.scale (h : Split P U W) (c : ℝ) : Split (show Op (Loc r) from c • P) (c • U) (c • W) := by
  intro v
  rw [LinearMap.smul_apply,Subalgebra.coe_smul,h,smul_mul_assoc,mul_smul_comm,smul_add]

end FTOD.Pulse
