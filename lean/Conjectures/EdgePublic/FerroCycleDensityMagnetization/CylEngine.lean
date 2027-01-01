import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Base

noncomputable section
namespace FTOD.CD
open Matrix Finset NormedSpace Equiv
open scoped Classical
open scoped Matrix.Norms.L2Operator

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

private def leftMove (u : Perm A) : FSM.Mat (Perm A) :=
  fun x y => if u * y = x then 1 else 0

private theorem leftMove_mul (u v : Perm A) : leftMove u * leftMove v = leftMove (u*v) := by
  ext x y
  simp only [Matrix.mul_apply, leftMove, mul_ite, mul_one, mul_zero, sum_ite_eq,mem_univ,
    ite_true, mul_assoc]

private theorem leftMove_sum (τ : I → Perm A) (n : ℕ) :
    ∑ p : Fin n → I, leftMove (FSM.net τ p) = (∑ i, leftMove (τ i))^n := by
  induction n with
  | zero =>
    ext a b
    simp [FSM.net, leftMove, Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type]
    simp only [FSM.snoc, ← leftMove_mul, ← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, pow_succ']

private theorem leftMove_exp (τ : I → Perm A) (g : ℝ) (x y : Perm A) :
    exp (g • ∑ i, leftMove (τ i)) x y = FSM.ww τ g (x*y⁻¹) := by
  let M := g • ∑ i, leftMove (τ i)
  have h : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • M^n) (exp M) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) M).hasSum
  have he := Pi.hasSum.mp (Pi.hasSum.mp h x) y
  refine he.tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [show M^n = g^n • (∑ i, leftMove (τ i))^n from smul_pow _ _ _,
    ← leftMove_sum]
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,leftMove,
    ← eq_mul_inv_iff_mul_eq]
  ring

private def entry (x : Perm A) : FSM.Mat (Perm A) →ₗ[ℝ] ℝ where
  toFun B := B x 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ww_right (τ : I → Perm A) (g : ℝ) (x : Perm A) :
    HasDerivAt (fun t => FSM.ww τ t x) (∑ i, FSM.ww τ g (x * (τ i)⁻¹)) g := by
  let M := ∑ i, leftMove (τ i)
  have h := (entry x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt g
    (hasDerivAt_exp_smul_const M g)
  change HasDerivAt (fun t => exp (t • M) x 1) ((exp (g • M) * M) x 1) g at h
  have he : (exp (g • M) * M) x 1 = ∑ i, FSM.ww τ g (x * (τ i)⁻¹) := by
    rw [show exp (g • M) * M = ∑ i, exp (g • M) * leftMove (τ i) from Matrix.mul_sum _ _ _,
      Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, leftMove, mul_one, mul_ite, mul_zero, sum_ite_eq,mem_univ,ite_true]
    exact leftMove_exp τ _ _ _
  rw [he] at h
  simpa only [M,leftMove_exp,inv_one,mul_one] using h

private theorem ww_left (τ : I → Perm A) (g : ℝ) (x : Perm A) :
    HasDerivAt (fun t => FSM.ww τ t x) (∑ i, FSM.ww τ g ((τ i)⁻¹ * x)) g := by
  let M := ∑ i, leftMove (τ i)
  have h := (entry x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt g
    (hasDerivAt_exp_smul_const' M g)
  change HasDerivAt (fun t => exp (t • M) x 1) ((M * exp (g • M)) x 1) g at h
  have he : (M * exp (g • M)) x 1 = ∑ i, FSM.ww τ g ((τ i)⁻¹ * x) := by
    rw [show M * exp (g • M) = ∑ i, leftMove (τ i) * exp (g • M) from Matrix.sum_mul _ _ _,
      Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, leftMove, ← eq_inv_mul_iff_mul_eq, ite_mul, one_mul, zero_mul,
      sum_ite_eq',mem_univ,ite_true]
    simpa only [inv_one,mul_one] using leftMove_exp τ g ((τ i)⁻¹ * x) 1
  rw [he] at h
  simpa only [M,leftMove_exp,inv_one,mul_one] using h

open Clock
variable {l : ℕ}

def bridge (β : ℝ) (K : G l → G l → ℝ) (t : ℝ) : ℝ :=
  (∑ x, ∑ y, FSM.ww (tau l) t x * FSM.ww (tau l) (β/2-t) y * K x y) / part l β 0

theorem bridge_deriv (β : ℝ) (K : G l → G l → ℝ) (t : ℝ) :
    HasDerivAt (bridge β K)
      (∑ e, (bridge β (fun x y => K (x * tau l e) y) t -
        bridge β (fun x y => K x (tau l e * y)) t)) t := by
  have hh (x y : G l) := ((ww_right (tau l) t x).mul
    ((ww_left (tau l) (β/2-t) y).comp t ((hasDerivAt_id' t).const_sub (β/2)))).mul_const (K x y)
  have hd := (HasDerivAt.fun_sum (u:=univ) fun x _ =>
    HasDerivAt.fun_sum (u:=univ) fun y _ => hh x y).div_const (part l β 0)
  refine hd.congr_deriv ?_
  simp only [Function.comp_apply,mul_neg,mul_one,← sub_eq_add_neg,sub_mul,Finset.mul_sum,
    Finset.sum_mul,Finset.sum_sub_distrib,bridge,← Finset.sum_div,← sub_div]
  congr 1
  have shift (F : G l → G l → Edge l → ℝ) :
      (∑ x, ∑ y, ∑ e, F x y e) = ∑ e, ∑ x, ∑ y, F x y e := by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun e x => ∑ y, F x y e)]
    exact sum_congr rfl fun _ _ => sum_comm
  congr 1
  · rw [shift]
    refine sum_congr rfl fun e _ => ?_
    refine (Fintype.sum_equiv (Equiv.mulRight (tau l e)) _ _ fun x => ?_).symm
    simp only [Equiv.coe_mulRight,mul_inv_cancel_right]
  · rw [shift]
    refine sum_congr rfl fun e _ => sum_congr rfl fun x _ => ?_
    refine (Fintype.sum_equiv (Equiv.mulLeft (tau l e)) _ _ fun y => ?_).symm
    simp only [Equiv.coe_mulLeft,inv_mul_cancel_left]

theorem bridge_smooth (β : ℝ) (K : G l → G l → ℝ) (n : ℕ) :
    ContDiff ℝ n (bridge β K) := by
  induction n generalizing K with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (bridge_deriv β K t).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (bridge_deriv β K t).differentiableAt,by simp,?_⟩
    rw [funext fun t => (bridge_deriv β K t).deriv]
    exact ContDiff.sum fun e _ => (ih _).sub (ih _)

theorem rotate (a b : G l) : weight 0 (a*b) = weight 0 (b*a) := by
  rw [weight_zero,weight_zero,← FSM.f0_conj _ a (b*a),← mul_assoc,mul_inv_cancel_right]

theorem perm_weight (p : List (Z × Z)) (x : G l) :
    weight 0 (x * perm l p) ≤ (2:ℝ)^p.length * weight 0 x := by
  induction p generalizing x with
  | nil => simp [perm]
  | cons a p ih =>
    rw [show perm l (a::p) = swap (md l a.1) (md l a.2) * perm l p by simp [perm],
      ← mul_assoc,List.length_cons,pow_succ,mul_assoc ((2:ℝ)^p.length)]
    exact (ih (x * swap (md l a.1) (md l a.2))).trans (mul_le_mul_of_nonneg_left
      (weight_swap_le 0 x _ _) (by positivity))

variable {ι : Type}

def flow (β : ℝ) (f : (ι → X l) → ℝ) (y : ι → Z) (p : List (Z × Z)) :=
  bridge β (fun x a => f (x ∘ md l ∘ y) * weight 0 (a*x*perm l p))

theorem flow_zero (β : ℝ) (f : (ι → X l) → ℝ) (y : ι → Z) (p : List (Z × Z)) :
    flow β f y p 0 = f (md l ∘ y) * thermal l β (FSM.T (perm l p)) := by
  rw [flow,bridge,← markedTrace_const,markedTrace]
  rw [sum_eq_single_of_mem 1 (mem_univ _) (by
    intro a _ ha
    simp only [Clock.ww_zero,ite_eq_right ha,zero_mul,sum_const_zero])]
  simp only [Clock.ww_zero,ite_true,one_mul,sub_zero,mul_one]
  rw [Finset.sum_div,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h := weight_trace 0 (perm l p*a)
  rw [zero_smul,exp_zero,one_mul] at h
  change _ * (f (md l ∘ y) * weight 0 (a * perm l p)) / _ = _
  rw [rotate,FSM.T_mul,← h,markedCoeff]
  ring

theorem flow_end (β : ℝ) (f : (ι → X l) → ℝ) (y : ι → Z) :
    flow β f y [] (β/2) = av l β (fun σ => f (σ ∘ md l ∘ y)) := by
  rw [flow,bridge,av,total,FSM.tot_eq,sub_self]
  simp only [Clock.ww_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq', mem_univ,
    ite_true,one_mul,perm,List.map_nil,List.prod_nil]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem flow_bound {β t : ℝ} (hb : 0 < β) (ht : t ∈ Set.Icc 0 (β/2))
    {f : (ι → X l) → ℝ} (hf : ∀ v, |f v| ≤ 1) (y : ι → Z) (p : List (Z × Z)) :
    |flow β f y p t| ≤ (2:ℝ)^p.length := by
  have hs : part l β 0 = ∑ x, FSM.ww (tau l) t x * ∑ a,
      FSM.ww (tau l) (β/2-t) a * weight 0 (a*x) := by
    rw [← Clock.sum_add,sub_add_cancel,part,total,FSM.tot_eq]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [flow,bridge,abs_div,abs_of_pos (part_zero _ hb),div_le_iff₀ (part_zero _ hb),
    hs,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  have hx := FSM.ww_nonneg (tau l) ht.1 x
  have ha := FSM.ww_nonneg (tau l) (sub_nonneg.mpr ht.2) a
  rw [abs_mul,abs_of_nonneg (mul_nonneg hx ha), abs_mul, abs_of_pos (weight_pos _ _)]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (weight_pos _ _).le (hf _)).trans (perm_weight p _))
    (mul_nonneg hx ha)).trans_eq ?_
  ring

end FTOD.CD
