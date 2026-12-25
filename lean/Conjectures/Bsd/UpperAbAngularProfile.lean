import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1

/-
Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2
lean/OAI/NumberTheory/RankCircuits/Assembly/{Flats,Angular}.lean
SPDX-License-Identifier: Apache-2.0
Changes: use the project's existing definitions, replace source-specific
tactics with Mathlib tactics, and package the result as the frozen conjunction.
-/

noncomputable section
namespace GoldAirAngular

open Filter Real
open scoped Topology Matrix
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Assembly
open OAI.NumberTheory.RankCircuits.Assembly.Param
open Conjectures.Bsd.UpperAirBudgetV1.Chamber

theorem dsq_flat (r : ℝ) (g : (GL (Fin 2) ℝ)) (u v : Vec) :
    dsq r (flat g u) (flat g v) =
      ∑ i, (v.1 i-u.1 i)^2 + r/2*(v.2-u.2)^2 := by
  rw [dsq,flat,flat,row_ofRow,row_ofRow,SPD.dsq_flat]
  rfl

theorem chord_flat (g : (GL (Fin 2) ℝ)) (u v : Vec) (t) :
    (flat g u).chord (flat g v) t = flat g ((1-t) • u + t • v) := by
  rw [chord,flat,flat,row_ofRow,row_ofRow,SPD.chord_flat]
  rfl

theorem sum_two {i j : Fin 2} (h : i ≠ j) (f : Fin 2 → ℝ) :
    ∑ k, f k = f i + f j := by
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · contradiction
  · rfl
  · exact add_comm ..
  · contradiction

private theorem kill {g : (GL (Fin 2) ℝ)} {i j : Fin 2} (h : i ≠ j) (hj : g.val j 1 = 0) :
    ∃ a b θ, ∀ v : Fin 2 → ℝ,
      SPD.flat g v = SPD.hv (a + v j) (b + v i) θ := by
  let o := SPD.flat g 0
  refine ⟨o.logH, o.logV, o.theta, fun v => ?_⟩
  have entry (v : Fin 2 → ℝ) k :
      (SPD.flat g v).mat k 1 = g.val i k * exp (v i) * g.val i 1 := by
    rw [SPD.flat,SPD.mat_pull,SPD.mat_diagE,Matrix.mul_apply,sum_two h]
    simp [hj]
  have hv : (SPD.flat g v).logV = o.logV + v i := by
    apply exp_injective
    rw [exp_add,SPD.exp_logV,SPD.exp_logV,entry,entry]
    simp; ring
  have hh : (SPD.flat g v).logH = o.logH + v j := by
    rw [SPD.logH,SPD.logH,hv,SPD.logdet_flat,SPD.logdet_flat,sum_two h]
    simp; ring
  have ht : (SPD.flat g v).theta = o.theta := by
    rw [SPD.theta,SPD.theta,div_eq_div_iff (SPD.posDef _).diag_pos.ne'
      (SPD.posDef _).diag_pos.ne',entry,entry,entry,entry]
    ring
  rw [← hh,← hv,← ht,SPD.hv_coords]

theorem exists_flat_generic {p q : Param} (h : p.θ ≠ q.θ) :
    ∃ g, Generic g ∧ ∃ u v, p = flat g u ∧ q = flat g v := by
  obtain ⟨g,u,v,hu,hv⟩ := SPD.exists_flat p.row q.row
  have hp : p = ofRow (SPD.flat g u) p.c := by rw [← hu,ofRow_row]
  have hq : q = ofRow (SPD.flat g v) q.c := by rw [← hv,ofRow_row]
  refine ⟨g,?_,(u,p.c),(v,q.c),hp,hq⟩
  intro j hj
  obtain ⟨i,hi⟩ := exists_ne j
  obtain ⟨a,b,θ,hv⟩ := kill hi hj
  apply h
  rw [hp,hq,hv,hv]
  simp [ofRow]

theorem chart {g : (GL (Fin 2) ℝ)} (hg : Generic g) {i j : Fin 2} (h : i ≠ j) :
    ∃ k a b θ, ∀ v, ((flat g v).shear k).row.pull SPD.swapXY =
      SPD.hv (a+v.1 j) (b+v.1 i) θ := by
  let k := -(g.val j 0) / g.val j 1
  let G := g * (SPD.shear k * SPD.swapXY)
  have hG : G.val j 1 = 0 := by
    rw [show G.val = g.val * ((SPD.shear k).val * SPD.swapXY.val) from rfl,
        Matrix.mul_apply]
    simp [SPD.val_shear,SPD.swapXY,Fin.sum_univ_two]
    dsimp [k]
    field_simp [hg j]
    ring
  obtain ⟨a,b,θ,hv⟩ := kill h hG
  refine ⟨k,a,b,θ,fun v => ?_⟩
  rw [shear_row, SPD.pull_pull, flat, row_ofRow,SPD.pull_flat]
  exact hv _

theorem chart_J {r : ℝ} (hr : 0 < r) {g : (GL (Fin 2) ℝ)} (hg : Generic g) (i : Fin 2) :
    ∃ k c, ∀ v, log (J r ((flat g v).shear k)) = c + v.1 i + v.2 := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,a,b,θ,hv⟩ := chart hg (Ne.symm hj)
  refine ⟨k,log r + b, fun v => ?_⟩
  have h : ((flat g v).shear k).row.mat 0 0 = exp (b+v.1 i) := by
    simpa [SPD.mat_swap, SPD.mat_hv] using
      congrArg (fun row => row.mat 1 1) (hv v)
  apply exp_injective
  rw [exp_log (J_pos hr _),J,h,show ((flat g v).shear k).c = v.2 from rfl]
  simp only [exp_add,exp_log hr]
  ring


theorem run_eq (t) : run t = chord (y 0) diagTest t := by
  simp [run,chord,y,diagTest,row,SPD.chord_hv,ofRow]

variable {r : ℝ} {F : Param → Param → ℝ → ℝ}

private theorem speeds (u v : Vec) (hn : u.1 ≠ v.1)
    (hs : ∑ k, u.1 k = ∑ k, v.1 k) :
    ∃ i j, i ≠ j ∧ ∃ w > (0:ℝ), v.1 i-u.1 i = -w ∧ v.1 j-u.1 j = w := by
  obtain ⟨i,hi⟩ : ∃ i, u.1 i ≠ v.1 i := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := exists_ne i
  rw [sum_two hj,sum_two hj] at hs
  rcases hi.lt_or_gt with h|h
  · exact ⟨j,i,hj, v.1 i-u.1 i, by linarith, by linarith, rfl⟩
  · exact ⟨i,j,hj.symm, v.1 j-u.1 j, by linarith, by linarith, rfl⟩

private theorem hv_bound (a b θ : ℝ) :
    ∃ C, ∀ t ≥ (0:ℝ),
      (SPD.hv (a+t) (b-t) θ).dsq (SPD.hv t (-t) 0) ≤ C := by
  refine ⟨a^2 + b^2 + 2 * (exp ((b-a)/2) * θ^2), fun t ht => ?_⟩
  apply le_trans (SPD.dsq_hv_le ..)
  have e : exp ((b-t-(a+t)+-t-t)/2) ≤ exp ((b-a)/2) := exp_le_exp.mpr (by linarith)
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg θ)]

theorem parallel (r : ℝ) {p q : Param}
    (h : p.θ ≠ q.θ) (hc : p.c = q.c) (hd : p.row.logdet = q.row.logdet) :
    ∃ w > (0:ℝ), dsq r p q = 2 * w^2 ∧
      ∃ k C, ∀ t ≥ (0:ℝ), ρ r ((chord p q t).shear k) (run (t*w)) ≤ C := by
  obtain ⟨g,hg,u,v,rfl,rfl⟩ := exists_flat_generic h
  change u.2 = v.2 at hc
  simp only [flat,row_ofRow,SPD.logdet_flat,add_right_inj] at hd
  obtain ⟨i,j,hij,w,hw,hi,hj⟩ := speeds u v (fun he => h (by rw [Prod.ext he hc])) hd
  refine ⟨w,hw,?_,?_⟩
  · rw [dsq_flat,sum_two hij]
    rw [hi,hj,hc]
    ring
  obtain ⟨k,a,b,θ,hk⟩ := chart hg hij
  obtain ⟨C,hC⟩ := hv_bound (a+u.1 j) (b+u.1 i) θ
  refine ⟨k, √(C + r/2 * (0-u.2)^2), fun t ht => ?_⟩
  apply sqrt_le_sqrt
  rw [chord_flat,dsq,← SPD.dsq_pull _ _ SPD.swapXY,hk]
  have e : (run (t*w)).row.pull SPD.swapXY = SPD.hv (t*w) (-(t*w)) 0 := SPD.swap_hv_zero ..
  rw [e]
  apply add_le_add
  · refine le_of_eq_of_le ?_ (hC (t*w) (by positivity))
    congr 2 <;> simp <;> nlinarith [congrArg (fun z : ℝ => t * z) hi, congrArg (fun z : ℝ => t * z) hj]
  · change r/2 * (0-((1-t)*u.2+t*v.2))^2 ≤ _
    rw [show (1-t)*u.2+t*v.2 = u.2 by rw [hc]; ring]

theorem angular (P : Profile r F) {p q : Param}
    (h : p.θ ≠ q.θ) (hc : p.c = q.c) (hd : p.row.logdet = q.row.logdet) :
    ∃ w > (0:ℝ), dsq r p q = 2*w^2 ∧
      ∀ u, F p q (w*u) = w * F (y 0) diagTest u := by
  obtain ⟨w,hw,hpq,k,C,hC⟩ := parallel r h hc hd
  refine ⟨w,hw,hpq, fun u => ?_⟩
  by_contra hu
  have hp : 0 < |F p q (w*u) - w * F (y 0) diagTest u| := abs_pos.mpr (sub_ne_zero.mpr hu)
  obtain ⟨t,ht,htw,htc⟩ :=
    ((eventually_ge_atTop 1).and
      (((tendsto_id.atTop_mul_const hw).eventually (eventually_ge_atTop 1)).and
       ((tendsto_id.atTop_mul_const hp).eventually
        (eventually_gt_atTop (ρ r (p.shear k) (y 0) + C))))).exists
  dsimp at htw htc
  have hl := (P.lip (p.shear k) ((chord p q t).shear k) (y 0) (run (t*w)) (t*(w*u))).trans
    (add_le_add_right (hC t (by linarith)) _)
  rw [P.shear, P.stretch _ _ _ ht, run_eq, ←mul_assoc t w u, P.stretch _ _ _ htw] at hl
  apply (not_le_of_gt htc)
  rw [mul_assoc t w (F (y 0) diagTest u), ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ t by linarith)] at hl
  exact hl

theorem shear_lower (r : ℝ) (p : Param) (k) :
    (1-ρ r p (p.shear k)) * (2 * exp (p.v-p.h) * k^2) ≤ dsq r p (p.shear k) := by
  obtain ⟨w, hw, ht⟩ := SPD.dsq_via_cosh p.row (p.shear k).row 0
    (by simp [row, shear, SPD.logdet_hv])
  have hs : dsq r p (p.shear k) = 2 * w ^ 2 := by
    simp only [dsq, hw]
    simp [shear]
  have hk : exp (p.v-p.h)*k^2 = 2 * cosh |w| - 2 := by
    simp [row, shear, SPD.trace_ratio_hv] at ht
    rw [cosh_abs]
    linarith only [ht]
  have hu : |w| ≤ ρ r p (p.shear k) := by
    rw [ρ, hs]
    exact le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg w])
  have hpow : 2 * cosh |w| - 2 = (exp |w| - 1)^2 / exp |w| := by
    rw [cosh_eq, exp_neg]
    field_simp
    ring
  have hl : 1 - |w| ≤ (exp |w|)⁻¹ := by
    rw [← exp_neg]
    linarith only [add_one_le_exp (-|w|)]
  have he := exp_pos |w|
  have h1 : exp |w| - 1 ≤ |w| * exp |w| := by
    have h2 : (1 - |w|) * exp |w| ≤ 1 := by
      apply (le_div_iff₀ he).mp
      simpa only [one_div] using hl
    linarith
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp_iff.mpr (abs_nonneg w))) h1 2
  have ht' : exp (p.v-p.h)*k^2 ≤ exp |w| * w^2 := by
    rw [hk, hpow, div_le_iff₀ he]
    rw [mul_pow, sq_abs] at hsq
    linarith only [hsq]
  have hmul : (1 - ρ r p (p.shear k)) * (exp (p.v-p.h)*k^2) ≤ w^2 := by
    calc
      _ ≤ (exp |w|)⁻¹ * (exp (p.v-p.h)*k^2) :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith only [hu]) hl) (by positivity)
      _ ≤ (exp |w|)⁻¹ * (exp |w| * w^2) := by gcongr
      _ = _ := inv_mul_cancel_left₀ he.ne' _
  rw [hs]
  linarith only [hmul]

theorem shear_origin (r k : ℝ) :
    dsq r (y 0) ((y 0).shear k) ∈ Set.Icc (2*k^2 - 4*|k|^3) (2*k^2) := by
  have h := shear_lower r (y 0) k
  have u := dsq_shear_le r (y 0) k
  rw [show (y 0).v-(y 0).h = 0 by simp [y], exp_zero,mul_one] at h u
  refine ⟨?_,u⟩
  have l : ρ r (y 0) ((y 0).shear k) ≤ 2*|k| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, u.trans ?_⟩
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg k]
  have e := mul_le_mul_of_nonneg_right l (sq_nonneg k)
  rw [show |k|^3 = |k| * k^2 by rw [← sq_abs k]; ring]
  linarith only [h,e]

end GoldAirAngular
end

open GoldAirAngular

theorem Conjectures.Bsd.UpperAbAngularProfile : (Conjectures.Bsd.UpperAirBudgetV1.Chamber.AbAngularProfile) := by
  exact ⟨run_eq, fun r _ _ h hc hd => parallel r h hc hd,
    fun _ _ hF _ _ h hc hd => angular hF h hc hd, shear_lower, shear_origin⟩
