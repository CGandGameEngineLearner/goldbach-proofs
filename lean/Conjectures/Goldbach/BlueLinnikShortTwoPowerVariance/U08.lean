import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U07
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger008 for the common LinnikFiveUnconditional environment.

/- HighBox -/
section
namespace Linnik2.Skew.High
open Linnik2.Skew.Prefix.Lines
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private theorem quotient_shift {g : ℕ} {h : ℤ}
    (hg : 1 ≤ g) (hh : h ≠ 0)
    (hgh : (g:ℤ) ∣ h) :
    h/g ≠ 0 ∧ (h/g).natAbs ≤ h.natAbs := by
  have he := Int.mul_ediv_cancel' hgh
  have he' : h.natAbs = g * (h/g).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs he.symm
  refine ⟨fun hz => hh (by rw [← he, hz, mul_zero]), ?_⟩
  exact_mod_cast (show (h/g).natAbs ≤ h.natAbs by rw [he']; exact Nat.le_mul_of_pos_left _ hg)

private theorem combine_real {X C D K : ℝ} (hX : 1 ≤ X) (hD : 1 ≤ D) :
    8*D + 2368*C*(X^(0.000001:ℝ))^2*(K*X^(-(0.00002:ℝ)))*X +
      2368*C*(X^(0.000001:ℝ))^2*(K*X^(-(0.00002:ℝ)))*X ≤
      (8*D + 4736*C*K)*X^(0.999982:ℝ) := by
  have hp : 0 < X := by linarith
  have he : (X^(0.000001:ℝ))^2*X^(-(0.00002:ℝ))*X = X^(0.999982:ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add_one hp.ne',
      show (0.000001:ℝ)*((2:ℕ):ℝ) + -0.00002 + 1 = 0.999982 by norm_num]
  have hh : 8*D ≤ 8*D*X^(0.999982:ℝ) := le_mul_of_one_le_right
    (by linarith) (Real.one_le_rpow hX (by norm_num))
  calc
    _ = 8*D + (4736*C*K)*((X^(0.000001:ℝ))^2*X^(-(0.00002:ℝ))*X) := by ring
    _ ≤ _ := by rw [he, add_mul]; exact add_le_add_left hh _

private theorem triangle {x y z : ℂ} :
    ‖x‖ ≤ ‖x-y-z‖ + ‖y‖ + ‖z‖ := by
  calc
    _ = ‖(x-y-z)+y+z‖ := by congr 1; abel
    _ ≤ ‖(x-y-z)+y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left (norm_add_le _ _) _

private theorem volume_all {X g Q V U : ℕ} (hX : 1 ≤ X)
    (hq : (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.6248:ℝ))
    (hu : (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.6248:ℝ)) (hg : 1 ≤ g) :
    (g:ℝ)*Q*V*U ≤ 8*(X:ℝ)^2 := by
  have hxp : (X:ℝ)^(0.6248:ℝ) ≤ X :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast hX) (by norm_num)
  calc
    _ = (Q:ℝ)*g * (U*V*1) := by ring
    _ ≤ (Q:ℝ)*g * (U*V*g) := by gcongr; exact_mod_cast hg
    _ ≤ (2*(X:ℝ)^(0.6248:ℝ)) * (4*(X:ℝ)^(0.6248:ℝ)) := by gcongr
    _ ≤ (2*(X:ℝ))*(4*X) := by gcongr
    _ = _ := by ring

theorem ordered_box (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {g Q V U : ℕ},
      h ≠ 0 → h.natAbs ≤ X → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) → (g:ℤ) ∣ h →
      1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.6248:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.6248:ℝ) →
      (Q:ℝ)*V*g ≤ 4*(X:ℝ)^(0.9998:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      (Q:ℝ)^3*(U:ℝ)^3*V*(g:ℝ)^3 ≤ 128*(X:ℝ)^(2.9989:ℝ) →
      (Q:ℝ)*(U:ℝ)^4*V*(g:ℝ)^2 ≤ 64*(X:ℝ)^(1.9998:ℝ) →
      Blocked (err w X h) g Q V U (C * (X:ℝ)^(0.999982:ℝ)) := by
  obtain ⟨C,hC,hamp⟩ := amp_smooth w
  obtain ⟨D,hD,herr⟩ := block_compare w
  obtain ⟨K,hK,hk⟩ := Linnik2.Skew.Prefix.Cedar.line_saving
  have hc : 0 < C := by linarith
  have hd : 0 < D := by linarith
  refine ⟨8*D + 4736*C*K, by positivity, ?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hlin hX
  intro h g Q V U hh hhs hA hgh hg hQ hV hU hUV hq hu hsl hv hcc hdd α β γ hα hβ hγ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hs : |(h:ℝ)/X| ≤ 1 := by
    rw [abs_div,Nat.abs_cast,div_le_one (by positivity)]
    have he : |(h:ℝ)| = (h.natAbs:ℝ) := by
      rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
    exact he.le.trans (by exact_mod_cast hhs)
  obtain ⟨ha,han⟩ := quotient_shift hg hh hgh
  have hA' := (Nat.cast_le.mpr han : ((h/g).natAbs:ℝ) ≤ h.natAbs).trans hA
  have ep := hlin hQ hV hU hg hUV hq ha (han.trans hhs) hsl hv hA' hcc hdd
  have em := hlin hQ hV hU hg hUV hq (neg_ne_zero.mpr ha)
    (by simpa only [Int.natAbs_neg] using han.trans hhs)
    hsl hv
    (by simpa only [Int.natAbs_neg] using hA') hcc hdd
  have ht : 1 ≤ (X:ℝ)^(0.000001:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hH := truncation_le (Q := Q) (V := V) (U := U) (g := g) hX
  obtain ⟨G,hG⟩ := hamp _ hs
  have hpos := smooth_shell hg hQ hV hU ht hH (by positivity) ep
    α β γ hα hβ hγ hC hG
  have hneg := smooth_shell hg hQ hV hU ht hH (by positivity) em
    α β γ hα hβ hγ hC hG.flip
  have hc' := herr hX hg hQ hV hU hgh (volume_all hX hq hu hg) α β γ hα hβ hγ
  exact (triangle.trans (add_le_add (add_le_add hc' hpos) hneg)).trans (combine_real hx hD)

theorem swap_box {F : ℕ → ℕ → ℂ} {g Q V U : ℕ} {Y : ℝ}
    (h : Blocked F g Q U V Y) : Blocked F g Q V U Y := by
  intro α β γ hα hβ hγ
  refine le_trans (le_of_eq ?_) (h α γ β hα hγ hβ)
  congr 1
  unfold block
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rw [mul_comm d b]
  ring


end
end Linnik2.Skew.High

end

/- HighBands -/
section
namespace Linnik2.Skew.High
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
structure Range (X : ℕ) (h : ℤ) (L R S : ℕ) : Prop where
  pos : h ≠ 0
  shift : h.natAbs ≤ X
  small : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)
  left : L ≤ X
  right : R ≤ X
  short : S ≤ R
  level : (L:ℝ) ≤ (X:ℝ)^(0.6248:ℝ)
  area : (S:ℝ)*R ≤ (X:ℝ)^(0.6248:ℝ)
  slope : (L:ℝ)*R ≤ (X:ℝ)^(0.9998:ℝ)
  cube : (L:ℝ)^3*(S:ℝ)^3*R ≤ (X:ℝ)^(2.9989:ℝ)
  fourth : (L:ℝ)*(S:ℝ)^4*R ≤ (X:ℝ)^(1.9998:ℝ)
  volume : (S:ℝ)*(R:ℝ)^2 ≤ (X:ℝ)^(0.9998:ℝ)
  face : (S:ℝ)*L ≤ (X:ℝ)^(0.9998:ℝ)


private theorem div_band {u v n : ℕ} (hu : u ≤ 2*(n/v)) : u*v ≤ 2*n := by
  calc
    _ ≤ 2*(n/v)*v := Nat.mul_le_mul_right _ hu
    _ = 2*(v*(n/v)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le n v)

lemma bands {X L R S g t Q U V : ℕ} {h : ℤ}
    (r : Range X h L R S) (ht : t ∣ g)
    (hq : Q ≤ 2*(L/g)) (hv : V ≤ 2*(R/t)) (hu : U ≤ 2*(S/(g/t))) :
    (Q:ℝ)*g ≤ 2*(L:ℝ) ∧ (U:ℝ)*V*g ≤ 4*(S:ℝ)*R ∧
    (U:ℝ) ≤ 2*(R:ℝ) ∧ (V:ℝ) ≤ 2*(R:ℝ) := by
  have u : U ≤ 2*R := hu.trans
    (Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans r.short))
  have v : V ≤ 2*R := hv.trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  have p : U*V*g ≤ 4*S*R := by
    calc
      _ = U*V*(g/t*t) := by rw [Nat.div_mul_cancel ht]
      _ = U*(g/t)*(V*t) := by ring
      _ ≤ (2*S)*(2*R) := Nat.mul_le_mul (div_band hu) (div_band hv)
      _ = _ := by ring
  exact ⟨by exact_mod_cast div_band hq, by exact_mod_cast p,
    by exact_mod_cast u, by exact_mod_cast v⟩

lemma Range.costs {X L R S g Q U V : ℕ} {h : ℤ}
    (r : Range X h L R S)
    (hq : (Q:ℝ)*g ≤ 2*(L:ℝ)) (hp : (U:ℝ)*V*g ≤ 4*(S:ℝ)*R)
    (hu : (U:ℝ) ≤ 2*(S:ℝ)) (hv : (V:ℝ) ≤ 2*(R:ℝ)) :
    (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.6248:ℝ) ∧
    (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.6248:ℝ) ∧
    (Q:ℝ)*V*g ≤ 4*(X:ℝ)^(0.9998:ℝ) ∧
    (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) ∧
    (Q:ℝ)^3*(U:ℝ)^3*V*(g:ℝ)^3 ≤ 128*(X:ℝ)^(2.9989:ℝ) ∧
    (Q:ℝ)*(U:ℝ)^4*V*(g:ℝ)^2 ≤ 64*(X:ℝ)^(1.9998:ℝ) := by
  refine ⟨hq.trans (mul_le_mul_of_nonneg_left r.level (by norm_num)),?_,?_,?_,?_,?_⟩
  · rw [mul_assoc (4:ℝ)] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left r.area (by norm_num))
  · have hm : (Q:ℝ)*V*g ≤ 4*((L:ℝ)*R) :=
      (by rw [mul_right_comm]; exact
        (mul_le_mul hq hv (by positivity) (by positivity)).trans_eq (by ring))
    exact hm.trans (mul_le_mul_of_nonneg_left r.slope (by norm_num))
  · have hpv := mul_le_mul hp hv (by positivity) (by positivity)
    rw [show (U:ℝ)*(V:ℝ)^2*g = (U:ℝ)*V*g*V by ring]
    exact hpv.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left r.volume (by norm_num)))
  · calc
      _ = ((Q:ℝ)*g)^3*(U:ℝ)^3*V := by ring
      _ ≤ (2*(L:ℝ))^3*(2*(S:ℝ))^3*(2*(R:ℝ)) := by gcongr
      _ = 128*((L:ℝ)^3*(S:ℝ)^3*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r.cube (by norm_num)
  · calc
      _ = ((Q:ℝ)*g)*((U:ℝ)*V*g)*(U:ℝ)^3 := by ring
      _ ≤ (2*(L:ℝ))*(4*(S:ℝ)*R)*(2*(S:ℝ))^3 := by gcongr
      _ = 64*((L:ℝ)*(S:ℝ)^4*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r.fourth (by norm_num)

end
end Linnik2.Skew.High

end

/- HighRect -/
section
namespace Linnik2.Skew.High
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open MeasureTheory
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private theorem log_loss :
    ∀ᶠ X : ℕ in atTop, ((Nat.log 2 X : ℝ)+2)^3 ≤ 64 * (X:ℝ)^(0.000002:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.000002)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hl.eventually_ge_atTop 1,
    hh.eventually_lt_const zero_lt_one] with X hX hlog hlim
  simp only [Function.comp_apply, Real.rpow_natCast] at hlim
  have hu : Real.log X ^ 3 ≤ (X:ℝ)^(0.000002:ℝ) :=
    ((div_lt_one (by positivity)).mp hlim).le
  have hb : (2:ℝ)^Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hp := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hp
  have hn : (Nat.log 2 X:ℝ)+2 ≤ 4*Real.log X := by
    have hm := mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (Nat.log 2 X))
    change 1 ≤ Real.log X at hlog
    linarith only [hp,hm,hlog]
  calc
    _ ≤ (4*Real.log X)^3 := pow_le_pow_left₀ (by positivity) hn _
    _ = 64*Real.log X^3 := by ring
    _ ≤ _ := by gcongr

private theorem exponent_cost {X n : ℕ} {C D : ℝ} (hX : 1 ≤ X) (hC : 0 < C) (hD : 0 < D)
    (ht : (n:ℝ) ≤ D*(X:ℝ)^(0.000003:ℝ))
    (hl : ((Nat.log 2 X : ℝ)+2)^3 ≤ 64 * (X:ℝ)^(0.000002:ℝ)) :
    (n:ℝ)^2 * (((Nat.log 2 X : ℝ)+2)^3 * (C * (X:ℝ)^(0.999982:ℝ))) ≤
      D^2 * 64 * C * (X:ℝ)^(0.99999:ℝ) := by
  have hx : (0:ℝ) < X := by positivity
  calc
    _ ≤ (D*(X:ℝ)^(0.000003:ℝ))^2 * (64*(X:ℝ)^(0.000002:ℝ) * (C*(X:ℝ)^(0.999982:ℝ))) := by
      gcongr
    _ = D^2 * 64 * C * (((X:ℝ)^(0.000003:ℝ))^2 * (X:ℝ)^(0.000002:ℝ) *
      (X:ℝ)^(0.999982:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
        show (0.000003:ℝ)*((2:ℕ):ℝ)+0.000002+0.999982 = 0.99999 by norm_num]

theorem rect_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S → RectBound (err w X h) L R S (C * (X:ℝ)^(0.99999:ℝ)) := by
  obtain ⟨C,hC,hbox⟩ := ordered_box w
  obtain ⟨D,hD,hd⟩ := InverseCompletion.farey_divisors_card_le_rpow 0.000003 (by norm_num)
  have hD0 : 0 < D := by linarith
  refine ⟨D^2*64*C, by positivity, ?_⟩
  filter_upwards [hbox,log_loss,eventually_ge_atTop 1] with X he hlog hX
  intro h L R S r
  have hv : (h.natAbs.divisors.card:ℝ) ≤ D*(X:ℝ)^(0.000003:ℝ) := by
    refine (hd h.natAbs (Int.natAbs_pos.mpr r.pos)).trans ?_
    have hh := r.shift
    gcongr
  have hc := exponent_cost hX hC hD0 hv hlog
  intro α β γ hα hβ hγ
  refine le_trans ?_ hc
  refine gcd_rect (F := err w X h) (L := L) (R := R) (S := S) r.pos (by positivity)
    (fun q v _ _ => err_vanish w X h q v) ?_ α β γ hα hβ hγ
  intro g hg t ht
  have hgh : (g:ℤ) ∣ h := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_divisors hg)
  refine dyadic_cut ((Nat.div_le_self ..).trans r.left) ((Nat.div_le_self ..).trans r.right)
    ((Nat.div_le_self ..).trans (r.short.trans r.right)) (by positivity) ?_
  intro Q V U hQ hV hU hq hv hu
  obtain ⟨cq,cp,cu,cv⟩ := bands r (Nat.dvd_of_mem_divisors ht) hq hv hu
  have cs : (U:ℝ) ≤ 2*(S:ℝ) := by
    exact_mod_cast hu.trans (Nat.mul_le_mul_left _ (Nat.div_le_self ..))
  rcases le_total U V with hUV|hVU
  · obtain ⟨q,p,s,b,c,d⟩ := r.costs cq cp cs cv
    exact he r.pos r.shift r.small hgh (Nat.pos_of_mem_divisors hg) hQ hV hU hUV q p s b c d
  · rw [mul_comm (U:ℝ)] at cp
    obtain ⟨q,p,s,b,c,d⟩ := r.costs cq cp ((Nat.cast_le.mpr hVU).trans cs) cu
    exact swap_box (he r.pos r.shift r.small hgh (Nat.pos_of_mem_divisors hg) hQ hU hV hVU q p s b c d)


end
end Linnik2.Skew.High

end

/- HighTail -/
section
namespace Linnik2.Skew.High
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open MeasureTheory
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private theorem tail_budget {X L R S : ℕ} {h : ℤ} (hX : 1 ≤ X) (r : Range X h L R S) :
    ∑ j ∈ Ioc ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ S,
      ((L:ℝ) + (R:ℝ)^2 + (1 + 6*X*(1/(j:ℝ)^2))) ≤
      15*(X:ℝ)^(0.999996:ℝ) := by
  let J := ⌊(X:ℝ)^(0.000004:ℝ)⌋₊
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := zero_lt_one.trans_le hx
  have hJ : 0 < J := Nat.floor_pos.mpr (Real.one_le_rpow hx (by norm_num))
  have hsr := (reciprocal_tail (R:=S) hJ).trans (scale_reciprocal hX)
  have hsize : ((Ioc J S).card:ℝ) ≤ S := by
    rw [Nat.card_Ioc]
    exact Nat.cast_le.mpr (Nat.sub_le S J)
  have hs : (S:ℝ) ≤ (X:ℝ)^(0.9998:ℝ) := by
    by_cases hS : S = 0
    · rw [hS, Nat.cast_zero]
      positivity
    have hr : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from (Nat.one_le_iff_ne_zero.mpr hS).trans r.short)
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)).trans r.volume
  have hdiag : ((Ioc J S).card:ℝ) * ((L:ℝ) + (R:ℝ)^2 + 1) ≤ 3*(X:ℝ)^(0.999996:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hsize (by positivity)).trans ?_
    have hj := Real.rpow_le_rpow_of_exponent_le hx (show (0.9998:ℝ) ≤ 0.999996 by norm_num)
    linarith only [hs,r.volume,r.face,hj]
  have hmain : 6*(X:ℝ)*(∑ j ∈ Ioc J S, (1:ℝ)/(j:ℝ)^2) ≤ 12*(X:ℝ)^(0.999996:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hsr (by positivity : (0:ℝ) ≤ 6*X)).trans_eq ?_
    rw [← mul_div_assoc, div_eq_iff (by positivity), mul_assoc (12:ℝ),
      ← Real.rpow_add hx0]
    norm_num
    ring
  rw [sum_add_distrib, sum_const, sum_add_distrib, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← Finset.mul_sum]
  change ((Ioc J S).card:ℝ) * _ + (((Ioc J S).card:ℝ) * 1 +
    6 * X * (∑ j ∈ Ioc J S, (1:ℝ)/(j:ℝ)^2)) ≤ _
  linarith only [hdiag, hmain]


lemma tail_piece (F : ℕ → ℕ → ℂ) (L R S j : ℕ) (h : S ≤ R) :
    ∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
      ∑ l ∈ (Icc 1 S).filter (j ∣ ·), ‖F q (a*l)‖ ≤
    ∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
      ∑ l ∈ (Icc 1 R).filter (j ∣ ·), ‖F q (a*l)‖ := by
  refine sum_le_sum fun q _ => sum_le_sum fun a _ => ?_
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc le_rfl h)) (fun _ _ _ => norm_nonneg _)

theorem tail_actual (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S →
      restCost (actual w X h) L R S ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ ≤
        C * (X:ℝ)^(0.999997:ℝ) := by
  let B := (SchwartzMap.seminorm ℝ 0 0) w + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  have hb (t : ℝ) : ‖w t‖ ≤ B :=
    (SchwartzMap.norm_le_seminorm ℝ w t).trans (le_add_of_nonneg_right zero_le_one)
  let ε := (0.000001:ℝ) / 3
  have he : 0 < ε := by norm_num [ε]
  obtain ⟨M, hM, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow ε he
  let K := M * (3:ℝ)^ε
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hM
    (Real.one_le_rpow (by norm_num) he.le)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨B * 15 * K^3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  intro h L R S r
  let D := K * (X:ℝ)^ε
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hx he.le)
  have hd' := zero_lt_one.trans_le hd
  have hD (u : ℕ) (hu : 1 ≤ u) (hu' : u ≤ 3*X) : (u.divisors.card:ℝ) ≤ D := by
    refine (hdiv u hu).trans ?_
    unfold D K
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hx0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu') he.le) (zero_le_one.trans hM)
  unfold restCost
  refine (sum_le_sum (fun j hj => (tail_piece _ _ _ _ j r.short).trans
    (Actual.block_bound w hw hb hd hX hD r.pos r.shift L R
      ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)))).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tail_budget hX r)
    (by positivity : 0 ≤ D^3)) hB.le).trans_eq ?_
  unfold D
  rw [mul_pow, ← Real.rpow_mul_natCast hx0.le,
    show (0.999997:ℝ) = 0.999996 + ε*(↑(3:ℕ):ℝ) by norm_num [ε],
    Real.rpow_add hx0]
  ring

end
end Linnik2.Skew.High

end

/- HighShift -/
section
namespace Linnik2.Skew.High
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open MeasureTheory
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private lemma tail_expand (F : ℕ → ℕ → ℂ) {L R S J : ℕ} (h : S ≤ R) :
    restCost F L R S J ≤ tail F L R J := by
  unfold restCost tail
  refine le_trans (sum_le_sum fun j _ => tail_piece F L R S j h) ?_
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h)
    (fun _ _ _ => by positivity)

private theorem tail_err (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (L R S J : ℕ) :
    restCost (err w X h) L R S J ≤ restCost (actual w X h) L R S J +
      (X:ℝ) * ‖∫ t : ℝ, w t‖ * restCost (fun q v => (density h q v : ℂ)) L R S J := by
  unfold restCost
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun q _ => sum_le_sum fun a _ =>
    sum_le_sum fun l _ => ?_
  unfold GBLin.ShiftSum.err
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  exact le_of_eq (by ring)

private theorem combine {X A B C M : ℝ} (hx : 1 ≤ X)
    (ha : 0 < A) {J : ℕ} (hj : (J:ℝ) ≤ X^(0.000004:ℝ)) :
    J*(A * X^(0.99999:ℝ)) + (B * X^(0.999997:ℝ) + X*M*(C*X^(-(0.000003:ℝ)))) ≤
      (A+B+M*C)*X^(0.999997:ℝ) := by
  have hp : 0 < X := by linarith
  have hd : X*M*(C*X^(-(0.000003:ℝ))) = M*C*X^(0.999997:ℝ) := by
    rw [show (0.999997:ℝ) = -0.000003 + 1 by norm_num,Real.rpow_add_one hp.ne']
    ring
  rw [hd,add_mul,add_mul,add_assoc]
  refine add_le_add_left ?_ _
  calc
    _ ≤ X^(0.000004:ℝ) * (A * X^(0.99999:ℝ)) := by gcongr
    _ = A * X^(0.999994:ℝ) := by
      rw [mul_left_comm,← Real.rpow_add hp]
      norm_num
    _ ≤ A * X^(0.999997:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) ha.le

theorem uniform_masked (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S → ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖masked (err w X h) L R S α β γ‖ ≤ K * (X:ℝ)^(0.999997:ℝ) := by
  obtain ⟨A,hA,hf⟩ := rect_bound w
  obtain ⟨B,hB,ht⟩ := Linnik2.Skew.High.tail_actual w hw
  obtain ⟨C,hC,hd⟩ := tail_density
  refine ⟨A+B+‖∫ t : ℝ, w t‖*C, by positivity, ?_⟩
  filter_upwards [hf,ht,hd,eventually_ge_atTop 1] with X hF hT hD hX
  intro h L R S r α β γ hα hβ hγ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  let J := ⌊(X:ℝ)^(0.000004:ℝ)⌋₊
  refine (masked_bound (J := J) (by positivity) (hF r) α β γ hα hβ hγ).trans ?_
  have hc := (tail_expand (S := S) _ r.short).trans (hD r.pos r.shift r.left r.right)
  have htail := (tail_err w X h L R S J).trans (add_le_add (hT r)
    (mul_le_mul_of_nonneg_left hc (by positivity)))
  exact (add_le_add_right htail _).trans (combine hx hA (Nat.floor_le (by positivity)))

private theorem factor_norm {A : ℝ} (ha : 0 ≤ A) {s : Finset ℕ} {f : ℕ → ℂ}
    (hf : ∀ n ∈ s, ‖f n‖ ≤ A) :
    ∃ f' : ℕ → ℂ, (∀ n, ‖f' n‖ ≤ 1) ∧ ∀ n ∈ s, f n = (A:ℂ) * f' n := by
  rcases ha.eq_or_lt with ha|ha
  · subst A
    refine ⟨fun _ => 0, fun _ => by simp, fun n hn => ?_⟩
    simpa using norm_le_zero_iff.mp (hf n hn)
  refine ⟨fun n => if n ∈ s then f n / A else 0, ?_, ?_⟩
  · intro n
    dsimp only
    split
    · rename_i hn
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact (div_le_one ha).mpr (hf n hn)
    · simp
  · intro n hn
    simp only [hn,↓reduceIte]; rw [mul_div_cancel₀ _ (by exact_mod_cast ha.ne')]

theorem rescale {F : ℕ → ℕ → ℂ} {L R S : ℕ} {Y : ℝ}
    (hf : ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖masked F L R S α β γ‖ ≤ Y)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (α β γ : ℕ → ℂ) (hα : ∀ q ∈ Icc 1 L, ‖α q‖ ≤ A)
    (hβ : ∀ a ∈ Icc 1 R, ‖β a‖ ≤ B) (hγ : ∀ b ∈ Icc 1 S, ‖γ b‖ ≤ C) :
    ‖masked F L R S α β γ‖ ≤ A*B*C*Y := by
  obtain ⟨α',ha',hea⟩ := factor_norm ha hα
  obtain ⟨β',hb',heb⟩ := factor_norm hb hβ
  obtain ⟨γ',hc',hec⟩ := factor_norm hc hγ
  have eq : masked F L R S α β γ =
      ((A:ℂ)*B*C)*masked F L R S α' β' γ' := by
    unfold masked
    simp only [mul_sum]
    refine sum_congr rfl fun q hq => sum_congr rfl fun a h₁ => sum_congr rfl fun l h₂ => ?_
    rw [hea q hq,heb a h₁,hec l h₂]
    split <;> ring
  rw [eq,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hf _ _ _ ha' hb' hc') (by positivity)


/-- Uniform two-factor correlation bound with two different sieve lengths. -/
theorem shifted (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S →
      ∀ {A B C : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C →
      ∀ α β γ : ℕ → ℂ, (∀ q ∈ Icc 1 L, ‖α q‖ ≤ A) →
      (∀ a ∈ Icc 1 R, ‖β a‖ ≤ B) → (∀ l ∈ Icc 1 S, ‖γ l‖ ≤ C) →
      ‖masked (err w X h) L R S α β γ‖ ≤ A*B*C*(K * (X:ℝ)^(0.999997:ℝ)) := by
  obtain ⟨K,hK,hk⟩ := uniform_masked w hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with X hx
  intro h L R S r A B C ha hb hc
  exact rescale (hx r) ha hb hc


end
end Linnik2.Skew.High

end

/- HighLengths -/
section
namespace Linnik2.Skew.High
open Real
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
/-- The complete area and slope conditions imply the rectangular bound and
permit different smooth sieve lengths. -/
theorem lengths {X R S : ℕ} {h : ℤ} {r s η : ℝ}
    (hX : 1 ≤ X) (hh : h ≠ 0) (hS : S ≤ R)
    (hs : 0 ≤ s) (_he : 0 ≤ η) (he' : η ≤ 0.0627)
    (hR : (R:ℝ) ≤ (X:ℝ)^r) (hT : (S:ℝ) ≤ (X:ℝ)^s)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^η)
    (hp : r+s ≤ 0.6248) (hc : 2*r+s ≤ 0.9998)
    (hq : 4*r+6*s ≤ 2.9989) (hd : 2*r+5*s ≤ 1.9998) :
    Range X h (R*S) R S := by
  have x : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have y : 0 < (X:ℝ) := by positivity
  have m : ((R*S:ℕ):ℝ) ≤ (X:ℝ)^(r+s) := by
    rw [Nat.cast_mul, Real.rpow_add y]
    exact mul_le_mul hR hT (by positivity) (by positivity)
  have n : ((R*S:ℕ):ℝ)*R ≤ (X:ℝ)^(r+s+r) := by
    rw [Real.rpow_add y]
    exact mul_le_mul m hR (by positivity) (by positivity)
  have l := m.trans (Real.rpow_le_rpow_of_exponent_le x hp)
  have v := n.trans (Real.rpow_le_rpow_of_exponent_le x
    (show r+s+r ≤ 0.9998 by linarith))
  refine ⟨hh,?_,ha.trans (rpow_le_rpow_of_exponent_le x he'),?_,?_,hS,l,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast ha.trans (Real.rpow_le_self_of_one_le x (by linarith))
  · exact_mod_cast l.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · have hle : r ≤ 1 := by linarith
    exact_mod_cast hR.trans (Real.rpow_le_self_of_one_le x hle)
  · rw [mul_comm, ← Nat.cast_mul]
    exact l
  · exact v
  · calc
      _ ≤ ((X:ℝ)^(r+s))^3*((X:ℝ)^s)^3*((X:ℝ)^r) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
        apply Real.rpow_le_rpow_of_exponent_le x
        push_cast
        linarith
  · calc
      _ ≤ ((X:ℝ)^(r+s))*((X:ℝ)^s)^4*((X:ℝ)^r) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
        apply Real.rpow_le_rpow_of_exponent_le x
        push_cast
        linarith
  · rw [Nat.cast_mul] at v
    exact le_trans (le_of_eq (by ring)) v
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS)
      (Nat.cast_nonneg (R*S))).trans v

theorem short {X R S : ℕ} {h : ℤ}
    (hX : 1 ≤ X) (hh : h ≠ 0) (hS : S ≤ R)
    (hR : (R:ℝ) ≤ (X:ℝ)^(0.37495:ℝ)) (hT : (S:ℝ) ≤ (X:ℝ)^(0.24985:ℝ))
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    Range X h (R*S) R S :=
  lengths hX hh hS (by norm_num) (by norm_num) (by norm_num) hR hT ha
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


end
end Linnik2.Skew.High

end

/- HighAdmit -/
section
namespace Linnik2.Skew.High
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def Admits (X : ℕ) (h : ℤ) (L R S : ℕ) : Prop :=
  Range X h L R S ∨ Range X h L S R

theorem masked_swap (F : ℕ → ℕ → ℂ) (L R S : ℕ) (α β γ : ℕ → ℂ) :
    masked F L R S α β γ = masked F L S R α γ β := by
  unfold masked
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp only [Nat.coprime_comm (m:=a) (n:=b),mul_comm a b]
  split <;> ring

theorem uniform_both (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Admits X h L R S → ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖masked (ShiftSum.err w X h) L R S α β γ‖ ≤ K * (X:ℝ)^(0.999997:ℝ) := by
  obtain ⟨K,hK,hk⟩ := uniform_masked w hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with X h
  rintro b L R S (r|r) α β γ hα hβ hγ
  · exact h r α β γ hα hβ hγ
  · rw [masked_swap]
    exact h r α γ β hα hγ hβ

theorem admissible_lengths {X R S : ℕ} {h : ℤ} {r s η : ℝ}
    (hX : 1 ≤ X) (hh : h ≠ 0)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (he : 0 ≤ η) (he' : η ≤ 0.0627)
    (hR : (R:ℝ) ≤ (X:ℝ)^r) (hT : (S:ℝ) ≤ (X:ℝ)^s)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^η)
    (hp : r+s ≤ 0.6248) (hu : r ≤ 0.9998-(r+s)) (hv : s ≤ 0.9998-(r+s))
    (hq : 4*(r+s)+2*min r s ≤ 2.9989) (hd : 2*(r+s)+3*min r s ≤ 1.9998) :
    Admits X h (R*S) R S := by
  rcases le_total S R with hsr|hrs
  · left
    rcases le_total s r with hle|hle
    · rw [min_eq_right hle] at hq hd
      exact lengths hX hh hsr hs he he' hR hT ha hp (by linarith) (by linarith) (by linarith)
    · rw [min_eq_left hle] at hq hd
      exact lengths hX hh hsr hr he he' (hR.trans
        (rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hle))
        ((Nat.cast_le.mpr hsr).trans hR) ha (by linarith) (by linarith) (by linarith) (by linarith)
  · right
    rw [mul_comm]
    rcases le_total s r with hle|hle
    · rw [min_eq_right hle] at hq hd
      exact lengths hX hh hrs hs he he'
        (hT.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hle))
        ((Nat.cast_le.mpr hrs).trans hT) ha hp (by linarith) (by linarith) (by linarith)
    · rw [min_eq_left hle] at hq hd
      exact lengths hX hh hrs hr he he' hT hR ha (by linarith) (by linarith) (by linarith) (by linarith)


end
end Linnik2.Skew.High

end

/- HighTagShift -/
section
namespace Linnik2.Skew.High
open Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section



theorem tagged_bilinear (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hu' : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S A : ℕ} {f g : ℕ → ℝ},
      Admits X h (R*S*A) R (S*A) → 1 ≤ R → 1 ≤ S → 2 ≤ A → Tame X R f → Tame X S g →
      ‖bilinear (R*S*A) (triple R S A f g u) (triple R S A f g u) (ShiftSum.err w X h)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨ψ,hψ,hp,hi⟩ := pieceC u hs hc
  have hint : Integrable ψ := (integrable_norm_iff hψ.aestronglyMeasurable).mp
    (by simpa using hp 0)
  let ε : ℝ := 0.000001 / 52
  obtain ⟨D,hD,hd⟩ := budget_exists ε (by norm_num [ε])
  obtain ⟨K,hK,hk⟩ := uniform_both w hw
  let M := ∫ t, ‖ψ t‖
  have hD' := zero_lt_one.trans_le hD
  have hm : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(M+1)*D^52*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 2] with X hb hX
  intro h R S A f g r hR hS hA hf hg
  have hL : R*S*A ≤ X := r.elim (fun a => a.left) (fun a => a.left)
  let B := D * (X:ℝ)^ε
  have H : Budget X B := hd X hX
  obtain ⟨hα,hl,hr,hf'⟩ := tag_cost H hL hR hS hA hu' (hf _ H) (hg _ H)
  have hn : 0 ≤ B := zero_le_one.trans H.one
  refine (UnitHeight.transfer f g hA hu hint hi (by positivity) (by positivity) hα hl hr hf' (hb r)).trans ?_
  have he : ((X:ℝ)^ε)^52*(X:ℝ)^(0.999997:ℝ) = (X:ℝ)^(0.999998:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
    norm_num [ε]
  calc
    _ = M*D^52*K*(((X:ℝ)^ε)^52*(X:ℝ)^(0.999997:ℝ)) := by unfold B M; ring
    _ ≤ _ := by rw [he]; gcongr; linarith


end
end Linnik2.Skew.High

end

/- SkewSelberg -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
def mixed (u v : ℝ → ℝ) (R S n : ℕ) : ℝ := Bsum u R n * Bsum v S n

theorem raw_identity (u v : ℝ → ℝ) (hu : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hv : ∀ x : ℝ, 1 ≤ x → v x = 0)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    {X R S T : ℕ} (hX : 1 ≤ X) (hR : 2 ≤ R) (hS : 2 ≤ S) (hT : 1 ≤ T)
    (hm : ∀ d ∈ Icc 1 (R*S), d ∣ T) (h : ℤ) :
    bilinear (R*S) (prodCoef R S (coef u R) (coef v S))
        (prodCoef R S (coef u R) (coef v S)) (ShiftSum.err w X h) =
      (∑' n : ℤ, w ((n:ℝ)/X) * (mixed u v R S n.natAbs:ℂ) *
        (mixed u v R S (n+h).natAbs:ℂ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        mixed u v R S j * mixed u v R S ((j:ℤ)+h).natAbs:ℝ) / T : ℝ) := by
  rw [lift w hw hX hT hm]
  simp only [mixed,prod_series,← bsum_series u hR hu,← bsum_series v hS hv,Int.natAbs_natCast]

private theorem powers {M D K X R : ℝ}
    (hm : 0 ≤ M) (hd : 1 ≤ D) (hk : 0 < K) (hx : 1 ≤ X) (hr : 0 ≤ R)
    (hr' : R ≤ X) :
    M * (D * R^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) ≤
      ((M+1)*D^4*K)*X^(0.999998:ℝ) := by
  have hxp : 0 < X := by linarith
  have hp : R^(0.00000025:ℝ) ≤ X^(0.00000025:ℝ) :=
    Real.rpow_le_rpow hr hr' (by norm_num)
  have hpow : (X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ) = X^(0.999998:ℝ) := by
    rw [← Real.rpow_mul_natCast hxp.le, ← Real.rpow_add hxp]
    norm_num
  calc
    _ ≤ (M+1) * (D * X^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) := by
      gcongr
      linarith
    _ = ((M+1)*D^4*K)*((X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ)) := by ring
    _ = _ := by rw [hpow]


/-- Asymmetric Selberg pair. Only the short second factor needs a smooth cutoff. -/
theorem raw_shifted (u v : ℝ → ℝ) (hs : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hv : ∀ x : ℝ, 1 ≤ x → v x = 0)
    (hu' : ∀ x : ℝ, |u x| ≤ 1) (hv' : ∀ x : ℝ, |v x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S T : ℕ},
      Range X h (R*S) R S → 2 ≤ S →
      1 ≤ T → (∀ d ∈ Icc 1 (R*S), d ∣ T) →
      ‖(∑' n : ℤ, w ((n:ℝ)/X) * (mixed u v R S n.natAbs:ℂ) *
        (mixed u v R S (n+h).natAbs:ℂ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        mixed u v R S j * mixed u v R S ((j:ℤ)+h).natAbs:ℝ) / T : ℝ)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨ψ,hψ,hp,hi⟩ := pieceC v hs hc
  have hint : Integrable ψ := (integrable_norm_iff hψ.aestronglyMeasurable).mp
    (by simpa using hp 0)
  obtain ⟨D,hD,hd⟩ := costs 0.00000025 (by norm_num)
  obtain ⟨K,hK,hk⟩ := uniform_masked w hw
  have hd' := zero_lt_one.trans_le hD
  have hm : 0 ≤ ∫ t, ‖ψ t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨((∫ t, ‖ψ t‖)+1)*D^4*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hb hX
  intro h R S T r hS hT hmul
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hR := hS.trans r.short
  obtain ⟨hα,hl,hr,hf⟩ := hd u v R S hR r.short hu' hv'
  rw [← raw_identity u v hu hv w hw hX hR hS hT hmul]
  have hc' := transfer (coef u R) hS hv hint hi (by positivity) (by positivity)
    hα hl hr hf (hb r)
  exact hc'.trans (powers hm hD hK hx (by positivity) (by exact_mod_cast r.right))


end
end Linnik2.Skew

end

/- SkewLengths -/
section
namespace Linnik2.Skew
open Real
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
/-- The complete area and slope conditions imply the rectangular bound and
permit different smooth sieve lengths. -/
theorem lengths {X R S : ℕ} {h : ℤ} {r s η : ℝ}
    (hX : 1 ≤ X) (hh : h ≠ 0) (hS : S ≤ R)
    (hs : 0 ≤ s) (he : 0 ≤ η) (he' : η ≤ 1)
    (hR : (R:ℝ) ≤ (X:ℝ)^r) (hT : (S:ℝ) ≤ (X:ℝ)^s)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^η)
    (hp : r+s ≤ 0.5714) (hc : 2*r+s+η/2 ≤ 0.9998) :
    Range X h (R*S) R S := by
  have x : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have y : 0 < (X:ℝ) := by positivity
  have m : ((R*S:ℕ):ℝ) ≤ (X:ℝ)^(r+s) := by
    rw [Nat.cast_mul, Real.rpow_add y]
    exact mul_le_mul hR hT (by positivity) (by positivity)
  have n : ((R*S:ℕ):ℝ)*R ≤ (X:ℝ)^(r+s+r) := by
    rw [Real.rpow_add y]
    exact mul_le_mul m hR (by positivity) (by positivity)
  have l := m.trans (Real.rpow_le_rpow_of_exponent_le x hp)
  have v := n.trans (Real.rpow_le_rpow_of_exponent_le x
    (show r+s+r ≤ 0.9998 by linarith))
  refine ⟨hh,?_,?_,?_,hS,l,?_,?_,?_,?_⟩
  · exact_mod_cast ha.trans (Real.rpow_le_self_of_one_le x he')
  · exact_mod_cast l.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · have hle : r ≤ 1 := by linarith
    exact_mod_cast hR.trans (Real.rpow_le_self_of_one_le x hle)
  · rw [mul_comm, ← Nat.cast_mul]
    exact l
  · refine (mul_le_mul ha (pow_le_pow_left₀ (by positivity) n 2) (sq_nonneg _) (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
    apply Real.rpow_le_rpow_of_exponent_le x
    push_cast
    linarith
  · rw [Nat.cast_mul] at v
    exact le_trans (le_of_eq (by ring)) v
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS)
      (Nat.cast_nonneg (R*S))).trans v

theorem short {X R S : ℕ} {h : ℤ}
    (hX : 1 ≤ X) (hh : h ≠ 0) (hS : S ≤ R)
    (hR : (R:ℝ) ≤ (X:ℝ)^(0.437:ℝ)) (hT : (S:ℝ) ≤ (X:ℝ)^(0.125:ℝ))
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.001:ℝ)) :
    Range X h (R*S) R S :=
  lengths hX hh hS (by norm_num) (by norm_num) (by norm_num) hR hT ha
    (by norm_num) (by norm_num)


end
end Linnik2.Skew

end

/- SkewConcrete -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap
open scoped ContDiff
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
/-- Mixed Selberg estimate at exponents 437/1000 and 1/8 for shifts up to X^(1/1000). -/
theorem short_shifted (u v : ℝ → ℝ) (hs : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hv : ∀ x : ℝ, 1 ≤ x → v x = 0)
    (hu' : ∀ x : ℝ, |u x| ≤ 1) (hv' : ∀ x : ℝ, |v x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S T : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.001:ℝ) →
      (R:ℝ) ≤ (X:ℝ)^(0.437:ℝ) → (S:ℝ) ≤ (X:ℝ)^(0.125:ℝ) → S ≤ R → 2 ≤ S →
      1 ≤ T → (∀ d ∈ Icc 1 (R*S), d ∣ T) →
      ‖(∑' n : ℤ, w ((n:ℝ)/X) * (mixed u v R S n.natAbs:ℂ) *
        (mixed u v R S (n+h).natAbs:ℂ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        mixed u v R S j * mixed u v R S ((j:ℤ)+h).natAbs:ℝ) / T : ℝ)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨C,hC,hc'⟩ := raw_shifted u v hs hc hu hv hu' hv' w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc',eventually_ge_atTop 1] with X h hX
  intro a R S T ha hab hR hS hsr hs' ht' hm
  exact h (short hX ha hsr hR hS hab) hs' ht' hm


end
end Linnik2.Skew

end

/- SkewShape -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

structure Shape (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u
  range : ∀ x, 0 ≤ u x ∧ u x ≤ 1
  top : ∀ x, 1 ≤ x → u x = 0
  flat : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ x, 0 ≤ x → x ≤ t → u x = 1

variable {u v : ℝ → ℝ}

theorem Shape.abs (hu : Shape u) (x : ℝ) : |u x| ≤ 1 := by
  rw [abs_of_nonneg (hu.range _).1]
  exact (hu.range _).2

def middle (u v : ℝ → ℝ) (x : ℝ) : ℝ := (u x + v x)/2

theorem Shape.mid (hu : Shape u) (hv : Shape v) : Shape (middle u v) := by
  have he : middle u v = (fun x => u x + v x) * (fun _ => (2:ℝ)⁻¹) := by
    funext x
    simp [middle,div_eq_mul_inv]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (hu.smooth.add hv.smooth).div_const 2
  · rw [he]
    exact (hu.compact.add hv.compact).mul_right
  · intro x
    dsimp [middle]
    constructor <;> linarith [hu.range x, hv.range x]
  · intro x hx
    simp [middle,hu.top _ hx,hv.top _ hx]
  · obtain ⟨a,ha,ha',hu'⟩ := hu.flat
    obtain ⟨b,hb,_,hv'⟩ := hv.flat
    refine ⟨min a b,lt_min ha hb,(min_le_left _ _).trans ha',?_⟩
    intro x h h'
    unfold middle
    rw [hu' x h (le_min_iff.mp h').1,hv' x h (le_min_iff.mp h').2]
    norm_num

/- The following log-floor estimate is from LocalSieve, with a variable plateau. -/
private theorem shiftLocalLevel_log_floor {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 1 ≤ Real.log (⌊x⌋₊ : ℝ) := by
  have hf : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr hx)
  have hp : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith only [hf, Nat.lt_floor_add_one x]
  have hl := Real.log_le_log (zero_lt_one.trans_le hx) hp
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  linarith only [hl, Real.log_two_lt_d9]

theorem Shape.lower (hu : Shape u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, c * Real.log R ≤ G u R 2 ∧ 1 ≤ G u R 2 := by
  obtain ⟨a,ha,ha',hp⟩ := hu.flat
  obtain ⟨C,hC,harm⟩ := TZPS.sqfHarmonic_approx (W := 1) le_rfl
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨a/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2, (hlog.const_mul_atTop ha).eventually_ge_atTop
    (2*(C+2))] with R hR hl
  change 2*(C+2) ≤ a * Real.log R at hl
  have hr : (1:ℝ) < R := by exact_mod_cast hR
  have hx := Real.one_le_rpow hr.le ha.le
  have h₂ := shiftLocalLevel_log_floor hx
  rw [Real.log_rpow (zero_lt_one.trans hr)] at h₂
  have h₃ := (abs_le.mp (harm _ (Nat.floor_pos.mpr hx))).1
  rw [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h₃
  have h₄ := sqfHarmonic_le_G ha' hp hR
  constructor <;> linarith only [h₂,h₃,h₄,hC,hl]


end
end Linnik2.Skew

end

/- SkewRescale -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def shrink (v : ℝ → ℝ) (t x : ℝ) : ℝ := v (t*x)

variable {u v : ℝ → ℝ} {t : ℝ}

theorem Shape.shrink (hv : Shape v) (ht : 1 ≤ t) :
    Shape (Linnik2.Skew.shrink v t) := by
  have hp := zero_lt_one.trans_le ht
  refine ⟨hv.smooth.comp (contDiff_const.mul contDiff_id),
    hv.compact.comp_smul hp.ne', fun x => hv.range _, ?_,?_⟩
  · intro x hx
    exact hv.top _ (one_le_mul_of_one_le_of_one_le ht hx)
  obtain ⟨a,ha,ha',h⟩ := hv.flat
  refine ⟨a/t,by positivity,(div_le_one hp).mpr (ha'.trans ht),?_⟩
  intro x hx h'
  exact h (t*x) (by positivity) (by rw [mul_comm]; exact (le_div_iff₀ hp).mp h')

def Nested (u v : ℝ → ℝ) : Prop := ∀ x : ℝ, 0 ≤ x → u x * v x = v x

theorem nested_shrink (hv : Shape v) (ht : 0 < t)
    (hp : ∀ x : ℝ, 0 ≤ x → x ≤ 1/t → u x = 1) :
    Nested u (shrink v t) := by
  intro x hx
  by_cases h : x ≤ 1/t
  · rw [hp x hx h,one_mul]
  · have hy := not_le.mp h
    have hz : 1 ≤ t * x := by rw [mul_comm]; exact ((div_lt_iff₀ ht).mp hy).le
    simp [shrink,hv.top _ hz]

theorem split_logs {R S : ℕ} (hs : 2 ≤ S) (h : S ≤ R)
    (ht : Real.log R = t * Real.log S) (q : ℕ) :
    t * (Real.log q / Real.log R) = Real.log q / Real.log S := by
  have hS := Real.log_pos (by exact_mod_cast hs : (1:ℝ) < S)
  have hR := Real.log_pos (by exact_mod_cast hs.trans h : (1:ℝ) < R)
  field_simp
  rw [ht]
  ring

theorem split_log_pow {H k j : ℕ} (hj : j ≠ 0) :
    Real.log ((H^k:ℕ):ℝ) = ((k:ℝ)/j) * Real.log ((H^j:ℕ):ℝ) := by
  push_cast
  rw [Real.log_pow, Real.log_pow]
  field_simp

theorem Bsum_shrink (hv : Shape v) {R S : ℕ} (hs : 2 ≤ S) (h : S ≤ R)
    (ht : Real.log R = t * Real.log S) (n : ℕ) :
    Bsum (shrink v t) R n = Bsum v S n := by
  have hS := Real.log_pos (by exact_mod_cast hs : (1:ℝ) < S)
  unfold Bsum shrink
  simp_rw [split_logs hs h ht]
  refine (sum_subset (Icc_subset_Icc (le_refl 1) h) ?_).symm
  intro q hq hq'
  have hl := (mem_Icc.mp hq).1
  have hsq : S ≤ q := by
    rw [mem_Icc] at hq'
    omega
  have hl' := Real.log_le_log (by positivity) (Nat.cast_le.mpr hsq : (S:ℝ) ≤ q)
  rw [hv.top _ ((one_le_div hS).mpr hl'),mul_zero,zero_div]


end
end Linnik2.Skew

end

/- SkewPolar -/
section
namespace Linnik2.Skew
open Finset

noncomputable section

/-- Polarization of a quadratic expression whose slots are u, v and their mean. -/
def blend (a b m : ℝ) : ℝ := 2*m - (a+b)/2

theorem blend_triangle (a b m : ℝ) : abs (blend a b m) ≤ 2 * abs m + (abs a + abs b) / 2 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num))

theorem blend_sub (a b m a' b' m' : ℝ) :
    blend a b m - blend a' b' m' = blend (a-a') (b-b') (m-m') := by
  unfold blend
  ring

theorem blend_sum {α : Type*} (s : Finset α) (a b m : α → ℝ) :
    blend (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, m i) =
      ∑ i ∈ s, blend (a i) (b i) (m i) := by
  unfold blend
  rw [sum_sub_distrib,← mul_sum,← sum_div,sum_add_distrib]

theorem blend_eval (m a x y : ℝ) (hy : x*y = y) :
    blend (m*x^2/a) (m*y^2/a) (m*((x+y)/2)^2/a) = m*y^1/a := by
  have h : blend (m*x^2/a) (m*y^2/a) (m*((x+y)/2)^2/a) = m*(x*y)/a := by
    unfold blend
    ring
  rw [h,hy,pow_one]

end
end Linnik2.Skew

end

/- SkewGram -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section
variable {u v : ℝ → ℝ}

theorem Nested.gram (hn : Nested u v) (R : ℕ) :
    blend (G u R 2) (G v R 2) (G (middle u v) R 2) = G v R 1 := by
  unfold G
  rw [blend_sum]
  refine sum_congr rfl fun q hq => ?_
  have h := mem_Icc.mp hq
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast h.1
  have h2 : (1:ℝ) ≤ R := by exact_mod_cast h.1.trans h.2
  exact blend_eval _ _ _ _ (hn _ (div_nonneg (Real.log_nonneg h1) (Real.log_nonneg h2)))

theorem Bsum_mid (u v : ℝ → ℝ) (R n : ℕ) :
    Bsum (middle u v) R n = (Bsum u R n + Bsum v R n)/2 := by
  unfold Bsum middle
  rw [← sum_add_distrib,Finset.sum_div]
  refine sum_congr rfl fun q _ => ?_
  ring

theorem Bsum_blend (u v : ℝ → ℝ) (R n : ℕ) :
    blend (Bsum u R n ^ 2) (Bsum v R n ^ 2) (Bsum (middle u v) R n ^ 2) =
      Bsum u R n * Bsum v R n := by
  rw [Bsum_mid]
  unfold blend
  ring

/-- Product on a common level, normalized to have CRT mean one under nesting. -/
def mesh (u v : ℝ → ℝ) (R : ℕ) (n : ℤ) : ℝ :=
  Bsum u R n.natAbs * Bsum v R n.natAbs / G v R 1

theorem mesh_eq (hv : Shape v) {R S : ℕ} (hs : 2 ≤ S) (h : S ≤ R)
    {t : ℝ} (ht : Real.log R = t * Real.log S) (n : ℤ) :
    mesh u (shrink v t) R n = mixed u v R S n.natAbs / G (shrink v t) R 1 := by
  rw [mesh,mixed,Bsum_shrink hv hs h ht]


end
end Linnik2.Skew

end

/- SkewGap -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def gap (w : 𝓢(ℝ,ℂ)) (X T : ℕ) (h : ℤ) (f g : ℤ → ℝ) : ℂ :=
  (∑' n : ℤ, w ((n:ℝ)/X) * (f n:ℂ) * (g (n+h):ℂ)) -
    (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T, f j * g ((j:ℤ)+h):ℝ) / T : ℝ)

theorem gap_scaled (w : 𝓢(ℝ,ℂ)) (X T : ℕ) (h : ℤ) (f g : ℤ → ℝ) (a b : ℝ) :
    gap w X T h (fun n => f n / a) (fun n => g n / b) =
      gap w X T h f g / ((a:ℂ)*b) := by
  unfold gap
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [sub_div]
  congr 1
  · rw [div_eq_mul_inv, ← tsum_mul_right]
    exact tsum_congr fun n => by simp only [div_eq_mul_inv,mul_inv]; ring
  · simp only [div_eq_mul_inv, mul_inv, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem gap_div_bound (w : 𝓢(ℝ,ℂ)) (X T : ℕ) (h : ℤ) (f g : ℤ → ℝ)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖gap w X T h (fun n => f n / a) (fun n => g n / b)‖ ≤ ‖gap w X T h f g‖ := by
  rw [gap_scaled,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (ha.trans (le_abs_self _))
    (hb.trans (le_abs_self _)))

variable {u v : ℝ → ℝ}

theorem gap_mesh (hu : Shape u) (hv : Shape v) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S T : ℕ} {t : ℝ},
      Range X h (R*S) R S → 2 ≤ S → Real.log R = t * Real.log S →
      1 ≤ G (shrink v t) R 1 → 1 ≤ T → (∀ d ∈ Icc 1 (R^2), d ∣ T) →
      ‖gap w X T h (mesh u (shrink v t) R) (mesh u (shrink v t) R)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨C,hC,hc⟩ := raw_shifted u v hv.smooth hv.compact hu.top hv.top hu.abs hv.abs w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with X hh
  intro h R S T t r hS ht hg hT hm
  let f (n : ℤ) := mixed u v R S n.natAbs
  have he : mesh u (shrink v t) R = fun n => f n / G (shrink v t) R 1 :=
    funext (mesh_eq hv hS r.short ht)
  have hr : R*S ≤ R^2 := by rw [sq]; exact Nat.mul_le_mul_left _ r.short
  rw [he]
  refine (gap_div_bound w X T h f f hg hg).trans ?_
  simpa only [gap,f,Int.natAbs_natCast] using hh r hS hT (fun d hd =>
    hm d (Icc_subset_Icc le_rfl hr hd))


end
end Linnik2.Skew

end

/- FlatTagGap -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def tag (R S A : ℕ) (f g : ℕ → ℝ) (u : ℝ → ℝ) (n : ℤ) : ℝ :=
  series (R*S) (sep R S f g) n * Bsum u A n.natAbs

theorem tag_series {R S A : ℕ} (f g : ℕ → ℝ) {u : ℝ → ℝ}
    (hA : 2 ≤ A) (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) :
    series (R*S*A) (triple R S A f g u) = tag R S A f g u := by
  funext n
  rw [triple,prod_series,tag,bsum_series u hA hu]

theorem tagged_gap (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hu' : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S A T : ℕ} {f g : ℕ → ℝ},
      Admits X h (R*S*A) R (S*A) → 1 ≤ R → 1 ≤ S → 2 ≤ A → Tame X R f → Tame X S g →
      1 ≤ T → (∀ d ∈ Icc 1 (R*S*A), d ∣ T) →
      ‖gap w X T h (tag R S A f g u) (tag R S A f g u)‖ ≤ C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨C,hC,hc'⟩ := tagged_bilinear u hs hc hu hu' w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc',eventually_ge_atTop 1] with X he hx
  intro h R S A T f g r hR hS hA hf hg hT hm
  have ht := he r hR hS hA hf hg
  rw [lift w hw hx hT hm,tag_series f g hA hu] at ht
  exact ht


end
end Linnik2.Skew.UnitHeight

end

/- FlatColors -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

/-- Two profiles, with no prime dividing an active modulus on both sides. -/
def Separate (R S : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ m ∈ Icc 1 R, ∀ n ∈ Icc 1 S,
    f (log m / log R) ≠ 0 → g (log n / log S) ≠ 0 → m.Coprime n

theorem coeff_active {R a : ℕ} {f : ℝ → ℝ} (hR : 2 ≤ R)
    (hf : ∀ x, 1 ≤ x → f x = 0) (ha : 1 ≤ a) (hne : coef f R a ≠ 0) :
    ∃ m ∈ Icc 1 R, a ∣ m ∧ f (log m / log R) ≠ 0 := by
  have hh : (∑ s ∈ Icc 1 R,
      if s.Coprime a then factor s * f (log ((a:ℝ)*s) / log R) else 0) ≠ 0 :=
    right_ne_zero_of_mul hne
  obtain ⟨s,hs,h⟩ := exists_ne_zero_of_sum_ne_zero hh
  split at h
  · have hs1 := (mem_Icc.mp hs).1
    have hp : f (log (↑(a*s:ℕ)) / log R) ≠ 0 := by
      rw [Nat.cast_mul]
      exact right_ne_zero_of_mul h
    refine ⟨a*s,mem_Icc.mpr ⟨Nat.mul_pos ha hs1,?_⟩,dvd_mul_right _ _,hp⟩
    by_contra! hn
    apply hp
    exact hf _ ((one_le_div (log_pos (by exact_mod_cast hR : (1:ℝ) < R))).mpr
      (log_le_log (by positivity) (by exact_mod_cast hn.le)))
  · contradiction

theorem Separate.product {R S : ℕ} {f g : ℝ → ℝ} (h : Separate R S f g)
    (hR : 2 ≤ R) (hS : 2 ≤ S)
    (hf : ∀ x, 1 ≤ x → f x = 0) (hg : ∀ x, 1 ≤ x → g x = 0) :
    sep R S (coef f R) (coef g S) = prodCoef R S (coef f R) (coef g S) := by
  funext q
  unfold sep prodCoef
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  by_cases hfa : coef f R a = 0
  · simp [hfa]
  by_cases hgb : coef g S b = 0
  · simp [hgb]
  obtain ⟨m,hm,ham,hfm⟩ := coeff_active hR hf (mem_Icc.mp ha).1 hfa
  obtain ⟨n,hn,hbn,hgn⟩ := coeff_active hS hg (mem_Icc.mp hb).1 hgb
  have hc := ((h m hm n hn hfm hgn).coprime_dvd_left ham).coprime_dvd_right hbn
  simp only [ite_and,ite_eq_left hc,hc.lcm_eq_mul]

theorem color_tame {R X : ℕ} (hRX : R ≤ X) {f : ℝ → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : Tame X R (coef f R) :=
  fun _ H _ ha => (H.smaller hRX).coefficient hf ha


end
end Linnik2.Skew.UnitHeight

end

/- FlatColoredGap -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def tripleWeight (R S A : ℕ) (f g u : ℝ → ℝ) (n : ℤ) : ℝ :=
  Bsum f R n.natAbs * Bsum g S n.natAbs * Bsum u A n.natAbs

theorem tag_eq {R S : ℕ} {f g : ℝ → ℝ} (h : Separate R S f g)
    (hR : 2 ≤ R) (hS : 2 ≤ S)
    (hf : ∀ x, 1 ≤ x → f x = 0) (hg : ∀ x, 1 ≤ x → g x = 0)
    (A : ℕ) (u : ℝ → ℝ) :
    tag R S A (coef f R) (coef g S) u = tripleWeight R S A f g u := by
  funext n
  rw [tag,h.product hR hS hf hg,prod_series,← bsum_series f hR hf,
    ← bsum_series g hS hg,tripleWeight]

/-- The smooth sieve times two bounded profiles supported on disjoint sets
of prime factors. The profiles and their supports may vary with X. -/
theorem colored_gap (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hu' : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S A T : ℕ} {f g : ℝ → ℝ},
      Admits X h (R*S*A) R (S*A) → 2 ≤ R → 2 ≤ S → 2 ≤ A → Separate R S f g →
      (∀ x, 1 ≤ x → f x = 0) → (∀ x, 1 ≤ x → g x = 0) →
      (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      1 ≤ T → (∀ d ∈ Icc 1 (R*S*A), d ∣ T) →
      ‖gap w X T h (tripleWeight R S A f g u) (tripleWeight R S A f g u)‖ ≤ C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨C,hC,hc'⟩ := tagged_gap u hs hc hu hu' w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc'] with X he
  intro h R S A T f g r hR hS hA hsep hf hg hf' hg' hT hm
  have hL : R*S*A ≤ X := r.elim (fun a => a.left) (fun a => a.left)
  have hRS := (Nat.le_mul_of_pos_right (R*S) (by omega : 0 < A)).trans hL
  have hr := (Nat.le_mul_of_pos_right R (by omega : 0 < S)).trans hRS
  have ht := (Nat.le_mul_of_pos_left S (by omega : 0 < R)).trans hRS
  rw [← tag_eq hsep hR hS hf hg]
  exact he r (by omega) (by omega) hA (color_tame hr hf') (color_tame ht hg') hT hm


end
end Linnik2.Skew.UnitHeight

end

/- FlatOpenShift -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def Covers (X R j : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, Budget X B → ∀ a ∈ Icc 1 R, |f a| ≤ (B^2)^j

def Represents (X L : ℕ) (Y : ℤ → ℝ) : Prop :=
  ∃ α, Covers X L 13 α ∧ series L α = Y

lemma expandBudget {X : ℕ} {B : ℝ} (h : Budget X B) : Budget X (B^2) := by
  have e := le_self_pow₀ h.one (by decide : 2 ≠ 0)
  exact ⟨h.one.trans e,fun n hn => (h.div n hn).trans e,h.harmonic.trans e⟩

theorem open_shift (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hu' : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S A : ℕ} {f g α : ℕ → ℝ},
      Admits X h (R*S*A) R (S*A) → 1 ≤ R → 1 ≤ S → 2 ≤ A → Covers X R 3 f → Covers X S 3 g →
      Covers X (R*S*A) 13 α →
      ‖bilinear (R*S*A) α (triple R S A f g u) (ShiftSum.err w X h)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨ψ,hψ,hp,hi⟩ := pieceC u hs hc
  have hint : Integrable ψ := (integrable_norm_iff hψ.aestronglyMeasurable).mp
    (by simpa using hp 0)
  let ε : ℝ := 0.000001 / 104
  obtain ⟨D,hD,hd⟩ := budget_exists ε (by norm_num [ε])
  obtain ⟨K,hK,hk⟩ := uniform_both w hw
  let M := ∫ t, ‖ψ t‖
  have hD' := zero_lt_one.trans_le hD
  have hm : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(M+1)*D^104*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 2] with X hb hX
  intro h R S A f g α r hR hS hA hf hg hα
  have hL : R*S*A ≤ X := r.elim (fun a => a.left) (fun a => a.left)
  let B := D * (X:ℝ)^ε
  have H : Budget X B := hd X hX
  obtain ⟨_,hl,hr,hf'⟩ := tag_cost (expandBudget H) hL hR hS hA hu' (hf _ H) (hg _ H)
  have hn : 0 ≤ B := zero_le_one.trans H.one
  refine (transfer f g hA hu hint hi (by positivity) (by positivity) (hα _ H) hl hr hf' (hb r)).trans ?_
  have he : ((X:ℝ)^ε)^104*(X:ℝ)^(0.999997:ℝ) = (X:ℝ)^(0.999998:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
    norm_num [ε]
  calc
    _ = M*D^104*K*(((X:ℝ)^ε)^104*(X:ℝ)^(0.999997:ℝ)) := by unfold B M; ring
    _ ≤ _ := by rw [he]; gcongr; linarith


end
end Linnik2.Skew.UnitHeight

end

/- FlatOpenGap -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

theorem open_gap (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hu' : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S A T : ℕ} {f g : ℕ → ℝ} {Y : ℤ → ℝ},
      Admits X h (R*S*A) R (S*A) → 1 ≤ R → 1 ≤ S → 2 ≤ A →
      Covers X R 3 f → Covers X S 3 g → Represents X (R*S*A) Y →
      1 ≤ T → (∀ d ∈ Icc 1 (R*S*A), d ∣ T) →
      ‖gap w X T h Y (tag R S A f g u)‖ ≤ C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨C,hC,hc'⟩ := open_shift u hs hc hu hu' w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc',eventually_ge_atTop 1] with X he hx
  rintro h R S A T f g Y r hR hS hA hf hg ⟨α,hα,rfl⟩ hT hm
  have ht := he r hR hS hA hf hg hα
  rw [lift w hw hx hT hm,tag_series f g hA hu] at ht
  exact ht

lemma covers_coef {X R : ℕ} (hR : R ≤ X) {u : ℝ → ℝ}
    (hu : ∀ B, Budget X B → ∀ x, |u x| ≤ B^2) :
    Covers X R 3 (coef u R) := by
  intro B H n hn
  have h := H.smaller hR
  have hB := zero_le_one.trans H.one
  calc
    _ ≤ B * ((∑ s ∈ Icc 1 R, |factor s|) * B^2) := by
      rw [coef,abs_mul]
      apply mul_le_mul ((cost_divwt (mem_Icc.mp hn).1).trans (h.short hn)) _
        (abs_nonneg _) hB
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun s _ => ?_
      split
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hu _ H _) (abs_nonneg _)
      · rw [abs_zero]
        positivity
    _ ≤ B^2 * (B^2 * B^2) := by
      have := h.mass
      have he := le_self_pow₀ H.one (by decide : 2 ≠ 0)
      gcongr
    _ = _ := by ring


end
end Linnik2.Skew.UnitHeight

end

/- FlatPacking -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def decode (R : ℕ) (t : ℝ) := ⌊exp (t * log R)⌋₊

def pack (R : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t < 1 ∧ decode R t ∈ P then f (decode R t) else 0

def wave (p : ℕ) (n : ℤ) : ℝ :=
  (ArithmeticFunction.moebius p : ℝ) * (ramSum p n.natAbs : ℝ) / (p.totient : ℝ)

def pulse (P : Finset ℕ) (f : ℕ → ℝ) (n : ℤ) := ∑ p ∈ P, f p * wave p n

variable {R X : ℕ} {P : Finset ℕ} {f : ℕ → ℝ}

lemma pack_zero (R : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) (ht : 1 ≤ t) :
    pack R P f t = 0 := by simp [pack,ht.not_gt]

lemma pack_at (hR : 2 ≤ R) (hp : P ⊆ Ico 1 R) {d : ℕ} (hd : 1 ≤ d) :
    pack R P f (log d / log R) = if d ∈ P then f d else 0 := by
  have hr : 0 < log R := log_pos (by exact_mod_cast hR : (1:ℝ) < R)
  have he : decode R (log d / log R) = d := by
    rw [decode,div_mul_cancel₀ _ hr.ne',exp_log (by positivity),Nat.floor_natCast]
  by_cases h : d ∈ P
  · have hd' := (mem_Ico.mp (hp h)).2
    have hw : log d / log R < 1 := (div_lt_one hr).mpr (log_lt_log (by positivity) (by exact_mod_cast hd'))
    simp [pack,hw,he,h]
  · simp [pack,he,h]

theorem pack_sum (hR : 2 ≤ R) (hp : P ⊆ Ico 1 R) (f : ℕ → ℝ) (n : ℤ) :
    Bsum (pack R P f) R n.natAbs = pulse P f n := by
  have h : P ⊆ Icc 1 R := hp.trans Ico_subset_Icc_self
  unfold Bsum pulse
  refine Eq.trans ?_ ((sum_subset h (f:=fun d => if d ∈ P then f d * wave d n else 0)
    (fun d _ hd => ite_eq_right hd)).symm.trans ?_)
  · refine sum_congr rfl fun p he => ?_
    rw [pack_at hR hp (mem_Icc.mp he).1]
    unfold wave
    split <;> ring
  · exact sum_congr rfl fun p he => ite_eq_left he

lemma pack_cost (hR : R ≤ X) (hf : ∀ B, Budget X B → ∀ p ∈ P, |f p| ≤ B^2) :
    Covers X R 3 (coef (pack R P f) R) := by
  refine covers_coef hR fun B H x => ?_
  unfold pack
  split
  next h => exact hf _ H _ h.2
  next => rw [abs_zero]; positivity


end
end Linnik2.Skew.UnitHeight

end

/- FlatFunctional -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

variable {w : 𝓢(ℝ,ℂ)} {X : ℕ}

lemma finite_gap (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) (hX : 1 ≤ X)
    (T : ℕ) (h : ℤ) (Y V : ℤ → ℝ) :
    gap w X T h Y V =
      (∑ n ∈ Icc (-(2*(X:ℤ))) (2*X), w ((n:ℝ)/X) * (Y n:ℂ) * (V (n+h):ℂ)) -
      (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T, Y j * V ((j:ℤ)+h):ℝ) / T : ℝ) := by
  unfold gap
  congr 1
  apply tsum_eq_sum
  intro n hn
  have h0 : w ((n:ℝ)/X) = 0 := by
    by_contra hne
    have hz : 0 < (X:ℝ) := by positivity
    have hb := hw _ hne
    rw [abs_div,abs_of_pos hz,div_le_iff₀ hz] at hb
    have hbn : |n| ≤ 2*(X:ℤ) := by exact_mod_cast hb
    exact hn (mem_Icc.mpr (abs_le.mp hbn))
  rw [h0,zero_mul,zero_mul]

def functional (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) (hX : 1 ≤ X)
    (T : ℕ) (h : ℤ) (Y : ℤ → ℝ) : (ℤ → ℝ) →ₗ[ℝ] ℂ where
  toFun := gap w X T h Y
  map_add' V W := by
    simp only [finite_gap hw hX,Pi.add_apply,Complex.ofReal_add,mul_add,sum_add_distrib,add_div]
    ring
  map_smul' r V := by
    simp only [finite_gap hw hX,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
      Complex.real_smul,Complex.ofReal_div,Complex.ofReal_sum,mul_sub,mul_sum]
    congr 1
    · exact sum_congr rfl fun n _ => by ring
    · simp only [div_eq_mul_inv,mul_sum,sum_mul]
      exact sum_congr rfl fun n _ => by ring


end
end Linnik2.Skew.UnitHeight

end

/- FlatTester -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def tagged (V : ℤ → ℝ) (u : ℝ → ℝ) (A : ℕ) (n : ℤ) : ℝ := V n * Bsum u A n.natAbs

def Test (X : ℕ) (h : ℤ) (A T : ℕ) (u : ℝ → ℝ) (Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ)
    (K : ℝ) (Y : ℤ → ℝ) : Prop :=
  ∀ {R S : ℕ} {f g : ℕ → ℝ},
    Admits X h (R*S*A) R (S*A) → 1 ≤ R → 1 ≤ S →
    Covers X R 3 f → Covers X S 3 g → Represents X (R*S*A) Y →
    (∀ d ∈ Icc 1 (R*S*A), d ∣ T) →
    ‖Γ (tag R S A f g u)‖ ≤ K

variable {X R S A T : ℕ} {P M : Finset ℕ} {f g : ℕ → ℝ} {h : ℤ}
  {u : ℝ → ℝ} {Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ} {K : ℝ} {Y : ℤ → ℝ}

def Fits (X : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) :=
  ∀ B, Budget X B → ∀ p ∈ P, |f p| ≤ B^2

lemma Fits.paired (hp : P ⊆ Ico 1 R) (hm : M ⊆ Ico 1 S) (hR : 2 ≤ R) (hS : 2 ≤ S)
    (hsep : ∀ p ∈ P, ∀ m ∈ M, f p ≠ 0 → g m ≠ 0 → p.Coprime m) :
    Separate R S (pack R P f) (pack S M g) := by
  intro p e m i
  rw [pack_at hR hp (mem_Icc.mp e).1,pack_at hS hm (mem_Icc.mp i).1]
  split
  next he =>
    split
    next hi => exact hsep p he m hi
    next => simp
  next => simp

theorem Test.product (H : Test X h A T u Γ K Y)
    (r : Admits X h (R*S*A) R (S*A)) (hR : 2 ≤ R) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hp : P ⊆ Ico 1 R) (hm : M ⊆ Ico 1 S)
    (hf : Fits X P f) (hg : Fits X M g)
    (hsep : ∀ p ∈ P, ∀ m ∈ M, f p ≠ 0 → g m ≠ 0 → p.Coprime m)
    (hY : Represents X (R*S*A) Y) (hT : ∀ d ∈ Icc 1 (R*S*A), d ∣ T) :
    ‖Γ (tagged (pulse P f * pulse M g) u A)‖ ≤ K := by
  have hL : R*S*A ≤ X := r.elim (fun a => a.left) (fun a => a.left)
  have hRS := (Nat.le_mul_of_pos_right (R*S) (by omega : 0 < A)).trans hL
  have hr := (Nat.le_mul_of_pos_right R (by omega : 0 < S)).trans hRS
  have ht := (Nat.le_mul_of_pos_left S (by omega : 0 < R)).trans hRS
  have he := H r (by omega) (by omega) (pack_cost hr hf) (pack_cost ht hg) hY hT
  rw [tag_eq (Fits.paired hp hm hR hS hsep) hR hS (pack_zero _ _ _) (pack_zero _ _ _)] at he
  have e : tripleWeight R S A (pack R P f) (pack S M g) u = tagged (pulse P f * pulse M g) u A := by
    funext n
    rw [tripleWeight,tagged,Pi.mul_apply,pack_sum hR hp,pack_sum hS hm]
  rwa [e] at he


end
end Linnik2.Skew.UnitHeight

end

/- MaskBits -/
section
namespace Linnik2.Skew.Screen
open Finset Filter Function
open scoped BigOperators
open scoped Topology

noncomputable section

variable {I : Type*} [DecidableEq I]

def red (b : Bool) : ℝ := if b then 2 else 0
def blue (b : Bool) : ℝ := if b then 0 else 2

lemma red_blue (b : Bool) : red b * blue b = 0 := by cases b <;> norm_num [red,blue]

lemma red_mean : (𝔼 b, red b) = 1 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  norm_num [red]

lemma blue_mean : (𝔼 b, blue b) = 1 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  norm_num [blue]

def paint (s : Finset I) (z : I → Bool) : ℝ := ∏ i ∈ s, blue (z i)

omit [DecidableEq I] in
theorem bounded (s : Finset I) (z : I → Bool) : |paint s z| ≤ 2^s.card := by
  rw [paint,abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (g:=fun _ => (2:ℝ)) ?_).trans_eq (prod_const _)
  intro i _
  cases hi : z i <;> norm_num [blue]

lemma distinct {s : Finset I} {i : I} (hi : i ∈ s) (z : I → Bool) :
    red (z i) * paint s z = 0 := by
  rw [paint,← mul_prod_erase _ _ hi,← mul_assoc,red_blue,zero_mul]

theorem coloring [Fintype I] (s : Finset I) (i : I) :
    (𝔼 z : I → Bool, red (z i) * paint s z) = if i ∈ s then 0 else 1 := by
  by_cases hi : i ∈ s
  · simp only [distinct hi,ite_eq_left hi,expect_const univ_nonempty]
  let u := fun j : I => if j = i then red else blue
  have he (z : I → Bool) : (∏ j ∈ insert i s, u j (z j)) = red (z i)*paint s z := by
    rw [prod_insert hi,paint]
    have h : u i = red := by simp [u]
    rw [h]
    exact congrArg (red (z i) * ·) (prod_congr rfl fun j hj => by
      have hn : j ≠ i := by rintro rfl; contradiction
      simp [u,hn])
  have ho (j : I) : (𝔼 v, u j v) = 1 := by unfold u; split <;> [exact red_mean; exact blue_mean]
  rw [ite_eq_right hi]
  simp_rw [← he]
  rw [GridCS.sample_prod]
  exact prod_eq_one fun j _ => ho j


end
end Linnik2.Skew.Screen

end

/- ScreenRows -/
section
namespace Linnik2.Skew.Screen
open Finset Filter Function
open scoped BigOperators
open scoped Topology

noncomputable section

variable {P : Finset ℕ}

def first (z : P → Bool) (p : ℕ) := if h : p ∈ P then red (z ⟨p,h⟩) else 0

def mask (P : Finset ℕ) (n : ℕ) : Finset P := univ.filter (fun p => p.val ∣ n)

def other (z : P → Bool) (n : ℕ) := paint (mask P n) z

lemma first_le (z : P → Bool) (p : ℕ) : |first z p| ≤ 2 := by
  unfold first
  split
  · unfold red
    split <;> norm_num
  · norm_num

lemma mask_le (hp : ∀ p ∈ P, Nat.Prime p) {n : ℕ} (hn : 0 < n) :
    (mask P n).card ≤ n.primeFactors.card := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro p h
  exact Nat.mem_primeFactors.mpr ⟨hp _ p.property, (mem_filter.mp h).2,hn.ne'⟩

theorem other_le (hp : ∀ p ∈ P, Nat.Prime p) {n : ℕ} (hn : 0 < n) (z : P → Bool) :
    |other z n| ≤ n.divisors.card := by
  refine (bounded _ _).trans ?_
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  calc
    _ ≤ (2:ℝ)^n.primeFactors.card := pow_le_pow_right₀ (by norm_num) (mask_le hp hn)
    _ = ∏ _i ∈ n.primeFactors, (2:ℝ) := (prod_const _).symm
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => by norm_num) ?_
      intro p h
      have hy := Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from h)
      exact_mod_cast (show 2 ≤ n.factorization p + 1 by omega)

theorem separate (z : P → Bool) {p n : ℕ} (hp : p ∈ P) (hd : p ∣ n) :
    first z p * other z n = 0 := by
  rw [first,dite_eq_left hp]
  exact distinct (mem_filter.mpr ⟨mem_univ _,hd⟩ : (⟨p,hp⟩ : P) ∈ mask P n) z

theorem average {p : ℕ} (hp : p ∈ P) (n : ℕ) :
    (𝔼 z : P → Bool, first z p * other z n) = if p ∣ n then 0 else 1 := by
  simp only [first,dite_eq_left hp,other,coloring,mask,mem_filter,mem_univ,true_and]


end
end Linnik2.Skew.Screen

end

/- ScreenForm -/
section
namespace Linnik2.Skew.Screen
open Finset Filter Function
open scoped BigOperators
open scoped Topology

noncomputable section

abbrev Array2 := ℕ → ℕ → ℂ

def form (P M : Finset ℕ) (F : Array2) (f g : ℕ → ℝ) : ℂ :=
  ∑ p ∈ P, ∑ m ∈ M, ((f p * g m : ℝ) : ℂ) * F p m

def Bound (P M : Finset ℕ) (F : Array2) (K : ℝ) : Prop :=
  ∀ f g : ℕ → ℝ, (∀ p ∈ P, |f p| ≤ 1) → (∀ m ∈ M, |g m| ≤ 1) →
    ‖form P M F f g‖ ≤ K

def SplitBound (P M : Finset ℕ) (F : Array2) (K : ℝ) : Prop :=
  ∀ f g : ℕ → ℝ, (∀ p ∈ P, |f p| ≤ 2) → (∀ m ∈ M, |g m| ≤ m.divisors.card) →
    (∀ p ∈ P, ∀ m ∈ M, p ∣ m → f p * g m = 0) → ‖form P M F f g‖ ≤ K

def gate (w : ℕ → ℕ → ℝ) (F : Array2) : Array2 := fun p m => (w p m : ℂ)*F p m

variable {P M : Finset ℕ} {F : Array2} {K : ℝ}

lemma randomize {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (a b : Ω → ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ p ∈ P, ∀ m ∈ M, (𝔼 z, a z p * b z m) = w p m)
    (f g : ℕ → ℝ) (h : ∀ z : Ω, ‖form P M F (f*a z) (g*b z)‖ ≤ K) :
    ‖form P M (gate w F) f g‖ ≤ K := by
  have he : form P M (gate w F) f g = 𝔼 z, form P M F (f*a z) (g*b z) := by
    simp only [form,gate,Pi.mul_apply,expect_sum_comm]
    refine sum_congr rfl fun p hp => sum_congr rfl fun m hm => ?_
    rw [←hw p hp m hm]
    have hc : ((𝔼 z, a z p * b z m : ℝ) : ℂ) = 𝔼 z, ((a z p * b z m : ℝ) : ℂ) :=
      RCLike.ofReal_expect (K:=ℂ) _ _
    rw [hc,expect_mul,mul_expect]
    refine expect_congr rfl fun z _ => ?_
    push_cast
    ring
  rw [he]
  exact le_trans (RCLike.norm_expect_le (K:=ℂ)) (expect_le univ_nonempty fun z _ => h z)

def free (F : Array2) : Array2 := gate (fun p m => if p ∣ m then 0 else 1) F

theorem SplitBound.sieve (h : SplitBound P M F K)
    (hp : ∀ p ∈ P, Nat.Prime p) (hm : ∀ m ∈ M, 0 < m) :
    Bound P M (free F) K := by
  intro f g hf hg
  refine randomize (Ω:=P → Bool) first other _ (fun p e m _ => average e m) f g ?_
  intro z
  refine h _ _ (fun p e => ?_) (fun m e => ?_) ?_
  · rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf p e)).trans (first_le z p)
  · rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg m e)).trans (other_le hp (hm m e) z)
  · intro p e m _ d
    simp only [Pi.mul_apply,mul_mul_mul_comm (f p) _ (g m),separate z e d,mul_zero]


end
end Linnik2.Skew.Screen

end

/- ScreenMatch -/
section
namespace Linnik2.Skew.Screen
open Finset Filter Function
open scoped BigOperators
open scoped Topology

noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I]

def spin (b : Bool) : ℝ := if b then 1 else -1

lemma spin_mean : (𝔼 b, spin b) = 0 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  norm_num [spin]

lemma spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

lemma spin_pair (i j : I) :
    (𝔼 z : I → Bool, spin (z i)*spin (z j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [spin_sq,expect_const univ_nonempty,ite_true]
  rw [GridCS.resample i]
  simp only [update_self,update_of_ne (Ne.symm h),←expect_mul,spin_mean,zero_mul,
    expect_const univ_nonempty,ite_eq_right h]

def atLabel {s : Finset ℕ} (z : s → Bool) (j : ℕ) : ℝ :=
  if e : j ∈ s then spin (z ⟨j,e⟩) else 0

lemma atLabel_abs {s : Finset ℕ} (z : s → Bool) (j : ℕ) : |atLabel z j| ≤ 1 := by
  unfold atLabel
  split
  · unfold spin
    split <;> norm_num
  · norm_num

lemma sameLabel {s : Finset ℕ} {i : ℕ} (e : i ∈ s) (j : ℕ) :
    (𝔼 z : s → Bool, atLabel z i * atLabel z j) = if i = j then 1 else 0 := by
  by_cases h : j ∈ s
  · simp only [atLabel,dite_eq_left e,dite_eq_left h,spin_pair,Subtype.mk.injEq]
  have ne : i ≠ j := by rintro rfl; contradiction
  simp only [atLabel,dite_eq_right h,mul_zero,expect_const univ_nonempty,ite_eq_right ne]

variable {P M : Finset ℕ} {F : Array2} {K : ℝ}

def equal (x y : ℕ → ℕ) (F : Array2) : Array2 :=
  gate (fun p m => if x p = y m then 1 else 0) F

lemma Bound.equal (h : Bound P M F K) (x y : ℕ → ℕ) :
    Bound P M (Screen.equal x y F) K := by
  intro f g hf hg
  refine randomize (Ω:=P.image x → Bool) (fun z p => atLabel z (x p))
    (fun z m => atLabel z (y m)) _ (fun p e m _ => sameLabel (mem_image_of_mem x e) (y m))
    f g ?_
  intro z
  refine h _ _ (fun p e => ?_) (fun m e => ?_)
  · rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf p e)).trans (atLabel_abs z _)
  · rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg m e)).trans (atLabel_abs z _)


end
end Linnik2.Skew.Screen

end

/- ScreenTriangle -/
section
namespace Linnik2.Skew.Screen
open Finset Filter Function
open scoped BigOperators
open scoped Topology

noncomputable section

variable {P M : Finset ℕ} {F : Array2} {K : ℝ}

def less (x y : ℕ → ℕ) (F : Array2) : Array2 :=
  fun p m => if x p < y m then F p m else 0

lemma unfold_step (P M : Finset ℕ) (F : Array2) (x y : ℕ → ℕ) (f g : ℕ → ℝ) :
    form P M (less x y F) f g =
      form P M (less (fun p => x p / 2) (fun m => y m / 2) F) f g +
      form P M (equal (fun p => x p / 2) (fun m => y m / 2) F)
        (fun p => if x p % 2 = 0 then f p else 0)
        (fun m => if y m % 2 = 1 then g m else 0) := by
  simp only [form,←sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
  simp only [less,equal,gate]
  rcases lt_trichotomy (x p / 2) (y m / 2) with h|h|h
  · simp [h,h.ne,show x p < y m by omega]
  · by_cases l : x p < y m
    · simp [h,l,show x p % 2 = 0 by omega,show y m % 2 = 1 by omega]
    · by_cases t : x p % 2 = 0
      · simp [h,l,show y m % 2 ≠ 1 by omega]
      · simp [h,l,t]
  · simp [h.not_gt,h.ne',show ¬ x p < y m by omega]

theorem Bound.triangle (h : Bound P M F K) (k : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ p ∈ P, x p < 2^k) (hy : ∀ m ∈ M, y m < 2^k) :
    Bound P M (less x y F) (k*K) := by
  induction k generalizing x y with
  | zero =>
    intro f g _ _
    have h0 : form P M (less x y F) f g = 0 := by
      refine sum_eq_zero fun p _ => sum_eq_zero fun m hm => ?_
      have hm' : y m < 1 := hy m hm
      simp [less,show ¬ x p < y m by omega]
    simp [h0]
  | succ k ih =>
    have h1 := ih (fun p => x p / 2) (fun m => y m / 2)
      (fun p hp => by have e := hx p hp; rw [pow_succ] at e; omega)
      (fun m hm => by have e := hy m hm; rw [pow_succ] at e; omega)
    have h2 := h.equal (fun p => x p / 2) (fun m => y m / 2)
    intro f g hf hg
    rw [unfold_step,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add (h1 f g hf hg) (h2 _ _ ?_ ?_))
    · intro p hp
      split <;> [exact hf p hp; simp]
    · intro m hm
      split <;> [exact hg m hm; simp]


end
end Linnik2.Skew.Screen

end

/- ScreenExtract -/
section
namespace Linnik2.Skew.Screen
open Finset Filter Function
open scoped BigOperators
open scoped Topology

noncomputable section

variable {P M : Finset ℕ} {F : Array2} {K : ℝ} {D E X : ℕ}

def sectionSum (P M : Finset ℕ) (F : Array2) (f : ℕ → ℝ) (D : ℕ) : ℂ :=
  ∑ p ∈ P, ∑ m ∈ M, if p*m ≤ D ∧ ¬p ∣ m then (f p:ℂ)*F p m else 0

def strip (P M : Finset ℕ) (F : Array2) (f : ℕ → ℝ) (E D : ℕ) : ℂ :=
  ∑ p ∈ P, ∑ m ∈ M, if E < p*m ∧ p*m ≤ D ∧ ¬p ∣ m then (f p:ℂ)*F p m else 0

theorem Bound.cut (h : Bound P M (free F) K)
    (hp : ∀ p ∈ P, 1 ≤ p ∧ p ≤ X) (hm : ∀ m ∈ M, 0 < m)
    (hd : D ≤ X) (f : ℕ → ℝ) (hf : ∀ p ∈ P, |f p| ≤ 1) :
    ‖sectionSum P M F f D‖ ≤ (↑(Nat.log 2 X + 1 : ℕ) : ℝ)*K := by
  have h0 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have e : sectionSum P M F f D =
      form P M (less (fun p => p-1) (fun m => D/m) (free F)) f (fun _ => 1) := by
    refine sum_congr rfl fun p he => sum_congr rfl fun m hme => ?_
    have hp1 := (hp p he).1
    have iff' : p-1 < D/m ↔ p*m ≤ D := by rw [←Nat.le_div_iff_mul_le (hm m hme)]; omega
    by_cases b : p*m ≤ D <;> by_cases c : p ∣ m <;> simp [less,free,gate,iff',b,c]
  rw [e]
  exact h.triangle _ _ _ (fun p he => lt_of_le_of_lt
    ((Nat.sub_le _ _).trans (hp p he).2) h0) (fun _ _ =>
      lt_of_le_of_lt ((Nat.div_le_self _ _).trans hd) h0) _ _ hf (fun _ _ => by simp)

theorem SplitBound.extract (h : SplitBound P M F K)
    (hp : ∀ p ∈ P, Nat.Prime p) (hp' : ∀ p ∈ P, p ≤ X) (hm : ∀ m ∈ M, 0 < m)
    (he : E ≤ D) (hd : D ≤ X) (f : ℕ → ℝ) (hf : ∀ p ∈ P, |f p| ≤ 1) :
    ‖strip P M F f E D‖ ≤ 2 * ((Nat.log 2 X:ℝ) + 1) * K := by
  have e : strip P M F f E D = sectionSum P M F f D - sectionSum P M F f E := by
    simp only [strip,sectionSum,←sum_sub_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
    by_cases b : p*m ≤ E
    · simp [b,b.trans he,b.not_gt]
    · simp [b,lt_of_not_ge b]
  have h1 := h.sieve hp hm
  have h2 (p) (t : p ∈ P) : 1 ≤ p ∧ p ≤ X := ⟨(hp p t).pos,hp' p t⟩
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (h1.cut h2 hm hd f hf)
    (h1.cut h2 hm (he.trans hd) f hf)).trans ?_)
  push_cast
  exact le_of_eq (by ring)


end
end Linnik2.Skew.Screen

end

/- FlatMatrix -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def matrix (Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ) (u : ℝ → ℝ) (A : ℕ) : Screen.Array2 :=
  fun p m => Γ (tagged (wave p * wave m) u A)

lemma matrix_form (Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ) (u : ℝ → ℝ) (A : ℕ) (P M : Finset ℕ)
    (f g : ℕ → ℝ) :
    Screen.form P M (matrix Γ u A) f g = Γ (tagged (pulse P f * pulse M g) u A) := by
  have e : tagged (pulse P f * pulse M g) u A =
      ∑ p ∈ P, ∑ m ∈ M, (f p * g m) • tagged (wave p * wave m) u A := by
    funext n
    simp only [tagged,Pi.mul_apply,pulse,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_mul_sum]
    simp only [sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  simp only [map_sum,map_smul,Complex.real_smul,Screen.form,matrix]

lemma two_budget {X : ℕ} {B : ℝ} (hX : 2 ≤ X) (H : Budget X B) : 2 ≤ B^2 := by
  have hc : (2:ℕ).divisors.card = 2 := by decide
  have hb := H.short (mem_Icc.mpr ⟨by decide,hX⟩)
  rw [hc,Nat.cast_ofNat] at hb
  exact hb.trans (le_self_pow₀ H.one (by decide : 2 ≠ 0))


end
end Linnik2.Skew.UnitHeight

end

/- FlatStrip -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def Offers (X : ℕ) (h : ℤ) (A R S : ℕ) :=
  Admits X h (R*S*A) R (S*A) ∨ Admits X h (S*R*A) S (R*A)

variable {X R S A T : ℕ} {P M : Finset ℕ} {h : ℤ}
  {u : ℝ → ℝ} {Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ} {K : ℝ} {Y : ℤ → ℝ}

lemma Offers.size (r : Offers X h A R S) : R*S*A ≤ X := by
  rcases r with (a|a)|(a|a)
  · exact a.left
  · exact a.left
  · rw [mul_comm R]; exact a.left
  · rw [mul_comm R]; exact a.left

theorem Test.split (H : Test X h A T u Γ K Y)
    (r : Offers X h A R S) (hR : 2 ≤ R) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hp : P ⊆ Ico 1 R) (hm : M ⊆ Ico 1 S) (hp' : ∀ p ∈ P, Nat.Prime p)
    (hY : Represents X (R*S*A) Y) (hT : ∀ d ∈ Icc 1 (R*S*A), d ∣ T) :
    Screen.SplitBound P M (matrix Γ u A) K := by
  have hRS := (Nat.le_mul_of_pos_right (R*S) (by omega : 0 < A)).trans r.size
  have ht := (Nat.le_mul_of_pos_left S (by omega : 0 < R)).trans hRS
  intro f g hf hg hsep
  have h1 : Fits X P f := fun _ H' p e => (hf p e).trans (two_budget (hS.trans ht) H')
  have h2 : Fits X M g := fun _ H' m e => (hg m e).trans ((H'.short
    (mem_Icc.mpr ⟨(mem_Ico.mp (hm e)).1,(mem_Ico.mp (hm e)).2.le.trans ht⟩)).trans
    (le_self_pow₀ H'.one (by decide : 2 ≠ 0)))
  have h3 (p : ℕ) (e : p ∈ P) (m : ℕ) (i : m ∈ M) (a : f p ≠ 0) (b : g m ≠ 0) :
      p.Coprime m := (hp' p e).coprime_iff_not_dvd.mpr fun d => mul_ne_zero a b (hsep p e m i d)
  rw [matrix_form]
  rcases r with r|r
  · exact H.product r hR hS hA hp hm h1 h2 h3 hY hT
  · rw [mul_comm (pulse _ _)]
    rw [mul_comm R S] at hY hT
    exact H.product r hS hR hA hm hp h2 h1 (fun m i p e b a => (h3 p e m i a b).symm) hY hT


end
end Linnik2.Skew.UnitHeight

end

/- FlatWave -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

lemma wave_factors {q : ℕ} (hq : Squarefree q) (n : ℤ) :
    wave q n = ∏ p ∈ q.primeFactors, aloc p n.natAbs := by
  by_cases h : n.natAbs = 0
  · have he : ramSum q n.natAbs = ramSum q q := by simp [ramSum,h]
    rw [wave,he,pieceA q q (Nat.pos_of_ne_zero hq.ne_zero) hq]
    exact prod_congr rfl fun p hp => by simp [aloc,Nat.dvd_of_mem_primeFactors hp,h]
  exact pieceA q n.natAbs (Nat.pos_of_ne_zero h) hq

lemma wave_non {q : ℕ} (hq : ¬ Squarefree q) : wave q = 0 := by
  funext n
  simp [wave,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

theorem wave_mul {r s : ℕ} (h : Nat.Coprime r s) :
    wave (r*s) = wave r * wave s := by
  by_cases hr : Squarefree r
  · by_cases hs : Squarefree s
    · funext n
      rw [Pi.mul_apply,wave_factors ((Nat.squarefree_mul h).mpr ⟨hr,hs⟩),wave_factors hr,
        wave_factors hs,h.primeFactors_mul,prod_union h.disjoint_primeFactors]
    · rw [wave_non (fun ht => hs ((Nat.squarefree_mul h).mp ht).2),wave_non hs,mul_zero]
  · rw [wave_non (fun ht => hr ((Nat.squarefree_mul h).mp ht).1),wave_non hr,zero_mul]

lemma wave_square {p m : ℕ} (hp : p.Prime) (hd : p ∣ m) : wave (p*m) = 0 :=
  wave_non (fun h => hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul h) hd)


end
end Linnik2.Skew.UnitHeight

end

/- FlatMarked -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def tally (P : Finset ℕ) (f : ℕ → ℝ) (d : ℕ) := ∑ p ∈ P, if p ∣ d then f p else 0

def marked (P : Finset ℕ) (f : ℕ → ℝ) (E D : ℕ) := pulse (Ioc E D) (tally P f)

variable {S p E D : ℕ}

lemma unpack_wave (hp : p.Prime) (hS : D < p*S) (n : ℤ) (x : ℝ) :
    (∑ d ∈ Ioc E D, (if p ∣ d then x else 0) * wave d n) =
    ∑ m ∈ Ico 1 S, if E < p*m ∧ p*m ≤ D ∧ ¬p ∣ m then x * (wave p * wave m) n else 0 := by
  calc
    _ = ∑ d ∈ (Ioc E D).filter (p ∣ ·), x * wave d n := by
      rw [sum_filter]
      exact sum_congr rfl fun d _ => by split <;> simp
    _ = ∑ m ∈ (Ico 1 S).filter (fun m => E < p*m ∧ p*m ≤ D), x * wave (p*m) n := by
      symm
      refine sum_nbij' (fun m => p*m) (fun d => d/p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m e
        exact mem_filter.mpr ⟨mem_Ioc.mpr (mem_filter.mp e).2,dvd_mul_right _ _⟩
      · intro d e
        obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp e).1
        have hd := Nat.mul_div_cancel' (mem_filter.mp e).2
        rw [mem_filter,hd,mem_Ico]
        have h := (Nat.mul_lt_mul_left hp.pos).mp (hd.trans_lt (r.trans_lt hS))
        have h0 : d/p ≠ 0 := by intro h0; rw [h0,mul_zero] at hd; omega
        exact ⟨⟨Nat.pos_of_ne_zero h0,h⟩,l,r⟩
      · exact fun m _ => Nat.mul_div_cancel_left _ hp.pos
      · exact fun d e => Nat.mul_div_cancel' (mem_filter.mp e).2
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases h : p ∣ m
      · simp [h,wave_square hp h]
      · simp [h,wave_mul (hp.coprime_iff_not_dvd.mpr h)]

theorem marked_eq {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hS : ∀ p ∈ P, D < p*S)
    (f : ℕ → ℝ) (E : ℕ) (u : ℝ → ℝ) (A : ℕ) :
    tagged (marked P f E D) u A =
      ∑ p ∈ P, ∑ m ∈ Ico 1 S, if E < p*m ∧ p*m ≤ D ∧ ¬p ∣ m then
        f p • tagged (wave p * wave m) u A else 0 := by
  funext n
  simp only [tagged,marked,pulse,tally,sum_mul,Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun p e => ?_
  rw [←sum_mul,unpack_wave (hp p e) (hS p e) n,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  split <;> simp [tagged,mul_assoc]


end
end Linnik2.Skew.UnitHeight

end

/- FlatSharp -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

variable {X R S A T E D : ℕ} {P : Finset ℕ} {h : ℤ}
  {u : ℝ → ℝ} {Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ} {K : ℝ} {Y : ℤ → ℝ}

theorem Test.block (H : Test X h A T u Γ K Y)
    (r : Offers X h A R S) (hR : 2 ≤ R) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hp : P ⊆ Ico 1 R) (hp' : ∀ p ∈ P, Nat.Prime p)
    (hs : ∀ p ∈ P, D < p*S) (he : E ≤ D) (hd : D ≤ X)
    (hY : Represents X (R*S*A) Y) (hT : ∀ d ∈ Icc 1 (R*S*A), d ∣ T)
    (f : ℕ → ℝ) (hf : ∀ p ∈ P, |f p| ≤ 1) :
    ‖Γ (tagged (marked P f E D) u A)‖ ≤ 2 * ((Nat.log 2 X:ℝ) + 1) * K := by
  have ht := H.split r hR hS hA hp (Subset.refl (Ico 1 S)) hp' hY hT
  have hRS := (Nat.le_mul_of_pos_right (R*S) (by omega : 0 < A)).trans r.size
  have hr := (Nat.le_mul_of_pos_right R (by omega : 0 < S)).trans hRS
  have hm (m : ℕ) (e : m ∈ Ico 1 S) : 0 < m := (mem_Ico.mp e).1
  have e := ht.extract hp' (fun p i => (mem_Ico.mp (hp i)).2.le.trans hr) hm he hd f hf
  have heq : Γ (tagged (marked P f E D) u A) =
      Screen.strip P (Ico 1 S) (matrix Γ u A) f E D := by
    rw [marked_eq hp' hs]
    simp only [map_sum,Screen.strip,matrix]
    refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
    split <;> simp [Complex.real_smul]
  rwa [heq]


end
end Linnik2.Skew.UnitHeight

end

/- FlatRepresent -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

variable {X R S A T E D : ℕ} {P : Finset ℕ} {h : ℤ}
  {u : ℝ → ℝ} {Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ} {K : ℝ} {Y : ℤ → ℝ}

lemma tally_bound {f : ℕ → ℝ} (hf : ∀ p ∈ P, |f p| ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    |tally P f d| ≤ d.divisors.card := by
  have e : P.filter (· ∣ d) ⊆ d.divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,Nat.ne_of_gt hd⟩
  rw [tally,←sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ P.filter (· ∣ d), (1:ℝ) := sum_le_sum fun p he => hf p (mem_filter.mp he).1
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast card_le_card e

lemma pulse_rep {M : Finset ℕ} (hm : M ⊆ Ico 1 R) (hr : 2 ≤ R) (ha : 2 ≤ A)
    (hx : R*A ≤ X) (hu : ∀ x, 1 ≤ x → u x = 0) (hu' : ∀ x, |u x| ≤ 1)
    {f : ℕ → ℝ} (hf : Fits X M f) :
    Represents X (R*A) (tagged (pulse M f) u A) := by
  have hR := (Nat.le_mul_of_pos_right R (by omega : 0 < A)).trans hx
  have hA := (Nat.le_mul_of_pos_left A (by omega : 0 < R)).trans hx
  refine ⟨prodCoef R A (coef (pack R M f) R) (coef u A),?_,?_⟩
  · intro B H q hq
    have hb := expandBudget H
    have ha' := hb.smaller hA
    exact (prod_cost (j:=3) (k:=3) hb (Icc_subset_Icc le_rfl hx hq)
      (pack_cost hR hf _ H) (fun _ h => ha'.coefficient hu' h)).trans
        (pow_le_pow_right₀ hb.one (by decide))
  · funext n
    rw [prod_series,←bsum_series _ hr (pack_zero _ _ _),←bsum_series _ ha hu,
      pack_sum hr hm,tagged]

theorem marked_rep (hd : D < R) (hr : 2 ≤ R) (ha : 2 ≤ A) (hx : R*A ≤ X)
    (hu : ∀ x, 1 ≤ x → u x = 0) (hu' : ∀ x, |u x| ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ p ∈ P, |f p| ≤ 1) :
    Represents X (R*A) (tagged (marked P f E D) u A) := by
  have hR := (Nat.le_mul_of_pos_right R (by omega : 0 < A)).trans hx
  have hsub : Ioc E D ⊆ Ico 1 R := by
    intro i hi
    rw [mem_Ioc] at hi
    exact mem_Ico.mpr ⟨by omega,hi.2.trans_lt hd⟩
  refine pulse_rep hsub hr ha hx hu hu' ?_
  intro B H i hi
  obtain ⟨h,h'⟩ := mem_Ico.mp (hsub hi)
  exact (tally_bound hf h).trans ((H.short (mem_Icc.mpr ⟨h,h'.le.trans hR⟩)).trans
    (le_self_pow₀ H.one (by decide : 2 ≠ 0)))


end
end Linnik2.Skew.UnitHeight

end

/- FlatPieces -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

variable {X R S A T E D : ℕ} {P : Finset ℕ} {h : ℤ}
  {u : ℝ → ℝ} {Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ} {K : ℝ} {Y : ℤ → ℝ}

def Slice (X : ℕ) (h : ℤ) (A D : ℕ) (P : Finset ℕ) : Prop :=
  ∃ R S : ℕ, Offers X h A R S ∧ 2 ≤ R ∧ 2 ≤ S ∧ D < R*S ∧
    P ⊆ Ico 1 R ∧ ∀ p ∈ P, D < p*S

def Pieces (X : ℕ) (h : ℤ) (A D : ℕ) (P : Finset ℕ) (J : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, (P.image c).card ≤ J ∧ ∀ p ∈ P,
    Slice X h A D (P.filter (fun q => c q = c p))

lemma marked_split (P : Finset ℕ) (f : ℕ → ℝ) (E D : ℕ) (c : ℕ → ℕ) (u : ℝ → ℝ) (A : ℕ) :
    tagged (marked P f E D) u A = ∑ i ∈ P.image c,
      tagged (marked (P.filter (fun q => c q = i)) f E D) u A := by
  have hm (q : ℕ) (hq : q ∈ P) : c q ∈ P.image c := mem_image_of_mem _ hq
  have ht (d : ℕ) : tally P f d =
      ∑ i ∈ P.image c, tally (P.filter (fun q => c q = i)) f d :=
    (sum_fiberwise_of_maps_to hm (fun p => if p ∣ d then f p else 0)).symm
  funext n
  simp only [Finset.sum_apply,tagged,marked,pulse,ht,sum_mul]
  rw [sum_comm]

theorem Test.pieces {J : ℕ} (H : Test X h A T u Γ K Y)
    (r : Pieces X h A D P J) (hA : 2 ≤ A) (hp : ∀ p ∈ P, Nat.Prime p)
    (he : E ≤ D) (hd : D ≤ X) (hK : 0 ≤ K)
    (hY : ∀ L : ℕ, D < L → 2 ≤ L → L*A ≤ X → Represents X (L*A) Y)
    (hT : ∀ d ∈ Icc 1 X, d ∣ T)
    (f : ℕ → ℝ) (hf : ∀ p ∈ P, |f p| ≤ 1) :
    ‖Γ (tagged (marked P f E D) u A)‖ ≤ J * (2 * ((Nat.log 2 X:ℝ) + 1) * K) := by
  obtain ⟨c,hc,hs⟩ := r
  rw [marked_split P f E D c,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ P.image c, 2 * ((Nat.log 2 X:ℝ) + 1) * K := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨p,he',rfl⟩ := mem_image.mp hi
      obtain ⟨R,S,r,hR,hS,hD,hp',hl⟩ := hs p he'
      have hRS := hR.trans (Nat.le_mul_of_pos_right R (by omega : 0 < S))
      exact H.block r hR hS hA hp' (fun q e => hp q (mem_filter.mp e).1)
        hl he hd (hY _ hD hRS r.size) (fun d e => hT d (Icc_subset_Icc le_rfl r.size e))
        f (fun q e => hf q (mem_filter.mp e).1)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr


end
end Linnik2.Skew.UnitHeight

end

/- FlatGlued -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

lemma log_price : ∀ᶠ X : ℕ in atTop, (Nat.log 2 X:ℝ)+1 ≤
    4*(X:ℝ)^(0.000001:ℝ) := by
  have hh := (isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 0.000001)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hl.eventually_ge_atTop 1,
    hh.eventually_lt_const zero_lt_one] with X hX hlog hlim
  change 1 ≤ Real.log X at hlog
  change Real.log X / (X:ℝ)^(0.000001:ℝ) < 1 at hlim
  have hu := (div_lt_one (by positivity : 0 < (X:ℝ)^(0.000001:ℝ))).mp hlim
  have hb : (2:ℝ)^Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hp := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hp
  have hm := mul_le_mul_of_nonneg_left
    (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (Nat.log 2 X))
  linarith only [hp,hm,hlog,hu]

def sieve (P : Finset ℕ) (f : ℕ → ℝ) (E D : ℕ) (u : ℝ → ℝ) (A : ℕ) :=
  tagged (marked P f E D) u A

theorem glued {u : ℝ → ℝ} (hu : Shape u)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {A T E D J : ℕ} {P : Finset ℕ} {f : ℕ → ℝ},
      Pieces X h A D P J → 2 ≤ A → (∀ p ∈ P, Nat.Prime p) → E ≤ D → D ≤ X →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) → (∀ p ∈ P, |f p| ≤ 1) →
      ‖gap w X T h (sieve P f E D u A) (sieve P f E D u A)‖ ≤
        (J:ℝ)*C*(X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := open_gap u hu.smooth hu.compact hu.top hu.abs w hw
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [hc,log_price,eventually_ge_atTop 1] with X e hp hX
  intro h A T E D J P f r hA hP he hd hT ht hf
  have test : Test X h A T u (functional hw hX T h (sieve P f E D u A))
      (C*(X:ℝ)^(0.999998:ℝ)) (sieve P f E D u A) := by
    intro R S a b i hr hs ha hb hy ht'
    exact e i hr hs hA ha hb hy hT ht'
  refine (test.pieces r hA hP he hd (by positivity)
    (fun _ hl hr hx => marked_rep hl hr hA hx hu.top hu.abs hf) ht f hf).trans ?_
  calc
    _ ≤ (J:ℝ)*(2*(4*(X:ℝ)^(0.000001:ℝ))*(C*(X:ℝ)^(0.999998:ℝ))) := by gcongr
    _ = _ := by
      rw [show (0.999999:ℝ) = 0.000001 + 0.999998 by norm_num,Real.rpow_add (by positivity)]
      ring


end
end Linnik2.Skew.UnitHeight

end

/- HighOpen -/
section
namespace Linnik2.Skew.High
open Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology
noncomputable section

section
theorem open_shift (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hu' : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S A : ℕ} {f g α : ℕ → ℝ},
      Admits X h (R*S*A) R (S*A) → 1 ≤ R → 1 ≤ S → 2 ≤ A → Covers X R 3 f → Covers X S 3 g →
      Covers X (R*S*A) 13 α →
      ‖bilinear (R*S*A) α (triple R S A f g u) (ShiftSum.err w X h)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨ψ,hψ,hp,hi⟩ := pieceC u hs hc
  have hint : Integrable ψ := (integrable_norm_iff hψ.aestronglyMeasurable).mp
    (by simpa using hp 0)
  let ε : ℝ := 0.000001 / 104
  obtain ⟨D,hD,hd⟩ := budget_exists ε (by norm_num [ε])
  obtain ⟨K,hK,hk⟩ := uniform_both w hw
  let M := ∫ t, ‖ψ t‖
  have hD' := zero_lt_one.trans_le hD
  have hm : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(M+1)*D^104*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 2] with X hb hX
  intro h R S A f g α r hR hS hA hf hg hα
  have hL : R*S*A ≤ X := r.elim (fun a => a.left) (fun a => a.left)
  let B := D * (X:ℝ)^ε
  have H : Budget X B := hd X hX
  obtain ⟨_,hl,hr,hf'⟩ := tag_cost (expandBudget H) hL hR hS hA hu' (hf _ H) (hg _ H)
  have hn : 0 ≤ B := zero_le_one.trans H.one
  refine (UnitHeight.transfer f g hA hu hint hi (by positivity) (by positivity) (hα _ H) hl hr hf' (hb r)).trans ?_
  have he : ((X:ℝ)^ε)^104*(X:ℝ)^(0.999997:ℝ) = (X:ℝ)^(0.999998:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
    norm_num [ε]
  calc
    _ = M*D^104*K*(((X:ℝ)^ε)^104*(X:ℝ)^(0.999997:ℝ)) := by unfold B M; ring
    _ ≤ _ := by rw [he]; gcongr; linarith

end

section
theorem open_gap (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hu' : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S A T : ℕ} {f g : ℕ → ℝ} {Y : ℤ → ℝ},
      Admits X h (R*S*A) R (S*A) → 1 ≤ R → 1 ≤ S → 2 ≤ A →
      Covers X R 3 f → Covers X S 3 g → Represents X (R*S*A) Y →
      1 ≤ T → (∀ d ∈ Icc 1 (R*S*A), d ∣ T) →
      ‖gap w X T h Y (tag R S A f g u)‖ ≤ C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨C,hC,hc'⟩ := open_shift u hs hc hu hu' w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc',eventually_ge_atTop 1] with X he hx
  rintro h R S A T f g Y r hR hS hA hf hg ⟨α,hα,rfl⟩ hT hm
  have ht := he r hR hS hA hf hg hα
  rw [lift w hw hx hT hm,tag_series f g hA hu] at ht
  exact ht


end

end
end Linnik2.Skew.High

end

/- HighTest -/
section
namespace Linnik2.Skew.High
open Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology
noncomputable section

section
def Test (X : ℕ) (h : ℤ) (A T : ℕ) (u : ℝ → ℝ) (Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ)
    (K : ℝ) (Y : ℤ → ℝ) : Prop :=
  ∀ {R S : ℕ} {f g : ℕ → ℝ},
    Admits X h (R*S*A) R (S*A) → 1 ≤ R → 1 ≤ S →
    Covers X R 3 f → Covers X S 3 g → Represents X (R*S*A) Y →
    (∀ d ∈ Icc 1 (R*S*A), d ∣ T) →
    ‖Γ (tag R S A f g u)‖ ≤ K

variable {X R S A T : ℕ} {P M : Finset ℕ} {f g : ℕ → ℝ} {h : ℤ}
  {u : ℝ → ℝ} {Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ} {K : ℝ} {Y : ℤ → ℝ}


theorem Test.product (H : Test X h A T u Γ K Y)
    (r : Admits X h (R*S*A) R (S*A)) (hR : 2 ≤ R) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hp : P ⊆ Ico 1 R) (hm : M ⊆ Ico 1 S)
    (hf : Fits X P f) (hg : Fits X M g)
    (hsep : ∀ p ∈ P, ∀ m ∈ M, f p ≠ 0 → g m ≠ 0 → p.Coprime m)
    (hY : Represents X (R*S*A) Y) (hT : ∀ d ∈ Icc 1 (R*S*A), d ∣ T) :
    ‖Γ (tagged (pulse P f * pulse M g) u A)‖ ≤ K := by
  have hL : R*S*A ≤ X := r.elim (fun a => a.left) (fun a => a.left)
  have hRS := (Nat.le_mul_of_pos_right (R*S) (by omega : 0 < A)).trans hL
  have hr := (Nat.le_mul_of_pos_right R (by omega : 0 < S)).trans hRS
  have ht := (Nat.le_mul_of_pos_left S (by omega : 0 < R)).trans hRS
  have he := H r (by omega) (by omega) (pack_cost hr hf) (pack_cost ht hg) hY hT
  rw [tag_eq (Fits.paired hp hm hR hS hsep) hR hS (pack_zero _ _ _) (pack_zero _ _ _)] at he
  have e : tripleWeight R S A (pack R P f) (pack S M g) u = tagged (pulse P f * pulse M g) u A := by
    funext n
    rw [tripleWeight,tagged,Pi.mul_apply,pack_sum hR hp,pack_sum hS hm]
  rwa [e] at he

end

section
def Offers (X : ℕ) (h : ℤ) (A R S : ℕ) :=
  Admits X h (R*S*A) R (S*A) ∨ Admits X h (S*R*A) S (R*A)

variable {X R S A T : ℕ} {P M : Finset ℕ} {h : ℤ}
  {u : ℝ → ℝ} {Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ} {K : ℝ} {Y : ℤ → ℝ}

lemma Offers.size (r : Offers X h A R S) : R*S*A ≤ X := by
  rcases r with (a|a)|(a|a)
  · exact a.left
  · exact a.left
  · rw [mul_comm R]; exact a.left
  · rw [mul_comm R]; exact a.left

theorem Test.split (H : Test X h A T u Γ K Y)
    (r : Offers X h A R S) (hR : 2 ≤ R) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hp : P ⊆ Ico 1 R) (hm : M ⊆ Ico 1 S) (hp' : ∀ p ∈ P, Nat.Prime p)
    (hY : Represents X (R*S*A) Y) (hT : ∀ d ∈ Icc 1 (R*S*A), d ∣ T) :
    Screen.SplitBound P M (matrix Γ u A) K := by
  have hRS := (Nat.le_mul_of_pos_right (R*S) (by omega : 0 < A)).trans r.size
  have ht := (Nat.le_mul_of_pos_left S (by omega : 0 < R)).trans hRS
  intro f g hf hg hsep
  have h1 : Fits X P f := fun _ H' p e => (hf p e).trans (two_budget (hS.trans ht) H')
  have h2 : Fits X M g := fun _ H' m e => (hg m e).trans ((H'.short
    (mem_Icc.mpr ⟨(mem_Ico.mp (hm e)).1,(mem_Ico.mp (hm e)).2.le.trans ht⟩)).trans
    (le_self_pow₀ H'.one (by decide : 2 ≠ 0)))
  have h3 (p : ℕ) (e : p ∈ P) (m : ℕ) (i : m ∈ M) (a : f p ≠ 0) (b : g m ≠ 0) :
      p.Coprime m := (hp' p e).coprime_iff_not_dvd.mpr fun d => mul_ne_zero a b (hsep p e m i d)
  rw [matrix_form]
  rcases r with r|r
  · exact H.product r hR hS hA hp hm h1 h2 h3 hY hT
  · rw [mul_comm (pulse _ _)]
    rw [mul_comm R S] at hY hT
    exact H.product r hS hR hA hm hp h2 h1 (fun m i p e b a => (h3 p e m i a b).symm) hY hT

end

section
variable {X R S A T E D : ℕ} {P : Finset ℕ} {h : ℤ}
  {u : ℝ → ℝ} {Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ} {K : ℝ} {Y : ℤ → ℝ}

theorem Test.block (H : Test X h A T u Γ K Y)
    (r : Offers X h A R S) (hR : 2 ≤ R) (hS : 2 ≤ S) (hA : 2 ≤ A)
    (hp : P ⊆ Ico 1 R) (hp' : ∀ p ∈ P, Nat.Prime p)
    (hs : ∀ p ∈ P, D < p*S) (he : E ≤ D) (hd : D ≤ X)
    (hY : Represents X (R*S*A) Y) (hT : ∀ d ∈ Icc 1 (R*S*A), d ∣ T)
    (f : ℕ → ℝ) (hf : ∀ p ∈ P, |f p| ≤ 1) :
    ‖Γ (tagged (marked P f E D) u A)‖ ≤ 2 * ((Nat.log 2 X:ℝ) + 1) * K := by
  have ht := H.split r hR hS hA hp (Subset.refl (Ico 1 S)) hp' hY hT
  have hRS := (Nat.le_mul_of_pos_right (R*S) (by omega : 0 < A)).trans r.size
  have hr := (Nat.le_mul_of_pos_right R (by omega : 0 < S)).trans hRS
  have hm (m : ℕ) (e : m ∈ Ico 1 S) : 0 < m := (mem_Ico.mp e).1
  have e := ht.extract hp' (fun p i => (mem_Ico.mp (hp i)).2.le.trans hr) hm he hd f hf
  have heq : Γ (tagged (marked P f E D) u A) =
      Screen.strip P (Ico 1 S) (matrix Γ u A) f E D := by
    rw [marked_eq hp' hs]
    simp only [map_sum,Screen.strip,matrix]
    refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
    split <;> simp [Complex.real_smul]
  rwa [heq]

end

section
variable {X R S A T E D : ℕ} {P : Finset ℕ} {h : ℤ}
  {u : ℝ → ℝ} {Γ : (ℤ → ℝ) →ₗ[ℝ] ℂ} {K : ℝ} {Y : ℤ → ℝ}

def Slice (X : ℕ) (h : ℤ) (A D : ℕ) (P : Finset ℕ) : Prop :=
  ∃ R S : ℕ, Offers X h A R S ∧ 2 ≤ R ∧ 2 ≤ S ∧ D < R*S ∧
    P ⊆ Ico 1 R ∧ ∀ p ∈ P, D < p*S

def Pieces (X : ℕ) (h : ℤ) (A D : ℕ) (P : Finset ℕ) (J : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, (P.image c).card ≤ J ∧ ∀ p ∈ P,
    Slice X h A D (P.filter (fun q => c q = c p))


theorem Test.pieces {J : ℕ} (H : Test X h A T u Γ K Y)
    (r : Pieces X h A D P J) (hA : 2 ≤ A) (hp : ∀ p ∈ P, Nat.Prime p)
    (he : E ≤ D) (hd : D ≤ X) (hK : 0 ≤ K)
    (hY : ∀ L : ℕ, D < L → 2 ≤ L → L*A ≤ X → Represents X (L*A) Y)
    (hT : ∀ d ∈ Icc 1 X, d ∣ T)
    (f : ℕ → ℝ) (hf : ∀ p ∈ P, |f p| ≤ 1) :
    ‖Γ (tagged (marked P f E D) u A)‖ ≤ J * (2 * ((Nat.log 2 X:ℝ) + 1) * K) := by
  obtain ⟨c,hc,hs⟩ := r
  rw [marked_split P f E D c,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ P.image c, 2 * ((Nat.log 2 X:ℝ) + 1) * K := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨p,he',rfl⟩ := mem_image.mp hi
      obtain ⟨R,S,r,hR,hS,hD,hp',hl⟩ := hs p he'
      have hRS := hR.trans (Nat.le_mul_of_pos_right R (by omega : 0 < S))
      exact H.block r hR hS hA hp' (fun q e => hp q (mem_filter.mp e).1)
        hl he hd (hY _ hD hRS r.size) (fun d e => hT d (Icc_subset_Icc le_rfl r.size e))
        f (fun q e => hf q (mem_filter.mp e).1)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr

end

end
end Linnik2.Skew.High

end

/- HighGlue -/
section
namespace Linnik2.Skew.High
open Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology
noncomputable section

section
theorem glued {u : ℝ → ℝ} (hu : Shape u)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {A T E D J : ℕ} {P : Finset ℕ} {f : ℕ → ℝ},
      Pieces X h A D P J → 2 ≤ A → (∀ p ∈ P, Nat.Prime p) → E ≤ D → D ≤ X →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) → (∀ p ∈ P, |f p| ≤ 1) →
      ‖gap w X T h (sieve P f E D u A) (sieve P f E D u A)‖ ≤
        (J:ℝ)*C*(X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := open_gap u hu.smooth hu.compact hu.top hu.abs w hw
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [hc,log_price,eventually_ge_atTop 1] with X e hp hX
  intro h A T E D J P f r hA hP he hd hT ht hf
  have test : Test X h A T u (functional hw hX T h (sieve P f E D u A))
      (C*(X:ℝ)^(0.999998:ℝ)) (sieve P f E D u A) := by
    intro R S a b i hr hs ha hb hy ht'
    exact e i hr hs hA ha hb hy hT ht'
  refine (test.pieces r hA hP he hd (by positivity)
    (fun _ hl hr hx => marked_rep hl hr hA hx hu.top hu.abs hf) ht f hf).trans ?_
  calc
    _ ≤ (J:ℝ)*(2*(4*(X:ℝ)^(0.000001:ℝ))*(C*(X:ℝ)^(0.999998:ℝ))) := by gcongr
    _ = _ := by
      rw [show (0.999999:ℝ) = 0.000001 + 0.999998 by norm_num,Real.rpow_add (by positivity)]
      ring

end

end
end Linnik2.Skew.High

end

/- HighRaw -/
section
namespace Linnik2.Skew.High
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff
noncomputable section
-- Adapted from the asymmetric Selberg pair.
private theorem powers {M D K X R : ℝ}
    (hm : 0 ≤ M) (hd : 1 ≤ D) (hk : 0 < K) (hx : 1 ≤ X) (hr : 0 ≤ R)
    (hr' : R ≤ X) :
    M * (D * R^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) ≤
      ((M+1)*D^4*K)*X^(0.999998:ℝ) := by
  have hxp : 0 < X := by linarith
  have hp : R^(0.00000025:ℝ) ≤ X^(0.00000025:ℝ) :=
    Real.rpow_le_rpow hr hr' (by norm_num)
  have hpow : (X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ) = X^(0.999998:ℝ) := by
    rw [← Real.rpow_mul_natCast hxp.le, ← Real.rpow_add hxp]
    norm_num
  calc
    _ ≤ (M+1) * (D * X^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) := by
      gcongr
      linarith
    _ = ((M+1)*D^4*K)*((X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ)) := by ring
    _ = _ := by rw [hpow]


/-- Asymmetric Selberg pair. Only the short second factor needs a smooth cutoff. -/
theorem raw_shifted (u v : ℝ → ℝ) (hs : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hv : ∀ x : ℝ, 1 ≤ x → v x = 0)
    (hu' : ∀ x : ℝ, |u x| ≤ 1) (hv' : ∀ x : ℝ, |v x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S T : ℕ},
      Range X h (R*S) R S → 2 ≤ S →
      1 ≤ T → (∀ d ∈ Icc 1 (R*S), d ∣ T) →
      ‖(∑' n : ℤ, w ((n:ℝ)/X) * (Linnik2.Skew.UnitHeight.mixed u v R S n.natAbs:ℂ) *
        (Linnik2.Skew.UnitHeight.mixed u v R S (n+h).natAbs:ℂ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        Linnik2.Skew.UnitHeight.mixed u v R S j * Linnik2.Skew.UnitHeight.mixed u v R S ((j:ℤ)+h).natAbs:ℝ) / T : ℝ)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨ψ,hψ,hp,hi⟩ := pieceC v hs hc
  have hint : Integrable ψ := (integrable_norm_iff hψ.aestronglyMeasurable).mp
    (by simpa using hp 0)
  obtain ⟨D,hD,hd⟩ := costs 0.00000025 (by norm_num)
  obtain ⟨K,hK,hk⟩ := uniform_masked w hw
  have hd' := zero_lt_one.trans_le hD
  have hm : 0 ≤ ∫ t, ‖ψ t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨((∫ t, ‖ψ t‖)+1)*D^4*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hb hX
  intro h R S T r hS hT hmul
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hR := hS.trans r.short
  obtain ⟨hα,hl,hr,hf⟩ := hd u v R S hR r.short hu' hv'
  rw [← Linnik2.Skew.UnitHeight.raw_identity u v hu hv w hw hX hR hS hT hmul]
  have hc' := transfer (coef u R) hS hv hint hi (by positivity) (by positivity)
    hα hl hr hf (hb r)
  exact hc'.trans (powers hm hD hK hx (by positivity) (by exact_mod_cast r.right))


end
end Linnik2.Skew.High

end

/- MassZone -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight

/-- The small and large factors, each enlarged by at most ten millionths,
still pass the integer energy tests. -/
theorem admissible {j : ℕ} (hj : j < 75) {X R S : ℕ} {h : ℤ}
    (hX : 1 ≤ X) (hh : h ≠ 0) (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    {p v : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v) (hd : p+v = size (d j)) (hw : p ≤ v)
    (hl : 2*size (d j) ≤ p + 0.9997) (hs : 3*size (d j)+p ≤ 1.9997)
    (hR : (R:ℝ) ≤ (X:ℝ)^(v+0.00001)) (hS : (S:ℝ) ≤ (X:ℝ)^(p+0.00001)) :
    High.Admits X h (R*S) R S := by
  have hc : size (d j) ≤ 0.5998 := by
    have h : d j ≤ 599800 := by unfold d b a; omega
    unfold size
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1000000)]
    norm_num
    exact_mod_cast h
  have hx := min_eq_right (add_le_add_left hw (0.00001:ℝ))
  refine High.admissible_lengths hX hh ?_ ?_ (by norm_num) (by norm_num) hR hS ha ?_ ?_ ?_ ?_ ?_
  all_goals linarith

theorem sizes {j : ℕ} (hj : j < 75) {p : ℝ}
    (h : (size (x j)+size a ≤ p ∧ p ≤ size (y j)+size a) ∨
      (size (z j) ≤ p ∧ p ≤ size (w j))) :
    0 ≤ p ∧ p ≤ size (d j)-p ∧ 2*size (d j) ≤ p+0.9997 ∧
      3*size (d j)+p ≤ 1.9997 ∧ 2*size (d j)+3*p ≤ 1.9997 := by
  obtain ⟨_,_,_,_,_,hx,hz,hy,hw,sy,sw,ty,tw,_⟩ := row j hj
  have px : (0:ℝ) ≤ x j := Nat.cast_nonneg _
  have pz : (0:ℝ) ≤ z j := Nat.cast_nonneg _
  have pa : (0:ℝ) ≤ a := Nat.cast_nonneg _
  rify at hx hz hy hw sy sw ty tw
  unfold size at *
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨by linarith only [px,pa,h₁],by linarith only [hy,h₂],by linarith only [hx,h₁],
      by linarith only [sy,h₂],by linarith only [ty,h₂]⟩
  · exact ⟨by linarith only [pz,h₁],by linarith only [hw,h₂],by linarith only [hz,h₁],
      by linarith only [sw,h₂],by linarith only [tw,h₂]⟩


end
end Linnik2.Skew.Band

end

/- MassWindow -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

/-- A multiplicative interval open on the left. -/
def win (u v : ℝ) := Ioc ⌊u⌋₊ ⌊v⌋₊

theorem in_win {m : ℕ} {u v : ℝ} (hu : 0 ≤ u) :
    m ∈ win u v ↔ u < m ∧ (m:ℝ) ≤ v := by
  rw [win,mem_Ioc,Nat.floor_lt hu]
  refine and_congr_right fun h => Nat.le_floor_iff' ?_
  intro hm
  rw [hm,Nat.cast_zero] at h
  exact not_lt_of_ge hu h

def amount (u v : ℝ) := ∑ n ∈ win u v, mu n

theorem amount_nonneg (u v : ℝ) : 0 ≤ amount u v := sum_nonneg fun n _ => mu_nonneg n

theorem amount_eq {u v : ℝ} (h : u ≤ v) :
    amount u v = mass v - mass u := by
  have hle := Nat.floor_mono h
  have hu : Icc 1 ⌊u⌋₊ ∪ win u v = Icc 1 ⌊v⌋₊ := by
    ext n
    simp only [mem_union,mem_Icc,win,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 ⌊u⌋₊) (win u v) := by
    rw [disjoint_left]
    exact fun _ h₁ h₂ => not_lt_of_ge (mem_Icc.mp h₁).2 (mem_Ioc.mp h₂).1
  unfold mass amount
  rw [← hu,sum_union hd,add_sub_cancel_left]

structure Harmonic (C : ℝ) : Prop where
  pos : 1 ≤ C
  err : ∀ {u : ℝ}, 1 ≤ u → |mass u - log u| ≤ C

theorem harmonic_exists : ∃ C, Harmonic C := by
  obtain ⟨C,hC,h⟩ := mass_asymptotic
  exact ⟨C,hC,@h⟩

variable {u v C : ℝ}

theorem Harmonic.lower (H : Harmonic C) (hu : 1 ≤ u) (h : u ≤ v) :
    log (v/u) - 2*C ≤ amount u v := by
  rw [amount_eq h,log_div (ne_of_gt (lt_of_lt_of_le zero_lt_one (hu.trans h))) (by positivity)]
  linarith only [(abs_le.mp (H.err hu)).2,(abs_le.mp (H.err (hu.trans h))).1]

theorem Harmonic.upper (H : Harmonic C) (hu : 0 < u) (h : u ≤ v) :
    amount u v ≤ log (v/u) + 2*C := by
  rw [amount_eq h,log_div (hu.trans_le h).ne' hu.ne']
  by_cases hu' : 1 ≤ u
  · linarith only [(abs_le.mp (H.err hu')).1,(abs_le.mp (H.err (hu'.trans h))).2]
  have hz : 0 ≤ mass u := sum_nonneg fun n _ => mu_nonneg n
  by_cases hv : 1 ≤ v
  · linarith only [hz,log_nonpos hu.le (le_of_not_ge hu'),H.pos,(abs_le.mp (H.err hv)).2]
  · have hv0 : mass v = 0 := by
      unfold mass
      rw [Nat.floor_eq_zero.mpr (not_le.mp hv)]
      simp
    linarith only [hz,hv0,log_le_log hu h,H.pos]


end
end Linnik2.Skew.Band

end

/- MassMultiple -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

variable {u v : ℝ} {m n k : ℕ}

theorem mu_mul_le (m n : ℕ) : mu (m*n) ≤ mu m * mu n := by
  by_cases h : m.Coprime n
  · exact (mu_mul h).le
  have hh : ¬ Squarefree (m*n) := fun q => h (Nat.coprime_of_squarefree_mul q)
  rw [show mu (m*n) = 0 by unfold mu; rw [ite_eq_right hh] ]
  exact mul_nonneg (mu_nonneg _) (mu_nonneg _)

def multiples (u v : ℝ) (k : ℕ) := (win u v).filter (k ∣ ·)
def bulk (u v : ℝ) (k : ℕ) := ∑ n ∈ multiples u v k, mu n

theorem bulk_eq (hu : 0 < u) (hk : 0 < k) (v : ℝ) :
    bulk u v k = ∑ m ∈ win (u/k) (v/k), mu (k*m) := by
  symm
  unfold bulk multiples
  refine sum_nbij' (fun m => k*m) (fun n => n/k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hx,hy⟩ := (in_win (by positivity)).mp hm
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < k)] at hx
    rw [le_div_iff₀ (by positivity : (0:ℝ) < k)] at hy
    rw [mem_filter,in_win hu.le,Nat.cast_mul,mul_comm (k:ℝ)]
    exact ⟨⟨hx,hy⟩,dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨h,hk'⟩ := mem_filter.mp hn
    rw [in_win hu.le] at h
    rw [in_win (by positivity),div_lt_iff₀ (by positivity : (0:ℝ) < k),
      le_div_iff₀ (by positivity : (0:ℝ) < k),← Nat.cast_mul,Nat.div_mul_cancel hk']
    exact h
  · exact fun m _ => Nat.mul_div_cancel_left m hk
  · exact fun _ hh => Nat.mul_div_cancel' (mem_filter.mp hh).2

theorem bulk_le (hu : 0 < u) (hk : 0 < k) (v : ℝ) :
    bulk u v k ≤ mu k * amount (u/k) (v/k) := by
  rw [bulk_eq hu hk,amount,mul_sum]
  exact sum_le_sum fun _ _ => mu_mul_le _ _

theorem bulk_prime {p : ℕ} (hu : 0 < u) (hp : p.Prime) (v : ℝ) :
    bulk u v p = mu p * (amount (u/p) (v/p) - bulk (u/p) (v/p) p) := by
  rw [bulk_eq hu hp.pos,amount,bulk,multiples,sum_filter,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : p ∣ m
  · have hn : ¬ Squarefree (p*m) := fun hs => (hp.coprime_iff_not_dvd.mp
      (Nat.coprime_of_squarefree_mul hs)) h
    rw [ite_eq_left h,sub_self,mul_zero,mu,ite_eq_right hn]
  · rw [ite_eq_right h,sub_zero,mu_mul (hp.coprime_iff_not_dvd.mpr h)]


end
end Linnik2.Skew.Band

end

/- MassScale -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

variable {u v C : ℝ}

lemma ratio_div {k : ℕ} (hk : 0 < k) (u v : ℝ) :
    (v / k : ℝ) / (u/k) = v/u :=
  div_div_div_cancel_right₀ (by positivity : (k:ℝ) ≠ 0) _ _

theorem Harmonic.bulk_upper (H : Harmonic C) (hu : 0 < u) (hv : u ≤ v)
    {k : ℕ} (hk : 0 < k) :
    bulk u v k ≤ mu k * (log (v/u) + 2*C) := by
  apply (bulk_le hu hk v).trans
  refine mul_le_mul_of_nonneg_left ?_ (mu_nonneg _)
  rw [← ratio_div hk u v]
  exact H.upper (by positivity) (by gcongr)

theorem Harmonic.bulk_lower (H : Harmonic C) (hv : u ≤ v)
    {p : ℕ} (hp : p.Prime) (hpu : (p:ℝ) ≤ u) :
    mu p * (log (v/u) - 2*C - mu p * (log (v/u) + 2*C)) ≤ bulk u v p := by
  have hp0 := hp.pos
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hpu
  have ht : 1 ≤ u / p := (one_le_div (by positivity : 0 < (p:ℝ))).mpr hpu
  have hv' : u/p ≤ v/p := by gcongr
  rw [bulk_prime hu hp,← ratio_div hp0]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (H.lower ht hv')
    (H.bulk_upper (zero_lt_one.trans_le ht) hv' hp0)) (mu_nonneg _)

/-- The (p−1)/p correction makes the marked Mertens sum exact. -/
def mark (p : ℕ) : ℝ := log p * ((p:ℝ)-1) / p
def atom (p : ℕ) : ℝ := log p / p

theorem mark_nonneg (p : ℕ) : 0 ≤ mark p := by
  rcases p.eq_zero_or_pos with rfl | h
  · simp [mark]
  have hm : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast h)
  exact div_nonneg (mul_nonneg (log_natCast_nonneg p) hm) (by positivity)

theorem mark_le {p : ℕ} (hp : p.Prime) : mark p ≤ log p := by
  have h := hp.pos
  rw [mark,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (log_natCast_nonneg _)

theorem mark_mul {p : ℕ} (hp : p.Prime) : mark p * mu p = atom p := by
  have hg : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hn : (p:ℝ)-1 ≠ 0 := (sub_pos.mpr hg).ne'
  rw [mu_prime hp,mark,atom]
  field_simp


end
end Linnik2.Skew.Band

end

/- MassPrime -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

/-- The two endpoints are on the logarithmic scale, before dividing by log X. -/
def primes (l r : ℝ) := (win (exp l) (exp r)).filter Nat.Prime

theorem in_primes {p : ℕ} {l r : ℝ} :
    p ∈ primes l r ↔ p.Prime ∧ l < log p ∧ log p ≤ r := by
  rw [primes,mem_filter,in_win (exp_pos _).le,and_comm]
  refine and_congr_right fun hp => ?_
  have hn : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [lt_log_iff_exp_lt hn, log_le_iff_le_exp hn]

def flow (P : Finset ℕ) := ∑ p ∈ P, atom p

theorem atom_nonneg (n : ℕ) : 0 ≤ atom n :=
  div_nonneg (log_natCast_nonneg _) (by positivity)

theorem atom_le (n : ℕ) : atom n ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [atom]
  rw [atom,div_le_one (by positivity)]
  exact log_le_self (by positivity)

theorem flow_nonneg (P) : 0 ≤ flow P := sum_nonneg fun n _ => atom_nonneg n

def init (l : ℝ) := (Ioc 0 ⌊exp l⌋₊).filter Nat.Prime

theorem flow_prime (l r : ℝ) (h : l ≤ r) :
    flow (primes l r) = flow (init r) - flow (init l) := by
  have he : ⌊exp l⌋₊ ≤ ⌊exp r⌋₊ := Nat.floor_mono (exp_monotone h)
  have hu : init l ∪ primes l r = init r := by
    ext n
    simp only [init,primes,win,mem_union,mem_filter,mem_Ioc]
    by_cases hn : n.Prime <;> simp [hn]; omega
  have hd : Disjoint (init l) (primes l r) := by
    rw [disjoint_left]
    exact fun _ h₁ h₂ => not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2
      (mem_Ioc.mp (mem_filter.mp h₂).1).1
  unfold flow
  rw [← hu,sum_union hd,add_sub_cancel_left]

structure Distribution (C : ℝ) : Prop where
  pos : 1 ≤ C
  err : ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → |flow (primes l r) - (r-l)| ≤ C

theorem distribution_exists : ∃ C, Distribution C := by
  obtain ⟨D,hD,hd⟩ := Mertens.E₁p.bounded
  have hi (t : ℝ) (ht : 0 ≤ t) : |flow (init t) - t| ≤ D := by
    unfold flow init atom
    rw [Mertens.sum_log_prime_div_eq, log_exp, add_sub_cancel_left]
    exact hd _ (one_le_exp_iff.mpr ht)
  refine ⟨2*D+1,by linarith,?_⟩
  intro l r hl hr
  rw [flow_prime l r hr,abs_le]
  constructor <;> linarith [abs_le.mp (hi l hl),abs_le.mp (hi r (hl.trans hr))]


end
end Linnik2.Skew.Band

end

/- MassFirst -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

def score (P : Finset ℕ) (n : ℕ) := ∑ p ∈ P, if p ∣ n then mark p else 0

def weighted (u v : ℝ) (f : ℕ → ℝ) := ∑ n ∈ win u v, mu n * f n

theorem weighted_score (P : Finset ℕ) (u v : ℝ) :
    weighted u v (score P) = ∑ p ∈ P, mark p * bulk u v p := by
  unfold weighted score
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [bulk,multiples,sum_filter,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : p ∣ n <;> simp [hp,mul_comm]

theorem score_nonneg (P : Finset ℕ) (n : ℕ) : 0 ≤ score P n :=
  sum_nonneg fun p _ => by split; exact mark_nonneg _; exact le_rfl

theorem Harmonic.first {C u v ε : ℝ} {P : Finset ℕ}
    (H : Harmonic C) (hu : 0 < u) (hv : u ≤ v)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ u ∧ mu p ≤ ε) :
    flow P * (log (v/u)-2*C-ε*(log (v/u)+2*C)) ≤ weighted u v (score P) := by
  have he := log_nonneg ((one_le_div hu).mpr hv)
  have hz : 0 ≤ log (v/u)+2*C := by linarith [H.pos]
  rw [weighted_score,flow,sum_mul]
  refine sum_le_sum fun p he => ?_
  obtain ⟨h₁,h₂,h₃⟩ := hp p he
  rw [← mark_mul h₁,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (H.bulk_lower hv h₁ h₂)) (mark_nonneg _)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_right h₃ hz) _)
    (mu_nonneg _)


end
end Linnik2.Skew.Band

end

/- MassCDF -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

def cut (P : Finset ℕ) (s : ℝ) := flow (P.filter fun p => log p ≤ s)

theorem cut_mono (P : Finset ℕ) : Monotone (cut P) := by
  intro s t h
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans h⟩) (fun n _ _ => atom_nonneg n)

theorem cut_prime {l r : ℝ} (h : l ≤ r) (s : ℝ) :
    cut (primes l r) s = flow (primes l (max l (min s r))) := by
  unfold cut
  congr 1
  ext n
  simp only [mem_filter,in_primes]
  by_cases e : l ≤ min s r
  · rw [max_eq_right e,le_min_iff]
    tauto
  · rw [max_eq_left (le_of_not_ge e)]
    refine ⟨fun ⟨⟨a,b,c⟩,d⟩ => False.elim (e (le_min (b.le.trans d) h)),?_⟩
    rintro ⟨_,a,b⟩
    exact False.elim (a.not_ge b)

theorem cut_union {P Q : Finset ℕ} (h : Disjoint P Q) (s : ℝ) :
    cut (P ∪ Q) s = cut P s + cut Q s := by
  unfold cut flow
  rw [filter_union,sum_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h)]

lemma flip_lengths {l r : ℝ} (h : l ≤ r) (s B : ℝ) :
    (max l (min s r)-l) + (max (B-r) (min (B-s) (B-l))-(B-r)) = r-l := by
  rcases le_total s l with hs|hs
  · rw [min_eq_left (hs.trans h),max_eq_left hs,min_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  rcases le_total s r with ht|ht
  · rw [min_eq_left ht,max_eq_right hs,min_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [min_eq_right ht,max_eq_right h,min_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring

theorem Distribution.flip {C l r B : ℝ} (H : Distribution C)
    (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ B) (s : ℝ) :
    |(cut (primes l r) s + cut (primes (B-r) (B-l)) (B-s)) - (r-l)| ≤ 2*C := by
  rw [cut_prime h,cut_prime (by linarith : B-r ≤ B-l)]
  have a := abs_le.mp (H.err hl (le_max_left l (min s r)))
  have b := abs_le.mp (H.err (sub_nonneg.mpr hr) (le_max_left (B-r) (min (B-s) (B-l))))
  rw [abs_le]
  constructor <;> linarith only [a,b,flip_lengths h s B]


end
end Linnik2.Skew.Band

end
