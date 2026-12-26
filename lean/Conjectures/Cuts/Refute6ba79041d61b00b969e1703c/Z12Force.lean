import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z02Source
import Mathlib
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z11Fourier

section PartForce
noncomputable section
namespace Shape
open Finset Quarter Complex
open scoped Classical
variable {K k r : ℕ}

lemma pw_slope (hK : minK ≤ (K:ℝ)) (k r : ℕ) (s : ℂ) :
    ‖∑ n ∈ ps K r, (pw K k r n:ℂ) * (n:ℂ)^(-s)‖ =
      ‖E1Sum K k s‖^r / r.factorial := by
  rw [pw_mellin hK,norm_div,norm_pow,norm_natCast]

lemma exp_freq (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ))
    (hL : 8*pConst*((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)) (hr : 1 ≤ r)
    {s : ℂ} (hs : 0 ≤ s.re) {t : ℝ}
    (ht : Real.log (2+|s.im|) ≤ 6*r*Real.log ((K^2:ℕ):ℝ) + Real.log (1+|t|)) :
    ‖E1Sum K k s‖^r / r.factorial ≤ ((((K^2:ℕ):ℝ)^s.re)^r)⁻¹ *
      (D k ^ r * (1+|t|)^((1:ℝ)/4)) := by
  have hN := (aBox_bounds hK).hN_pos
  have hp := (aBox_bounds hK).hlogN
  set N : ℝ := ((K^2:ℕ):ℝ)
  set L := Real.log N
  set kp := ((k+1:ℕ):ℝ)
  have hkp : 0 < kp := by unfold kp; positivity
  have hpos : 0 < L := by linarith
  have hc : 0 < pConst := by linarith [pConst_one]
  have hs0 : 0 ≤ Real.log (1+|t|) := Real.log_nonneg (by simp)
  have he : N^s.re * ‖E1Sum K k s‖ ≤ 12*pConst*kp*r + Real.log (1+|t|)/4 := by
    have hl : 2 * pConst * kp / L ≤ 1/4 := by rw [div_le_iff₀ hpos]; linarith
    calc _ ≤ N^s.re * (2 * pConst * kp / L * N^(-s.re) *
               (6*r*L + Real.log (1+|t|))) :=
             mul_le_mul_of_nonneg_left ((E1_bound hRH hK k hs).trans
               (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)
      _ = 12*pConst*kp*r + 2 * pConst * kp / L * Real.log (1+|t|) := by
        rw [←mul_assoc,mul_left_comm (N^s.re),←Real.rpow_add hN,add_neg_cancel,Real.rpow_zero]
        field_simp; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hl hs0]
  rw [le_inv_mul_iff₀ (by positivity),←mul_div_assoc,←mul_pow]
  apply (Real.pow_div_factorial_le_exp _ (by positivity) _).trans
  rw [D,←Real.exp_nat_mul, Real.rpow_def_of_pos (by positivity : 0 < 1+|t|),←Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  unfold logE
  change _ ≤ (r:ℝ)*((20000 + 12*pConst)*kp) + _
  nlinarith only [he, mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hkp.le]

lemma pw_freq {δ : ℝ} (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ))
    (hL : 8*pConst*((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)) (hr : 1 ≤ r)
    (hd : 0 < δ) (hδ : 1 ≤ δ * (((K^2:ℕ):ℝ)^r)^2) :
    FreqBound (ps K r) (xi id) (pw K k r) δ (D k ^ r) := by
  intro t
  rw [pw_spec hK,norm_div,norm_pow,norm_natCast]
  have h := exp_freq hRH hK hL hr (s:=-((dilate δ t:ℂ)*I)) (by simp) (t:=t)
    (by simpa using log_dilate hK hr hd hδ t)
  simpa using h

lemma pw_linear (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ))
    (hL : 8*pConst*((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)) (hr : 1 ≤ r) :
    |∑ n ∈ ps K r, pw K k r n/n| ≤ D k ^ r / ((K^2:ℕ):ℝ)^r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he := exp_freq hRH hK hL hr (s:=1) (by simp) (t:=0)
    (by simp only [one_im, abs_zero,add_zero,Real.log_one]; nlinarith [
      (aBox_bounds hK).hlogN,Real.log_two_lt_d9])
  rw [←pw_slope hK] at he
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  simpa [ofReal_sum,Complex.cpow_neg,div_eq_mul_inv,mul_comm] using he

lemma pw_total (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ))
    (hL : 8*pConst*((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)) (hr : 1 ≤ r) :
    |∑ n ∈ ps K r, pw K k r n| ≤ D k ^ r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he := exp_freq hRH hK hL hr (s:=0) (by simp) (t:=0)
    (by simp only [zero_im, abs_zero,add_zero,Real.log_one]; nlinarith [
      (aBox_bounds hK).hlogN,Real.log_two_lt_d9])
  rw [←pw_slope hK] at he
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  simpa [ofReal_sum] using he

end Shape
end
end PartForce

section PartAway
/- Reuse the smoothing and mass balance of BN01 with a power-sized buffer.
The critical range is deliberately left for the separate exponential sums. -/
noncomputable section
namespace Shape
open Finset Quarter
open scoped Classical
variable {K k r : ℕ} {Y c A₀ : ℝ}

structure Loose (K k : ℕ) (c A : ℝ) : Prop where
  hK : minK ≤ (K:ℝ)
  hc : 0 < c
  hq : QBlkProps K k
  hL : 8*pConst*((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)
  hw : 1 ≤ A
  hr : 72*((k+1:ℕ):ℝ) ≤ c/4*A
  he : (4+energyConst)*D k ≤ c/4*A
  hsmall : D k ≤ c*Real.sqrt (K:ℝ)
  hMass : 3*(MBlk K k:ℝ) ≤ c/4*A*K

lemma ps_xi {δ : ℝ} (hK : minK ≤ (K:ℝ))
    (hr : 1 ≤ r) (hd : δ ≤ 1) :
    let l := (r:ℝ)*Real.log ((K^2:ℕ):ℝ)
    ∀ I ∈ ps K r, l ≤ xi id I ∧ xi id I + δ ≤ l+4*r := by
  intro l I hi
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hn := (aBox_bounds hK).hN_pos
  have h9 : Real.log 9 ≤ 3 := by
    have h : (9:ℝ) ≤ 2.7^3 := by norm_num
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc (9:ℝ) ≤ 2.7^3 := h
      _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have ⟨hl,hu⟩ := ps_bounds hi
  have ha := Real.log_le_log (by positivity) hl
  have hb := Real.log_le_log (lt_of_lt_of_le (by positivity) hl) hu
  rw [Real.log_pow] at ha
  rw [Real.log_pow,Real.log_mul (by positivity) hn.ne'] at hb
  exact ⟨ha,by simp only [l,xi,id_eq]; nlinarith⟩

lemma rem_small (hRH : RiemannHypothesis) (hf : Loose K k c A₀)
    (hr : 1 ≤ r) (hY : 0 ≤ Y) (hsm : Y^2 < (K:ℝ)^r) :
    |rem K k r (Y^4)| ≤ Y*c^r := by
  have hk := (aBox_bounds hf.hK).hK_pos
  have hc := hf.hc
  have h0 : rem K k r (Y^4) = -(Y^4 * ∑ n ∈ ps K r, pw K k r n / n) := by
    rw [rem,remainder,mul_sum,←sum_neg_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hb := (ps_bounds hn).1
    rw [N_power] at hb
    have hz : Y^4 < (n:ℝ) := by
      rw [show 4 = 2*2 by decide,pow_mul]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hsm (by positivity) (by norm_num)) hb
    have ht := Nat.floor_eq_zero.mpr ((div_lt_one
      (show 0 < (n:ℝ) by linarith [pow_nonneg hY 4])).mpr hz)
    simp only [Quarter.saw,id_eq,ht,Nat.cast_zero];ring
  rw [h0,abs_neg,abs_mul,abs_of_nonneg (pow_nonneg hY 4)]
  refine (mul_le_mul_of_nonneg_left (pw_linear hRH hf.hK hf.hL hr)
    (pow_nonneg hY 4)).trans ?_
  have hx : Y < (Real.sqrt K)^r := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [←pow_mul,mul_comm r 2,pow_mul,Real.sq_sqrt (by positivity)]
  rw [N_power,mul_div_assoc',div_le_iff₀ (by positivity)]
  have hD := pow_le_pow_left₀ (show 0 ≤ D k by linarith [D_one k]) hf.hsmall r
  rw [mul_pow] at hD
  calc Y^4*D k^r = Y * Y^3 * D k^r := by ring
    _ ≤ Y*((Real.sqrt K)^r)^3 * (c^r * (Real.sqrt K)^r) := by
      have hd : 0 < D k := by linarith [D_one k]
      gcongr
    _ = Y*c^r*((K:ℝ)^r)^2 := by
      rw [show ((K:ℝ)^r)^2 = ((Real.sqrt K)^r)^4 by
        rw [show 4 = 2*2 by decide,pow_mul,←pow_mul (Real.sqrt K) r 2,mul_comm r 2,pow_mul,
          Real.sq_sqrt (by positivity)]]
      ring

lemma rem_trivial (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k) (r : ℕ)
    {z : ℝ} (hz : 0 ≤ z) :
    |rem K k r z| ≤ (3*(MBlk K k:ℝ))^r := by
  rw [rem,remainder]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans (pw_mass hK hq r))
  intro i hi
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (saw_le (by positivity))


set_option maxHeartbeats 500000 in
lemma rem_medium (hRH : RiemannHypothesis) (hf : Loose K k c A₀)
    (hr : 1 ≤ r) (hY : 0 ≤ Y)
    (hsm : (K:ℝ)^r ≤ Y^2) (hbig : (A₀ ^ r)^3 * Y ≤ (K:ℝ)^r) :
    |rem K k r (Y^4)| ≤ Y*c^r := by
  let V := (K:ℝ)^r
  let A := A₀ ^ r
  let l := (r:ℝ)*Real.log ((K^2:ℕ):ℝ)
  let R := (8*((k+1:ℕ):ℝ))^r
  let C := (c/4)^r
  have hb := aBox_bounds hf.hK
  have hV : 0 < V := pow_pos hb.hK_pos _
  have hV1 : 1 ≤ V := one_le_pow₀ (by linarith [hb.hK_ge])
  have hY' : 1 ≤ Y := by nlinarith [show 1 ≤ Y^2 from hV1.trans hsm]
  have hA : 1 ≤ A := one_le_pow₀ hf.hw
  have ⟨hd,hδ,hδv,_⟩ := width_bounds hY' hA hsm hbig
  have hd' : 1 ≤ width Y V A * (((K^2:ℕ):ℝ)^r)^2 := by rw [N_power]; exact hδv
  have hfreq := pw_freq hRH hf.hK hf.hL hr hd hd'
  have hxi := ps_xi hf.hK hr hδ
  have hM (i : ℕ) (hi : i ∈ ps K r) :
      (0:ℝ) < i ∧ (i:ℝ) ≤ 9^r * V^2 ∧ Y^4/(i:ℝ) ≤ ratio Y V := by
    have ⟨hl,hu⟩ := ps_bounds hi
    rw [mul_pow,N_power] at hu
    rw [N_power] at hl
    exact ⟨lt_of_lt_of_le (by positivity) hl,hu,div_le_div_of_nonneg_left
      (by positivity) (by positivity) hl⟩
  have hInj : Set.InjOn id (↑(ps K r) : Set ℕ) := Function.injective_id.injOn
  have hR : 0 ≤ R := by unfold R; positivity
  have hC : 0 ≤ C := pow_nonneg (div_nonneg hf.hc.le (by norm_num)) r
  have hD : 0 < D k := by linarith [D_one k]
  have hz := smooth_discrete hInj hd (show 0 ≤ Y^4 by positivity)
    (show 0 ≤ (9:ℝ)^r * V^2 by positivity) (show 0 ≤ ratio Y V by unfold ratio; positivity)
    (show 0 ≤ R/V by positivity) (pow_pos hD r)
    (show l ≤ l+4*r by simp) hM hxi (a:=pw K k r) (fun n _ => by simpa only [qmax,div_pow,R,V] using pw_bound hf.hK hf.hq r n) hfreq
  have hCA : C * A = (c/4 * A₀)^r := by rw [mul_pow]
  have hh : (l+4*r-l+energyConst)*D k^r ≤ C*A := by
    rw [hCA]
    exact (rlog_bound hr _).trans (pow_le_pow_left₀
      (mul_nonneg (by linarith [energyConst_nonneg]) hD.le) hf.he _)
  have hs : (∑ I ∈ ps K r, |pw K k r I|) ≤ C*A*V := by
    rw [hCA]
    exact (pw_mass hf.hK hf.hq r).trans (by unfold V; rw [←mul_pow]; exact pow_le_pow_left₀ (by positivity) hf.hMass r)
  have hu : R*9^r ≤ C*A := by
    unfold R
    rw [←mul_pow,hCA]
    exact pow_le_pow_left₀ (by positivity) (by linarith [hf.hr]) _
  have hq : R ≤ C*A := (le_mul_of_one_le_right hR (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9))).trans hu
  rw [rem]
  refine hz.trans ((balance_scale hY' hA hsm hbig hC hh hs hq hu).trans ?_)
  rw [mul_comm Y]
  refine mul_le_mul_of_nonneg_right ?_ hY
  unfold C
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm 4]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (pow_nonneg hf.hc.le _)


end Shape
end
end PartAway

section PartBand
noncomputable section
namespace Shape

lemma vpos_aux {x y : ℝ} {p : ℕ} (hx : 0 < x) (h : x^p = y) : 0 < y :=
  (pow_pos hx p).trans_eq h

structure Band (R V B : ℝ) : Prop where
  hr : 9 ≤ R
  hv : R^100000 = V
  hb : 0 < B
  low : V ≤ (R^2)^3 * B^2500
  high : B^2500 ≤ V * R^3

variable {R V B : ℝ}

lemma Band.rpos (w : Band R V B) : 0 < R := by linarith [w.hr]
lemma Band.vpos (w : Band R V B) : 0 < V := vpos_aux w.rpos w.hv
lemma Band.rlog (w : Band R V B) : 0 < Real.log R :=
  Real.log_pos (by linarith [w.hr])
lemma Band.vlog (w : Band R V B) : Real.log V = 100000 * Real.log R := by
  rw [←w.hv,Real.log_pow]; norm_num
lemma Band.lowlog (w : Band R V B) : 99994 * Real.log R ≤ 2500 * Real.log B := by
  have h := Real.log_le_log w.vpos w.low
  have hr := w.rpos
  have hb := w.hb
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,w.vlog] at h
  norm_num at h
  linarith
lemma Band.hilog (w : Band R V B) : 2500 * Real.log B ≤ 100003 * Real.log R := by
  have h := Real.log_le_log (pow_pos w.hb _) w.high
  have hr := w.rpos
  rw [Real.log_mul w.vpos.ne' (by positivity),Real.log_pow,Real.log_pow,w.vlog] at h
  norm_num at h
  linarith
lemma Band.six (w : Band R V B) : 6 ≤ B := by
  refine le_trans (show (6:ℝ) ≤ R by linarith [w.hr]) ?_
  exact (Real.log_le_log_iff w.rpos w.hb).mp (by linarith [w.lowlog,w.rlog])
lemma Band.start (w : Band R V B) : B^4990 ≤ V^2 := by
  rw [←Real.log_le_log_iff (pow_pos w.hb _) (pow_pos w.vpos _),Real.log_pow,Real.log_pow,w.vlog]
  norm_num
  linarith [w.hilog,w.rlog]
lemma Band.stop (w : Band R V B) : R * V^2 ≤ B^5001 := by
  have hr := w.rpos
  have hv := w.vpos
  rw [←Real.log_le_log_iff (by positivity) (pow_pos w.hb _),
    Real.log_mul hr.ne' (by positivity),Real.log_pow,Real.log_pow,w.vlog]
  norm_num
  linarith [w.lowlog,w.rlog]
lemma Band.side (w : Band R V B) : (B^500)^3 < V^2 := by
  rw [←Real.log_lt_log_iff (pow_pos (pow_pos w.hb _) _) (pow_pos w.vpos _),
    Real.log_pow,Real.log_pow,Real.log_pow,w.vlog]
  norm_num
  linarith [w.hilog,w.rlog]
lemma Band.save (w : Band R V B) : R / V * (R * B^4986) ≤ B^2500 / R^2 := by
  have hr := w.rpos
  have hv := w.vpos
  have hb := w.hb
  rw [←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_div hr.ne' hv.ne',
    Real.log_mul hr.ne' (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,w.vlog]
  norm_num
  linarith [w.hilog,w.rlog]
private lemma add_small {x : ℝ} (hr : 9 ≤ R) (h : R^3 ≤ x) : x/R^2 + R/2 ≤ x*(1/R) := by
  have hp : 0 < R := by linarith
  field_simp
  have h' := lt_of_lt_of_le (pow_pos hp 3) h
  nlinarith only [h,mul_le_mul_of_nonneg_left hr h'.le,h']

lemma Band.rest (w : Band R V B) : B^2500 / R^2 + R/2 ≤ B^2500 * (1/R) := by
  have hr := w.rpos
  have hb := w.hb
  have h : R^3 ≤ B^2500 := by
    rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    norm_num;linarith [w.lowlog,w.rlog]
  exact add_small w.hr h

end Shape
end
end PartBand

section PartNear
noncomputable section
namespace Shape
open Finset Quarter
open scoped Classical
variable {K k r : ℕ} {B C w : ℝ}

set_option maxRecDepth 10000 in
lemma balanced {n : ℕ} (hN : 1 ≤ ((K^2:ℕ):ℝ))
    (ha : r ≤ 3*n) (hs : (B^500)^3 < ((K:ℝ)^r)^2) :
    B^500 < ((K^2:ℕ):ℝ)^n := by
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [←N_power] at hs
  rw [←pow_mul _ n 3,mul_comm n 3]
  exact hs.trans_le (pow_le_pow_right₀ hN ha)

def Critical (C : ℝ) :=
    ∀ {K k r : ℕ} {B w : ℝ}, minK ≤ (K:ℝ) → QBlkProps K k → (MBlk K k:ℝ) ≤ K →
      1 ≤ r → 9 ≤ w → Band (w^r) ((K:ℝ)^r) B →
      |∑ n ∈ ps K r, pw K k r n * tooth (B^10000/n)| ≤
        qmax K k ^r * (C * B^4986)

set_option maxRecDepth 10000 in
lemma critical_exists : ∃ C, 0 < C ∧ Critical C := by
  obtain ⟨C,hC,h1⟩ := single_saw
  obtain ⟨D,hD,h2⟩ := multi_saw
  refine ⟨C+D,by positivity,?_⟩
  intro K k r B w hK hq hm hr hw hb
  have hp := hb.hb
  have hq' := qmax_pos hK k
  have hstart := hb.start
  have hstop := hb.stop
  have hu : (9*((K^2:ℕ):ℝ))^r ≤ B^5001 := by
    rw [mul_pow,N_power]
    exact le_trans (by gcongr) hstop
  rw [←N_power] at hstart
  rcases hr.eq_or_lt with he | he
  · subst r
    rw [pow_one] at hstart hu ⊢
    refine (h1 hK hm hb.six hstart hu).trans ?_
    gcongr;linarith
  obtain ⟨a,b,rfl,hra,hrb⟩ : ∃ a b : ℕ, r = a+b ∧ r ≤ 3*a ∧ r ≤ 3*b :=
    ⟨r/2, r-r/2,by omega,by omega,by omega⟩
  have hN := (aBox_bounds hK).hN_ge1
  refine (h2 hK hq (by linarith [hb.six] : 2 ≤ B) (balanced hN hra hb.side) (balanced hN hrb hb.side)
    hstart hu).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : D ≤ C+D)
    (pow_le_pow_right₀ (by linarith [hb.six] : 1 ≤ B) (by decide : 4985 ≤ 4986))
    (by positivity) (by positivity)) (by positivity)

set_option maxRecDepth 10000 in
lemma rem_tooth (K k r : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    |rem K k r z| ≤ |∑ n ∈ ps K r, pw K k r n * tooth (z/n)| +
      |∑ n ∈ ps K r, pw K k r n| / 2 := by
  have he : rem K k r z = -(∑ n ∈ ps K r, pw K k r n * tooth (z/n)) -
      (∑ n ∈ ps K r, pw K k r n) / 2 := by
    rw [rem,remainder,←sum_neg_distrib,sum_div,←sum_sub_distrib]
    exact sum_congr rfl (fun n _ => Endpoint.flaw_id _ (by positivity) _)
  rw [he]
  refine (abs_sub ..).trans_eq ?_
  rw [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]

set_option maxRecDepth 10000 in
lemma rem_near (hRH : RiemannHypothesis) (hf : Loose K k (1/w) (w^2))
    (hC : 0 < C) (hc : Critical C) (hm : (MBlk K k:ℝ) ≤ K)
    (hw : 9 ≤ w) (hD : D k ≤ w) (hCw : C ≤ w)
    (hQ : 8*((k+1:ℕ):ℝ) ≤ w) (hr : 1 ≤ r) (hb : Band (w^r) ((K:ℝ)^r) B) :
    |rem K k r ((B^2500)^4)| ≤ B^2500 * (1/w)^r := by
  have hp := hb.hb
  have hw' : 1 ≤ w := by linarith
  have hQ' : qmax K k ^ r ≤ w^r/(K:ℝ)^r := by
    rw [qmax,div_pow];exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hQ _) (by positivity)
  have hC' : C ≤ w^r := hCw.trans (le_self_pow₀ hw' (by omega))
  have hD' := pow_le_pow_left₀ (by linarith [D_one k]) hD r
  have htot := (pw_total hRH hf.hK hf.hL hr).trans hD'
  rw [←pow_mul,show 2500 * 4 = 10000 by decide, div_pow,one_pow]
  apply (rem_tooth K k r (by positivity)).trans
  refine le_trans (add_le_add ((hc hf.hK hf.hq hm hr hw hb).trans ?_)
    (div_le_div_of_nonneg_right htot (by norm_num))) hb.rest
  exact (mul_le_mul hQ' (mul_le_mul_of_nonneg_right hC' (by positivity))
    (by positivity) (by positivity)).trans hb.save

end Shape
end
end PartNear

section PartRaw
noncomputable section
namespace Shape
open Quarter Finset Filter
open scoped Classical Topology
variable {K k r : ℕ} {w C : ℝ}

/-- The base for the separation of the critical range. -/
def grow (K : ℕ) : ℝ := (K:ℝ)^(((100000:ℕ):ℝ)⁻¹)

lemma grow_pow (K : ℕ) : grow K ^ 100000 = K :=
  Real.rpow_inv_natCast_pow (by positivity) (by decide)

structure Raw (K k : ℕ) : Prop where
  hK : minK ≤ (K:ℝ)
  hq : QBlkProps K k
  hL : 8*pConst*((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)
  hM : (MBlk K k:ℝ) ≤ K
  hw : 12 ≤ grow K
  hR : 72*((k+1:ℕ):ℝ) ≤ grow K /4
  hE : (4+energyConst)*D k ≤ grow K /4
  hD : D k ≤ grow K
  hC : ∃ C : ℝ, 0 < C ∧ C ≤ grow K ∧ Critical C

lemma raw_event (hRH : RiemannHypothesis) (k : ℕ) : ∀ᶠ K : ℕ in atTop, Raw K k := by
  obtain ⟨C,hC,h⟩ := critical_exists
  have hN : Tendsto (fun K : ℕ => ((K^2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hw : Tendsto grow atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (((100000:ℕ):ℝ)⁻¹))).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop minK),
    (Real.tendsto_log_atTop.comp hN).eventually (eventually_ge_atTop (8*pConst*((k+1:ℕ):ℝ))),
    hw.eventually (eventually_ge_atTop 12),
    hw.eventually (eventually_ge_atTop (4*(72*((k+1:ℕ):ℝ)))),
    hw.eventually (eventually_ge_atTop (4*((4+energyConst)*D k))),
    hw.eventually (eventually_ge_atTop (D k)),hw.eventually (eventually_ge_atTop C)]
    with K hK hL hw hR hE hD hC'
  have hL' := log_needed hL
  have hq := q_bounds hRH hK hL'
  refine ⟨hK,hq,hL,?_,hw,by linarith,by linarith,hD,C,hC,hC',h⟩
  refine hq.hM_le.trans ?_
  rw [N_half,div_le_iff₀ (by linarith [(aBox_bounds hK).hlogN]),mul_comm]
  exact mul_le_mul_of_nonneg_left hL' (aBox_bounds hK).hK_pos.le

lemma Raw.loose (h : Raw K k) : Loose K k (1/grow K) (grow K ^ 2) := by
  have hp : 0 < grow K := by linarith [h.hw]
  have h1 : 1 ≤ grow K := by linarith [h.hw]
  have he : 1 / grow K / 4 * grow K^2 = grow K /4 := by field_simp
  refine ⟨h.hK,by positivity,h.hq,h.hL,one_le_pow₀ h1,by rw [he];exact h.hR,
    by rw [he];exact h.hE,?_,?_⟩
  · refine h.hD.trans ?_
    rw [one_div,le_inv_mul_iff₀ hp,←sq]
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul,←grow_pow K]
    exact pow_le_pow_right₀ h1 (by decide)
  · rw [he]
    exact mul_le_mul (by linarith [h.hw]) h.hM (by positivity) (by positivity)

lemma Raw.mid (hRH : RiemannHypothesis) (h : Raw K k) (hr : 1 ≤ r) {Y : ℝ}
    (hY : 0 < Y) (hh : Y ≤ (K:ℝ)^r * (grow K^r)^3) :
    |rem K k r (Y^4)| ≤ Y * (1/grow K)^r := by
  by_cases hsmall : Y^2 < (K:ℝ)^r
  · exact rem_small hRH h.loose hr hY.le hsmall
  rcases le_total (((grow K ^ 2)^r)^3 * Y) ((K:ℝ)^r) with hl|hl
  · exact rem_medium hRH h.loose hr hY.le (le_of_not_gt hsmall) hl
  let B := Y^(((2500:ℕ):ℝ)⁻¹)
  have he : B^2500 = Y := Real.rpow_inv_natCast_pow hY.le (by decide)
  have hp : 0 < B := by unfold B; positivity
  have hb : Band (grow K^r) ((K:ℝ)^r) B := by
    constructor
    · exact (show 9 ≤ grow K by linarith [h.hw]).trans
        (le_self_pow₀ (by linarith [h.hw]) (by omega))
    · rw [←pow_mul,mul_comm r,pow_mul,grow_pow]
    · exact hp
    · rw [he,←pow_mul _ r 2,mul_comm r,pow_mul]
      exact hl
    · rwa [he]
  obtain ⟨C,hC,hC',hc⟩ := h.hC
  have hQ : 8*((k+1:ℕ):ℝ) ≤ grow K := by linarith [h.hR,h.hw]
  simpa only [he] using rem_near hRH h.loose hC hc h.hM (by linarith [h.hw]) h.hD hC' hQ hr hb

end Shape
end
end PartRaw
