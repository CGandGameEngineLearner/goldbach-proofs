import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Fits
-- SPDX-License-Identifier: Apache-2.0

/-! ### LaneArea -/

/-! Admissible total area for the level-averaged interval bound. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


def laneArea (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  max ((a*d:ℤ).natAbs*dualSize C D S k) (traceSize C R S k / wideArea N R S k d)

lemma nat_mul_bound (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    ((a*d:ℤ).natAbs:ℝ) ≤ a.natAbs*N := by
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hd).1).2).trans
    (Nat.floor_le e.basic.2.2.1.le)) (by positivity)

lemma lane_caps (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : (a.natAbs:ℝ)*N ≤ 4*C*D*R*S) :
    MoveCaps C D N R S a k d (laneArea C D N R S a k d)
      (traceSize C R S k / laneArea C D N R S a k d) ∧
    traceSize C R S k / laneArea C D N R S a k d ≤ wideArea N R S k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨_,ht,hj,hq,hN,hZ⟩ := geom_sizes e
  have hv := wide_one e d
  have hv' := one_pos.trans_le hv
  have hk' := one_pos.trans_le hk
  have hu : 0 < laneArea C D N R S a k d := (div_pos hj hv').trans_le (le_max_right ..)
  have hv₁ : traceSize C R S k / laneArea C D N R S a k d ≤ wideArea N R S k d :=
    (div_le_iff₀ hu).mpr (by rw [mul_comm]; exact (div_le_iff₀ hv').mp (le_max_right ..))
  have h₁ : N/d ≤ wideArea N R S k d := le_max_right ..
  have h₂ : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  have hd' := one_pos.trans_le h₂
  have h₃ : traceSize C R S k ≤ 4*traceSize C R S k := by linarith only [hj]
  refine ⟨⟨hu,div_pos hj hu,?_,?_,?_,?_,?_⟩,hv₁⟩
  · refine max_le ?_ ((div_le_self hj.le hv).trans hZ)
    refine (mul_le_mul_of_nonneg_right (nat_mul_bound e hd) ht.le).trans
      (le_trans ?_ (le_self_pow₀ e.scale_lower.1 (by decide)))
    unfold scale dualSize
    refine (mul_le_mul_of_nonneg_left (div_le_self (by positivity) e.hd) (by positivity)).trans ?_
    have : 1 ≤ D*R := one_le_mul_of_one_le_of_one_le e.hd e.hr
    exact (le_mul_of_one_le_right (by positivity) this).trans_eq (by ring)
  · exact hv₁.trans ((max_le hq ((part_range hn hd).2.trans hN)).trans
      (le_self_pow₀ e.scale_lower.1 (by decide)))
  · rwa [mul_div_cancel₀ _ hu.ne']
  · refine (mul_le_mul_of_nonneg_right (show (a*d:ℤ).natAbs*dualSize C D S k ≤
      laneArea C D N R S a k d from le_max_left ..) (div_pos hj hu).le).trans ?_
    rwa [mul_div_cancel₀ _ hu.ne']
  rw [laneArea,mul_max_of_nonneg _ _ (by positivity)]
  refine max_le ?_ ((mul_le_mul_of_nonneg_right h₁ (div_pos hj hv').le).trans ?_)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right ha ht.le).trans_eq ?_)
    · rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
      exact le_of_eq (by field_simp)
    unfold dualSize traceSize
    field_simp
  rwa [mul_div_cancel₀ _ hv'.ne']


end MovingKloosterman
end

/-! ### LaneRoot -/

/-! The high and low contributions at the chosen areas. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


lemma lane_root (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : ((a*d:ℤ).natAbs:ℝ) ≤ 4*k*dualSize C D S k) :
    (2*Real.sqrt k*Real.sqrt (laneArea C D N R S a k d))*wideArea N R S k d ≤
      (4*k*dualSize C D S k)*wideArea N R S k d +
         2*k*(k*S*C*Real.sqrt (R*(R*S+N))) := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hv := one_pos.trans_le (wide_one e d)
  have ht := (geom_sizes e).2.1
  have hj := (geom_sizes e).2.2.1
  have hk' := one_pos.trans_le hk
  rw [laneArea,max_def]
  split
  · rw [mul_assoc]
    nth_rw 2 [←Real.sqrt_sq hv.le]
    rw [←Real.sqrt_mul (div_pos hj hv).le,
      show traceSize C R S k / wideArea N R S k d * wideArea N R S k d ^2 =
        traceSize C R S k * wideArea N R S k d by field_simp]
    apply le_add_of_nonneg_of_le (by positivity)
    apply mul_le_mul _ (trace_root e hd) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨hk'.le,le_self_pow₀ hk (by decide)⟩) (by norm_num)
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hv.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha ht.le)
    (by positivity)).trans_eq (by ring)

lemma lane_rate (e : Params C D N R S a k) :
    (R*S+dualSize C D S k+4*k*dualSize C D S k)*D ≤
      5*(k:ℝ)^2*S*(C+R*D) := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have kk := le_self_pow₀ hk (by decide : (2:ℕ) ≠ 0)
  rw [add_mul,add_mul,mul_assoc (4*k:ℝ),dualSize,div_mul_cancel₀ _ hD.ne']
  have h₁ : R*S*D ≤ (k:ℝ)^2*(R*S*D) := le_mul_of_one_le_left (by positivity) (hk.trans kk)
  have h₂ := mul_le_mul_of_nonneg_right kk (show 0 ≤ S*C by positivity)
  have h₃ : 0 ≤ (k:ℝ)^2*(R*S*D) := by positivity
  linarith only [h₁,h₂,h₃]

lemma lane_main (e : Params C D N R S a k) (d : ℕ) :
    (k:ℝ)^2*D^2*R*dualSize C D S k *
      ((R*S+dualSize C D S k+4*k*dualSize C D S k)*wideArea N R S k d)/levelSize R S k ≤
      5*mainTerm C D N R S k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hk' := one_pos.trans_le hk
  calc
    _ = ((R*S+dualSize C D S k+4*k*dualSize C D S k)*D) *
      (wideArea N R S k d)*((k:ℝ)^2*C) := by
        unfold dualSize levelSize
        field_simp
    _ ≤ (5*(k:ℝ)^2*S*(C+R*D))*(k*(R*S+N/d))*((k:ℝ)^2*C) := by
      have hv := one_pos.trans_le (wide_one e d)
      have ht := (geom_sizes e).2.1
      gcongr ?_ * ?_ * _
      · exact lane_rate e
      exact area_max e d
    _ = _ := by unfold mainTerm; ring

lemma lane_error (e : Params C D N R S a k) :
    (k:ℝ)^2*D^2*R*dualSize C D S k *
      (2*k*(k*S*C*Real.sqrt (R*(R*S+N))))/levelSize R S k =
      2*errorTerm C D N R S k := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hk' := one_pos.trans_le hk
  unfold dualSize levelSize errorTerm
  field_simp


end MovingKloosterman
end

/-! ### LanePay -/

/-! A scale choice covering every block with a short multiplier. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


lemma lane_fare (e : Params C D N R S a k) (hv : V ≤ wideArea N R S k d) :
    fare (levelSize R S k) (N/d) V ≤ 2*(wideArea N R S k d/levelSize R S k) := by
  have hp := one_pos.trans_le (geom_sizes e).1
  have h₀ : 1 ≤ wideArea N R S k d / levelSize R S k := (one_le_div hp).mpr (le_max_left ..)
  unfold fare
  have h : V/levelSize R S k ≤ wideArea N R S k d / levelSize R S k :=
    div_le_div_of_nonneg_right hv hp.le
  linarith only [h₀,h,min_le_left (V/levelSize R S k) (N/d*Real.sqrt V/levelSize R S k)]

lemma lane_small (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : (a.natAbs:ℝ)*N ≤ 4*C*D*R*S)
    (hb : ((a*d:ℤ).natAbs:ℝ) ≤ 4*k*dualSize C D S k) :
    AvgFits C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨hq,ht,hj,_⟩ := geom_sizes e
  have hp := one_pos.trans_le hq
  have hv := one_pos.trans_le (wide_one e d)
  obtain ⟨hu,hf⟩ := lane_caps e hd ha
  have hup := hu.up
  have hk' := one_pos.trans_le hk
  refine ⟨2*Real.sqrt k,_,_,hu,?_,?_,?_⟩
  · have hh := Real.one_le_sqrt.mpr hk
    linarith
  · rw [mul_pow, Real.sq_sqrt hk'.le]
    exact hb.trans_eq (by ring)
  rw [avgCost,mul_div_cancel₀ _ hup.ne',div_self hj.ne',mul_one]
  refine (mul_le_mul_of_nonneg_left (lane_fare e hf) (by positivity)).trans ?_
  have hn₁ : 0 ≤ mainTerm C D N R S k d := by unfold mainTerm; positivity
  have hn₂ : 0 ≤ errorTerm C D N R S k := by unfold errorTerm; positivity
  have hh := mul_le_mul_of_nonneg_left (lane_root e hd hb)
    (show 0 ≤ (k:ℝ)^2*D^2*R*dualSize C D S k by positivity)
  have hh' := div_le_div_of_nonneg_right hh hp.le
  have hm := lane_main e d
  have he := lane_error e
  simp only [div_eq_mul_inv] at hm he hh' ⊢
  linarith only [hh',hm,he,terms_le e hd,hn₁,hn₂]


end MovingKloosterman
end

/-! ### LaneRegion -/

/-! The initial range of the average estimate and an equivalent reduced inequality. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


lemma lane_move (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : (a.natAbs:ℝ)*N ≤ 4*C*D*R*S)
    (hb : ((a*d:ℤ).natAbs:ℝ) ≤ 4*max 1 (k*dualSize C D S k)) :
    AvgFits C D N R S a k d ∨ MoveFits C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  rcases le_total 1 (k*dualSize C D S k) with ht|ht
  · rw [max_eq_right ht,←mul_assoc] at hb
    exact .inl (lane_small e hd ha hb)
  rw [max_eq_left ht,mul_one] at hb
  have hk' := one_pos.trans_le hk
  have hs₁ := one_le_mul_of_one_le_of_one_le e.hs e.hc
  have hs₂ := one_le_mul_of_one_le_of_one_le hk hs₁
  have hd' : (k:ℝ)*(k*(S*C)) ≤ D := by
    unfold dualSize at ht
    rw [←mul_div_assoc,div_le_iff₀ hD,one_mul] at ht
    exact le_trans (le_of_eq (by ring)) ht
  have hd₁ : C*S ≤ D := by
    rw [mul_comm]
    exact le_trans (le_mul_of_one_le_left (by positivity) hk)
      ((le_mul_of_one_le_left (by positivity) hk).trans hd')
  have hd₂ : (k:ℝ) ≤ C*D := (le_mul_of_one_le_right hk'.le hs₂).trans
    (hd'.trans (le_mul_of_one_le_left hD.le e.hc))
  right
  apply move_long e hd
  · refine hd₁.trans (le_mul_of_one_le_left hD.le ?_)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk)
  have hu : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
  rw [wideArea,mul_max_of_nonneg _ _ (by positivity)]
  refine max_le ?_ ?_
  · rw [levelSize]
    refine (mul_le_mul hb (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd₂ hr.le) hs.le) (by positivity) (by norm_num)).trans_eq ?_
    ring
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ hu.ne']
  exact ha

lemma only_part (hd : d ∈ partA N a.natAbs) (h : a.natAbs = 1) : d = 1 := by
  by_contra he
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
  exact hp.not_dvd_one (h ▸ (mem_filter.mp hd).2 p hp hpd)

theorem averaged_short : Claim (fun C D N R S a k =>
    (a.natAbs:ℝ)*N ≤ 4*C*D*R*S ∧
      (a.natAbs = 1 ∨ (a.natAbs:ℝ)*N ≤ 4*max 1 (k*dualSize C D S k))) := by
  apply claim_of_blocks
  apply (avg_blocks.join move_blocks).restrict
  intro C D N R S a k d e hd h
  apply lane_move e hd h.1
  rcases h.2 with h|h
  · rw [only_part hd h,Nat.cast_one,mul_one,h,Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..)
  exact (nat_mul_bound e hd).trans h

def ResidualAvg (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ResidualFlip C D N R S a k d ∧ ¬AvgFits C D N R S a k d ∧ ¬FlipFits AvgFits C D N R S a k d

theorem avg_residual : First ↔ Blocks ResidualAvg := by
  rw [flip_residual]
  constructor
  · exact fun h => h.restrict (fun _ _ hh => hh.1)
  intro h
  apply ((avg_blocks.join avg_reverse).join h).restrict
  intro C D N R S a k d _ _ hu
  exact (Classical.em _).imp_right (fun hh => ⟨hu,not_or.mp hh⟩)


end MovingKloosterman
end

/-! ### LaneHigh -/

/-! The large phase case. Placing both frequency restrictions at equality. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


lemma mult_pos (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    1 ≤ ((a*d:ℤ).natAbs:ℝ) := by
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  exact one_le_mul_of_one_le_of_one_le e.basic.2.2.2.2.2.1
    (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1)

lemma mult_x (a : ℤ) (N : ℝ) (hd : 0 < (d:ℝ)) :
    ((a*d:ℤ).natAbs:ℝ)*(N/d) = a.natAbs*N := by
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ hd.ne']

lemma trace_vol (e : Params C D N R S a k) :
    dualSize C D S k * (C*D*R*S) = traceSize C R S k := by
  have hd := e.basic.2.1
  unfold dualSize traceSize
  field_simp

lemma high_caps (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : C*D*R*S ≤ (a.natAbs:ℝ)*N) :
    MoveCaps C D N R S a k d (traceSize C R S k / (N/d))
      (C*D*R*S / (a*d:ℤ).natAbs) := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨hq,ht,hj,_,hN,hz⟩ := geom_sizes e
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
  have hm := mult_pos e hd
  have hm' := one_pos.trans_le hm
  have hx := (part_range hn hd).1
  have hx' := one_pos.trans_le hx
  rw [←mult_x a N hd'] at ha
  have hv := (div_le_iff₀ hm').mpr (ha.trans_eq (mul_comm ..))
  have h₃ : traceSize C R S k ≤ 4*traceSize C R S k := by linarith only [hj]
  refine ⟨by positivity,by positivity,(div_le_self hj.le hx).trans hz,?_,?_,?_,?_⟩
  · exact hv.trans (((part_range hn hd).2.trans hN).trans
      (le_self_pow₀ e.scale_lower.1 (by decide)))
  · refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
    rwa [div_mul_cancel₀ _ hx'.ne']
  · rw [mul_comm _ (dualSize ..),mul_assoc,mul_div_cancel₀ _ hm'.ne',trace_vol e]
    exact h₃
  rwa [mul_div_cancel₀ _ hx'.ne']

lemma high_fares (hQ : 0 < Q) (hu : 0 < U) (hv : 0 < V) (hJ : 0 < J) :
    fare Q H U * fare Q J V ≤ (1+U/Q)*(1+V/Q) := by
  exact mul_le_mul (add_le_add le_rfl (min_le_left ..)) (add_le_add le_rfl (min_le_left ..))
    (zero_le_one.trans (fare_one hQ hJ.le hv.le)) (by positivity)


end MovingKloosterman
end

/-! ### LaneFast -/

/-! An explicit price for arbitrary multiplier in the high-frequency range. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


lemma high_expansion (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : C*D*R*S ≤ (a.natAbs:ℝ)*N) :
    planeCost C D N R S k d (traceSize C R S k/(N/d)) (C*D*R*S/(a*d:ℤ).natAbs) ≤
      k*(a.natAbs*S*N*R) + C*S*(N/d)*(R*D) +
      C^2*S*((k:ℝ)*(a*d:ℤ).natAbs*(R*S)+C*D*R*S) := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨hq,ht,hj,_⟩ := geom_sizes e
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
  have hm' := one_pos.trans_le (mult_pos e hd)
  have hk' := one_pos.trans_le hk
  have hh := high_caps e hd ha
  unfold planeCost
  refine (mul_le_mul_of_nonneg_left
    (high_fares (one_pos.trans_le hq) hh.up hh.vp (by positivity)) (by positivity)).trans_eq ?_
  rw [show (a.natAbs:ℝ)*S*N*R=(a.natAbs*N)*S*R by ring,←mult_x a N hd']
  unfold levelSize traceSize dualSize
  field_simp

lemma main_floor (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    mainTerm C D N R S k d + (k:ℝ)^5*(a.natAbs*S*N*R) ≤ prize C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  have ht : 0 ≤ theta := by norm_num [theta]
  unfold mainTerm prize partTerm diagonal
  rw [mul_assoc ((k:ℝ)^5),←mul_add]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  exact (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hd' ht)).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow ha ht))

lemma fast_fit (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : C*D*R*S ≤ (a.natAbs:ℝ)*N)
    (hb : C^2*S*((k:ℝ)*(a*d:ℤ).natAbs*(R*S)+C*D*R*S) ≤ 60*prize C D N R S a k d) :
    MoveFits C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hk' := one_pos.trans_le hk
  refine ⟨_,_,high_caps e hd ha,(high_expansion e hd ha).trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide : (5:ℕ) ≠ 0))
    (by positivity : 0 ≤ a.natAbs*S*N*R)
  have h₂ : C*S*(N/d)*(R*D) ≤ mainTerm C D N R S k d := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (by positivity)) (le_add_of_nonneg_left hc.le) (by positivity) (by positivity)
  linarith only [main_floor e hd,prize_nn e d,h₁,h₂,hb]


end MovingKloosterman
end

/-! ### LaneUnit -/

/-! Both signs and all progression moduli for unit shift, with no size restrictions. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


lemma fast_small (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : C*D*R*S ≤ (a.natAbs:ℝ)*N)
    (hb : ((a*d:ℤ).natAbs:ℝ) ≤ 4*(k:ℝ)^4) : MoveFits C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
  have hk' := one_pos.trans_le hk
  apply fast_fit e hd ha
  rw [←mult_x a N hd'] at ha
  have h₁ : C*D*R*S ≤ 4*(k:ℝ)^5*(N/d) := by
    refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide)) (by norm_num))
  have h₂ : (k:ℝ)*(a*d:ℤ).natAbs*(R*S) ≤ 4*(k:ℝ)^5*(R*S) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left hb hk'.le).trans_eq (by ring)
  have h₃ : (k:ℝ)^5*C*S*(R*S+N/d)*C ≤ mainTerm C D N R S k d := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show 0 ≤ R*D by positivity))
      (by positivity)).trans_eq ?_
    unfold mainTerm
    ring
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₁)
    (show 0 ≤ C^2*S by positivity)
  have h₅ : 0 ≤ (k:ℝ)^5*(a.natAbs*S*N*R) := by positivity
  linarith only [h₄,h₃,h₅,main_floor e hd,prize_nn e d]

lemma small_multiple (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hb : ((a*d:ℤ).natAbs:ℝ) ≤ 4) :
    AvgFits C D N R S a k d ∨ MoveFits C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  rcases le_total (a.natAbs*N) (C*D*R*S) with ha|ha
  · exact lane_move e hd (ha.trans (by nlinarith only [show 0 ≤ C*D*R*S by positivity]))
      (hb.trans (le_mul_of_one_le_right (by norm_num) (le_max_left ..)))
  exact .inr (fast_small e hd ha (hb.trans
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hk))))

theorem unit_multiplier : Claim (fun _ _ _ _ _ a _ => a.natAbs = 1) := by
  apply claim_of_blocks
  apply (avg_blocks.join move_blocks).restrict
  intro C D N R S a k d e hd h
  apply small_multiple e hd
  rw [only_part hd h,Nat.cast_one,mul_one,h,Nat.cast_one]
  norm_num

def ResidualMultiple (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ResidualAvg C D N R S a k d ∧ 4 < ((a*d:ℤ).natAbs:ℝ)

theorem multiple_residual : First ↔ Blocks ResidualMultiple := by
  rw [avg_residual]
  constructor
  · exact fun h => h.restrict (fun _ _ hh => hh.1)
  intro h
  apply ((avg_blocks.join move_blocks).join h).restrict
  intro C D N R S a k d e hd hu
  exact (le_or_gt ((a*d:ℤ).natAbs:ℝ) 4).imp (small_multiple e hd) (fun hh => ⟨hu,hh⟩)


end MovingKloosterman
end

/-! ### BareArea -/

/-! A full right area and comparison with the exact shifted price. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

lemma bare_caps {P : ℝ} (e : Params C D N R S a k) (hk : (k:ℝ) ≤ C*D)
    (hm : levelSize R S k ≤ P) (haP : a.natAbs*N ≤ P) :
    Caps C D N R S a k (traceSize C R S k/P) (levelSize R S k) := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk'⟩ := e.basic
  obtain ⟨hq,ht,hj,hQ,_,hz⟩ := geom_sizes e
  have hp := hq.trans hm
  have hp' := one_pos.trans_le hp
  have h₃ : traceSize C R S k ≤ 4*traceSize C R S k := by linarith only [hj]
  have h₄ : levelSize R S k ≤ C*D*R*S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hr.le) hs.le
  refine ⟨div_pos hj hp',one_pos.trans_le hq,(div_le_self hj.le hp).trans hz,
    hQ.trans (le_self_pow₀ e.scale_lower.1 (by decide)),?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hm (div_pos hj hp').le).trans ?_
    rwa [div_mul_cancel₀ _ hp'.ne']
  · exact (mul_le_mul_of_nonneg_left h₄ ht.le).trans ((trace_vol e).le.trans h₃)
  refine (mul_le_mul_of_nonneg_right haP (div_pos hj hp').le).trans ?_
  rwa [mul_div_cancel₀ _ hp'.ne']



lemma bare_low (e : Params C D N R S a k) (d : ℕ)
    (r : ℕ) (hr : r ∈ band R) (s : ℕ) (hs : s ∈ band S) :
    MovingPlane.price (k*r*s) (a*d:ℤ).natAbs (N/d) (levelSize R S k) ≤ 2 := by
  have hh : levelSize R S k ≤ (↑(k*r*s:ℕ):ℝ) := by
    rw [levelSize,Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (band_range e.basic.2.2.2.1 hr).1.le
      (Nat.cast_nonneg _)) (band_range e.basic.2.2.2.2.1 hs).1.le e.basic.2.2.2.2.1.le
        (by positivity)
  have h := (div_le_one (one_pos.trans_le ((geom_sizes e).1.trans hh))).mpr hh
  unfold MovingPlane.price
  exact (add_le_add le_rfl ((min_le_left ..).trans h)).trans_eq (by norm_num)

def force (a : ℤ) (d : ℕ) := (a.natAbs:ℝ)^theta*(d:ℝ)^theta

lemma force_one (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    1 ≤ force a d := by
  have h := e.basic.2.2.2.2.2.1
  have hl : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  have hn : 0 ≤ theta := by norm_num [theta]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h hn) (Real.one_le_rpow hl hn)

lemma force_pay (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    force a d * mainTerm C D N R S k d + errorTerm C D N R S k ≤
      prize C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hh := one_pos.trans_le (force_one e hd)
  unfold mainTerm errorTerm prize partTerm diagonal
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity))
  rw [show (k:ℝ)^5*(a.natAbs:ℝ)^theta*((d:ℝ)^theta*
      (C*S*(R*S+N/d)*(C+R*D)+a.natAbs*S*N*R)) =
    force a d * (k^5*(C*S*(R*S+N/d)*(C+R*D)+a.natAbs*S*N*R)) by unfold force; ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)) hh.le


end MovingKloosterman
end

/-! ### BarePrice -/

/-! Expansion at the full level, with the issued multiplier powers retained. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


variable {P : ℝ}

lemma bare_exact (e : Params C D N R S a k) (hp : 0 < P) :
    bareCost C D R S k (traceSize C R S k/P) (levelSize R S k) 2 =
    2*(k:ℝ)^2*C*S*(P*(R*D+k*C)) + 2*k^2*C*D*Real.sqrt (traceSize C R S k*P) := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hk' := one_pos.trans_le hk
  have hu := (geom_sizes e).2.2.1
  have hh : Real.sqrt (traceSize C R S k/P)*P = Real.sqrt (traceSize C R S k*P) := by
    nth_rw 2 [←Real.sqrt_sq hp.le]
    rw [←Real.sqrt_mul (by positivity),show traceSize C R S k/P*P^2 =
      traceSize C R S k*P by field_simp]
  rw [←hh,bareCost,levelSize,dualSize]
  field_simp

lemma bare_sqrt (e : Params C D N R S a k) (hh : P ≤ 64*(k:ℝ)^3*(R*S+N)) :
    2*(k:ℝ)^2*C*D*Real.sqrt (traceSize C R S k*P) ≤ 16*errorTerm C D N R S k := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hu := (geom_sizes e).2.2.1
  have he : Real.sqrt (traceSize C R S k*P) ≤
      8*(k:ℝ)^2*S*C*Real.sqrt (R*(R*S+N)) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    refine ⟨by positivity,(mul_le_mul_of_nonneg_left hh hu.le).trans_eq ?_⟩
    unfold traceSize
    ring
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by unfold errorTerm; ring)

lemma bare_pay (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hp : 0 < P) (hh : P ≤ 64*(k:ℝ)^3*(R*S+N))
    (hg : P*(R*D+k*C) ≤ 64*(k:ℝ)^3*(R*S+N/d)*(C+R*D)*force a d) :
    bareCost C D R S k (traceSize C R S k/P) (levelSize R S k) 2 ≤
      256 * prize C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hm : 2*(k:ℝ)^2*C*S*(P*(R*D+k*C)) ≤ 128*(force a d*mainTerm C D N R S k d) := by
    exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by unfold mainTerm; ring)
  have h₁ : 0 ≤ errorTerm C D N R S k := by unfold errorTerm; positivity
  rw [bare_exact e hp]
  linarith only [hm,h₁,bare_sqrt e hh,force_pay e hd,prize_nn e d]


end MovingKloosterman
end

/-! ### BareThin -/

/-! Progression moduli larger than the product of both lengths. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


lemma width_three (hc : C ≤ k) (hk : 0 < (k:ℝ)) : width C k ≤ 3 := by
  have hh := (div_le_iff₀ hk).mpr (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
  unfold width
  linarith

lemma thin_fit (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (h : C*D < (k:ℝ)) : Affordable C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hp := one_pos.trans_le hk
  have h₁ := width_three ((le_mul_of_one_le_right hc.le e.hd).trans h.le) hp
  have h₂ := width_three ((le_mul_of_one_le_left hD.le e.hc).trans h.le) hp
  have h₃ := mul_le_mul h₁ h₂ (width_nn hD k) (by norm_num)
  have h₄ := pow_le_pow_left₀ (mul_nonneg (width_nn hc k) (width_nn hD k)) h₃ 2
  have h₅ : 1 < (k:ℝ) := lt_of_le_of_lt (one_le_mul_of_one_le_of_one_le e.hc e.hd) h
  have h₆ : (2:ℝ) ≤ k := by
    have hh : 1 < k := by exact_mod_cast h₅
    exact_mod_cast hh
  have h₇ : (3*3:ℝ)^2 ≤ 4*(k:ℝ)^5 := by
    have ht := pow_le_pow_left₀ (by norm_num) h₆ 5
    norm_num at ht
    linarith
  have he : (k:ℝ)^5*((N/d)*R*S) ≤ mainTerm C D N R S k d := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh : (N/d)*R*S ≤ C*D*((N/d)*R*S) :=
      le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le e.hc e.hd)
    refine hh.trans ?_
    rw [show C*D*(N/d*R*S)= C*S*(N/d)*(R*D) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (by positivity)) (le_add_of_nonneg_left hc.le) (by positivity) (by positivity)
  have he' := (le_add_of_nonneg_right (show 0 ≤ errorTerm C D N R S k by
    unfold errorTerm; positivity)).trans (terms_le e hd)
  unfold Affordable cheapest envelope sparseCost
  refine (min_le_right ..).trans ((min_le_right ..).trans ?_)
  refine (mul_le_mul_of_nonneg_left (h₄.trans h₇) (by positivity)).trans ?_
  linarith only [he,he']


end MovingKloosterman
end

/-! ### BareMargin -/

/-! A new uniform range of the issued estimate, for arbitrary progressions. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


def Margin (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  a.natAbs*N ≤ 64*(k:ℝ)^3*(R*S+N) ∧
  (a.natAbs*N)*(R*D+k*C) ≤ 64*(k:ℝ)^3*(R*S+N/d)*(C+R*D)*force a d

lemma margin_main (e : Params C D N R S a k) {P : ℝ} (hp : 0 ≤ P)
    (h : P ≤ 64*(k:ℝ)^2*(R*S+N/d)*force a d) :
    P*(R*D+k*C) ≤ 64*(k:ℝ)^3*(R*S+N/d)*(C+R*D)*force a d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have he : R*D+k*C ≤ k*(C+R*D) := by
    rw [mul_add,add_comm]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hk)
  exact (mul_le_mul h he (by positivity) (hp.trans h)).trans_eq (by ring)

lemma margin_fit (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (h : Margin C D N R S a k d) : Affordable C D N R S a k d ∨ PlainFits C D N R S a k d := by
  rcases lt_or_ge (C*D) (k:ℝ) with hk|hk
  · exact .inl (thin_fit e hd hk)
  let P := max (levelSize R S k) (a.natAbs*N)
  have hl : levelSize R S k ≤ P := le_max_left ..
  have hu : (a.natAbs:ℝ)*N ≤ P := le_max_right ..
  have hq := (geom_sizes e).1
  have hp := one_pos.trans_le (hq.trans hl)
  refine .inr ⟨_,_,2,bare_caps e hk hl hu,by norm_num,bare_low e d,bare_pay e hd hp ?_ ?_⟩
  · obtain ⟨hc,hD,hn,hr,hs,_,h₁⟩ := e.basic
    refine max_le ?_ h.1
    rw [levelSize,mul_assoc (k:ℝ)]
    exact mul_le_mul ((le_self_pow₀ h₁ (by decide)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
      (le_add_of_nonneg_right hn.le) (by positivity) (by positivity)
  obtain ⟨hc,hD,hn,hr,hs,_,h₁⟩ := e.basic
  unfold P
  rw [
    max_mul_of_nonneg _ _ (by positivity)]
  refine max_le (margin_main e (zero_le_one.trans hq) ?_) h.2
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (force_one e hd))
  rw [levelSize,mul_assoc (k:ℝ)]
  exact mul_le_mul ((le_self_pow₀ h₁ (by decide)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num)))
    (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)

theorem margin_blocks : Blocks Margin :=
  (affordable_blocks.join plain_blocks).restrict fun e hd h => margin_fit e hd h

theorem level_mass : Claim (fun _ _ N R S a k =>
    (a.natAbs:ℝ)*N ≤ 64*(k:ℝ)^2*(R*S)) := by
  apply claim_of_blocks
  apply margin_blocks.restrict
  intro C D N R S a k d e hd h
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  refine ⟨h.trans ?_,margin_main e (by positivity) (h.trans ?_)⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide : (2:ℕ) ≤ 3))
      (by norm_num)) (le_add_of_nonneg_right hn.le) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity)).trans (le_mul_of_one_le_right (by positivity) (force_one e hd))


end MovingKloosterman
end

/-! ### BareRegion -/

/-! Further necessary inequalities on a remaining coefficient block. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


def Beyond (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ResidualMultiple C D N R S a k d ∧
  (k:ℝ) ≤ C*D ∧ 64*(k:ℝ)^2*(R*S) < a.natAbs*N ∧
  ¬Margin C D N R S a k d ∧ ¬PlainFits C D N R S a k d ∧
  ¬FlipFits PlainFits C D N R S a k d

lemma no_margin (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (h : ¬Margin C D N R S a k d) :
    64*(k:ℝ)^2*(R*S) < a.natAbs*N := by
  by_contra! h'
  apply h
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  refine ⟨h'.trans ?_,margin_main e (by positivity) (h'.trans ?_)⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide : (2:ℕ) ≤ 3))
      (by norm_num)) (le_add_of_nonneg_right hn.le) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity)).trans (le_mul_of_one_le_right (by positivity) (force_one e hd))

theorem beyond_iff : First ↔ Blocks Beyond := by
  rw [multiple_residual]
  constructor
  · exact fun h => h.restrict (fun _ _ hh => hh.1)
  intro h
  apply (affordable_blocks.join (plain_blocks.join (plain_reverse.join h))).restrict
  intro C D N R S a k d e hd hu
  by_cases he : Affordable C D N R S a k d
  · exact .inl he
  right
  by_cases hp : PlainFits C D N R S a k d
  · exact .inl hp
  right
  have hh : ¬Margin C D N R S a k d := fun h' =>
    (margin_fit e hd h').elim he hp
  exact (Classical.em _).imp_right (fun hn =>
    ⟨hu,le_of_not_gt fun h' => he (thin_fit e hd h'),no_margin e hd hh,hh,hp,hn⟩)


end MovingKloosterman
end
