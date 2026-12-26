import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Ranges

noncomputable section
namespace Quarter
open Finset BH04
open scoped Classical
variable {K k r : ℕ} {c Y : ℝ} {J : Finset (BlkIdx K)}

set_option maxHeartbeats 500000 in
lemma rem_medium (hRH : RiemannHypothesis) (hf : Fit K k c)
    (hr : 1 ≤ r) (hJ : J.card ≤ 2000*K) (hY : 0 ≤ Y)
    (hsm : (K:ℝ)^r ≤ Y^2) (hbig : (buffer k c ^ r)^3 * Y ≤ (K:ℝ)^r) :
    |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r (Y^4)| ≤ Y*c^r := by
  let V := (K:ℝ)^r
  let A := buffer k c ^ r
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
  have hfreq := block_spec hRH hf.hK hf.hL hr hJ hd hd'
  have hxi := raw_xi (J:=J) hf.hK hr hδ
  have hM (i : Finset (BlkIdx K)) (hi : i ∈ parts J r) :
      (0:ℝ) < raw K i ∧ (raw K i:ℝ) ≤ 9^r * V^2 ∧ Y^4/(raw K i:ℝ) ≤ ratio Y V := by
    have ⟨hl,hu⟩ := raw_bounds hi
    rw [mul_pow,N_power] at hu
    rw [N_power] at hl
    exact ⟨lt_of_lt_of_le (by positivity) hl,hu,div_le_div_of_nonneg_left
      (by positivity) (by positivity) hl⟩
  have hInj : Set.InjOn (raw K) (↑(parts J r) : Set (Finset (BlkIdx K))) :=
    (prod_inj hf.hK).injOn
  have hR : 0 ≤ R := by unfold R; positivity
  have hC : 0 ≤ C := pow_nonneg (div_nonneg hf.hc.le (by norm_num)) r
  have hD : 0 < D k := by linarith [D_one k]
  have hz := smooth_discrete hInj hd (show 0 ≤ Y^4 by positivity)
    (show 0 ≤ (9:ℝ)^r * V^2 by positivity) (show 0 ≤ ratio Y V by unfold ratio; positivity)
    (show 0 ≤ R/V by positivity) (pow_pos hD r)
    (show l ≤ l+4*r by simp) hM hxi (a:=wt K k) (fun _ hi => wt_le hf.hq hi) hfreq
  have hCA : C * A = (c/4 * buffer k c)^r := by rw [mul_pow]
  have hh : (l+4*r-l+energyConst)*D k^r ≤ C*A := by
    rw [hCA]
    exact (rlog_bound hr _).trans (pow_le_pow_left₀
      (mul_nonneg (by linarith [energyConst_nonneg]) hD.le) hf.he _)
  have hs : (∑ I ∈ parts J r, |wt K k I|) ≤ C*A*V := by
    rw [hCA]
    exact (wt_mass hf.hq J r).trans (by unfold V; rw [←mul_pow]; exact pow_le_pow_left₀ (by positivity) hf.hMass r)
  have hu : R*9^r ≤ C*A := by
    unfold R
    rw [←mul_pow,hCA]
    exact pow_le_pow_left₀ (by positivity) (by linarith [hf.hr]) _
  have hq : R ≤ C*A := (le_mul_of_one_le_right hR (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9))).trans hu
  rw [rem_eq]
  refine hz.trans ((balance_scale hY' hA hsm hbig hC hh hs hq hu).trans ?_)
  rw [mul_comm Y]
  refine mul_le_mul_of_nonneg_right ?_ hY
  unfold C
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm 4]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (pow_nonneg hf.hc.le _)

theorem rem_uniform (hRH : RiemannHypothesis) (hf : Fit K k c)
    (hr : 1 ≤ r) (hJ : J.card ≤ 2000*K) {z : ℝ} (hz : 0 ≤ z) :
    |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r z| ≤ z^((1:ℝ)/4)*c^r := by
  set Y := z^((1:ℝ)/4)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have he : z = Y^4 := by
    unfold Y
    rw [←Real.rpow_natCast _ 4,←Real.rpow_mul hz]
    norm_num
  conv_lhs => rw [he]
  rcases lt_or_ge (Y^2) ((K:ℝ)^r) with h1|h1
  · exact rem_small hRH hf hr hJ hY h1
  rcases le_total ((K:ℝ)^r) ((buffer k c ^ r)^3 * Y) with h2|h2
  · exact rem_large hf J r h2
  · exact rem_medium hRH hf hr hJ hY h1 h2
end Quarter
