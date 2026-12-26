import Conjectures.TriangleLogSaving.Is2.Z03Zone

section PartPivRows
noncomputable section
namespace Extend.Piv
open Endpoint Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_sub)
variable {B X U V C : ℝ} {s : Finset ℕ}

lemma unweighted (w : Window B s) (f : Frequency B X) :
    ‖∑ n ∈ s, phase X n‖ ≤ vdcC * B^4900 := by
  have hb := w.pos
  have h1 := w.one
  obtain ⟨hl,hu⟩ := freq_one w f (show (1:ℝ) ≤ 1 from le_rfl) (one_mul (B^5001))
  simp only [div_one] at hl hu
  apply (reciprocal w.two (pow_le_pow_right₀ h1 (show 2501 ≤ 5001 by decide))
    hl hu w.int ?_).trans
  · have hd : 0 < vdcC := by linarith [vdcC_ge]
    rw [div_le_iff₀ (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [← pow_add]
    exact pow_le_pow_right₀ h1 (by decide)
  · intro v hv
    have hh := scale_range (u:=1) (v:=v) w (U:=1) (by simp) (by simpa using h1)
      zero_lt_one (one_mul (B^5001)) (by simpa using hv)
    exact hh

lemma type_one_row (w : Window B s) (f : Frequency B X) (N u : ℕ)
    (hu : 1 ≤ u) (hu' : (u:ℝ) ≤ B^1000) :
    ‖∑ v ∈ (Icc 1 N).filter (fun v => u*v ∈ s), phase X (u*v)‖ ≤
      vdcC * (B^5001 / u) / B^248 := by
  have hb := w.pos
  have h1 := w.one
  have hp : (0:ℝ) < u := by exact_mod_cast hu
  have he : (u:ℝ) * (B^5001 / u) = B^5001 := mul_div_cancel₀ _ hp.ne'
  have hv : B^2501 ≤ B^5001 / u := by
    rw [le_div_iff₀ hp]
    calc
      _ ≤ B^2501 * B^1000 := by gcongr
      _ = B^3501 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hf := freq_one w f (show (1:ℝ) ≤ u by exact_mod_cast hu) he
  have hl : (u:ℝ) ≤ u*B := le_mul_of_one_le_right hp.le h1
  have h := reciprocal w.two hv hf.1 hf.2 (w.slice u N) (fun v h =>
    scale_range w le_rfl hl hp he (mem_filter.mp h).2)
  simp only [phase, Nat.cast_mul, div_div] at h ⊢
  exact h

lemma type_one (w : Window B s) (f : Frequency B X)
    (hC : 1 ≤ C) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖a n‖ ≤ C*B)
    (hs : ∀ n, a n ≠ 0 → (n:ℝ) ≤ B^1000) :
    ‖bil ⌊B^5001⌋₊ s a zetaA (phase X)‖ ≤ 5002 * C * vdcC * B^4900 := by
  have hb := w.pos
  have h1 := w.one
  have hd : 0 < vdcC := by linarith [vdcC_ge]
  have hc : 0 < C := by linarith
  let N := ⌊B^5001⌋₊
  have hhm : (∑ u ∈ Icc 1 N, (u:ℝ)⁻¹) ≤ 5002 * B := by
    have h := harmonic_floor_le_one_add_log _ (one_le_pow₀ (n:=5001) h1)
    rw [Real.log_pow] at h
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
    exact h.trans (by push_cast; linarith [Real.log_le_sub_one_of_pos hb])
  let L := C*B * (vdcC * B^5001 / B^248)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  unfold bil
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ u ∈ Icc 1 N, L * (u:ℝ)⁻¹ := by
      refine sum_le_sum fun u hu => ?_
      have he : (∑ v ∈ Icc 1 N, if u*v ∈ s then a u * zetaA v * phase X (u*v) else 0) =
          a u * ∑ v ∈ (Icc 1 N).filter (fun v => u*v ∈ s), phase X (u*v) := by
        rw [mul_sum,sum_filter]
        exact sum_congr rfl fun v hv => by rw [zetaA_of_pos (mem_Icc.mp hv).1, mul_one]
      rw [he,norm_mul]
      by_cases hh : a u = 0
      · rw [hh,norm_zero,zero_mul]; positivity
      refine (mul_le_mul (ha u hu) (type_one_row w f N u (mem_Icc.mp hu).1 (hs u hh))
        (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp [L]; ring
    _ ≤ L * (5002 * B) := by rw [← mul_sum]; gcongr
    _ = 5002 * C * vdcC * B^4755 := by dsimp [L];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (show 4755 ≤ 4900 by decide)) (by positivity)
lemma two_slice (w : Window B s) (f : Frequency B X)
    (hC : 1 ≤ C) (a d : ℕ → ℂ) (b : Bool)
    (ha : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖a n‖ ≤ C*B)
    (hd : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖d n‖ ≤ C*B)
    (hU : B^500 ≤ U) (hU' : U ≤ B^2500)
    (t : Finset ℕ) (ht : t ⊆ Icc 1 ⌊B^5001⌋₊)
    (hum : ∀ u ∈ t, U ≤ (u:ℝ) ∧ (u:ℝ) ≤ U*B) :
    ‖∑ u ∈ t, ∑ v ∈ Icc 1 ⌊B^5001⌋₊, a u * d v * hit s b X u v‖ ≤
      2 * vdcC * C^2 * B^4900 := by
  have hb := w.pos
  have h1 := w.one
  have hc : 0 < C := by linarith
  have hd0 : 0 < vdcC := by linarith [vdcC_ge]
  have hp : 0 < U := lt_of_lt_of_le (by positivity) hU
  let V := B^5001 / U
  have huv : U * V = B^5001 := mul_div_cancel₀ _ hp.ne'
  clear_value V
  have hV : B^2501 ≤ V := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [huv]
    exact (mul_le_mul_of_nonneg_right hU' (show 0 ≤ B^2501 by positivity)).trans_eq (by ring)
  have hv : 0 < V := pos_of_mul_pos_right (by rw [huv];positivity) hp.le
  have hV' : V ≤ B^5001 := by
    rw [← huv]
    exact le_mul_of_one_le_left hv.le (le_trans (one_le_pow₀ h1) hU)
  have hs : Icc 1 ⌊V⌋₊ ⊆ Icc 1 ⌊B^5001⌋₊ := Icc_subset_Icc_right (Nat.floor_mono hV')
  have hvv : ((Icc 1 ⌊V⌋₊).card:ℝ) ≤ V := by simpa using Nat.floor_le hv.le
  have hut : (t.card:ℝ) ≤ U*B :=
    card_max (by positivity) fun u hu => ⟨(mem_Icc.mp (ht hu)).1, (hum u hu).2⟩
  have hcorr (u : ℕ) (hu : u ∈ t) (z : ℕ) (hz : z ∈ t) (hne : u ≠ z) :
      ‖∑ v ∈ Icc 1 ⌊V⌋₊, hit s b X u v * (starRingEnd ℂ) (hit s b X z v)‖ ≤ vdcC * V / B^248 := by
    rw [hit_corr]
    obtain ⟨hfl,hfu⟩ := freq_diff w f hp hU' huv (hum u hu).1 (hum u hu).2
      (hum z hz).1 (hum z hz).2 hne
    apply reciprocal w.two hV hfl hfu ((cells_int w _ _ _).inter (cells_int w _ _ _))
    exact fun v hv' => scale_range w (hum u hu).1 (hum u hu).2 hp huv
      (mem_filter.mp (mem_inter.mp hv').1).2.2
  have he : (∑ u ∈ t, ∑ v ∈ Icc 1 ⌊B^5001⌋₊, a u * d v * hit s b X u v) =
      (∑ u ∈ t, ∑ v ∈ Icc 1 ⌊V⌋₊, a u * d v * hit s b X u v) := by
    refine sum_congr rfl fun u hu => (sum_subset hs ?_).symm
    intro v hvm hvn
    have hn : u*v ∉ s := fun hy => hvn (mem_Icc.mpr ⟨(mem_Icc.mp hvm).1,
      Nat.le_floor (scale_range w (hum u hu).1 (hum u hu).2 hp huv hy).2⟩)
    simp [hit, hn]
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  exact (cauchy_rows (by positivity : 0 ≤ C*B) (by positivity : 0 ≤ vdcC*V/B^248)
    (fun u hu => ha u (ht hu)) (fun v h => hd v (hs h)) (fun u _ v _ => hit_norm s b X u v)
      hcorr).trans (cauchy_scale w.two hC hU huv (Nat.cast_nonneg _) (Nat.cast_nonneg _) hut hvv)
lemma half_sum (w : Window B s) (f : Frequency B X)
    (hC : 1 ≤ C) (a d : ℕ → ℂ) (b : Bool)
    (ha : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖a n‖ ≤ C*B)
    (hd : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖d n‖ ≤ C*B)
    (hs : ∀ u, a u ≠ 0 → ⌊B^500⌋₊ < u) :
    ‖∑ u ∈ Icc 1 ⌊B^5001⌋₊, ∑ v ∈ Icc 1 ⌊B^5001⌋₊, a u * d v * hit s b X u v‖ ≤
      4002 * vdcC * C^2 * B^4900 := by
  have hn (u v : ℕ) (h : a u * d v * hit s b X u v ≠ 0) :
      u * v ∈ s ∧ u ≤ v ∧ ⌊B^500⌋₊ < u := by
    have hh := (mul_ne_zero_iff.mp h)
    have ha' := hs u (mul_ne_zero_iff.mp hh.1).1
    have hf : side b u v ∧ u*v ∈ s := by
      by_contra hc
      exact hh.2 (ite_eq_right hc)
    exact ⟨hf.2,side_ge hf.1, ha'⟩
  rw [bin_sum w _ hn]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ bins, 2 * vdcC * C^2 * B^4900 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hil,hiu⟩ := mem_Icc.mp hi
      exact two_slice w f hC a d b ha hd (pow_le_pow_right₀ w.one hil)
        (pow_le_pow_right₀ w.one hiu) _ (tile_subset _ _) fun _ h => tile_bound h
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show bins.card = 2001 by simp [bins]]
      push_cast;ring

lemma type_two (w : Window B s) (f : Frequency B X)
    (hC : 1 ≤ C) (a d : ℕ → ℂ)
    (ha : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖a n‖ ≤ C*B)
    (hd : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖d n‖ ≤ C*B)
    (hs : ∀ u, a u ≠ 0 → ⌊B^500⌋₊ < u) (ht : ∀ u, d u ≠ 0 → ⌊B^500⌋₊ < u) :
    ‖bil ⌊B^5001⌋₊ s a d (phase X)‖ ≤ 8004 * vdcC * C^2 * B^4900 := by
  rw [bil_half]
  exact (norm_add_le _ _).trans ((add_le_add (half_sum w f hC a d true ha hd hs)
    (half_sum w f hC d a false hd ha ht)).trans_eq (by ring))

end Extend.Piv
end
end PartPivRows

section PartPivMang
noncomputable section
namespace Extend.Piv
open Endpoint Finset
open Quarter
open scoped ArithmeticFunction.vonMangoldt
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK_norm)
variable {B X C : ℝ} {s : Finset ℕ}

private lemma low_z_sum (w : Window B s) (f : Frequency B X) :
    ‖∑ n ∈ s, (low ⌊B^500⌋₊ * zetaA) n * phase X n‖ ≤
      5002 * vdcC * B^4900 := by
  rw [conv_bil w.subset]
  simpa only [mul_one] using type_one w f (C:=1) le_rfl (low ⌊B^500⌋₊)
    (fun n _ => (low_norm _ _).trans (by simpa using w.one))
    (fun n hn => by
      have h : n ≤ ⌊B^500⌋₊ := le_of_not_gt (fun h => hn (low_eq h))
      have h' := w.pos
      exact ((Nat.le_floor_iff (by positivity)).mp h).trans (pow_le_pow_right₀ w.one (by decide)))

private lemma lnHills (w : Window B s) : Hills s (fun n => Real.log n) := by
  intro i hi j _ k _ h _
  refine (min_le_left _ _).trans (Real.log_le_log ?_ ?_)
  · exact_mod_cast w.npos hi
  · exact_mod_cast h

private lemma low_log_sum (w : Window B s) (f : Frequency B X) :
    ‖∑ n ∈ s, (Real.log n:ℂ) * ((low ⌊B^500⌋₊ * zetaA) n * phase X n)‖ ≤
      (5001*5002)*vdcC * B^4901 := by
  have hB := w.pos
  have hv : 0 < vdcC := by linarith [vdcC_ge]
  apply (abelC (C:=5002*vdcC*B^4900) (by positivity) (fun _ w => low_z_sum w f) s w
    (fun n => Real.log n) (5001*B) (by positivity)
      (fun n hn => ⟨Real.log_natCast_nonneg _,log_scale w.two (w.bounds _ hn).2⟩)
      (lnHills w)).trans_eq
  ring

private lemma log_low_bil (w : Window B s) (f : Frequency B X) :
    ‖bil ⌊B^5001⌋₊ s (logLow ⌊B^500⌋₊) zetaA (phase X)‖ ≤
      5002 * 5001 * vdcC * B^4900 := by
  have hb := w.pos
  refine type_one w f (by norm_num) _ ?_ ?_
  · intro n h
    change ‖low _ n * (Real.log n:ℂ)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact (mul_le_of_le_one_left (Real.log_natCast_nonneg n) (low_norm ..)).trans
      (log_scale w.two ((Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp h).2))
  · intro n hn
    have h : n ≤ ⌊B^500⌋₊ := le_of_not_gt fun hh => hn (by simp [logLow,low_eq hh])
    exact ((Nat.le_floor_iff (by positivity)).mp h).trans (pow_le_pow_right₀ w.one (by decide))



private lemma short_bil (w : Window B s) (f : Frequency B X)
    (hc : 1 ≤ C) (ht : Tau C B) :
    ‖bil ⌊B^5001⌋₊ s (low ⌊B^500⌋₊ * lamS ⌊B^500⌋₊ : ArithmeticFunction ℂ) zetaA (phase X)‖ ≤
      5002 * (5001*C*B) * vdcC * B^4900 := by
  have hb := w.pos
  have hc' : 1 ≤ 5001*C*B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hc) w.one
  refine type_one w f hc' _ ?_ ?_
  · intro n hn
    have hl := log_scale w.two ((Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2)
    exact (small_lam_bound ..).trans ((mul_le_mul (ht _ hn) hl (Real.log_natCast_nonneg _)
      (by have : 0 < C := by linarith
          positivity)).trans_eq (by ring))
  · intro u hu
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (small_lam_support hu)
    rw [Nat.cast_pow] at hh
    exact hh.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
      (show 0 ≤ B^500 by positivity)) 2).trans_eq (by ring))

private lemma long_bil (w : Window B s) (f : Frequency B X)
    (hc : 1 ≤ C) (ht : Tau C B) :
    ‖bil ⌊B^5001⌋₊ s (lamL ⌊B^500⌋₊) (high ⌊B^500⌋₊ * zetaA : ArithmeticFunction ℂ) (phase X)‖ ≤
      8004 * vdcC * (5001+C)^2 * B^4900 := by
  have hb := w.pos
  refine type_two w f (by linarith) _ _ ?_ ?_ ?_ (fun _ h => high_support h)
  · intro n hn
    have hl := log_scale w.two ((Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2)
    exact (lam_bounds ..).2.trans (hl.trans (by gcongr; linarith))
  · intro n hn
    exact (conv_norm (high_norm _) zetaA_norm n).trans ((ht _ hn).trans (by gcongr; linarith))
  · exact fun n hn => lt_of_not_ge (fun h => hn (lamL_zero h))

theorem mang_mode :
    ∃ C : ℝ, 0 < C ∧ ∀ {B X : ℝ} {s : Finset ℕ}, Window B s → Frequency B X →
      ‖∑ n ∈ s, (Λ n:ℂ) * phase X n‖ ≤ C * B^4901 := by
  obtain ⟨C,hC,h⟩ := tau_bound
  have hv : 0 < vdcC := by linarith [vdcC_ge]
  have hc : 0 < C := by linarith
  refine ⟨(5001*5002)*vdcC + 5002*5001*vdcC + 5002*(5001*C)*vdcC +
    8004*vdcC*(5001+C)^2,by positivity,?_⟩
  intro B X s w f
  have hb := w.pos
  rw [lam_identity w.subset w.lt]
  have ha := h B w.two
  have hle : B^4900 ≤ B^4901 := pow_le_pow_right₀ w.one (by decide)
  refine (norm_add_le ..).trans ((add_le_add
    ((norm_sub_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add (low_log_sum w f) ((log_low_bil w f).trans
        (mul_le_mul_of_nonneg_left hle (by positivity)))))
      (short_bil w f hC ha)))
    ((long_bil w f hC ha).trans (mul_le_mul_of_nonneg_left hle (by positivity)))).trans_eq ?_)
  ring
lemma prime_mode :
    ∃ C : ℝ, 0 < C ∧ ∀ {B X : ℝ} {s : Finset ℕ}, Window B s → Frequency B X →
      ‖∑ n ∈ s, (pm n:ℂ) * phase X n‖ ≤ C * B^4901 := by
  obtain ⟨C,hC,hc⟩ := mang_mode
  obtain ⟨D,hd⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C + |D|, by positivity,?_⟩
  intro B X s w f
  have hb := w.pos
  have hn := hd (B^5001)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at hn
  have h1 : Real.sqrt (B^5001) ≤ B^4901 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [←pow_mul]; exact pow_le_pow_right₀ w.one (by decide)⟩
  have he : (∑ n ∈ s, (pm n:ℂ)*phase X n) =
      (∑ n ∈ s, (Λ n:ℂ) * phase X n) -
      ∑ n ∈ s.filter (fun n => ¬ n.Prime), (Λ n:ℂ) * phase X n := by
    rw [sum_filter,←sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · simp [hp, pm,ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp,pm]
  rw [he,add_mul]
  refine (norm_sub_le ..).trans (add_le_add (hc w f) ?_)
  refine (norm_sum_le ..).trans ?_
  simp only [phase,norm_mul, eK_norm, mul_one,Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
    (hn.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))))
  intro n he
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨w.npos ha,Nat.le_floor (w.bounds n ha).2⟩, hb⟩
theorem pweight_mode :
    ∃ C : ℝ, 0 < C ∧ ∀ {B X : ℝ} {s : Finset ℕ}, Window B s → Frequency B X →
      ∀ L : ℝ, ‖∑ n ∈ s, (Endpoint.pweight L n:ℂ) * phase X n‖ ≤ C * B^4901 := by
  obtain ⟨C,hC,h⟩ := prime_mode
  refine ⟨4*C,by positivity,?_⟩
  intro B X s w f L
  have hb := w.pos
  have h1 := abelC (C:=C*B^4901) (by positivity) (fun _ w => h w f) s w
    (fun n => win (Real.log n - L)) 4 (by norm_num) (fun _ _ => win_bound _) (win_hills w L)
  rw [mul_assoc]
  refine le_trans (le_of_eq ?_) h1
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold Endpoint.pweight;push_cast;ring

end Extend.Piv
end
end PartPivMang

section PartPivSaw
noncomputable section
namespace Extend.Piv
open Endpoint Finset
open LeanLab.Song2020.Repair591FourierMajorant

structure Diagram (B Z : ℝ) : Prop where
  lo : B^9970 ≤ Z
  hi : Z ≤ B^10674

private lemma frequency_mode {B Z : ℝ} (hb : 2 ≤ B) (hz : Diagram B Z)
    {h : ℤ} (hh : h ∈ core ⌊B^16⌋₊) : Frequency B (Z * h) := by
  have hp : 0 < B := by linarith
  have hw : 0 ≤ Z := (pow_nonneg hp.le _).trans hz.lo
  obtain ⟨h1,h2⟩ := core_mem hh
  have hle := h2.trans (Nat.floor_le (by positivity))
  constructor
  · rw [abs_mul,abs_of_nonneg hw]
    exact hz.lo.trans (le_mul_of_one_le_right hw h1)
  · rw [abs_mul,abs_of_nonneg hw]
    exact (mul_le_mul hz.hi hle (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma saw_core (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B Z : ℝ} {s : Finset ℕ}, Window B s → Diagram B Z →
      ∀ (f : ℕ → ℝ), (∀ n ∈ s, |f n| ≤ 1) →
      (∀ X : ℝ, Frequency B X →
        ‖∑ d ∈ s, (f d:ℂ) * phase X d‖ ≤ D * B^4901 ∧
        ‖∑ d ∈ s, phase X d‖ ≤ D * B^4901) →
      |∑ d ∈ s, f d * saw (Z / d)| ≤ C * B^4985 := by
  obtain ⟨C,hC,hbound⟩ := fourier_bound
  refine ⟨1 + C * (6 * D + 2), by positivity,?_⟩
  intro B Z s w hz f hf hE
  have hb := w.pos
  have h1 := w.one
  let H := ⌊B^16⌋₊
  have hHp : 1 ≤ H := Nat.floor_pos.mpr (one_le_pow₀ h1)
  have hH : (1:ℝ) ≤ H := by exact_mod_cast hHp
  have hhlo : B^16 ≤ 2 * (H:ℝ) := by
    have hh : B^16 < (H:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hhhi : (H:ℝ) ≤ B^16 := Nat.floor_le (by positivity)
  have hv := hbound H hHp s (fun d => (f d:ℂ)) (fun d => Z / d) (D * B^4901)
    (by positivity) (fun d hd => by rw [Complex.norm_real,Real.norm_eq_abs];exact hf d hd) (by
      intro h hh
      simp_rw [phase_eq]
      exact hE _ (frequency_mode w.two hz hh))
  have hcast :
      ‖∑ d ∈ s, (f d:ℂ) * (saw (Z / d):ℂ)‖ =
        |∑ d ∈ s, (f d) * saw (Z / d)| := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast;rfl
  rw [← hcast]
  have hx : 6 * H * (D * B^4901) ≤ 6 * D * B^4985 := by
    calc
      _ ≤ 6 * B^16 * (D * B^4901) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhhi (by norm_num)) (by positivity)
      _ = 6 * D * B^4917 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1 (show 4917 ≤ 4985 by decide)) (by positivity)
  have hy : (s.card:ℝ) / H ≤ 2 * B^4985 := by
    rw [div_le_iff₀ (show (0:ℝ) < H by linarith)]
    calc
      _ ≤ B^5001 := w.size
      _ = B^16 * B^4985 := by ring
      _ ≤ 2 * (H:ℝ) * B^4985 := mul_le_mul_of_nonneg_right hhlo (by positivity)
      _ = _ := by ring
  exact hv.trans ((mul_le_mul_of_nonneg_left (add_le_add hx hy) hC).trans
    (by linarith only [show 0 ≤ B^4985 by positivity]))



theorem saw_scale (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B Z : ℝ} {s : Finset ℕ}, Window B s → Diagram B Z →
      ∀ (f : ℕ → ℝ) {R : ℝ}, 0 < R → (∀ n ∈ s, |f n| ≤ R) →
      (∀ X : ℝ, Frequency B X →
        ‖∑ d ∈ s, (f d:ℂ) * phase X d‖ ≤ R * (D * B^4901)) →
      |∑ d ∈ s, f d * saw (Z / d)| ≤ R * (C * B^4985) := by
  have hv : 0 < vdcC := by linarith [vdcC_ge]
  obtain ⟨C,hC,h⟩ := saw_core (D+vdcC) (by positivity)
  refine ⟨C,hC,?_⟩
  intro B Z s w hz f R hR hf hE
  have hb := w.pos
  have hh := h w hz (fun n => f n / R) (by
    intro n hn
    rw [abs_div,abs_of_pos hR];exact div_le_one_of_le₀ (hf _ hn) hR.le) (by
    intro X hX
    constructor
    · simp only [Complex.ofReal_div, div_mul_eq_mul_div, ←sum_div,norm_div,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact ((div_le_iff₀' hR).mpr (hE X hX)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · exact (unweighted w hX).trans
        (mul_le_mul (by linarith) (pow_le_pow_right₀ w.one (by decide)) (by positivity)
          (by positivity)))
  simp only [div_mul_eq_mul_div,←sum_div,abs_div,abs_of_pos hR] at hh
  exact (div_le_iff₀' hR).mp hh

end Extend.Piv
end
end PartPivSaw
