import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingIdeal
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingPatch

/-
Exact Volterra-Fubini de-uniformization connecting `ideal` to `pieceEff` with tail bound
`(aRate α * T)^N / N!`.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory
open scoped Classical ENNReal

/-! ### Uniformized series `unifSlice` / `unif` and de-uniformization to `pieceEff` -/

def unifSlice (α T : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (v : ℝ) (x : Y) (q : ℝ → Y) : ℝ :=
  Real.exp (-(T - v) * aRate α) * aRate α ^ n *
    ∫ r in sector (n := n) v T, ip n (fun z => F (patch q v r (z.map clipState))) x

def unif (α T : ℝ) (F : (ℝ → Y) → ℝ) (v : ℝ) (x : Y) (q : ℝ → Y) : ℝ :=
  ∑' n : ℕ, unifSlice α T F n v x q

lemma unifSlice_upd (α T : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (v : ℝ) (x : Y) (q : ℝ → Y) :
    unifSlice α T F n v x (upd q v x) = unifSlice α T F n v x q := by
  unfold unifSlice; simp_rw [patch_upd_eq]

lemma unif_upd (α T : ℝ) (F : (ℝ → Y) → ℝ) (v : ℝ) (x : Y) (q : ℝ → Y) :
    unif α T F v x (upd q v x) = unif α T F v x q := by
  unfold unif; simp_rw [unifSlice_upd]

lemma sector_vol_sub (n : ℕ) {v T : ℝ} (hvT : v < T) :
    (volume (sector (n := n) v T)).toReal = (T - v) ^ n / (n.factorial : ℝ) := by
  let φ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.addLeft v
  have hmp : MeasurePreserving φ volume volume :=
    MeasureTheory.volume_preserving_pi fun _ => MeasureTheory.measurePreserving_add_left volume v
  have hφ (t : Fin n → ℝ) : (φ t : Fin n → ℝ) = fun i => v + t i := funext fun _ => rfl
  have hpre : φ ⁻¹' sector (n := n) v T = sector (n := n) 0 (T - v) := by
    ext t
    rw [Set.mem_preimage, hφ]
    simp only [sector, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsm, hb⟩
      exact ⟨fun i j hij => by linarith [hsm hij],
        fun i => ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩⟩
    · rintro ⟨hsm, hb⟩
      exact ⟨fun i j hij => by linarith [hsm hij],
        fun i => ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩⟩
  rw [← hmp.measure_preimage (sectorMeas v T).nullMeasurableSet, hpre,
    sector_vol_eq n (sub_pos.mpr hvT)]

lemma map_volume_pi_mul_left (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (volume : Measure (Fin n → ℝ)).map (fun θ i => c * θ i) =
      (ENNReal.ofReal c⁻¹) ^ n • (volume : Measure (Fin n → ℝ)) := by
  have h1 : (ENNReal.ofReal c) ^ n • (volume : Measure (Fin n → ℝ)).map (fun θ i => c * θ i) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
    symm
    refine Measure.pi_eq (μ := fun _ : Fin n => (volume : Measure ℝ)) fun s hs => ?_
    have hm : Measurable (fun θ : Fin n → ℝ => fun i => c * θ i) :=
      Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
    rw [smul_apply, smul_eq_mul, Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun θ : Fin n → ℝ => fun i => c * θ i) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i => (fun x : ℝ => c * x) ⁻¹' s i) := by ext θ; simp
    rw [hpre, volume_pi, Measure.pi_pi]
    have hfac (i : Fin n) : volume ((fun x : ℝ => c * x) ⁻¹' s i) = ENNReal.ofReal c⁻¹ * volume (s i) := by
      rw [Real.volume_preimage_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_pow, one_mul]
  rw [← volume_pi] at h1
  have hcancel := congrArg ((ENNReal.ofReal c⁻¹) ^ n • ·) h1
  rw [smul_smul, ← mul_pow, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_pow, one_smul] at hcancel
  exact hcancel

lemma sector_affine_eq {n : ℕ} {v T : ℝ} (hvT : v < T) (f : (Fin n → ℝ) → ℝ) :
    (∫ r in sector (n := n) v T, f r) =
      (T - v) ^ n * ∫ θ in sector (n := n) 0 1, f (fun i => v + (T - v) * θ i) := by
  have hc : 0 < T - v := sub_pos.mpr hvT
  let e1 : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.addLeft v
  have hmp1 : MeasurePreserving e1 volume volume :=
    MeasureTheory.volume_preserving_pi fun _ => MeasureTheory.measurePreserving_add_left volume v
  let g (t : Fin n → ℝ) : ℝ := (sector (n := n) v T).indicator f (e1 t)
  have hstep1 : (∫ r in sector (n := n) v T, f r) = ∫ t : Fin n → ℝ, g t := by
    rw [← integral_indicator (sectorMeas v T), ← hmp1.integral_comp']
  have hstep2 : (∫ θ : Fin n → ℝ, g (fun i => (T - v) * θ i)) =
      ((T - v)⁻¹) ^ n * ∫ t : Fin n → ℝ, g t := by
    let e2 : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
      MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.mulLeft₀ (T - v) hc.ne'
    have he2_fn : (e2 : (Fin n → ℝ) → (Fin n → ℝ)) = fun θ i => (T - v) * θ i :=
      funext fun _ => funext fun _ => rfl
    have hmap2 : Measure.map e2 (volume : Measure (Fin n → ℝ)) =
        (ENNReal.ofReal (T - v)⁻¹) ^ n • volume := by
      rw [he2_fn]; exact map_volume_pi_mul_left n hc
    have hme := integral_map_equiv (μ := (volume : Measure (Fin n → ℝ))) e2 g
    rw [hmap2, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_pos.mpr hc).le,
      smul_eq_mul, he2_fn] at hme
    exact hme.symm
  have hstep3 : (∫ θ : Fin n → ℝ, g (fun i => (T - v) * θ i)) =
      ∫ θ in sector (n := n) 0 1, f (fun i => v + (T - v) * θ i) := by
    rw [← integral_indicator (sectorMeas 0 1)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    have hmem : (fun i : Fin n => v + (T - v) * θ i) ∈ sector (n := n) v T ↔
        θ ∈ sector (n := n) 0 1 := by
      simp only [sector, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hsm, hb⟩
        refine ⟨fun i j hij => lt_of_mul_lt_mul_left (by linarith [hsm hij]) hc.le,
          fun i => ⟨pos_of_mul_pos_right (by linarith [(hb i).1]) hc.le,
            lt_of_mul_lt_mul_left (by linarith [(hb i).2]) hc.le⟩⟩
      · rintro ⟨hsm, hb⟩
        exact ⟨fun i j hij => by have := mul_lt_mul_of_pos_left (hsm hij) hc; linarith,
          fun i => ⟨by have := mul_pos hc (hb i).1; linarith,
            by have := mul_lt_mul_of_pos_left (hb i).2 hc; linarith⟩⟩
    have he1_app : e1 (fun i => (T - v) * θ i) = fun i => v + (T - v) * θ i :=
      funext fun _ => rfl
    dsimp only [g]; rw [he1_app]
    by_cases hθ : θ ∈ sector (n := n) 0 1
    · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem (hmem.mpr hθ)]
    · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem (mt hmem.mp hθ)]
  rw [hstep1, ← hstep3, hstep2, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]

lemma ip_patch_cont_sector {n : ℕ} {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (q : ℝ → Y) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v < T) {x : Y} (hx : RefreshPath.State x) :
    ContinuousOn (fun r : Fin n → ℝ => ip n (fun z => F (patch q v r (z.map clipState))) x)
      (sector (n := n) v T) := by
  intro r hr
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun s hs hdist => ?_⟩
  rw [Real.dist_eq]
  exact (ip_move (patch_obs hF q v s) (patch_obs hF q v r) dist_nonneg
    (fun z => patch_sector_lip hT hF q hv0 hvT hs hr dist_nonneg
      (fun k => (dist_le_pi_dist s r k).trans_eq rfl) z) hx).trans_lt hdist

lemma ip_patch_joint_cont {n : ℕ} {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (q : ℝ → Y) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v < T) (i : ℕ) {x : Y} (hx : RefreshPath.State x) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ =>
      ip n (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i p.2)))
      (sector (n := n) v T ×ˢ Set.Ioc (0 : ℝ) 1) := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let M : ℝ := 1 + (3 * (n : ℝ) + 1) * (2 * x i)
  have hM : 0 < M := by have := hx.2.1 i; positivity
  refine ⟨ε / M, div_pos hε hM, fun r hr hdist => ?_⟩
  rw [Real.dist_eq]
  have h1 : dist r.1 p.1 < ε / M := (le_max_left _ _).trans_lt hdist
  have h2 : dist r.2 p.2 < ε / M := (le_max_right _ _).trans_lt hdist
  have hst_r := RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ⟨hr.2.1.le, hr.2.2⟩)
    (RefreshPath.cut_sum hx.2.2 i r.2)
  have hst_p := RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ⟨hp.2.1.le, hp.2.2⟩)
    (RefreshPath.cut_sum hx.2.2 i p.2)
  have hA := ip_move (n := n) (patch_obs hF q v r.1) (patch_obs hF q v p.1) dist_nonneg
    (fun z => patch_sector_lip hT hF q hv0 hvT hr.1 hp.1 dist_nonneg
      (fun k => (dist_le_pi_dist r.1 p.1 k).trans_eq rfl) z) hst_r
  have hB : |ip n (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
      ip n (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i p.2))| ≤
      (3 * (n : ℝ) + 1) * (2 * x i) * dist r.2 p.2 := by
    have hd1 : TothMixing.d1 (RefreshPath.rank (RefreshPath.cut x i r.2))
        (RefreshPath.rank (RefreshPath.cut x i p.2)) ≤ 2 * x i * |r.2 - p.2| := by
      refine (TothMixing.rank_l1_contr (RefreshPath.cut_nn hx.2.1 i ⟨hr.2.1.le, hr.2.2⟩)
        (RefreshPath.cut_nn hx.2.1 i ⟨hp.2.1.le, hp.2.2⟩) (RefreshPath.cut_sum hx.2.2 i r.2).summable
        (RefreshPath.cut_sum hx.2.2 i p.2).summable).trans ?_
      have := TothMixing.d1_cut_diff_t hx.2.1 i r.2 p.2; linarith
    calc _ ≤ (3 * (n : ℝ) + 1) * (2 * x i * |r.2 - p.2|) :=
          (ip_lip_d1 (n := n) (patch_obs hF q v p.1) hst_r hst_p).trans
            (mul_le_mul_of_nonneg_left hd1 (by positivity))
      _ = (3 * (n : ℝ) + 1) * (2 * x i) * dist r.2 p.2 := by rw [Real.dist_eq]; ring
  have hxi := hx.2.1 i
  have htri := (abs_add_le _ _).trans (add_le_add hA hB)
  have hsum_eq : ip n (fun z => F (patch q v r.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
      ip n (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i p.2)) =
      (ip n (fun z => F (patch q v r.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
        ip n (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2))) +
      (ip n (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
        ip n (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i p.2))) := by
    ring
  rw [hsum_eq]
  have h2' : (3 * (n : ℝ) + 1) * (2 * x i) * dist r.2 p.2 ≤
      (3 * (n : ℝ) + 1) * (2 * x i) * (ε / M) :=
    mul_le_mul_of_nonneg_left h2.le (by positivity)
  have hfin : dist r.1 p.1 + (3 * (n : ℝ) + 1) * (2 * x i) * dist r.2 p.2 < M * (ε / M) := by
    dsimp only [M]; linarith
  exact htri.trans_lt (hfin.trans_eq (mul_div_cancel₀ ε hM.ne'))

lemma unifSlice_bound (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v ≤ T) {x : Y} (hx : RefreshPath.State x) (q : ℝ → Y) :
    |unifSlice α T F n v x q| ≤ Real.exp (-(T - v) * aRate α) * (aRate α * (T - v)) ^ n / (n.factorial : ℝ) := by
  unfold unifSlice
  have ha := aRate_pos α
  by_cases hveq : v = T
  · subst hveq
    cases n with
    | zero =>
      rw [sector_integral_zero]
      simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, pow_zero, mul_one, one_mul,
        Nat.factorial_zero, Nat.cast_one, div_one, ip]
      exact hF.1 _
    | succ m =>
      have hemp : sector (n := m + 1) v v = ∅ := by
        ext t; simp only [sector, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; linarith [(h.2 0).1, (h.2 0).2]
      rw [hemp, setIntegral_empty]; simp
  · have hvlt : v < T := lt_of_le_of_ne hvT hveq
    have hint : IntegrableOn (fun r : Fin n → ℝ => ip n (fun z => F (patch q v r (z.map clipState))) x)
        (sector (n := n) v T) := by
      refine IntegrableOn.of_bound (sectorVol_lt_top v T)
        ((ip_patch_cont_sector hT hF q hv0 hvlt hx).aestronglyMeasurable (sectorMeas v T)) 1 ?_
      rw [ae_restrict_iff' (sectorMeas v T)]
      exact ae_of_all _ fun _ _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hx)
    have hi : |∫ r in sector (n := n) v T, ip n (fun z => F (patch q v r (z.map clipState))) x| ≤
        (T - v) ^ n / (n.factorial : ℝ) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle := setIntegral_mono_on hint.norm (integrableOn_const (hs := (sectorVol_lt_top v T).ne))
        (sectorMeas v T) (fun _ _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hx))
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, sector_vol_sub n hvlt] at hle
      exact hle
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos ha n)]
    calc Real.exp (-(T - v) * aRate α) * aRate α ^ n * |∫ r in sector (n := n) v T, _|
        ≤ Real.exp (-(T - v) * aRate α) * aRate α ^ n * ((T - v) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ = Real.exp (-(T - v) * aRate α) * (aRate α * (T - v)) ^ n / (n.factorial : ℝ) := by
          rw [mul_pow]; ring

lemma unifSlice_bound_T (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v ≤ T) {x : Y} (hx : RefreshPath.State x) (q : ℝ → Y) :
    |unifSlice α T F n v x q| ≤ (aRate α * T) ^ n / (n.factorial : ℝ) := by
  have ha := aRate_pos α
  refine (unifSlice_bound α hT hF n hv0 hvT hx q).trans ?_
  have he1 : Real.exp (-(T - v) * aRate α) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have : 0 ≤ T - v := sub_nonneg.mpr hvT; nlinarith)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc Real.exp (-(T - v) * aRate α) * (aRate α * (T - v)) ^ n
      ≤ 1 * (aRate α * T) ^ n := mul_le_mul he1
        (pow_le_pow_left₀ (by have : 0 ≤ T - v := sub_nonneg.mpr hvT; positivity)
          (mul_le_mul_of_nonneg_left (by linarith) ha.le) n) (by positivity) zero_le_one
    _ = (aRate α * T) ^ n := one_mul _

lemma unifSlice_lip_d1 (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v ≤ T) {x y : Y} (hx : RefreshPath.State x)
    (hy : RefreshPath.State y) (q : ℝ → Y) :
    |unifSlice α T F n v x q - unifSlice α T F n v y q| ≤
      (3 * (n : ℝ) + 1) * ((aRate α * T) ^ n / (n.factorial : ℝ)) * TothMixing.d1 x y := by
  have ha := aRate_pos α
  unfold unifSlice
  rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos ha n)]
  have he1 : Real.exp (-(T - v) * aRate α) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have : 0 ≤ T - v := sub_nonneg.mpr hvT; nlinarith)
  by_cases hveq : v = T
  · subst hveq
    cases n with
    | zero =>
      rw [sector_integral_zero, sector_integral_zero]
      have hlip := ip_lip_d1 (n := 0) (patch_obs hF q v Fin.elim0) hx hy
      simpa using hlip
    | succ m =>
      have hemp : sector (n := m + 1) v v = ∅ := by
        ext t; simp only [sector, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; linarith [(h.2 0).1, (h.2 0).2]
      rw [hemp, setIntegral_empty, setIntegral_empty]
      simp only [sub_self, abs_zero, mul_zero]
      have := d1_nonneg x y; positivity
  have hvlt : v < T := lt_of_le_of_ne hvT hveq
  have hint_z : ∀ z, RefreshPath.State z →
      IntegrableOn (fun r : Fin n → ℝ => ip n (fun w => F (patch q v r (w.map clipState))) z)
        (sector (n := n) v T) := fun z hz => by
    refine IntegrableOn.of_bound (sectorVol_lt_top v T)
      ((ip_patch_cont_sector hT hF q hv0 hvlt hz).aestronglyMeasurable (sectorMeas v T)) 1 ?_
    rw [ae_restrict_iff' (sectorMeas v T)]
    exact ae_of_all _ fun _ _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hz)
  rw [← integral_sub (hint_z x hx) (hint_z y hy)]
  have hi : |∫ r in sector (n := n) v T,
      (ip n (fun w => F (patch q v r (w.map clipState))) x -
       ip n (fun w => F (patch q v r (w.map clipState))) y)| ≤
      (T - v) ^ n / (n.factorial : ℝ) * ((3 * (n : ℝ) + 1) * TothMixing.d1 x y) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle := setIntegral_mono_on ((hint_z x hx).sub (hint_z y hy)).norm
      (integrableOn_const (hs := (sectorVol_lt_top v T).ne)) (sectorMeas v T)
      (fun r _ => (Real.norm_eq_abs _).le.trans (ip_lip_d1 (patch_obs hF q v r) hx hy))
    rw [setIntegral_const, smul_eq_mul, Measure.real, sector_vol_sub n hvlt] at hle
    exact hle
  have htv : (T - v) ^ n ≤ T ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hvT) (by linarith) n
  have hd := d1_nonneg x y
  calc Real.exp (-(T - v) * aRate α) * aRate α ^ n * |∫ r in sector (n := n) v T, _|
      ≤ 1 * aRate α ^ n * (T ^ n / (n.factorial : ℝ) * ((3 * (n : ℝ) + 1) * TothMixing.d1 x y)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right he1 (pow_pos ha n).le) ?_ (abs_nonneg _) (by positivity)
        exact hi.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htv (by positivity)) (by positivity))
    _ = (3 * (n : ℝ) + 1) * ((aRate α * T) ^ n / (n.factorial : ℝ)) * TothMixing.d1 x y := by
        rw [mul_pow]; ring

lemma unif_bound (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {v : ℝ} (hv0 : 0 ≤ v) (hvT : v ≤ T) {x : Y} (hx : RefreshPath.State x) (q : ℝ → Y) :
    |unif α T F v x q| ≤ 1 := by
  unfold unif
  have hsum_exp : HasSum (fun n : ℕ => Real.exp (-(T - v) * aRate α) *
      (aRate α * (T - v)) ^ n / (n.factorial : ℝ)) 1 := by
    have h0 : HasSum (fun n : ℕ => (aRate α * (T - v)) ^ n / (n.factorial : ℝ))
        (Real.exp (aRate α * (T - v))) := by
      simpa [div_eq_mul_inv] using
        Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp (aRate α * (T - v)))
    refine ((h0.mul_left (Real.exp (-(T - v) * aRate α))).congr_fun (fun n => by ring)).trans_eq ?_
    have h00 : -(T - v) * aRate α + aRate α * (T - v) = 0 := by ring
    rw [← Real.exp_add, h00, Real.exp_zero]
  have hs : Summable (fun n : ℕ => unifSlice α T F n v x q) :=
    Summable.of_norm_bounded hsum_exp.summable fun n =>
      (Real.norm_eq_abs _).le.trans (unifSlice_bound α hT hF n hv0 hvT hx q)
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum (fun n => (Real.norm_eq_abs _).le.trans (unifSlice_bound α hT hF n hv0 hvT hx q))
      hsum_exp.summable).trans_eq hsum_exp.tsum_eq)

lemma unif_lip_d1 (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {v : ℝ} (hv0 : 0 ≤ v) (hvT : v ≤ T) {x y : Y} (hx : RefreshPath.State x)
    (hy : RefreshPath.State y) (q : ℝ → Y) :
    |unif α T F v x q - unif α T F v y q| ≤
      (3 * aRate α * T + 1) * Real.exp (aRate α * T) * TothMixing.d1 x y := by
  have ha := aRate_pos α
  have hsum_exp : HasSum (fun n : ℕ => (aRate α * T) ^ n / (n.factorial : ℝ))
      (Real.exp (aRate α * T)) := by
    simpa [div_eq_mul_inv] using
      Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp (aRate α * T))
  have hsx : Summable (fun n => unifSlice α T F n v x q) :=
    Summable.of_norm_bounded hsum_exp.summable fun n =>
      (Real.norm_eq_abs _).le.trans (unifSlice_bound_T α hT hF n hv0 hvT hx q)
  have hsy : Summable (fun n => unifSlice α T F n v y q) :=
    Summable.of_norm_bounded hsum_exp.summable fun n =>
      (Real.norm_eq_abs _).le.trans (unifSlice_bound_T α hT hF n hv0 hvT hy q)
  have hsum_n : HasSum (fun n : ℕ => (n : ℝ) * ((aRate α * T) ^ n / (n.factorial : ℝ)))
      ((aRate α * T) * Real.exp (aRate α * T)) := by
    let fn (n : ℕ) : ℝ := (n : ℝ) * ((aRate α * T) ^ n / (n.factorial : ℝ))
    have hs1 : HasSum (fun n : ℕ => fn (n + 1)) ((aRate α * T) * Real.exp (aRate α * T)) := by
      refine (hsum_exp.mul_left (aRate α * T)).congr_fun fun n => ?_
      dsimp only [fn]
      rw [Nat.factorial_succ, pow_succ]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn]
    exact (hasSum_nat_add_iff' (f := fn) 1).mp (by simpa [fn, Finset.sum_range_one] using hs1)
  have hmaj : HasSum (fun n : ℕ => (3 * (n : ℝ) + 1) * ((aRate α * T) ^ n / (n.factorial : ℝ)) * TothMixing.d1 x y)
      ((3 * aRate α * T + 1) * Real.exp (aRate α * T) * TothMixing.d1 x y) :=
    ((((hsum_n.mul_left 3).add hsum_exp).mul_right (TothMixing.d1 x y)).congr_fun (fun n => by ring)).trans_eq
      (by ring)
  unfold unif
  rw [← hsx.tsum_sub hsy, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (hsx.sub hsy).norm).trans
    (((hsx.sub hsy).norm.tsum_le_tsum (fun n => (Real.norm_eq_abs _).le.trans
      (unifSlice_lip_d1 α hT hF n hv0 hvT hx hy q)) hmaj.summable).trans_eq hmaj.tsum_eq)

lemma abs_pow_sub_pow_le {a b M : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M)
    (n : ℕ) : |a ^ n - b ^ n| ≤ (n : ℝ) * M ^ (n - 1) * |a - b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hM : 0 ≤ M := ha0.trans haM
      rw [show a ^ (m + 2) - b ^ (m + 2) = a ^ (m + 1) * (a - b) + (a ^ (m + 1) - b ^ (m + 1)) * b by ring]
      calc |a ^ (m + 1) * (a - b) + (a ^ (m + 1) - b ^ (m + 1)) * b|
          ≤ |a ^ (m + 1) * (a - b)| + |(a ^ (m + 1) - b ^ (m + 1)) * b| := abs_add_le _ _
        _ = a ^ (m + 1) * |a - b| + |a ^ (m + 1) - b ^ (m + 1)| * b := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha0 _), abs_of_nonneg hb0]
        _ ≤ M ^ (m + 1) * |a - b| + (((m + 1 : ℕ) : ℝ) * M ^ m * |a - b|) * M := by
            refine add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 haM _) (abs_nonneg _)) ?_
            exact mul_le_mul (by simpa using ih) hbM hb0 (by positivity)
        _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 1) * |a - b| := by
            rw [pow_succ]; push_cast; ring

def sliceLipConst (α T : ℝ) (n : ℕ) : ℝ :=
  (aRate α + 1) * ((aRate α * T) ^ n / (n.factorial : ℝ)) +
    if n = 0 then 0 else aRate α * ((aRate α * T) ^ (n - 1) / ((n - 1).factorial : ℝ))

lemma sliceLipConst_nonneg (α : ℝ) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : 0 ≤ sliceLipConst α T n := by
  have ha := (aRate_pos α).le
  unfold sliceLipConst
  refine add_nonneg (by positivity) ?_
  split_ifs <;> positivity

lemma unifSlice_time_lip (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) {x₀ : Y} {q : ℝ → Y} (hq : ∀ r, u ≤ r → q r = x₀)
    {v₁ v₂ : ℝ} (hv₁ : u < v₁) (hv₁T : v₁ < T) (hv₂ : u < v₂) (hv₂T : v₂ < T)
    {x : Y} (hx : RefreshPath.State x) :
    |unifSlice α T F n v₁ x q - unifSlice α T F n v₂ x q| ≤ sliceLipConst α T n * |v₁ - v₂| := by
  have ha := aRate_pos α
  have hv₁0 : 0 ≤ v₁ := hu0.trans hv₁.le
  have hv₂0 : 0 ≤ v₂ := hu0.trans hv₂.le
  unfold unifSlice
  rw [sector_affine_eq hv₁T, sector_affine_eq hv₂T]
  set e1 := Real.exp (-(T - v₁) * aRate α)
  set e2 := Real.exp (-(T - v₂) * aRate α)
  set p1 := (aRate α * (T - v₁)) ^ n
  set p2 := (aRate α * (T - v₂)) ^ n
  set I1 := ∫ θ in sector (n := n) 0 1,
    ip n (fun z => F (patch q v₁ (fun i => v₁ + (T - v₁) * θ i) (z.map clipState))) x
  set I2 := ∫ θ in sector (n := n) 0 1,
    ip n (fun z => F (patch q v₂ (fun i => v₂ + (T - v₂) * θ i) (z.map clipState))) x
  have hrew1 : e1 * aRate α ^ n * ((T - v₁) ^ n * I1) = e1 * p1 * I1 := by
    dsimp only [p1]; rw [mul_pow]; ring
  have hrew2 : e2 * aRate α ^ n * ((T - v₂) ^ n * I2) = e2 * p2 * I2 := by
    dsimp only [p2]; rw [mul_pow]; ring
  rw [hrew1, hrew2]
  have he1_le : e1 ≤ 1 := Real.exp_le_one_iff.mpr (by have : 0 ≤ T - v₁ := sub_nonneg.mpr hv₁T.le; nlinarith)
  have he2_le : e2 ≤ 1 := Real.exp_le_one_iff.mpr (by have : 0 ≤ T - v₂ := sub_nonneg.mpr hv₂T.le; nlinarith)
  have he_diff : |e1 - e2| ≤ aRate α * |v₁ - v₂| := by
    have h1 := abs_exp_neg_sub_le (a := (T - v₁) * aRate α) (b := (T - v₂) * aRate α)
      (by have : 0 ≤ T - v₁ := sub_nonneg.mpr hv₁T.le; positivity)
      (by have : 0 ≤ T - v₂ := sub_nonneg.mpr hv₂T.le; positivity)
    have hsub : (T - v₁) * aRate α - (T - v₂) * aRate α = -(v₁ - v₂) * aRate α := by ring
    rw [hsub, abs_mul, abs_neg, abs_of_pos ha] at h1
    have he1' : e1 = Real.exp (-((T - v₁) * aRate α)) := by dsimp only [e1]; congr 1; ring
    have he2' : e2 = Real.exp (-((T - v₂) * aRate α)) := by dsimp only [e2]; congr 1; ring
    rw [he1', he2']; simpa only [mul_comm (|v₁ - v₂|) (aRate α)] using h1
  have hp1_le : p1 ≤ (aRate α * T) ^ n :=
    pow_le_pow_left₀ (by have : 0 ≤ T - v₁ := sub_nonneg.mpr hv₁T.le; positivity)
      (mul_le_mul_of_nonneg_left (by linarith) ha.le) n
  have hp2_le : p2 ≤ (aRate α * T) ^ n :=
    pow_le_pow_left₀ (by have : 0 ≤ T - v₂ := sub_nonneg.mpr hv₂T.le; positivity)
      (mul_le_mul_of_nonneg_left (by linarith) ha.le) n
  have hp_diff : |p1 - p2| ≤ (n : ℝ) * (aRate α * T) ^ (n - 1) * aRate α * |v₁ - v₂| := by
    have h1 := abs_pow_sub_pow_le (a := aRate α * (T - v₁)) (b := aRate α * (T - v₂)) (M := aRate α * T)
      (by have : 0 ≤ T - v₁ := sub_nonneg.mpr hv₁T.le; positivity)
      (mul_le_mul_of_nonneg_left (by linarith) ha.le)
      (by have : 0 ≤ T - v₂ := sub_nonneg.mpr hv₂T.le; positivity)
      (mul_le_mul_of_nonneg_left (by linarith) ha.le) n
    have hsub : aRate α * (T - v₁) - aRate α * (T - v₂) = -(aRate α * (v₁ - v₂)) := by ring
    rw [hsub, abs_neg, abs_mul, abs_of_pos ha] at h1
    simpa [p1, p2, mul_assoc] using h1
  have hint_aff : ∀ v, 0 ≤ v → v < T →
      IntegrableOn (fun θ : Fin n → ℝ =>
        ip n (fun z => F (patch q v (fun i => v + (T - v) * θ i) (z.map clipState))) x)
        (sector (n := n) 0 1) := by
    intro v hv0' hvT'
    have hcont : ContinuousOn (fun θ : Fin n → ℝ =>
        ip n (fun z => F (patch q v (fun i => v + (T - v) * θ i) (z.map clipState))) x)
        (sector (n := n) 0 1) := by
      have haff_c : Continuous (fun θ : Fin n → ℝ => fun i => v + (T - v) * θ i) :=
        continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i))
      refine (ip_patch_cont_sector hT hF q hv0' hvT' hx).comp haff_c.continuousOn fun θ hθ => ?_
      have hc : 0 < T - v := sub_pos.mpr hvT'
      exact ⟨fun i j hij => by have := mul_lt_mul_of_pos_left (hθ.1 hij) hc; linarith,
        fun i => ⟨by have := mul_pos hc (hθ.2 i).1; linarith,
          by have := mul_lt_mul_of_pos_left (hθ.2 i).2 hc; linarith⟩⟩
    refine IntegrableOn.of_bound (sectorVol_lt_top 0 1)
      (hcont.aestronglyMeasurable (sectorMeas 0 1)) 1 ?_
    rw [ae_restrict_iff' (sectorMeas 0 1)]
    exact ae_of_all _ fun _ _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hx)
  have hI1_le : |I1| ≤ 1 / (n.factorial : ℝ) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle := setIntegral_mono_on (hint_aff v₁ hv₁0 hv₁T).norm
      (integrableOn_const (hs := (sectorVol_lt_top 0 1).ne)) (sectorMeas 0 1)
      (fun _ _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hx))
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, sector_vol_eq n zero_lt_one, one_pow] at hle
    exact hle
  have hI_diff : |I1 - I2| ≤ (1 / (n.factorial : ℝ)) * |v₁ - v₂| := by
    rw [← integral_sub (hint_aff v₁ hv₁0 hv₁T) (hint_aff v₂ hv₂0 hv₂T), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle := setIntegral_mono_on ((hint_aff v₁ hv₁0 hv₁T).sub (hint_aff v₂ hv₂0 hv₂T)).norm
      (integrableOn_const (C := |v₁ - v₂|) (hs := (sectorVol_lt_top 0 1).ne)) (sectorMeas 0 1) fun θ hθ => by
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      have hsec1 : (fun i => v₁ + (T - v₁) * θ i) ∈ sector (n := n) v₁ T :=
        ⟨fun i j hij => by have := mul_lt_mul_of_pos_left (hθ.1 hij) (sub_pos.mpr hv₁T); linarith,
         fun i => ⟨by have := mul_pos (sub_pos.mpr hv₁T) (hθ.2 i).1; linarith,
           by have := mul_lt_mul_of_pos_left (hθ.2 i).2 (sub_pos.mpr hv₁T); linarith⟩⟩
      have hsec2 : (fun i => v₂ + (T - v₂) * θ i) ∈ sector (n := n) v₂ T :=
        ⟨fun i j hij => by have := mul_lt_mul_of_pos_left (hθ.1 hij) (sub_pos.mpr hv₂T); linarith,
         fun i => ⟨by have := mul_pos (sub_pos.mpr hv₂T) (hθ.2 i).1; linarith,
           by have := mul_lt_mul_of_pos_left (hθ.2 i).2 (sub_pos.mpr hv₂T); linarith⟩⟩
      have hcoord : ∀ i, |(v₁ + (T - v₁) * θ i) - (v₂ + (T - v₂) * θ i)| ≤ |v₁ - v₂| := fun i => by
        rw [show (v₁ + (T - v₁) * θ i) - (v₂ + (T - v₂) * θ i) = (1 - θ i) * (v₁ - v₂) by ring,
          abs_mul, abs_of_nonneg (sub_nonneg.mpr (hθ.2 i).2.le)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hθ.2 i).1])
      exact ip_move (n := n) (patch_obs hF q v₁ _) (patch_obs hF q v₂ _) (abs_nonneg _)
        (fun z => patch_time_lip hT hF hu0 hq hv₁ hv₁T hv₂ hv₂T hsec1 hsec2 (abs_nonneg _) le_rfl hcoord _) hx
    rw [setIntegral_const, smul_eq_mul, Measure.real, sector_vol_eq n zero_lt_one, one_pow] at hle
    simp only [Pi.sub_apply] at hle
    exact hle
  rw [show e1 * p1 * I1 - e2 * p2 * I2 =
    (e1 - e2) * p1 * I1 + e2 * (p1 - p2) * I1 + e2 * p2 * (I1 - I2) by ring]
  have hA : |(e1 - e2) * p1 * I1| ≤ aRate α * ((aRate α * T) ^ n / (n.factorial : ℝ)) * |v₁ - v₂| := by
    rw [abs_mul, abs_mul,
      abs_of_nonneg (a := p1) (by dsimp only [p1]; have : 0 ≤ T - v₁ := sub_nonneg.mpr hv₁T.le; positivity)]
    calc |e1 - e2| * p1 * |I1|
        ≤ (aRate α * |v₁ - v₂|) * (aRate α * T) ^ n * (1 / (n.factorial : ℝ)) :=
          mul_le_mul (mul_le_mul he_diff hp1_le (by dsimp only [p1]; have : 0 ≤ T - v₁ := sub_nonneg.mpr hv₁T.le; positivity) (by positivity))
            hI1_le (abs_nonneg _) (by positivity)
      _ = aRate α * ((aRate α * T) ^ n / (n.factorial : ℝ)) * |v₁ - v₂| := by ring
  have hB : |e2 * (p1 - p2) * I1| ≤
      (if n = 0 then 0 else aRate α * ((aRate α * T) ^ (n - 1) / ((n - 1).factorial : ℝ))) * |v₁ - v₂| := by
    cases n with
    | zero => simp [p1, p2]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc e2 * |p1 - p2| * |I1|
          ≤ 1 * (((m + 1 : ℕ) : ℝ) * (aRate α * T) ^ m * aRate α * |v₁ - v₂|) * (1 / ((m + 1).factorial : ℝ)) :=
            mul_le_mul (mul_le_mul he2_le (by simpa using hp_diff) (abs_nonneg _) zero_le_one)
              hI1_le (abs_nonneg _) (by positivity)
        _ = aRate α * ((aRate α * T) ^ m / (m.factorial : ℝ)) * |v₁ - v₂| := by
            rw [Nat.factorial_succ]; push_cast
            have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hm1]
  have hC' : |e2 * p2 * (I1 - I2)| ≤ ((aRate α * T) ^ n / (n.factorial : ℝ)) * |v₁ - v₂| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by dsimp only [p2]; have : 0 ≤ T - v₂ := sub_nonneg.mpr hv₂T.le; positivity)]
    calc e2 * p2 * |I1 - I2|
        ≤ 1 * (aRate α * T) ^ n * ((1 / (n.factorial : ℝ)) * |v₁ - v₂|) :=
          mul_le_mul (mul_le_mul he2_le hp2_le (by dsimp only [p2]; have : 0 ≤ T - v₂ := sub_nonneg.mpr hv₂T.le; positivity) zero_le_one)
            hI_diff (abs_nonneg _) (by positivity)
      _ = ((aRate α * T) ^ n / (n.factorial : ℝ)) * |v₁ - v₂| := by ring
  calc |(e1 - e2) * p1 * I1 + e2 * (p1 - p2) * I1 + e2 * p2 * (I1 - I2)|
      ≤ |(e1 - e2) * p1 * I1| + |e2 * (p1 - p2) * I1| + |e2 * p2 * (I1 - I2)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ aRate α * ((aRate α * T) ^ n / (n.factorial : ℝ)) * |v₁ - v₂| +
          (if n = 0 then 0 else aRate α * ((aRate α * T) ^ (n - 1) / ((n - 1).factorial : ℝ))) * |v₁ - v₂| +
          ((aRate α * T) ^ n / (n.factorial : ℝ)) * |v₁ - v₂| := add_le_add (add_le_add hA hB) hC'
    _ = sliceLipConst α T n * |v₁ - v₂| := by unfold sliceLipConst; split_ifs <;> ring

lemma unif_time_lip (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {u : ℝ} (hu0 : 0 ≤ u) {x₀ : Y} {q : ℝ → Y} (hq : ∀ r, u ≤ r → q r = x₀)
    {v₁ v₂ : ℝ} (hv₁ : u < v₁) (hv₁T : v₁ < T) (hv₂ : u < v₂) (hv₂T : v₂ < T)
    {x : Y} (hx : RefreshPath.State x) :
    |unif α T F v₁ x q - unif α T F v₂ x q| ≤
      (2 * aRate α + 1) * Real.exp (aRate α * T) * |v₁ - v₂| := by
  have hsum_exp : HasSum (fun n : ℕ => (aRate α * T) ^ n / (n.factorial : ℝ))
      (Real.exp (aRate α * T)) := by
    simpa [div_eq_mul_inv] using
      Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp (aRate α * T))
  have hs1 : Summable (fun n : ℕ => unifSlice α T F n v₁ x q) :=
    Summable.of_norm_bounded hsum_exp.summable fun n =>
      (Real.norm_eq_abs _).le.trans (unifSlice_bound_T α hT hF n (hu0.trans hv₁.le) hv₁T.le hx q)
  have hs2 : Summable (fun n : ℕ => unifSlice α T F n v₂ x q) :=
    Summable.of_norm_bounded hsum_exp.summable fun n =>
      (Real.norm_eq_abs _).le.trans (unifSlice_bound_T α hT hF n (hu0.trans hv₂.le) hv₂T.le hx q)
  have hsum_shift : HasSum (fun n : ℕ =>
      if n = 0 then (0 : ℝ) else aRate α * ((aRate α * T) ^ (n - 1) / ((n - 1).factorial : ℝ)))
      (aRate α * Real.exp (aRate α * T)) := by
    rw [← hasSum_nat_add_iff' 1]; simpa using hsum_exp.mul_left (aRate α)
  have hmaj : HasSum (fun n : ℕ => sliceLipConst α T n * |v₁ - v₂|)
      ((2 * aRate α + 1) * Real.exp (aRate α * T) * |v₁ - v₂|) :=
    (((hsum_exp.mul_left (aRate α + 1)).add hsum_shift).mul_right |v₁ - v₂|).trans_eq (by ring)
  unfold unif
  rw [← hs1.tsum_sub hs2, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (hs1.sub hs2).norm).trans
    (((hs1.sub hs2).norm.tsum_le_tsum (fun n => (Real.norm_eq_abs _).le.trans
      (unifSlice_time_lip α hT hF n hu0 hq hv₁ hv₁T hv₂ hv₂T hx)) hmaj.summable).trans_eq hmaj.tsum_eq)

lemma unif_cont_Ioo (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {u : ℝ} (hu0 : 0 ≤ u) {x₀ : Y} {q : ℝ → Y} (hq : ∀ r, u ≤ r → q r = x₀)
    {x : Y} (hx : RefreshPath.State x) :
    ContinuousOn (fun v => unif α T F v x q) (Set.Ioo u T) := by
  let L : ℝ := (2 * aRate α + 1) * Real.exp (aRate α * T)
  have hL : 0 < L := by have := aRate_pos α; positivity
  intro v hv
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / L, div_pos hε hL, fun w hw hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |unif α T F w x q - unif α T F v x q|
      ≤ L * |w - v| := unif_time_lip α hT hF hu0 hq hw.1 hw.2 hv.1 hv.2 hx
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

lemma K_eff_unif_cont_Ioo (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {u : ℝ} (hu0 : 0 ≤ u) {x₀ : Y} {q : ℝ → Y} (hq : ∀ r, u ≤ r → q r = x₀)
    {x : Y} (hx : RefreshPath.State x) :
    ContinuousOn (fun v => K_eff α (fun z => unif α T F v z q) x) (Set.Ioo u T) := by
  let L : ℝ := aRate α * ((2 * aRate α + 1) * Real.exp (aRate α * T))
  have hL : 0 < L := by have := aRate_pos α; positivity
  intro v hv
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / L, div_pos hε hL, fun w hw hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hsub := K_eff_sub α zero_le_one zero_le_one
    (fun z hz => unif_bound α hT hF (hu0.trans hw.1.le) hw.2.le hz q)
    (fun z hz => unif_bound α hT hF (hu0.trans hv.1.le) hv.2.le hz q) hx
    (fun i => ⟨cut_int_of_lip (by have := aRate_pos α; positivity)
        (fun z₁ z₂ hz₁ hz₂ => unif_lip_d1 α hT hF (hu0.trans hw.1.le) hw.2.le hz₁ hz₂ q) hx i,
      cut_int_of_lip (by have := aRate_pos α; positivity)
        (fun z₁ z₂ hz₁ hz₂ => unif_lip_d1 α hT hF (hu0.trans hv.1.le) hv.2.le hz₁ hz₂ q) hx i⟩)
  rw [← hsub]
  have hbd := K_eff_bound_aRate α (C := (2 * aRate α + 1) * Real.exp (aRate α * T) * |w - v|)
    (by have := aRate_pos α; positivity)
    (fun z hz => unif_time_lip α hT hF hu0 hq hw.1 hw.2 hv.1 hv.2 hz) hx
  calc |K_eff α (fun z => unif α T F w z q - unif α T F v z q) x|
      ≤ L * |w - v| := by dsimp only [L]; linarith
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

lemma unifSlice_zero (α T : ℝ) (F : (ℝ → Y) → ℝ) (v : ℝ) {x : Y} (hx : RefreshPath.State x)
    (q : ℝ → Y) :
    unifSlice α T F 0 v x q = Real.exp (-(T - v) * aRate α) * F (upd q v x) := by
  unfold unifSlice
  rw [sector_integral_zero]
  simp only [pow_zero, mul_one, ip, List.map_cons, List.map_nil, clipState_eq_of_state hx, patch_zero]

lemma unifSlice_succ (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v ≤ T) {x : Y} (hx : RefreshPath.State x) (q : ℝ → Y) :
    unifSlice α T F (n + 1) v x q =
      ∫ t in v..T, Real.exp (-(t - v) * aRate α) * aRate α *
        kernel (fun z => unifSlice α T F n t z (upd q v x)) x := by
  by_cases hveq : v = T
  · subst hveq
    unfold unifSlice
    have hemp : sector (n := n + 1) v v = ∅ := by
      ext t; simp only [sector, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; linarith [(h.2 0).1, (h.2 0).2]
    rw [hemp, setIntegral_empty, mul_zero, intervalIntegral.integral_same]
  have hvlt : v < T := lt_of_le_of_ne hvT hveq
  have hint_top : IntegrableOn
      (fun r : Fin (n + 1) → ℝ => ip (n + 1) (fun z => F (patch q v r (z.map clipState))) x)
      (sector (n := n + 1) v T) := by
    refine IntegrableOn.of_bound (sectorVol_lt_top v T)
      ((ip_patch_cont_sector hT hF q hv0 hvlt hx).aestronglyMeasurable (sectorMeas v T)) 1 ?_
    rw [ae_restrict_iff' (sectorMeas v T)]
    exact ae_of_all _ fun _ _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hx)
  unfold unifSlice
  rw [sector_integral_succ hvT _ hint_top, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le hvT, intervalIntegral.integral_of_le hvT,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 ≤ t := hv0.trans ht.1.le
  have htT : t < T := ht.2
  have hswap : kernel (fun z => ∫ r' in sector (n := n) t T,
      ip n (fun w => F (patch (upd q v x) t r' (w.map clipState))) z) x =
      ∫ r' in sector (n := n) t T,
        ip (n + 1) (fun w => F (patch q v (Fin.cons t r') (w.map clipState))) x := by
    let μ := (volume : Measure (Fin n → ℝ)).restrict (sector (n := n) t T)
    have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact sectorVol_lt_top t T⟩
    have hks := pd2Kernel_integral_swap μ
      (fun r' z => ip n (fun w => F (patch (upd q v x) t r' (w.map clipState))) z)
      zero_le_one (fun _ _ hz => ip_bound zero_le_one (fun _ => hF.1 _) hz)
      (fun z hz => (ip_patch_cont_sector hT hF (upd q v x) ht0 htT hz).aestronglyMeasurable (sectorMeas t T))
      (fun i {y} hy => by
        have hopen : MeasurableSet (sector (n := n) t T ×ˢ Set.Ioc (0 : ℝ) 1) :=
          (sectorMeas t T).prod measurableSet_Ioc
        dsimp only [μ]
        rw [Measure.prod_restrict]
        exact (ip_patch_joint_cont hT hF (upd q v x) ht0 htT i hy).aestronglyMeasurable hopen) hx
    rw [hks]
    refine setIntegral_congr_fun (sectorMeas t T) fun r' hr' => ?_
    simp only [ip]
    refine pd2Kernel_congr_state (fun z hz => ?_) hx
    refine ip_congr_state (fun w _ => ?_) hz
    simp only [preF, List.map_cons, clipState_eq_of_state hx]
    rw [patch_cons q ht.1.le (fun i => (hr'.2 i).1)]
  have hconst : kernel (fun z => Real.exp (-(T - t) * aRate α) * aRate α ^ n *
      ∫ r' in sector (n := n) t T, ip n (fun w => F (patch (upd q v x) t r' (w.map clipState))) z) x =
      (Real.exp (-(T - t) * aRate α) * aRate α ^ n) *
        kernel (fun z => ∫ r' in sector (n := n) t T,
          ip n (fun w => F (patch (upd q v x) t r' (w.map clipState))) z) x := by
    have hbd_int : ∀ z, RefreshPath.State z →
        |∫ r' in sector (n := n) t T, ip n (fun w => F (patch (upd q v x) t r' (w.map clipState))) z| ≤
        (T - t) ^ n / (n.factorial : ℝ) := fun z hz => by
      have hint_z : IntegrableOn (fun r' : Fin n → ℝ =>
          ip n (fun w => F (patch (upd q v x) t r' (w.map clipState))) z) (sector (n := n) t T) := by
        refine IntegrableOn.of_bound (sectorVol_lt_top t T)
          ((ip_patch_cont_sector hT hF (upd q v x) ht0 htT hz).aestronglyMeasurable (sectorMeas t T)) 1 ?_
        rw [ae_restrict_iff' (sectorMeas t T)]
        exact ae_of_all _ fun _ _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hz)
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle := setIntegral_mono_on hint_z.norm (integrableOn_const (hs := (sectorVol_lt_top t T).ne))
        (sectorMeas t T) (fun _ _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hz))
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, sector_vol_sub n htT] at hle
      exact hle
    exact pd2Kernel_const_mul _ (by have : 0 ≤ T - t := sub_nonneg.mpr htT.le; positivity) hbd_int hx
  rw [hconst, hswap]
  have hexp : Real.exp (-(t - v) * aRate α) * Real.exp (-(T - t) * aRate α) =
      Real.exp (-(T - v) * aRate α) := by rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(T - v) * aRate α) * aRate α ^ (n + 1) * _
      = (Real.exp (-(t - v) * aRate α) * Real.exp (-(T - t) * aRate α)) * (aRate α * aRate α ^ n) * _ := by
        rw [hexp, pow_succ']
    _ = _ := by ring

lemma unif_eq_ideal (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {x : Y} (hx : RefreshPath.State x) :
    unif α T F 0 x (fun _ => x) = ideal α T F x := by
  rw [ideal_eq_sector_tsum α hT hF hx]
  unfold unif unifSlice
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hexp : -(T - 0) * aRate α = -aRate α * T := by ring
  rw [hexp, mul_assoc]
  congr 2
  refine setIntegral_congr_fun (sectorMeas 0 T) fun r _ => ?_
  refine ip_congr_state (fun z _ => ?_) hx
  exact patch_zero_F hF (fun _ => x) r (z.map clipState)

lemma unif_volterra_eq (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {u : ℝ} (hu0 : 0 ≤ u) {x : Y} (hx : RefreshPath.State x)
    {q : ℝ → Y} (hq : ∀ r, u ≤ r → q r = x)
    {v : ℝ} (hv : v ∈ Set.Icc u T) :
    unif α T F v x q = Real.exp (-(T - v) * aRate α) * F q +
      ∫ t in v..T, Real.exp (-(t - v) * aRate α) *
        (K_eff α (fun z => unif α T F t z q) x + (aRate α - r_eff α x) * unif α T F t x q) := by
  have hv0 : 0 ≤ v := hu0.trans hv.1
  have hvT : v ≤ T := hv.2
  have ha := aRate_pos α
  have hqu : upd q v x = q := upd_eq_self_of_const fun r hr => hq r (hv.1.trans hr)
  have hsum_exp : HasSum (fun n : ℕ => (aRate α * T) ^ n / (n.factorial : ℝ))
      (Real.exp (aRate α * T)) := by
    simpa [div_eq_mul_inv] using Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp (aRate α * T))
  have hs : Summable (fun n : ℕ => unifSlice α T F n v x q) :=
    Summable.of_norm_bounded hsum_exp.summable fun n =>
      (Real.norm_eq_abs _).le.trans (unifSlice_bound_T α hT hF n hv0 hvT hx q)
  unfold unif
  rw [hs.tsum_eq_zero_add, unifSlice_zero α T F v hx q, hqu]
  congr 1
  simp_rw [unifSlice_succ α hT hF _ hv0 hvT hx q, hqu]
  have hsw_int : (∑' n : ℕ, ∫ t in v..T, Real.exp (-(t - v) * aRate α) * aRate α *
      kernel (fun z => unifSlice α T F n t z q) x) =
      ∫ t in v..T, ∑' n : ℕ, Real.exp (-(t - v) * aRate α) * aRate α *
        kernel (fun z => unifSlice α T F n t z q) x := by
    simp_rw [intervalIntegral.integral_of_le hvT, integral_Ioc_eq_integral_Ioo]
    rw [← integral_tsum]
    · intro n
      have hker_c : ContinuousOn (fun t => kernel (fun z => unifSlice α T F n t z q) x) (Set.Ioo v T) := by
        intro t ht
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        let L : ℝ := sliceLipConst α T n + 1
        have hL : 0 < L := by linarith [sliceLipConst_nonneg α hT.le n]
        refine ⟨ε / L, div_pos hε hL, fun s hs hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have hsub := pd2Kernel_sub (by positivity) (by positivity)
          (fun z hz => unifSlice_bound_T α hT hF n (hv0.trans hs.1.le) hs.2.le hz q)
          (fun z hz => unifSlice_bound_T α hT hF n (hv0.trans ht.1.le) ht.2.le hz q) hx
          (fun i => ⟨cut_int_of_lip (by positivity)
              (fun z₁ z₂ hz₁ hz₂ => unifSlice_lip_d1 α hT hF n (hv0.trans hs.1.le) hs.2.le hz₁ hz₂ q) hx i,
            cut_int_of_lip (by positivity)
              (fun z₁ z₂ hz₁ hz₂ => unifSlice_lip_d1 α hT hF n (hv0.trans ht.1.le) ht.2.le hz₁ hz₂ q) hx i⟩)
        rw [← hsub]
        have hk := pd2Kernel_bound (mul_nonneg (sliceLipConst_nonneg α hT.le n) (abs_nonneg _))
          (fun z hz => unifSlice_time_lip α hT hF n hu0 hq (hv.1.trans_lt hs.1) hs.2 (hv.1.trans_lt ht.1) ht.2 hz) hx
        calc |kernel (fun z => unifSlice α T F n s z q - unifSlice α T F n t z q) x|
            ≤ sliceLipConst α T n * |s - t| := hk
          _ ≤ L * |s - t| := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _)
          _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
          _ = ε := mul_div_cancel₀ ε hL.ne'
      exact (((Continuous.continuousOn (by fun_prop)).mul continuousOn_const).mul hker_c).aestronglyMeasurable
        measurableSet_Ioo
    · refine ne_of_lt ?_
      have hbd (n : ℕ) :
          ∫⁻ t in Set.Ioo v T,
            ‖Real.exp (-(t - v) * aRate α) * aRate α * kernel (fun z => unifSlice α T F n t z q) x‖ₑ ≤
          ENNReal.ofReal ((T - v) * aRate α * ((aRate α * T) ^ n / (n.factorial : ℝ))) := by
        have hpt : ∀ t ∈ Set.Ioo v T,
            ‖Real.exp (-(t - v) * aRate α) * aRate α * kernel (fun z => unifSlice α T F n t z q) x‖ₑ ≤
            ENNReal.ofReal (aRate α * ((aRate α * T) ^ n / (n.factorial : ℝ))) := fun t ht => by
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos ha]
          refine ENNReal.ofReal_le_ofReal ?_
          have he1 : Real.exp (-(t - v) * aRate α) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by have : 0 ≤ t - v := sub_nonneg.mpr ht.1.le; nlinarith)
          have hker := pd2Kernel_bound (C := (aRate α * T) ^ n / (n.factorial : ℝ)) (by positivity)
            (fun z hz => unifSlice_bound_T α hT hF n (hv0.trans ht.1.le) ht.2.le hz q) hx
          calc Real.exp (-(t - v) * aRate α) * aRate α * |kernel _ x|
              ≤ 1 * aRate α * ((aRate α * T) ^ n / (n.factorial : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right he1 ha.le) hker (abs_nonneg _) (by positivity)
            _ = aRate α * ((aRate α * T) ^ n / (n.factorial : ℝ)) := by rw [one_mul]
        calc ∫⁻ t in Set.Ioo v T, _
            ≤ ∫⁻ _t in Set.Ioo v T, ENNReal.ofReal (aRate α * ((aRate α * T) ^ n / (n.factorial : ℝ))) :=
              setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hpt)
          _ = ENNReal.ofReal (aRate α * ((aRate α * T) ^ n / (n.factorial : ℝ))) * volume (Set.Ioo v T) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal ((T - v) * aRate α * ((aRate α * T) ^ n / (n.factorial : ℝ))) := by
              rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      refine lt_of_le_of_lt (tsum_le_tsum hbd) ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have : 0 ≤ T - v := sub_nonneg.mpr hvT; positivity)
        (hsum_exp.summable.mul_left ((T - v) * aRate α))]
      exact ENNReal.ofReal_lt_top
  rw [hsw_int]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hvT] at ht
  rw [tsum_mul_left]
  have hsum_L : Summable (fun n : ℕ => (3 * (n : ℝ) + 1) * ((aRate α * T) ^ n / (n.factorial : ℝ))) := by
    let fn (n : ℕ) : ℝ := (n : ℝ) * ((aRate α * T) ^ n / (n.factorial : ℝ))
    have hs1 : HasSum (fun n : ℕ => fn (n + 1)) ((aRate α * T) * Real.exp (aRate α * T)) := by
      refine (hsum_exp.mul_left (aRate α * T)).congr_fun fun n => ?_
      dsimp only [fn]
      rw [Nat.factorial_succ, pow_succ]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn]
    have hsn : Summable fn :=
      ((hasSum_nat_add_iff' (f := fn) 1).mp (by simpa [fn, Finset.sum_range_one] using hs1)).summable
    exact ((hsn.mul_left 3).add hsum_exp.summable).congr fun n => by dsimp only [fn]; ring
  have hker_tsum := pd2Kernel_tsum_swap (fun n z => unifSlice α T F n t z q)
    (b := fun n => (aRate α * T) ^ n / (n.factorial : ℝ))
    (L := fun n => (3 * (n : ℝ) + 1) * ((aRate α * T) ^ n / (n.factorial : ℝ)))
    (fun _ => by positivity) hsum_exp.summable (fun _ => by positivity) hsum_L
    (fun n z hz => unifSlice_bound_T α hT hF n (hv0.trans ht.1) ht.2 hz q)
    (fun n z w hz hw => unifSlice_lip_d1 α hT hF n (hv0.trans ht.1) ht.2 hz hw q) hx
  rw [← hker_tsum, mul_assoc]
  congr 1
  exact aRate_mul_kernel α zero_le_one (fun z hz => unif_bound α hT hF (hv0.trans ht.1) ht.2 hz q) hx

lemma unif_deunif (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) {x : Y} (hx : RefreshPath.State x)
    {q : ℝ → Y} (hq : ∀ r, u ≤ r → q r = x) :
    unif α T F u x q = holdEff α u T x * F q +
      ∫ t in u..T, holdEff α u t x * K_eff α (fun z => unif α T F t z q) x := by
  have ha := aRate_pos α
  exact volterra_deunif huT (M := max 1 (aRate α)) (by positivity)
    (unif_cont_Ioo α hT hF hu0 hq hx)
    (K_eff_unif_cont_Ioo α hT hF hu0 hq hx)
    (fun v hv => (unif_bound α hT hF (hu0.trans hv.1) hv.2 hx q).trans (le_max_left _ _))
    (fun v hv => (K_eff_bound_aRate α zero_le_one
      (fun z hz => unif_bound α hT hF (hu0.trans hv.1) hv.2 hz q) hx).trans (by
      rw [mul_one]; exact le_max_right _ _))
    (fun v hv => unif_volterra_eq α hT hF hu0 hx hq hv)

/-! ### Non-uniformized effective slices `effPiece` and exact tail bound -/

def effPiece (α T : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (v : ℝ) (x : Y) (q : ℝ → Y) : ℝ :=
  ∫ r in sector (n := n) v T, walkEff α T n r v (fun z => F (patch q v r (z.map clipState))) x

lemma effPiece_upd (α T : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (v : ℝ) (x : Y) (q : ℝ → Y) :
    effPiece α T F n v x (upd q v x) = effPiece α T F n v x q := by
  unfold effPiece; simp_rw [patch_upd_eq]

lemma effPiece_zero (α T : ℝ) (F : (ℝ → Y) → ℝ) (v : ℝ) {x : Y} (hx : RefreshPath.State x)
    (q : ℝ → Y) :
    effPiece α T F 0 v x q = holdEff α v T x * F (upd q v x) := by
  unfold effPiece
  rw [sector_integral_zero]
  simp only [walkEff, List.map_cons, List.map_nil, clipState_eq_of_state hx, patch_zero]

lemma effPiece_zero_eq_pieceEff (α : ℝ) {T : ℝ} {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {x : Y} (hx : RefreshPath.State x) :
    effPiece α T F n 0 x (fun _ => x) = pieceEff α T F n x := by
  unfold effPiece pieceEff
  refine setIntegral_congr_fun (sectorMeas 0 T) fun r _ => ?_
  refine walkEff_congr_state α T r 0 (fun z _ => ?_) hx
  exact patch_zero_F hF (fun _ => x) r (z.map clipState)

lemma walkEff_patch_cont_sector (α : ℝ) {T : ℝ} (hT : 0 < T) {n : ℕ}
    {F : (ℝ → Y) → ℝ} (hF : JL T F) (q : ℝ → Y) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v < T)
    {x : Y} (hx : RefreshPath.State x) :
    ContinuousOn (fun r : Fin n → ℝ =>
      walkEff α T n r v (fun z => F (patch q v r (z.map clipState))) x)
      (sector (n := n) v T) := by
  have ha := aRate_pos α
  let M : ℝ := aRate α ^ n + 2 * ((n : ℝ) + 1) * aRate α ^ (n + 1)
  have hM : 0 < M := by positivity
  intro r hr
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / M, div_pos hε hM, fun s hs hdist => ?_⟩
  rw [Real.dist_eq]
  have hts : ∀ i, |s i - r i| ≤ dist s r := fun i => (dist_le_pi_dist s r i).trans_eq rfl
  have h1 := walkEff_move α hv0 hvT.le hs (patch_obs hF q v s) (patch_obs hF q v r) dist_nonneg
    (fun z => patch_sector_lip hT hF q hv0 hvT hs hr dist_nonneg hts z) hx
  have h2 := walkEff_time_lip α hv0 hv0 hvT.le hvT.le hs hr dist_nonneg (by simp) hts
    (patch_obs hF q v r) hx
  have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsum : walkEff α T n s v (fun z => F (patch q v s (z.map clipState))) x -
      walkEff α T n r v (fun z => F (patch q v r (z.map clipState))) x =
      (walkEff α T n s v (fun z => F (patch q v s (z.map clipState))) x -
        walkEff α T n s v (fun z => F (patch q v r (z.map clipState))) x) +
      (walkEff α T n s v (fun z => F (patch q v r (z.map clipState))) x -
        walkEff α T n r v (fun z => F (patch q v r (z.map clipState))) x) := by ring
  rw [hsum]
  calc _ ≤ M * dist s r := by dsimp only [M]; linarith
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

lemma walkEff_patch_joint_cont (α : ℝ) {T : ℝ} (hT : 0 < T) {n : ℕ}
    {F : (ℝ → Y) → ℝ} (hF : JL T F) (q : ℝ → Y) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v < T)
    (i : ℕ) {x : Y} (hx : RefreshPath.State x) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ =>
      walkEff α T n p.1 v (fun z => F (patch q v p.1 (z.map clipState)))
        (RefreshPath.rank (RefreshPath.cut x i p.2)))
      (sector (n := n) v T ×ˢ Set.Ioc (0 : ℝ) 1) := by
  have ha := aRate_pos α
  let M1 : ℝ := aRate α ^ n + 2 * ((n : ℝ) + 1) * aRate α ^ (n + 1)
  let M2 : ℝ := L_eff α T n * (2 * x i)
  let M : ℝ := M1 + M2
  have hM : 0 < M := by
    have := L_eff_nonneg α hT.le n; have := hx.2.1 i; dsimp only [M, M1, M2]; positivity
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / M, div_pos hε hM, fun r hr hdist => ?_⟩
  rw [Real.dist_eq]
  have h1 : dist r.1 p.1 < ε / M := (le_max_left _ _).trans_lt hdist
  have h2 : dist r.2 p.2 < ε / M := (le_max_right _ _).trans_lt hdist
  have hst_r := RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ⟨hr.2.1.le, hr.2.2⟩)
    (RefreshPath.cut_sum hx.2.2 i r.2)
  have hst_p := RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ⟨hp.2.1.le, hp.2.2⟩)
    (RefreshPath.cut_sum hx.2.2 i p.2)
  have hts : ∀ k, |r.1 k - p.1 k| ≤ dist r.1 p.1 := fun k => (dist_le_pi_dist r.1 p.1 k).trans_eq rfl
  have hA : |walkEff α T n r.1 v (fun z => F (patch q v r.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
      walkEff α T n p.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2))| ≤
      M1 * dist r.1 p.1 := by
    have hm1 := walkEff_move α hv0 hvT.le hr.1 (patch_obs hF q v r.1) (patch_obs hF q v p.1) dist_nonneg
      (fun z => patch_sector_lip hT hF q hv0 hvT hr.1 hp.1 dist_nonneg hts z) hst_r
    have hm2 := walkEff_time_lip α hv0 hv0 hvT.le hvT.le hr.1 hp.1 dist_nonneg (by simp) hts
      (patch_obs hF q v p.1) hst_r
    have htri := (abs_add_le _ _).trans (add_le_add hm1 hm2)
    have hsum : walkEff α T n r.1 v (fun z => F (patch q v r.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
        walkEff α T n p.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) =
        (walkEff α T n r.1 v (fun z => F (patch q v r.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
          walkEff α T n r.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2))) +
        (walkEff α T n r.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
          walkEff α T n p.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2))) := by
      ring
    rw [hsum]; dsimp only [M1]; linarith
  have hB : |walkEff α T n p.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
      walkEff α T n p.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i p.2))| ≤
      M2 * dist r.2 p.2 := by
    have hd1 : TothMixing.d1 (RefreshPath.rank (RefreshPath.cut x i r.2))
        (RefreshPath.rank (RefreshPath.cut x i p.2)) ≤ 2 * x i * |r.2 - p.2| := by
      refine (TothMixing.rank_l1_contr (RefreshPath.cut_nn hx.2.1 i ⟨hr.2.1.le, hr.2.2⟩)
        (RefreshPath.cut_nn hx.2.1 i ⟨hp.2.1.le, hp.2.2⟩) (RefreshPath.cut_sum hx.2.2 i r.2).summable
        (RefreshPath.cut_sum hx.2.2 i p.2).summable).trans ?_
      have := TothMixing.d1_cut_diff_t hx.2.1 i r.2 p.2; linarith
    calc _ ≤ L_eff α T n * (2 * x i * |r.2 - p.2|) :=
          (walkEff_lip_d1 α hv0 hvT.le hp.1 (patch_obs hF q v p.1) hst_r hst_p).trans
            (mul_le_mul_of_nonneg_left hd1 (L_eff_nonneg α hT.le n))
      _ = M2 * dist r.2 p.2 := by dsimp only [M2]; rw [Real.dist_eq]; ring
  have hsum : walkEff α T n r.1 v (fun z => F (patch q v r.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
      walkEff α T n p.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i p.2)) =
      (walkEff α T n r.1 v (fun z => F (patch q v r.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
        walkEff α T n p.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2))) +
      (walkEff α T n p.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i r.2)) -
        walkEff α T n p.1 v (fun z => F (patch q v p.1 (z.map clipState))) (RefreshPath.rank (RefreshPath.cut x i p.2))) := by
    ring
  rw [hsum]
  have hM1 : 0 < M1 := by dsimp only [M1]; positivity
  have hM2 : 0 ≤ M2 := mul_nonneg (L_eff_nonneg α hT.le n) (by have := hx.2.1 i; positivity)
  have ha1 := mul_lt_mul_of_pos_left h1 hM1
  have ha2 := mul_le_mul_of_nonneg_left h2.le hM2
  calc _ ≤ M1 * dist r.1 p.1 + M2 * dist r.2 p.2 := (abs_add_le _ _).trans (add_le_add hA hB)
    _ < M * (ε / M) := by dsimp only [M]; linarith
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma effPiece_slice_swap (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {v t : ℝ} (hv0 : 0 ≤ v) (hvt : v < t) (htT : t < T)
    {x : Y} (hx : RefreshPath.State x) (q : ℝ → Y) :
    (∫ r' in sector (n := n) t T,
      walkEff α T (n + 1) (Fin.cons t r') v (fun z => F (patch q v (Fin.cons t r') (z.map clipState))) x) =
    holdEff α v t x * K_eff α (fun z => effPiece α T F n t z (upd q v x)) x := by
  have ha := aRate_pos α
  have ht0 : 0 ≤ t := hv0.trans hvt.le
  let μ := (volume : Measure (Fin n → ℝ)).restrict (sector (n := n) t T)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact sectorVol_lt_top t T⟩
  have hsw := K_eff_integral_swap α μ
    (fun r' z => if r' ∈ sector (n := n) t T then
      walkEff α T n r' t (fun w => F (patch (upd q v x) t r' (w.map clipState))) z else 0)
    (pow_nonneg ha.le n)
    (fun r' z hz => by
      split_ifs with hr'
      · simpa using walkEff_bound α htT.le hr' zero_le_one (fun _ => hF.1 _) hz
      · simp; positivity)
    (fun z hz => by
      have hcongr : (fun r' => if r' ∈ sector (n := n) t T then
          walkEff α T n r' t (fun w => F (patch (upd q v x) t r' (w.map clipState))) z else 0) =ᵐ[μ]
          fun r' => walkEff α T n r' t (fun w => F (patch (upd q v x) t r' (w.map clipState))) z := by
        change ∀ᵐ r' ∂volume.restrict (sector (n := n) t T), _
        rw [ae_restrict_iff' (sectorMeas t T)]; exact ae_of_all _ fun _ hr' => ite_eq_left hr'
      exact ((walkEff_patch_cont_sector α hT hF (upd q v x) ht0 htT hz).aestronglyMeasurable
        (sectorMeas t T)).congr hcongr.symm)
    (fun i {y} hy => by
      have hopen : MeasurableSet (sector (n := n) t T ×ˢ Set.Ioc (0 : ℝ) 1) :=
        (sectorMeas t T).prod measurableSet_Ioc
      dsimp only [μ]
      rw [Measure.prod_restrict]
      have hcongr : (fun p : (Fin n → ℝ) × ℝ => if p.1 ∈ sector (n := n) t T then
          walkEff α T n p.1 t (fun w => F (patch (upd q v x) t p.1 (w.map clipState)))
            (RefreshPath.rank (RefreshPath.cut y i p.2)) else 0) =ᵐ[(volume.prod volume).restrict (sector (n := n) t T ×ˢ Set.Ioc (0 : ℝ) 1)]
          fun p => walkEff α T n p.1 t (fun w => F (patch (upd q v x) t p.1 (w.map clipState)))
            (RefreshPath.rank (RefreshPath.cut y i p.2)) := by
        change ∀ᵐ p ∂(volume.prod volume).restrict (sector (n := n) t T ×ˢ Set.Ioc (0 : ℝ) 1), _
        rw [ae_restrict_iff' hopen]; exact ae_of_all _ fun _ hp => ite_eq_left hp.1
      exact ((walkEff_patch_joint_cont α hT hF (upd q v x) ht0 htT i hy).aestronglyMeasurable hopen).congr
        hcongr.symm) hx
  have hL : K_eff α (fun z => effPiece α T F n t z (upd q v x)) x =
      K_eff α (fun z => ∫ r', (if r' ∈ sector (n := n) t T then
        walkEff α T n r' t (fun w => F (patch (upd q v x) t r' (w.map clipState))) z else 0) ∂μ) x := by
    refine K_eff_congr_state α hx fun z _ => ?_
    unfold effPiece
    exact setIntegral_congr_fun (sectorMeas t T) fun _ hr' => (ite_eq_left hr').symm
  rw [hL, hsw, ← integral_const_mul]
  refine setIntegral_congr_fun (sectorMeas t T) fun r' hr' => ?_
  simp only [ite_eq_left hr']
  simp only [walkEff, Fin.cons_zero]
  congr 1
  refine K_eff_congr_state α hx fun z hz => ?_
  have hsucc : (fun i : Fin n => (Fin.cons t r' : Fin (n + 1) → ℝ) i.succ) = r' :=
    funext fun i => Fin.cons_succ (α := fun _ => ℝ) t r' i
  rw [hsucc]
  refine walkEff_congr_state α T r' t (fun w _ => ?_) hz
  simp only [preF, List.map_cons, clipState_eq_of_state hx]
  rw [patch_cons q hvt.le (fun i => (hr'.2 i).1)]

lemma effPiece_succ (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v ≤ T) {x : Y} (hx : RefreshPath.State x) (q : ℝ → Y) :
    effPiece α T F (n + 1) v x q =
      ∫ t in v..T, holdEff α v t x * K_eff α (fun z => effPiece α T F n t z (upd q v x)) x := by
  by_cases hveq : v = T
  · subst hveq
    unfold effPiece
    have hemp : sector (n := n + 1) v v = ∅ := by
      ext t; simp only [sector, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; linarith [(h.2 0).1, (h.2 0).2]
    rw [hemp, setIntegral_empty, intervalIntegral.integral_same]
  have hvlt : v < T := lt_of_le_of_ne hvT hveq
  have ha := aRate_pos α
  have hint_top : IntegrableOn
      (fun r : Fin (n + 1) → ℝ =>
        walkEff α T (n + 1) r v (fun z => F (patch q v r (z.map clipState))) x)
      (sector (n := n + 1) v T) := by
    refine IntegrableOn.of_bound (sectorVol_lt_top v T)
      ((walkEff_patch_cont_sector α hT hF q hv0 hvlt hx).aestronglyMeasurable (sectorMeas v T))
      (aRate α ^ (n + 1)) ?_
    rw [ae_restrict_iff' (sectorMeas v T)]
    exact ae_of_all _ fun r hr => (Real.norm_eq_abs _).le.trans
      (by simpa using walkEff_bound α hvT hr zero_le_one (fun _ => hF.1 _) hx)
  unfold effPiece
  rw [sector_integral_succ hvT _ hint_top,
    intervalIntegral.integral_of_le hvT, intervalIntegral.integral_of_le hvT,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht =>
    effPiece_slice_swap α hT hF n hv0 ht.1 ht.2 hx q

lemma effPiece_bound (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v ≤ T) {x : Y} (hx : RefreshPath.State x) (q : ℝ → Y) :
    |effPiece α T F n v x q| ≤ (aRate α * (T - v)) ^ n / (n.factorial : ℝ) := by
  unfold effPiece
  have ha := aRate_pos α
  by_cases hveq : v = T
  · subst hveq
    cases n with
    | zero =>
      rw [sector_integral_zero]
      simp only [walkEff, holdEff, sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      exact hF.1 _
    | succ m =>
      have hemp : sector (n := m + 1) v v = ∅ := by
        ext t; simp only [sector, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; linarith [(h.2 0).1, (h.2 0).2]
      rw [hemp, setIntegral_empty]; simp
  have hvlt : v < T := lt_of_le_of_ne hvT hveq
  have hint : IntegrableOn (fun r : Fin n → ℝ =>
      walkEff α T n r v (fun z => F (patch q v r (z.map clipState))) x) (sector (n := n) v T) := by
    refine IntegrableOn.of_bound (sectorVol_lt_top v T)
      ((walkEff_patch_cont_sector α hT hF q hv0 hvlt hx).aestronglyMeasurable (sectorMeas v T))
      (aRate α ^ n) ?_
    rw [ae_restrict_iff' (sectorMeas v T)]
    exact ae_of_all _ fun r hr => (Real.norm_eq_abs _).le.trans
      (by simpa using walkEff_bound α hvT hr zero_le_one (fun _ => hF.1 _) hx)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle := setIntegral_mono_on hint.norm
    (integrableOn_const (C := aRate α ^ n) (hs := (sectorVol_lt_top v T).ne))
    (sectorMeas v T) (fun r hr => (Real.norm_eq_abs _).le.trans
      (by simpa using walkEff_bound α hvT hr zero_le_one (fun _ => hF.1 _) hx))
  rw [setIntegral_const, smul_eq_mul, Measure.real, sector_vol_sub n hvlt] at hle
  calc _ ≤ (T - v) ^ n / (n.factorial : ℝ) * aRate α ^ n := hle
    _ = (aRate α * (T - v)) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring

lemma effPiece_lip_d1 (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v ≤ T) {x y : Y} (hx : RefreshPath.State x)
    (hy : RefreshPath.State y) (q : ℝ → Y) :
    |effPiece α T F n v x q - effPiece α T F n v y q| ≤
      (T ^ n / (n.factorial : ℝ) * L_eff α T n) * TothMixing.d1 x y := by
  unfold effPiece
  by_cases hveq : v = T
  · subst hveq
    cases n with
    | zero =>
      rw [sector_integral_zero, sector_integral_zero]
      have hlip := walkEff_lip_d1 α hv0 le_rfl (t := (Fin.elim0 : Fin 0 → ℝ))
        (by simp [sector, StrictMono]) (patch_obs hF q v Fin.elim0) hx hy
      simpa using hlip
    | succ m =>
      have hemp : sector (n := m + 1) v v = ∅ := by
        ext t; simp only [sector, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; linarith [(h.2 0).1, (h.2 0).2]
      rw [hemp, setIntegral_empty, setIntegral_empty, sub_self, abs_zero]
      have := L_eff_nonneg α hT.le (m + 1); have := d1_nonneg x y; positivity
  have hvlt : v < T := lt_of_le_of_ne hvT hveq
  have hint_z : ∀ z, RefreshPath.State z →
      IntegrableOn (fun r : Fin n → ℝ =>
        walkEff α T n r v (fun w => F (patch q v r (w.map clipState))) z)
        (sector (n := n) v T) := fun z hz => by
    refine IntegrableOn.of_bound (sectorVol_lt_top v T)
      ((walkEff_patch_cont_sector α hT hF q hv0 hvlt hz).aestronglyMeasurable (sectorMeas v T))
      (aRate α ^ n) ?_
    rw [ae_restrict_iff' (sectorMeas v T)]
    exact ae_of_all _ fun r hr => (Real.norm_eq_abs _).le.trans
      (by simpa using walkEff_bound α hvT hr zero_le_one (fun _ => hF.1 _) hz)
  rw [← integral_sub (hint_z x hx) (hint_z y hy), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle := setIntegral_mono_on ((hint_z x hx).sub (hint_z y hy)).norm
    (integrableOn_const (C := L_eff α T n * TothMixing.d1 x y) (hs := (sectorVol_lt_top v T).ne))
    (sectorMeas v T)
    (fun r hr => by
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      exact walkEff_lip_d1 α hv0 hvT hr (patch_obs hF q v r) hx hy)
  rw [setIntegral_const, smul_eq_mul, Measure.real, sector_vol_sub n hvlt] at hle
  simp only [Pi.sub_apply] at hle
  have htv : (T - v) ^ n ≤ T ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hvT) (by linarith) n
  have hLnn := L_eff_nonneg α hT.le n
  have hd := d1_nonneg x y
  calc _ ≤ (T - v) ^ n / (n.factorial : ℝ) * (L_eff α T n * TothMixing.d1 x y) := hle
    _ ≤ T ^ n / (n.factorial : ℝ) * (L_eff α T n * TothMixing.d1 x y) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htv (by positivity)) (by positivity)
    _ = (T ^ n / (n.factorial : ℝ) * L_eff α T n) * TothMixing.d1 x y := by ring

lemma integral_pow_sub (u T : ℝ) (N : ℕ) :
    (∫ t in u..T, (T - t) ^ N) = (T - u) ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
  have hderiv : ∀ t ∈ Set.uIcc u T,
      HasDerivAt (fun s => -((T - s) ^ (N + 1) / ((N + 1 : ℕ) : ℝ))) ((T - t) ^ N) t := fun t _ => by
    have h1 : HasDerivAt (fun s => T - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub T
    have h3 := ((h1.pow (N + 1)).div_const ((N + 1 : ℕ) : ℝ)).neg
    convert h3 using 1
    have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]; field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) u T)]
  simp

lemma unif_sub_trunc_effPiece_le (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (N : ℕ) : ∀ {u : ℝ}, 0 ≤ u → u ≤ T → ∀ {x : Y}, RefreshPath.State x →
    ∀ {q : ℝ → Y}, (∀ r, u ≤ r → q r = x) →
    |unif α T F u x q - ∑ n ∈ Finset.range N, effPiece α T F n u x q| ≤
      (aRate α * (T - u)) ^ N / (N.factorial : ℝ) := by
  have ha := aRate_pos α
  induction N with
  | zero =>
    intro u hu0 huT x hx q _
    simpa using unif_bound α hT hF hu0 huT hx q
  | succ N ih =>
    intro u hu0 huT x hx q hq
    have hqu : upd q u x = q := upd_eq_self_of_const hq
    have hsum_split : (∑ n ∈ Finset.range (N + 1), effPiece α T F n u x q) =
        effPiece α T F 0 u x q + ∑ n ∈ Finset.range N, effPiece α T F (n + 1) u x q := by
      rw [Finset.sum_range_succ', add_comm]
    rw [hsum_split, unif_deunif α hT hF hu0 huT hx hq, effPiece_zero α T F u hx q, hqu]
    have hcancel : (holdEff α u T x * F q + ∫ t in u..T, holdEff α u t x * K_eff α (fun z => unif α T F t z q) x) -
        (holdEff α u T x * F q + ∑ n ∈ Finset.range N, effPiece α T F (n + 1) u x q) =
        (∫ t in u..T, holdEff α u t x * K_eff α (fun z => unif α T F t z q) x) -
          ∑ n ∈ Finset.range N, ∫ t in u..T, holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x := by
      simp_rw [effPiece_succ α hT hF _ hu0 huT hx q, hqu]; ring
    rw [hcancel]
    have hint_unif : IntervalIntegrable (fun t => holdEff α u t x * K_eff α (fun z => unif α T F t z q) x) volume u T := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huT]
      refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        (((Continuous.continuousOn (by unfold holdEff; fun_prop)).mul
          (K_eff_unif_cont_Ioo α hT hF hu0 hq hx)).aestronglyMeasurable
          measurableSet_Ioo) (aRate α) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact ae_of_all _ fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (holdEff_pos α u t x)]
        have hK := K_eff_bound_aRate α zero_le_one
          (fun z hz => unif_bound α hT hF (hu0.trans ht.1.le) ht.2.le hz q) hx
        calc holdEff α u t x * |K_eff α _ x|
            ≤ 1 * (aRate α * 1) := mul_le_mul (holdEff_le_one α ht.1.le hx) hK (abs_nonneg _) zero_le_one
          _ = aRate α := by ring
    have hint_eff (n : ℕ) : IntervalIntegrable
        (fun t => holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x) volume u T := by
      by_cases hveq : u = T
      · subst hveq; exact IntervalIntegrable.refl
      have hult : u < T := lt_of_le_of_ne huT hveq
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huT]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hint_top : IntegrableOn
          (fun r : Fin (n + 1) → ℝ =>
            walkEff α T (n + 1) r u (fun z => F (patch q u r (z.map clipState))) x)
          (sector (n := n + 1) u T) := by
        refine IntegrableOn.of_bound (sectorVol_lt_top u T)
          ((walkEff_patch_cont_sector α hT hF q hu0 hult hx).aestronglyMeasurable (sectorMeas u T))
          (aRate α ^ (n + 1)) ?_
        rw [ae_restrict_iff' (sectorMeas u T)]
        exact ae_of_all _ fun r hr => (Real.norm_eq_abs _).le.trans
          (by simpa using walkEff_bound α huT hr zero_le_one (fun _ => hF.1 _) hx)
      have hint_left := (hmp.symm.integrable_comp_of_integrable
        ((integrable_indicator_iff (sectorMeas u T)).mpr hint_top)).integral_prod_left
      refine hint_left.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioo
      have hsymm (r' : Fin n → ℝ) : e.symm (t, r') = Fin.cons t r' := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
      have hmem (r' : Fin n → ℝ) :
          Fin.cons t r' ∈ sector (n := n + 1) u T ↔ r' ∈ sector (n := n) t T := by
        simp only [sector, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hsm, hb⟩
          exact ⟨fun i j hij => hsm (Fin.succ_lt_succ_iff.mpr hij),
            fun i => ⟨hsm (Fin.succ_pos i), (hb i.succ).2⟩⟩
        · rintro ⟨hsm, hb⟩
          refine ⟨fun i j hij => ?_, fun i => ?_⟩
          · cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact absurd hij (lt_irrefl _)
              | succ j' => simpa using (hb j').1
            | succ i' =>
              cases j using Fin.cases with
              | zero => exact absurd hij (Fin.not_lt_zero _)
              | succ j' => simpa using hsm (Fin.succ_lt_succ_iff.mp hij)
          · refine Fin.cases ht (fun j => ⟨ht.1.trans (hb j).1, (hb j).2⟩) i
      have hslice_eq : (∫ r' : Fin n → ℝ,
          (sector (n := n + 1) u T).indicator
            (fun r => walkEff α T (n + 1) r u (fun z => F (patch q u r (z.map clipState))) x)
            (e.symm (t, r'))) =
          ∫ r' in sector (n := n) t T,
            walkEff α T (n + 1) (Fin.cons t r') u (fun z => F (patch q u (Fin.cons t r') (z.map clipState))) x := by
        rw [← integral_indicator (sectorMeas t T)]
        refine integral_congr_ae (ae_of_all _ fun r' => ?_)
        dsimp only
        rw [hsymm r']
        by_cases hr' : r' ∈ sector (n := n) t T
        · rw [Set.indicator_of_mem hr', Set.indicator_of_mem ((hmem r').mpr hr')]
        · rw [Set.indicator_of_notMem hr', Set.indicator_of_notMem (mt (hmem r').mp hr')]
      change (∫ r' : Fin n → ℝ,
          (sector (n := n + 1) u T).indicator
            (fun r => walkEff α T (n + 1) r u (fun z => F (patch q u r (z.map clipState))) x)
            (e.symm (t, r'))) = _
      rw [hslice_eq, effPiece_slice_swap α hT hF n hu0 ht.1 ht.2 hx q, hqu]
    have hint_eff_sum : IntervalIntegrable
        (fun t => ∑ n ∈ Finset.range N, holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x) volume u T := by
      have hfn : (fun t => ∑ n ∈ Finset.range N, holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x) =
          ∑ n ∈ Finset.range N, fun t => holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x := by
        funext t; simp [Finset.sum_apply]
      rw [hfn]
      exact IntervalIntegrable.sum (Finset.range N) fun n _ => hint_eff n
    have hsum_int : ∀ s : Finset ℕ,
        (∫ t in u..T, ∑ n ∈ s, holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x) =
          ∑ n ∈ s, ∫ t in u..T, holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hfn : (fun t => ∑ n ∈ s, holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x) =
            ∑ n ∈ s, fun t => holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x := by
          funext t; simp [Finset.sum_apply]
        have his : IntervalIntegrable
            (fun t => ∑ n ∈ s, holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x) volume u T := by
          rw [hfn]; exact IntervalIntegrable.sum s fun n _ => hint_eff n
        simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add (hint_eff a) his, ih]
    rw [← hsum_int (Finset.range N), ← intervalIntegral.integral_sub hint_unif hint_eff_sum]
    have hpt : ∀ t ∈ Set.Icc u T,
        |holdEff α u t x * K_eff α (fun z => unif α T F t z q) x -
          ∑ n ∈ Finset.range N, holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x| ≤
        aRate α * ((aRate α * (T - t)) ^ N / (N.factorial : ℝ)) := by
      intro t ht
      rw [← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_pos (holdEff_pos α u t x)]
      have hint_ep (k i : ℕ) : IntervalIntegrable
          (fun s => effPiece α T F k t (RefreshPath.rank (RefreshPath.cut x i s)) q) volume 0 1 :=
        cut_int_of_lip (mul_nonneg (by positivity) (L_eff_nonneg α hT.le k))
          (fun z w hz hw => effPiece_lip_d1 α hT hF k (hu0.trans ht.1) ht.2 hz hw q) hx i
      have hsum_K_all : ∀ m : ℕ, (∑ n ∈ Finset.range m, K_eff α (fun z => effPiece α T F n t z q) x) =
          K_eff α (fun z => ∑ n ∈ Finset.range m, effPiece α T F n t z q) x := by
        intro m
        induction m with
        | zero =>
          have h0 := (K_eff_const_mul α (h := fun _ => (1 : ℝ)) 0 zero_le_one (fun _ _ => by simp) hx).symm
          simpa only [Finset.sum_range_zero, zero_mul] using h0
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          have h1 : ∀ z, RefreshPath.State z →
              |∑ k ∈ Finset.range m, effPiece α T F k t z q| ≤
              ∑ k ∈ Finset.range m, (aRate α * (T - t)) ^ k / (k.factorial : ℝ) := fun z hz =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
              effPiece_bound α hT hF k (hu0.trans ht.1) ht.2 hz q)
          have hbm : 0 ≤ ∑ k ∈ Finset.range m, (aRate α * (T - t)) ^ k / (k.factorial : ℝ) :=
            Finset.sum_nonneg fun k _ => by have : 0 ≤ T - t := sub_nonneg.mpr ht.2; positivity
          have hKadd := K_eff_add α hbm (by have : 0 ≤ T - t := sub_nonneg.mpr ht.2; positivity)
            h1 (fun z hz => effPiece_bound α hT hF m (hu0.trans ht.1) ht.2 hz q) hx
            (fun i => ⟨by
              have hfn : (fun s => ∑ k ∈ Finset.range m, effPiece α T F k t (RefreshPath.rank (RefreshPath.cut x i s)) q) =
                  ∑ k ∈ Finset.range m, fun s => effPiece α T F k t (RefreshPath.rank (RefreshPath.cut x i s)) q := by
                funext s; simp [Finset.sum_apply]
              rw [hfn]
              exact IntervalIntegrable.sum (Finset.range m) fun k _ => hint_ep k i, hint_ep m i⟩)
          simpa only [Finset.sum_range_succ] using hKadd.symm
      rw [hsum_K_all N]
      have hbd_sum : ∀ z, RefreshPath.State z →
          |∑ n ∈ Finset.range N, effPiece α T F n t z q| ≤
          ∑ n ∈ Finset.range N, (aRate α * (T - t)) ^ n / (n.factorial : ℝ) := fun z hz =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ =>
          effPiece_bound α hT hF n (hu0.trans ht.1) ht.2 hz q)
      have hbN : 0 ≤ ∑ n ∈ Finset.range N, (aRate α * (T - t)) ^ n / (n.factorial : ℝ) :=
        Finset.sum_nonneg fun n _ => by have : 0 ≤ T - t := sub_nonneg.mpr ht.2; positivity
      have hsub := K_eff_sub α zero_le_one hbN
        (fun z hz => unif_bound α hT hF (hu0.trans ht.1) ht.2 hz q) hbd_sum hx
        (fun i => ⟨cut_int_of_lip (by positivity)
            (fun z w hz hw => unif_lip_d1 α hT hF (hu0.trans ht.1) ht.2 hz hw q) hx i,
          by
            have hfn : (fun s => ∑ k ∈ Finset.range N, effPiece α T F k t (RefreshPath.rank (RefreshPath.cut x i s)) q) =
                ∑ k ∈ Finset.range N, fun s => effPiece α T F k t (RefreshPath.rank (RefreshPath.cut x i s)) q := by
              funext s; simp [Finset.sum_apply]
            rw [hfn]
            exact IntervalIntegrable.sum (Finset.range N) fun k _ => hint_ep k i⟩)
      rw [← hsub]
      have hdiff_z : ∀ z, RefreshPath.State z →
          |unif α T F t z q - ∑ n ∈ Finset.range N, effPiece α T F n t z q| ≤
          (aRate α * (T - t)) ^ N / (N.factorial : ℝ) := fun z hz => by
        rw [← unif_upd α T F t z q]
        simp_rw [← effPiece_upd α T F _ t z q]
        exact ih (hu0.trans ht.1) ht.2 hz (fun r hr => upd_eq_of_ge q hr z)
      have hK := K_eff_bound_aRate α (by have : 0 ≤ T - t := sub_nonneg.mpr ht.2; positivity) hdiff_z hx
      calc holdEff α u t x * |K_eff α _ x|
          ≤ 1 * (aRate α * ((aRate α * (T - t)) ^ N / (N.factorial : ℝ))) :=
            mul_le_mul (holdEff_le_one α ht.1 hx) hK (abs_nonneg _) zero_le_one
        _ = aRate α * ((aRate α * (T - t)) ^ N / (N.factorial : ℝ)) := one_mul _
    calc |∫ t in u..T, _|
        ≤ ∫ t in u..T, |holdEff α u t x * K_eff α (fun z => unif α T F t z q) x -
            ∑ n ∈ Finset.range N, holdEff α u t x * K_eff α (fun z => effPiece α T F n t z q) x| :=
          intervalIntegral.abs_integral_le_integral_abs huT
      _ ≤ ∫ t in u..T, aRate α * ((aRate α * (T - t)) ^ N / (N.factorial : ℝ)) :=
          intervalIntegral.integral_mono_on huT
            ((hint_unif.sub hint_eff_sum).abs)
            (Continuous.intervalIntegrable (by fun_prop) u T) hpt
      _ = (aRate α * (T - u)) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
          have hfn : (fun t => aRate α * ((aRate α * (T - t)) ^ N / (N.factorial : ℝ))) =
              fun t => (aRate α ^ (N + 1) / (N.factorial : ℝ)) * (T - t) ^ N := by
            funext t; rw [mul_pow, pow_succ']; ring
          rw [hfn, intervalIntegral.integral_const_mul, integral_pow_sub u T N,
            Nat.factorial_succ, mul_pow]
          push_cast; field_simp

lemma ideal_sub_trunc_pieceEff_le (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (N : ℕ) {x : Y} (hx : RefreshPath.State x) :
    |ideal α T F x - ∑ n ∈ Finset.range N, pieceEff α T F n x| ≤
      (aRate α * T) ^ N / (N.factorial : ℝ) := by
  rw [← unif_eq_ideal α hT hF hx]
  have heq : (∑ n ∈ Finset.range N, pieceEff α T F n x) =
      ∑ n ∈ Finset.range N, effPiece α T F n 0 x (fun _ => x) :=
    Finset.sum_congr rfl fun n _ => (effPiece_zero_eq_pieceEff α hF n hx).symm
  rw [heq]
  simpa using unif_sub_trunc_effPiece_le α hT hF N le_rfl hT.le hx (fun _ _ => rfl)

end FerroBridge
