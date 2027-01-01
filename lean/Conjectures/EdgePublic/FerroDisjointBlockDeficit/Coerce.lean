import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Compare

noncomputable section
namespace FTOD.EndWindow
open Finset Filter Axis
open scoped Classical Topology

variable {r l q k : ℕ} {β m ε t s u a δ : ℝ}

private theorem ladder {R M Y Z b X A D T F L G N : ℝ}
    (hg : 1 ≤ s*G) (hs : 0 < s) (_he : 0 < ε) (hv : G*N = L)
    (hr : Z - a*L - s*G*(R+(D+T)) - 2*(s*F)^2*G ≤ Y)
    (hu : Y ≤ Z + 4*b*(1+s*G) + s*G*(-M+X))
    (hb : 0 ≤ b) (ht : 8*b ≤ ε) (ha : a*N ≤ s*ε) (hd : D ≤ ε) (hx : X ≤ ε)
    (hn : T ≤ ε) (hf : 2*s*F^2 ≤ ε)
    (hall : A = M - R) : A ≤ 6*ε := by
  have hp : 0 < s*G := zero_lt_one.trans_le hg
  have hgp := pos_of_mul_pos_right hp hs.le
  have hb' : 4*b*(1+s*G) ≤ ε*(s*G) := by
    linarith only [mul_le_mul_of_nonneg_left hg hb,mul_le_mul_of_nonneg_right ht hp.le]
  have ha' : a*L ≤ s*ε*G := by rw [← hv,mul_comm G,← mul_assoc]; gcongr
  apply le_of_mul_le_mul_left _ hp
  rw [hall]
  linarith only [hr,hu,hb',ha',mul_le_mul_of_nonneg_left hd hp.le,
    mul_le_mul_of_nonneg_left hx hp.le,mul_le_mul_of_nonneg_left hn hp.le,
    mul_le_mul_of_nonneg_left hf hp.le]

theorem window_floor (hr : r+3 ∣ l+3) (hb : 0 < β) (he : 0 < ε)
    (hq : 1 ≤ q) (ht : 0 < t) (ht' : t ≤ β/2)
    (hc : cost (V r)*t ≤ 1/2) (hc' : 8*(cost (V r)*t) ≤ ε)
    (hT : t * tax r q k ≤ ε)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (hu : 0 < u)
    (hu' : 2*s*slopeK q m = u * V r)
    (hf : s * envelope t 1 (q*reach r) ≤ 1/2)
    (hf' : 2*s*(envelope t 1 (q*reach r))^2 ≤ ε)
    (ha : 0 < a) (ha' : a ≤ 1) (haN : a * V r ≤ s*ε)
    (hd : drift (q*reach r) k a ≤ ε)
    (hx : slopeK q m * δ ≤ ε)
    (hrate : rate β u r l ≤ -(m^2)+δ)
    (hg : 1 ≤ s*(grid r l).card) :
    m^(2*q) - radius (boxSites r l) β a k q ≤ 6*ε := by
  obtain ⟨hw,hl⟩ := log_lower hr hb ht ht' hs ha ha' q k hf
  have hh := log_upper hr hb ht.le hc hs hs' hq hu hu' hrate hw
  rw [mul_assoc 4] at hh
  exact ladder hg hs he (grid_volume hr) hl hh (by unfold cost; positivity) hc' haN hd hx hT hf' rfl

private theorem small_left {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t*x ≤ d := by
  have h : Tendsto (fun t => t*x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun y => y) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using h0.mul_const x
  exact (h.eventually (gt_mem_nhds hd)).mono fun _ hl => hl.le

private lemma first_time (hb : 0 < β) (he : 0 < ε) (r q k : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ β/2 ∧ cost (V r)*t ≤ 1/2 ∧ 8*(cost (V r)*t) ≤ ε ∧
      t * tax r q k ≤ ε := by
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  filter_upwards [self_mem_nhdsWithin,small_left (half_pos hb) 1,
    small_left (half_pos one_pos) (cost (V r)),small_left he (8*cost (V r)),
    small_left he (tax r q k)] with t ht hu hv hw hy
  exact ⟨ht,by rwa [mul_one] at hu,by rwa [mul_comm],by linarith only [hw],hy⟩

private lemma second_time (he : 0 < ε) {b : ℝ} (hb : 0 < b) (r : ℕ) (F : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ u : ℝ, 0 < u → u ≤ d →
      ∃ s : ℝ, 0 < s ∧ 2*s ≤ 1 ∧ 2*s*b = u*V r ∧ s*F ≤ 1/2 ∧ 2*s*F^2 ≤ ε := by
  let c := (V r:ℝ)/(2*b)
  have hc : 0 < c := div_pos (volume_pos r) (by positivity)
  obtain ⟨d,hd,h1,h2,h3⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).and
     ((small_left one_pos (2*c)).and
       ((small_left (half_pos one_pos) (c*F)).and (small_left he (2*c*F^2))))).exists
  refine ⟨d,hd,fun u hu hle => ⟨u*c,by positivity,?_,?_,?_,?_⟩⟩
  · linarith only [h1,mul_le_mul_of_nonneg_right hle hc.le]
  · unfold c;field_simp
  · rcases le_total 0 F with h|h
    · linarith only [h2,mul_le_mul_of_nonneg_right hle (mul_nonneg hc.le h)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (by norm_num)
  · linarith only [h3,mul_le_mul_of_nonneg_right hle (mul_nonneg hc.le (sq_nonneg F))]

private theorem tilt_choice (he : 0 < ε) (hs : 0 < s)
    (r q k : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ a < d ∧ a ≤ 1 ∧ a*V r ≤ s*ε ∧ drift (q*reach r) k a ≤ ε := by
  have hcont : Continuous (drift (q*reach r) k) := by unfold drift; fun_prop
  have hl : Tendsto (drift (q*reach r) k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [show drift (q*reach r) k 0 = 0 by simp [drift]] using
      hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := 0) (s := Set.Ioi 0))
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hd),
    nhdsWithin_le_nhds (gt_mem_nhds one_pos),small_left (mul_pos hs he) (V r),
    hl.eventually (gt_mem_nhds he)] with a ha ha' ha1 hv hw
  exact ⟨ha,ha',le_of_lt ha1,hv,le_of_lt hw⟩

theorem near_floor (hb : 0 < β) (hm : 0 < m) (hm' : Mag β m)
    {p : ℝ} (hp : Concentrates β k p) (hq : 1 ≤ q) (he : 0 < ε)
    (R : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ r ≥ R, ∃ l ≥ r, ∃ a : ℝ,
      (∑ σ, law l β a k σ * (weight 0 σ * |cnt (boxSites r l) k σ / (V r : ℝ) - p|)) ≤ d ∧
      m^(2*q) - radius (boxSites r l) β a k q ≤ 6*ε := by
  obtain ⟨R',d',hd',hc⟩ := hp _ hd
  have hslope : 0 < slopeK q m := by
    have : 0 < q := hq
    unfold slopeK
    positivity
  obtain ⟨r,hr,hr',h⟩ := ((eventually_ge_atTop R).and
    ((eventually_ge_atTop R').and (rate_upper hb hm' (div_pos he hslope)))).exists
  obtain ⟨t,ht,ht',htc,htc',htx⟩ := first_time hb he r q k
  obtain ⟨b,hb',hs⟩ := second_time he hslope r (envelope t 1 (q*reach r))
  obtain ⟨u,hu,hub,hu'⟩ := h b hb'
  obtain ⟨s,hs0,hs1,hsc,hse,hse'⟩ := hs u hu hub
  obtain ⟨a,ha,had,ha1,hav,hdr⟩ := tilt_choice he hs0 r q k d' hd'
  have hvol : Tendsto (fun l => (V l:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.cast_le.mpr (le_trans (Nat.le_add_right l 3)
      (Nat.le_self_pow (by decide) _))) tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop r).and
    (hu'.and ((hvol.const_mul_atTop hs0).eventually (eventually_ge_atTop (V r:ℝ)))))
  obtain ⟨l,hl,hdiv,hmean⟩ := hc r hr' a ha had N
  obtain ⟨hlr,hraw,hL⟩ := hN l hl
  refine ⟨r,hr,l,hlr,a,hmean,window_floor hdiv hb he hq ht ht' htc htc' htx hs0 hs1 hu
    hsc hse hse' ha ha1 hav hdr ?_ (hraw hdiv) ?_⟩
  · exact (mul_div_cancel₀ ε hslope.ne').le
  · apply le_of_mul_le_mul_right _ (volume_pos r)
    rw [one_mul,mul_assoc,grid_volume hdiv]
    exact hL

end FTOD.EndWindow
