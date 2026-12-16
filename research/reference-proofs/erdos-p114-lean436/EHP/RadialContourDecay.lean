module

public import EHP.RadialProductRatio
public import EHP.ExteriorModeDecay

@[expose] public section
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate

namespace EHP

def radialContourRate (m k : ℕ) (c T A W : ℝ) : ℝ :=
  (2*A)^k*W^m/(c*T)^(2*(m+k))

private theorem paired_kernel_bound {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖≤1) (hcent : ∑ j,ξ j=0) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0<k) (hq : 0<q) (c T r a A W : ℝ)
    (hc : 0<c) (hc₁ : c<1) (hT : 0<T) (hcr : 1<c*T) (hr : T≤r)
    (ha : 0≤a) (ha₁ : a<1) (hcut : 1/(c*T^2)≤a)
    (hA : 1/(1-a^2)≤A) (hA₂ : A≤2) (hW : 0≤W) (hW₂ : 2≤W^2)
    (w : ℂ) (hw : ‖w‖=c*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤
      (radialContourRate m k c T A W*(T/r)^(2*(m+k)))^q := by
  have hr₀ := hT.trans_le hr
  have hD : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0<1+a)]
  have hA₀ : 0<A := (one_div_pos.mpr hD).trans_le hA
  let t : ℂ := ((r:ℂ)*w)⁻¹
  let u : ℂ := conj (w/(r:ℂ))
  have ht : ‖t‖≤a := by
    calc
      _ = 1/(c*r^2) := by
        simp only [t,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
        ring
      _ ≤ 1/(c*T^2) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hr _) hc.le)
      _ ≤ a := hcut
  have hu : ‖u‖=c := by
    simp only [u,norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
    field_simp
  have hw₁ : 1<‖w‖ := hw ▸ hcr.trans_le (mul_le_mul_of_nonneg_left hr hc.le)
  have hw₀ := norm_pos_iff.mp (zero_lt_one.trans hw₁)
  have hcw : conj w ≠ 0 := by simpa using hw₀
  have hphase : t=(((‖w‖^2)⁻¹:ℝ):ℂ)*u := by
    dsimp only [t,u]
    rw [Complex.ofReal_inv,Complex.ofReal_pow,←Complex.mul_conj',map_div₀,Complex.conj_ofReal]
    field_simp [hw₀,hcw,Complex.ofReal_ne_zero.mpr hr₀.ne']
  have hscale_lt : (‖w‖^2)⁻¹<1 := by
    rw [inv_lt_one₀ (by positivity : 0<‖w‖^2)]
    exact one_lt_pow₀ hw₁ (by decide)
  have hratio := centered_radial_product_ratio hm ξ hcent hξ u (hu.le.trans hc₁.le)
    _ W (by positivity) hscale_lt hW hW₂
  rw [←hphase] at hratio
  have hξt (j : Fin m) : ‖ξ j*t‖≤a := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hξ j) ht (norm_nonneg _) zero_le_one
  have hres := (centered_disk_resolvent hm ξ hcent t a ha ha₁ hξt).trans hA
  have hminus := outer_mode_bound_of_resolvent hm ξ hξ H hH k q hk hq t u
    (by rw [hH t (mem_ball_zero_iff.mpr (ht.trans_lt ha₁))]; exact hres.trans hA₂)
    (hu.trans_lt hc₁) _ le_rfl
  have hboth : ‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖ ≤
      ((2*A)^k*W^m)^q := by
    calc
      _ = ‖rootResolvent ξ t^k/rootProduct ξ t‖^q*(‖H t‖*‖exteriorModeMinus ξ H k q u‖) := by
        simp only [exteriorModePlus,norm_mul,norm_pow]; ring
      _ ≤ ‖rootResolvent ξ t^k/rootProduct ξ t‖^q*((2:ℝ)^k*‖rootProduct ξ u‖)^q :=
        mul_le_mul_of_nonneg_left hminus (by positivity)
      _ = ((2*‖rootResolvent ξ t‖)^k*(‖rootProduct ξ u‖/‖rootProduct ξ t‖))^q := by
        rw [←mul_pow,norm_div,norm_pow,mul_pow (2:ℝ)]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul
        (pow_le_pow_left₀ (by positivity) (by linarith only [hres] : 2*‖rootResolvent ξ t‖≤2*A) _)
        hratio (by positivity) (by positivity)) q
  calc
    _ = ((c*r)^(2*(m+k)*q))⁻¹*(‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖) := by
      simp only [exteriorModeKernel,norm_mul,norm_inv,norm_pow,norm_conj,hw,t,u,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hboth (by positivity)
    _ = _ := by
      have hscale : ((c*r)^(2*(m+k)))⁻¹ = ((c*T)^(2*(m+k)))⁻¹*(T/r)^(2*(m+k)) := by
        simp only [←inv_pow,←mul_pow]
        congr 1
        field_simp
      rw [pow_mul,←inv_pow,hscale]
      simp only [radialContourRate,div_eq_mul_inv,mul_pow,inv_pow]
      ring

/-- Fourier-mode decay from the ratio of the root products at the two
points on a common radius in the integral kernel. -/
theorem radial_polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (hcent : ∑ i,ξ i=0) (k q : ℕ) (hk : 0<k) (hq : 0<q)
    (c T r a A W : ℝ) (hc : 0<c) (hc₁ : c<1) (hT : 1<T) (hcr : 1<c*T) (hr : T≤r)
    (ha : 0≤a) (ha₁ : a<1) (hcut : 1/(c*T^2)≤a)
    (hA : 1/(1-a^2)≤A) (hA₂ : A≤2) (hW : 0≤W) (hW₂ : 2≤W^2)
    (hrate : radialContourRate p.natDegree k c T A W≤1) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤
      (p.natDegree:ℝ)/r*(radialContourRate p.natDegree k c T A W*(T/r)^(2*(p.natDegree+k))) := by
  have hT₀ : 0<T := zero_lt_one.trans hT
  have hr₀ := hT₀.trans_le hr
  have hr₁ := hT.trans_le hr
  have hcr' := hcr.le.trans (mul_le_mul_of_nonneg_left hr hc.le)
  obtain ⟨H,_,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hs := fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hs k q r hr₁,
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hr₀.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let ρ := radialContourRate p.natDegree k c T A W*(T/r)^(2*(p.natDegree+k))
  apply le_trans (b:=ρ^q)
  · apply circleAverage_annulus_bound _ (c*r) _ hcr'
    · intro w hw
      have hlo : 1≤‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
      exact exteriorModeKernel_analytic hn ξ hunit H hHa k q r hr₀ w
        ⟨((div_lt_one hr₀).mpr hr₁).trans_le hlo,
          (mem_closedBall_zero_iff.mp hw.1).trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hc₁) hr₀])⟩
    · exact fun w hw => paired_kernel_bound hn ξ hunit hcent H hs k q hk hq c T r a A W hc hc₁
        hT₀ hcr hr ha ha₁ hcut hA hA₂ hW hW₂ w (mem_sphere_zero_iff_norm.mp hw)
  · have hD : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0<1+a)]
    have hA₀ := (one_div_pos.mpr hD).le.trans hA
    have hρ : 0≤radialContourRate p.natDegree k c T A W := by unfold radialContourRate; positivity
    have hp : (T/r)^(2*(p.natDegree+k))≤1 :=
      pow_le_one₀ (div_nonneg hT₀.le hr₀.le) ((div_le_one hr₀).mpr hr)
    have hbound : radialContourRate p.natDegree k c T A W*(T/r)^(2*(p.natDegree+k))≤1 := by
      simpa only [one_mul] using mul_le_mul hrate hp (by positivity) zero_le_one
    exact pow_le_of_le_one (mul_nonneg hρ (by positivity)) hbound hq.ne'

end EHP
