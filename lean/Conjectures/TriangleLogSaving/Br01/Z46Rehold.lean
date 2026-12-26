import Conjectures.TriangleLogSaving.Br01.Z45TotalCost

section PartRehold
noncomputable section
namespace Osc
open MeasureTheory Finset
open PrimeRows (X coord angle)
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ}

def Spec.rehold (S : Spec K) (x : X K) : Spec K := { S with b := coord x 2 }

lemma Hall.rehold (h : Hall S b T l) (x : X K) : Hall (S.rehold x) b T l := by
  have ha : Armed (S.rehold x) b := ⟨h.armed.toReady,h.armed.rem⟩
  refine ⟨ha,h.fund,h.low,h.high,h.freq,h.cap,?_⟩
  intro j hj t ht
  have hc := h.atCell j hj t ht
  exact ⟨hc.cell,hc.site,ha,h.fund⟩

lemma lock_angle (hk : 2 ≤ K) (x y : X K) {n : ℕ} (hn : n ∈ Icc 1 K) :
    angle 2 (lock x y) n = angle 2 (lock (fun _ => coord x 2) y) n := by
  obtain ⟨hp,hk'⟩ := mem_Icc.mp hn
  obtain ⟨he,ho⟩ := odd_decomp hp
  rw [← he,angle_odd _ ho,angle_odd _ ho,lock,lock,renew_two _ _ axes_sub hk,
    renew_two _ _ axes_sub hk]
  by_cases ht : PrimeRows.rough 2 n = 1
  · simp only [ht,↓reduceIte];rfl
  have hr := PrimeRows.r_pos 2 hp
  have hi : PrimeRows.rough 2 n ∈ axes K :=
    axes_mem.mpr ⟨by omega,(PrimeRows.r_le _ _).trans hk',ho⟩
  rw [renew_in _ _ hi,renew_in _ _ hi]
  rfl

lemma rnd_lock (hk : 2 ≤ K) (x y : X K) (G : ℂ → ℂ) (d : ℕ → ℝ) (z : ℂ) :
    rnd G K d (lock x y) z = rnd G K d (lock (fun _ => coord x 2) y) z := by
  unfold rnd field
  apply congrArg (remTerm K z + ·)
  refine sum_congr rfl fun n hn => ?_
  simp only [term,Pi.add_apply,lock_angle hk x y hn]

lemma Hall.rehold_eq (h : Hall S b T l) (x y : X K) :
    S.unheld (lock x y) = (S.rehold x).subject y := by
  have hk := (h.bench (index_zero h.large)).cell.large
  exact funext fun z => rnd_lock (by omega : 2 ≤ K) x y S.G (tune S.u) (chart (Real.log K) S.c z)

lemma Hall.rehold_charge (h : Hall S b T l) (x y : X K) (a c : ℝ) :
    chargeAt S.unheld T l a c (lock x y) = chargeAt (S.rehold x).subject T l a c y := by
  simp only [chargeAt,score,tally,h.rehold_eq x y]
end Osc
end
end PartRehold

section PartRelease
noncomputable section
namespace Osc
open MeasureTheory Finset Filter
open PrimeRows (X coord)
variable {K : ℕ} {S U : Spec K} {b : Base} {a c T l C : ℝ}

lemma unlock {F G : X K → ℝ} (hf : Integrable F (law K)) (hg : Integrable G (law K))
    (hb : ∀ x : X K,
      |(∫ y, F (lock x y) ∂law K) - ∫ y, G (lock x y) ∂law K| ≤ C) :
    |(∫ x, F x ∂law K) - ∫ x, G x ∂law K| ≤ C := by
  have hi : Integrable (fun x => ∫ y, F (lock x y) ∂law K) (law K) :=
    ((renew_mp (axes K)).integrable_comp_of_integrable hf).integral_prod_left
  have hj : Integrable (fun x => ∫ y, G (lock x y) ∂law K) (law K) :=
    ((renew_mp (axes K)).integrable_comp_of_integrable hg).integral_prod_left
  rw [show (∫ x, F x ∂law K) = ∫ x, ∫ y, F (lock x y) ∂law K ∂law K from choose_int _ hf,
    show (∫ x, G x ∂law K) = ∫ x, ∫ y, G (lock x y) ∂law K ∂law K from choose_int _ hg,
    ← integral_sub hi hj,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall ?_)).trans
  · simp
  exact fun x => (Real.norm_eq_abs _).trans_le (hb x)

lemma Hall.released (h : Hall S b T l) (hu : Hall U b T l)
    (hb : ∀ x : X K, |(∫ y, chargeAt (S.rehold x).subject T l a c y ∂law K) -
      ∫ y, chargeAt (U.rehold x).subject T l a c y ∂law K| ≤ C) :
    |(∫ x, chargeAt S.unheld T l a c x ∂law K) -
      ∫ x, chargeAt U.unheld T l a c x ∂law K| ≤ C := by
  refine unlock (h.raw_int _ _) (hu.raw_int _ _) ?_
  intro x
  simp_rw [h.rehold_charge,hu.rehold_charge]
  exact hb x

lemma Hall.raw_diff (h : Hall S b T l) (hu : Hall U b T l) (he : Clear T l a c) :
    |(∫ x, chargeAt S.unheld T l a c x ∂law K) -
      ∫ x, chargeAt U.unheld T l a c x ∂law K| ≤ b.w 2399600 :=
  h.released hu fun x => (h.rehold x).charge_diff (hu.rehold x) he

lemma Hall.raw_crude (h : Hall S b T l) (hu : Hall U b T l) (a c : ℝ) :
    |(∫ x, chargeAt S.unheld T l a c x ∂law K) -
      ∫ x, chargeAt U.unheld T l a c x ∂law K| ≤ b.w 4800021 :=
  h.released hu fun x => (h.rehold x).charge_crude (hu.rehold x) a c
end Osc
end
end PartRelease

section PartView
noncomputable section
namespace Osc
open Complex Finset
open scoped Classical

def roots (t E L : ℝ) (F : ℂ → ℂ) :=
  {z : ℂ | t < z.re ∧ z.re < t+E ∧ |L*z.im| ≤ 2 ∧ F z = 0}
def weightAt (d L c : ℝ) (z : ℂ) :=
  ((bell ((z.re-c)/d) * cut (L*z.im):ℝ):ℂ) * tone L z
def slopeAt (h E : ℝ) := 2/(h*E)
def shiftAt (t E c : ℝ) := 2*(c-t)/E - 1

structure View (h E d L : ℝ) : Prop where
  pos : 0 < h
  extent : 0 < E
  width : 0 < d
  large : 1 ≤ d*h
  freq : 2 ≤ L/h

variable {t E d L c h : ℝ} {z w : ℂ}

lemma View.open_iff (v : View h E d L) (t c : ℝ) (z : ℂ) :
    |slopeAt h E * z.re + shiftAt t E c| < 1 ↔
      t < (chart h c z).re ∧ (chart h c z).re < t+E := by
  have hx := v.extent
  have hy := v.pos
  have he : slopeAt h E*z.re + shiftAt t E c =
      2*((chart h c z).re-t)/E - 1 := by
    rw [slopeAt,shiftAt,chart_re];field_simp;ring
  rw [he,abs_lt]
  constructor
  · rintro ⟨ha,hb⟩;field_simp at ha hb;constructor <;> linarith
  rintro ⟨ha,hb⟩;constructor <;> field_simp <;> linarith

lemma View.side (v : View h E d L) (c : ℝ) (z : ℂ) :
    ((chart h c z).re-c)/d = z.re/(d*h) := by rw [chart_re,add_sub_cancel_left];ring

lemma View.band (v : View h E d L) (c : ℝ) (z : ℂ) :
    L*(chart h c z).im = L/h*z.im := by rw [chart_im];ring

lemma View.back (v : View h E d L) (c : ℝ) (hw : |L*w.im| ≤ 2)
    (he : |(w.re-c)/d| < 1) : unwind h c w ∈ slab (d*h) (L/h) := by
  rw [← chart_unwind (c := c) v.pos w,v.band] at hw
  rw [← chart_unwind (c := c) v.pos w,v.side,abs_div,
    abs_of_pos (mul_pos v.width v.pos),div_lt_iff₀ (mul_pos v.width v.pos),one_mul] at he
  exact (slab_mem v.large v.freq).mpr ⟨he.le,hw⟩

lemma weight_off (hn : 1 ≤ |(w.re-c)/d|) (L : ℝ) : weightAt d L c w = 0 := by
  simp only [weightAt,bell_off hn,zero_mul,ofReal_zero]
end Osc
end
end PartView

section PartChartLink
noncomputable section
namespace Osc
open Complex Finset
open scoped Classical
variable {t E d L c h : ℝ} {F g : ℂ → ℂ}

lemma View.trace_link (v : View h E d L) (hf : (roots t E L F).Finite)
    (hh : (zeros (slab (d*h) (L/h)) (F ∘ chart h c)).Finite)
    (ho : ∀ w, 1 ≤ |(w.re-c)/d| → g w = 0) :
    trace (F ∘ chart h c) (screen (slopeAt h E) (shiftAt t E c) (g ∘ chart h c)) hh.toFinset =
      trace F g hf.toFinset := by
  let m := fun z => (analyticOrderNatAt (F ∘ chart h c) z:ℂ) *
    screen (slopeAt h E) (shiftAt t E c) (g ∘ chart h c) z
  have he (z : ℂ) (hz : t < (chart h c z).re ∧ (chart h c z).re < t+E) :
      m z = (analyticOrderNatAt F (chart h c z):ℂ) * g (chart h c z) := by
    unfold m
    rw [chart_ord v.pos,screen,ite_eq_left ((v.open_iff t c z).mpr hz)];rfl
  have hp (z : ℂ) (hz : m z ≠ 0) : t < (chart h c z).re ∧ (chart h c z).re < t+E := by
    apply (v.open_iff t c z).mp
    by_contra hn
    exact hz (by simp only [m,screen,ite_eq_right hn,mul_zero])
  unfold trace
  refine sum_bij_ne_zero (fun z _ _ => chart h c z) ?_ ?_ ?_ (fun z _ hz => he z (hp z hz))
  · intro z hz hn
    have ht := hh.mem_toFinset.mp hz
    refine hf.mem_toFinset.mpr ⟨(hp z hn).1,(hp z hn).2,?_,ht.2⟩
    rw [v.band]
    exact ((slab_mem v.large v.freq).mp ht.1).2
  · intro z _ _ w _ _ hzw
    exact Function.LeftInverse.injective (g := unwind h c) (fun z => unwind_chart v.pos z) hzw
  intro w hw hn
  obtain ⟨ha,hb,hi,hz⟩ := hf.mem_toFinset.mp hw
  have hd : |(w.re-c)/d| < 1 := lt_of_not_ge (fun h => hn (by rw [ho _ h,mul_zero]))
  have hu := chart_unwind (c := c) v.pos w
  refine ⟨unwind h c w,hh.mem_toFinset.mpr ⟨v.back c hi hd,by rw [Function.comp_apply,hu,hz]⟩,
    ?_,hu⟩
  change m (unwind h c w) ≠ 0
  rw [he _ (by rw [hu]; exact ⟨ha,hb⟩),hu]
  exact hn

lemma View.weight_chart (v : View h E d L) (c : ℝ) (z : ℂ) :
    weightAt d L c (chart h c z) = cis (L*c) * window (d*h) (L/h) z := by
  rw [weightAt,v.side,v.band,ofReal_mul,window,tone,tone,cis]
  have he : I * L * chart h c z = ((L*c:ℝ):ℂ)*I + I*(↑(L/h:ℝ))*z := by
    rw [chart,ofReal_div,ofReal_mul];ring
  rw [he,Complex.exp_add];ring
end Osc
end
end PartChartLink

section PartOneWindow
noncomputable section
namespace Osc
open Complex Finset
open PrimeRows (X)
open scoped Classical

def oneWindow (t E d L c : ℝ) (F : ℂ → ℂ) :=
  let W := ∑ᶠ z ∈ roots t E L F, (analyticOrderNatAt F z:ℂ) * weightAt d L c z
  let D := ∑ᶠ z ∈ roots t E L F, (analyticOrderNatAt F z:ℝ) * ‖weightAt d L c z‖^2
  ‖W‖^2 - D

variable {t E d L c h : ℝ} {F : ℂ → ℂ}

lemma screen_const (a b : ℝ) (u : ℂ) (f : ℂ → ℂ) :
    screen a b (fun z => u*f z) = fun z => u*screen a b f z := by
  funext z;exact screen_mul a b (fun _ => u) f z

lemma trace_const (F f : ℂ → ℂ) (u : ℂ) (s : Finset ℂ) :
    trace F (fun z => u*f z) s = u * trace F f s := by
  rw [trace,trace,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma View.one_eq (v : View h E d L) (hf : (roots t E L F).Finite)
    (hh : (zeros (slab (d*h) (L/h)) (F ∘ chart h c)).Finite) :
    oneWindow t E d L c F =
      ‖trace (F ∘ chart h c) (screen (slopeAt h E) (shiftAt t E c)
        (window (d*h) (L/h))) hh.toFinset‖^2 -
      (trace (F ∘ chart h c) (screen (slopeAt h E) (shiftAt t E c)
        (fun z => (squareWindow (d*h) (L/h) z:ℂ))) hh.toFinset).re := by
  have hw := v.trace_link hf hh (g := weightAt d L c) (fun _ hz => weight_off hz _)
  have hd := v.trace_link hf hh (g := fun w => ((‖weightAt d L c w‖^2:ℝ):ℂ))
    (fun w hz => by simp [weight_off hz L])
  have he : weightAt d L c ∘ chart h c =
      fun z => cis (L*c)*window (d*h) (L/h) z := funext (v.weight_chart c)
  have hs : (fun w => ((‖weightAt d L c w‖^2:ℝ):ℂ)) ∘ chart h c =
      fun z => (squareWindow (d*h) (L/h) z:ℂ) := by
    funext z
    rw [Function.comp_apply,v.weight_chart,norm_mul,cis_norm,one_mul];rfl
  rw [he,screen_const,trace_const] at hw
  rw [hs] at hd
  unfold oneWindow
  rw [finsum_mem_eq_finite_toFinset_sum _ hf,finsum_mem_eq_finite_toFinset_sum _ hf,hd,
    ← one_mul ‖trace _ _ hh.toFinset‖,← cis_norm (L*c),← norm_mul,hw]
  simp only [trace,re_sum,mul_re,natCast_re,ofReal_re,natCast_im,zero_mul,sub_zero]

lemma View.one_charge {K : ℕ} {G : X K → ℂ → ℂ}
    (v : View h E d L) (hf : (roots t E L F).Finite)
    (x : X K) (hg : G x = F ∘ chart h c)
    (hh : (zeros (slab (d*h) (L/h)) (G x)).Finite) :
    oneWindow t E d L c F = chargeAt G (d*h) (L/h) (slopeAt h E) (shiftAt t E c) x := by
  have hx : (zeros (slab (d*h) (L/h)) (F ∘ chart h c)).Finite := hg ▸ hh
  unfold chargeAt score tally
  rw [hg,finsum_mem_eq_finite_toFinset_sum _ hx,finsum_mem_eq_finite_toFinset_sum _ hx]
  exact v.one_eq hf hx
end Osc
end
end PartOneWindow

section PartPane
noncomputable section
namespace Osc
open Complex Finset

structure Pane (K : ℕ) (t E L : ℝ) : Prop where
  large : 1000 ≤ K
  log : 100 ≤ Real.log K
  lo : 2*Real.pi*K^2 ≤ t
  hi : t+E ≤ 2*Real.pi*((K:ℝ)+1)^2
  len : 4*K ≤ E
  cap : E ≤ 16*K
  freq : 2*Real.log K ≤ L

def peak (t d : ℝ) (j : ℕ) := t + ((j:ℝ)+1/2)*d
def closedStrip (t E L : ℝ) := {z : ℂ | t ≤ z.re ∧ z.re ≤ t+E ∧ |L*z.im| ≤ 2}
variable {K : ℕ} {t E L : ℝ} {G : ℂ → ℂ} {j : ℕ} {z : ℂ}
namespace Pane

lemma k (p : Pane K t E L) : (1000:ℝ) ≤ K := by exact_mod_cast p.large
lemma kp (p : Pane K t E L) : (0:ℝ) < K := by linarith [p.k]
lemma hp (p : Pane K t E L) : 0 < Real.log K := by linarith [p.log]
lemma ep (p : Pane K t E L) : 0 < E := by linarith [p.k,p.len]
lemma dx (p : Pane K t E L) : 4 ≤ E / K :=
  (le_div_iff₀ p.kp).mpr p.len
lemma dy (p : Pane K t E L) : E / K ≤ 16 :=
  (div_le_iff₀ p.kp).mpr p.cap
lemma dxp (p : Pane K t E L) : 0 < E / K := by linarith [p.dx]
lemma span_eq (p : Pane K t E L) : (K:ℝ)*(E/K) = E := mul_div_cancel₀ _ p.kp.ne'
lemma view (p : Pane K t E L) : View (Real.log K) E (E / K) L :=
  ⟨p.hp,p.ep,p.dxp,(one_le_mul_of_one_le_of_one_le (by linarith [p.dx])
    (by linarith [p.log])),(le_div_iff₀ p.hp).mpr p.freq⟩

lemma wall (p : Pane K t E L) (hz : z ∈ closedStrip t E L) : Close K z := by
  have hh := hz.2.2
  rw [abs_mul,abs_of_pos (by linarith [p.log,p.freq] : 0 < L)] at hh
  refine ⟨p.large,p.log,by linarith [p.lo,hz.1],by linarith [p.hi,hz.2.1],?_⟩
  nlinarith [mul_le_mul_of_nonneg_right p.freq (abs_nonneg z.im)]

lemma comp (p : Pane K t E L) : IsCompact (closedStrip t E L) := by
  apply (tile_comp t E).of_isClosed_subset
    ((isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_re continuous_const).inter (band_closed L)))
  intro z hz
  change z ∈ closedStrip t E L at hz
  exact ⟨abs_le.mpr ⟨by linarith [hz.1,p.ep],by linarith [hz.2.1]⟩,
    (p.wall hz).im.trans (by linarith [p.k,p.len])⟩

lemma roots_mem {F : ℂ → ℂ} (hz : z ∈ roots t E L F) : z ∈ closedStrip t E L :=
  ⟨hz.1.le,hz.2.1.le,hz.2.2.1⟩

lemma finite (p : Pane K t E L) (hg : Rsv.IsLogGamma G) (a : ℕ → ℝ) :
    (roots t E L (field G K a)).Finite :=
  (finite_field hg a p.comp (fun _ hz => (p.wall hz).zone)).subset
    (fun _ hz => ⟨roots_mem hz,hz.2.2.2⟩)

lemma regular (p : Pane K t E L) (hg : Rsv.IsLogGamma G) (a : ℕ → ℝ) :
    (roots t E L (field G K a)).Finite ∧ ∀ z ∈ roots t E L (field G K a),
      AnalyticAt ℂ (field G K a) z ∧ 0 < analyticOrderNatAt (field G K a) z := by
  refine ⟨p.finite hg a,fun _ hz => ?_⟩
  have hi := (p.wall (roots_mem hz)).inner
  exact ⟨hi.zone.field_an hg a,hi.order hg hz.2.2.2⟩
end Pane
end Osc
end
end PartPane
