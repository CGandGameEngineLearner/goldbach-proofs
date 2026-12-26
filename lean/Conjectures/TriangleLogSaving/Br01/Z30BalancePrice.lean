import Conjectures.TriangleLogSaving.Br01.Z29Offset
import Conjectures.TriangleLogSaving.Br01.Z09Lp
import Conjectures.TriangleLogSaving.Br01.Z03Cube
import Conjectures.TriangleLogSaving.Br01.Z13Odds
import Conjectures.TriangleLogSaving.Br01.Z16Meas

section PartBalancePrice
noncomputable section
namespace Osc
open Jet MeasureTheory

lemma balance_limit (d e : Draw) (v w : Cov) :
    ((balanced d).dot (normal w)).diff ((balanced e).dot (normal v)) =
      ((balanced d).dot ((normal w).diff (normal v))).plus
        (((balanced d).diff (balanced e)).dot (normal v)) := by
  rw [← dot_sub,← sub_dot]
  apply Jet.ext <;> simp only [plus,diff] <;> ring

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s t : X → ℝ} {y : X → ℂ} {v z : Cov} {A D M : ℝ} {a : ℤ} {r : Scale}

lemma solo_offset (hs : AEStronglyMeasurable s μ) (hy : Mom μ 8 y A) (hA : 1 ≤ A) :
    Offset μ (fun x => solo (s x) (y x)) A :=
  ⟨hA,hs,hy,Mom.const (by decide) (norm_zero.trans_le (zero_le_one.trans hA))⟩

lemma balance_bound (hs : AEStronglyMeasurable s μ) (hy : Mom μ 8 y A) (hA : 1 ≤ A) :
    Cloud μ 2 (fun x => balanced (solo (s x) (y x))) (A^2+A^2) := by
  have hn := hy.via (h := fun x => -y x) hy.meas.neg (Filter.Eventually.of_forall
    fun x => (norm_neg _).le)
  have hh := (solo_offset hs hy hA).tok.add (solo_offset hs.neg hn hA).tok
  have he (u : ℝ) (a : ℂ) : -solo u a = solo (-u) (-a) := by simp [solo]
  simp only [balanced,he]
  exact hh

lemma balance_price (hr : Rich r.b) (hp : Buffer r v z 10 20 (a-2390000))
    (hg : 1 ≤ M*r.w 0 5) (hm : 0 ≤ M)
    (hs : Mom μ 4 s (r.w (a-1180000) 1)) (ht : Mom μ 4 t (r.w (a-1180000) 1))
    (hd : Mom μ 4 (fun x => s x-t x) (r.w (-1190000) 1))
    (hy : Mom μ 8 y (r.w (-1190000) 1)) :
    Cloud μ 2 (fun x => ((balanced (solo (s x) (y x))).dot (normal z)).diff
      ((balanced (solo (t x) 0)).dot (normal v))) (r.b.w (a-2350000) * M) := by
  have hb := balance_bound hs.meas (hy.weak ((r.le (by decide : (-1190000:ℤ) ≤ 0)
    le_rfl).trans_eq r.w1)) r.ge
  have hu := r.plus r.sq_le r.sq_le (k := 1) (p := 4) (by decide) (by decide) le_rfl le_rfl
  have h₁ := hb.first hr hu hp hg (by decide) (l := a-2350001) (by omega)
  have hh := balance_diff hs ht hd (hy.smaller (by decide) (by decide))
  have hx := r.times le_rfl (r.add (i := a-1180000) (j := a-1180000) (k := a-1179999)
    (m := 1) (n := 1) (p := 1) (by omega) (by omega) le_rfl le_rfl)
    (i := -1190000) (m := 1) (add_nonneg hs.nn hs.nn)
  have h₂ := hh.lower hr (hx.trans (r.le le_rfl (by decide : 1+1 ≤ 4))) hp.left hg
    (by decide) hp.norm (l := a-2350001) (by omega)
  simp_rw [balance_limit]
  apply (h₁.add h₂).weak
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (r.b.add (by omega) (by omega)) hm
end Osc
end
end PartBalancePrice

section PartDrawMom
noncomputable section
namespace Osc
open PrimeRows (X coord)
open Finset MeasureTheory
abbrev law (K : ℕ) := cube (Fin (K+1))
variable {K : ℕ} {s : Finset ℕ} {u : ℕ → ℝ → Draw} {b : ℕ → ℝ} {V : ℝ}

lemma draw_mom (hs : s ⊆ axes K) (hu : ∀ i ∈ s, Axis (u i) (b i))
    (hv : ∑ i ∈ s, (b i)^2 ≤ V^2) (hV : 0 < V) :
    Mom (law K) 8 (draws s (ix K) u) (1300000*V) := by
  have hj := (ix_inj (K := K)).mono (show (s:Set ℕ) ⊆ odds K from hs.trans axes_sub)
  have hx := real_khin (g := fun i t => (u i t).1) hj (fun i hi => (hu i hi).ct.fst)
    (fun i hi t => by rw [(hu i hi).flip];rfl) (fun i hi => (hu i hi).x) hv (by decide : 1 ≤ 8) hV
  have hy := khin (G := fun i t => (u i t).2.1) hj (fun i hi => (hu i hi).ct.snd.fst)
    (fun i hi => (hu i hi).ay) (fun i hi => (hu i hi).y) hv (by decide : 1 ≤ 8) hV
  have hz := khin (G := fun i t => (u i t).2.2) hj (fun i hi => (hu i hi).ct.snd.snd)
    (fun i hi => (hu i hi).az) (fun i hi => (hu i hi).z) hv (by decide : 1 ≤ 8) hV
  apply (hx.to_norm.add (hy.to_norm.add hz.to_norm)).weak
    (show _ ≤ 1300000*V by norm_num [kh,Nat.factorial];linarith) |>.via (draws_ct hu).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [draws,Prod.norm_def,Prod.fst_sum,Prod.snd_sum]
  exact (max_le (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    ((max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left
      (norm_nonneg _))).trans (le_add_of_nonneg_left (norm_nonneg _)))).trans (le_abs_self _)

def costAt (K r : ℕ) := (Real.sqrt (Real.log K))⁻¹ * (Real.sqrt r)⁻¹
def play (K : ℕ) (f : ℕ → Vec) (r : ℕ) := act ((costAt K r:ℂ) • f r)
def stream (K : ℕ) (s : Finset ℕ) (f : ℕ → Vec) := draws s (ix K) (play K f)
def stake (B : ℝ) (r : ℕ) := 2*B*(Real.sqrt r)⁻¹

lemma play_axis {B : ℝ} {f : ℕ → Vec} {r : ℕ}
    (hf : (Real.sqrt (Real.log K))⁻¹ * ‖f r‖ ≤ B) :
    Axis (play K f r) (stake B r) := by
  rw [stake,mul_assoc]
  apply act_axis
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,costAt,abs_of_nonneg (by positivity),mul_right_comm]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

lemma stake_sq (s : Finset ℕ) (A : ℝ) :
    ∑ r ∈ s, (stake A r)^2 = (2*A)^2 * ∑ r ∈ s, (r:ℝ)⁻¹ := by
  simp only [stake,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_sum]


lemma drawAxis {g : Grid K} {z : Scale} {i : ℤ} {m : ℕ} {f : ℕ → Vec} {r : ℕ}
    (hr : Ready g z.b) (hf : ‖f r‖ ≤ z.w i m) :
    Axis (play K f r) (stake (z.w (i-1200000) m) r) := by
  apply play_axis
  rw [hr.sqrt,z.b.inv]
  exact (z.timesL le_rfl hf (norm_nonneg _)).trans (z.le (by omega) le_rfl)

lemma Ready.stream {g : Grid K} {z : Scale} {i : ℤ} {m : ℕ} {f : ℕ → Vec}
    (hr : Ready g z.b) (hs : s ⊆ axes K) (hc : ∑ r ∈ s, (r:ℝ)⁻¹ ≤ g.debt)
    (hf : ∀ r ∈ s, ‖f r‖ ≤ z.w i m) :
    Mom (law K) 8 (Osc.stream K s f) (z.w (i-1199997) m) := by
  have ha := fun r h => drawAxis (f := f) hr (hf r h)
  let B := z.w (i-1200000) m
  have hb : 0 < B := z.pos _ _
  have hh := z.b.p 1
  have hv : ∑ r ∈ s, (stake B r)^2 ≤ (2*B*z.b.w 1)^2 := by
    rw [stake_sq,mul_pow (2*B) (z.b.w 1)]
    exact mul_le_mul_of_nonneg_left ((hc.trans hr.debt).trans
      (by nlinarith [z.b.w2])) (sq_nonneg _)
  apply (draw_mom hs ha hv (by positivity)).weak
  have hx := z.timesL z.b.w2 le_rfl hb.le
  exact (z.timesL (hr.toRich.num (show (1300000:ℝ) ≤ 10^80 by norm_num))
    (z.timesR hx le_rfl hh.le) (by positivity)).trans (z.le (by omega) le_rfl)

lemma Ready.lone {g : Grid K} {z : Scale} {i : ℤ} {m : ℕ} {f : ℕ → Vec}
    (hr : Ready g z.b) (hf : ‖f 1‖ ≤ z.w i m) :
    ‖play K f 1 0‖ ≤ z.w (i-1199999) m := by
  have hh := (drawAxis (f := f) hr hf).bound 0
  rw [stake,Nat.cast_one,Real.sqrt_one,inv_one,mul_one] at hh
  exact hh.trans ((z.timesL z.b.w2 le_rfl (z.nn _ _)).trans (z.le (by omega) le_rfl))
end Osc
end
end PartDrawMom

section PartStream
noncomputable section
namespace Osc
open Finset Complex MeasureTheory
open PrimeRows (X coord)
open scoped ComplexConjugate

lemma act_add (a b : Vec) (t : ℝ) : act (a+b) t = act a t + act b t := by
  simp [act,duo,oscillate,add_mul];constructor <;> ring
lemma act_scale (a : Vec) (w : ℝ) (t : ℝ) : act ((w:ℂ) • a) t = w • act a t := by
  simp [act,duo,oscillate,mul_assoc,mul_add]
lemma act_sub (a b : Vec) (t : ℝ) : act (a-b) t = act a t - act b t := by
  rw [eq_sub_iff_add_eq,← act_add,sub_add_cancel]
variable {K : ℕ}

lemma play_add (K : ℕ) (f g : ℕ → Vec) (r : ℕ) (t : ℝ) :
    play K (f+g) r t = play K f r t+play K g r t := by
  simp only [play,Pi.add_apply,smul_add,act_add]
lemma play_sub (K : ℕ) (f g : ℕ → Vec) (r : ℕ) (t : ℝ) :
    play K (f-g) r t = play K f r t-play K g r t := by
  simp only [play,Pi.sub_apply,smul_sub,act_sub]
lemma stream_add (s : Finset ℕ) (f g : ℕ → Vec) (x : X K) :
    stream K s (f+g) x = stream K s f x + stream K s g x := by
  simp only [stream,draws,play_add,sum_add_distrib]
lemma stream_sub (s : Finset ℕ) (f g : ℕ → Vec) (x : X K) :
    stream K s (f-g) x = stream K s f x - stream K s g x := by
  simp only [stream,draws,play_sub,sum_sub_distrib]
lemma stream_ct (K : ℕ) (s : Finset ℕ) (f : ℕ → Vec) : Continuous (stream K s f) :=
  continuous_finsetSum _ (fun i _ => (duo_ct _ _ _).comp (continuous_apply _))
lemma stream_sum (s : Finset ℕ) (f : ℕ → Vec) (x : X K) :
    stream K s f x = ∑ r ∈ s, play K f r (coord x r) := rfl

variable (g : Grid K)
include g in
lemma play_cov (f : ℕ → Vec) (r : ℕ) :
    stats (play K f r) = ((r*Real.log K:ℝ)⁻¹) • covar (f r) := by
  rw [play,act_stats,covar,gram_pad,conj_ofReal,← ofReal_mul]
  have he : costAt K r * costAt K r = (r*Real.log K:ℝ)⁻¹ := by
    rw [← sq,costAt,mul_pow,inv_pow,inv_pow,Real.sq_sqrt g.logpos.le,Real.sq_sqrt (Nat.cast_nonneg _),
      mul_inv,mul_comm]
  rw [he]
  generalize (r*Real.log K:ℝ)⁻¹ = a
  rw [show ∀ x : Mat, (a:ℂ) • x = a • x from fun x => by
    exact (Complex.coe_smul a x)]
  exact Prod.ext (map_smul Complex.reCLM a (gram (f r) (f r)).1) rfl

lemma stream_cov (g : Grid K) (f : ℕ → Vec) :
    ∑ r ∈ g.body, stats (play K f r) = actualCov g f := by
  simp only [play_cov g,actualCov,Grid.comb]
end Osc
end
end PartStream

section PartSize
noncomputable section
namespace Osc
open Complex Finset
open PrimeRows (X coord)
variable {G : ℂ → ℂ} {K r : ℕ} {z : ℂ}

lemma row_ct (G : ℂ → ℂ) (K : ℕ) (h : ℝ) (d : ℕ → ℝ) (z : ℂ)
    (k : Bool) (r : ℕ) : Continuous (fun p : ℝ × ℝ => row G K h d p.1 z k r p.2) := by
  unfold row oscillate wing shortWave waveArg turn
  fun_prop

lemma coord_ct (K r : ℕ) : Continuous (fun x : X K => coord x r) := continuous_apply _

lemma readout_ct (hg : Rsv.IsLogGamma G) (hz : Zone K z) (h : ℝ)
    (d : ℕ → ℝ) (k : Bool) : Continuous (readout G K h d z k) := by
  cases k
  · exact rnd_cont G K d z
  change Continuous (fun x => deriv (rnd G K d x) z * (1/(h:ℂ)))
  simp only [rnd,slope_eq hg hz]
  refine (continuous_const.add (continuous_finsetSum _ (fun n hn => ?_))).mul continuous_const
  have ha := angle_cont (K := K) n
  simp only [slopeTerm,Pi.add_apply]
  fun_prop

lemma small_size : ∃ A : ℝ, 1 ≤ A ∧ ∀ (K : ℕ) (z : ℂ), Close K z →
    ∀ k : Bool, ‖small K (Real.log K) z k‖ ≤ A := by
  obtain ⟨A,ha,he⟩ := rem_wide
  refine ⟨A,ha,?_⟩
  intro K z hz k
  have hh : A*(K:ℝ)^(-1/4:ℝ) ≤ A := mul_le_of_le_one_right (by linarith)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hz.zone.k]) (by norm_num))
  cases k
  · exact (he K z hz).1.trans hh
  have hg : 0 < Real.log K := by linarith [hz.log]
  rw [small,ite_eq_left rfl,norm_mul,norm_div,norm_one,norm_real,Real.norm_eq_abs,abs_of_pos hg]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_iff₀ hg).mpr
    (by linarith [hz.log]))).trans ((he K z hz).2.trans hh)
end Osc
end
end PartSize

section PartMix
noncomputable section
namespace Osc
open MeasureTheory Filter
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  {F : (ι → ℝ) → E} {p : ℕ} {A : ℝ}

lemma Mom.mixed (s : Finset ι) (hm : AEStronglyMeasurable F (cube ι))
    (he : ∀ x, Mom (cube ι) p (fun y => F (choose s x y)) A) :
    Mom (cube ι) p F A := by
  have hc := choose_preserving s
  have hp := (he 0).pos
  have hr := hm.comp_measurePreserving hc
  have ht := Mom.prod_power (F := fun y x => F (choose s x y)) hr.prod_swap
    (Eventually.of_forall he)
  have hi : Integrable (fun x => ‖F x‖^p) (cube ι) := by
    apply (hc.integrable_comp ((hm.norm.aemeasurable.pow_const _).aestronglyMeasurable)).mp
    exact ht.swap
  apply Mom.make hp (he 0).nn hm hi
  rw [choose_int s hi]
  have hj := (hc.integrable_comp_of_integrable hi).integral_prod_left
  exact (integral_mono hj (integrable_const (A^p)) (fun x => (he x).power)).trans_eq (by simp)

lemma choose_cont (s : Finset ι) : Continuous (Function.uncurry (choose s)) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ s <;> simp only [Function.uncurry,choose,hi,↓reduceIte] <;> fun_prop
end Osc
end
end PartMix

section PartRead
noncomputable section
namespace Osc
open Complex Finset MeasureTheory Filter
open PrimeRows (X coord)

lemma fixed_readout_mom {p : ℕ} (hp : 1 ≤ p) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {G : ℂ → ℂ} {K : ℕ} {z : ℂ}, Rsv.IsLogGamma G → Close K z →
    ∀ (d : ℕ → ℝ) (k : Bool) (x : X K),
    Mom (cube (Fin (K+1))) p (fun y => readout G K (Real.log K) d z k
      (renew (axes K) x y)) (B * Real.log K) := by
  obtain ⟨A,ha,he⟩ := small_size
  have hh := height_pos
  have hh' : 0 ≤ kh p := by unfold kh; positivity
  refine ⟨A + 2*height + kh p * (2*height),by nlinarith,?_⟩
  intro G K z hg hz d k
  intro x
  let a := small K (Real.log K) z k + row G K (Real.log K) d (coord x 2) z k 1 0
  have hb : ‖a‖ ≤ A + 2*height := by
    apply (norm_add_le _ _).trans
    exact add_le_add (he _ _ hz k) (by simpa using hz.row_le hg d (coord x 2) (r := 1) (by decide) k 0)
  have hq : Mom (cube (Fin (K+1))) p (fun _ => a) (A+2*height) :=
    Mom.from_const hp (by linarith) aestronglyMeasurable_const (Eventually.of_forall fun _ => hb)
  have hv := hz.total_mom hg d (coord x 2) k hp
  have ht := (hq.add hv).weak (show A+2*height+kh p*(2*height*Real.log K) ≤
      (A+2*height+kh p*(2*height))*Real.log K by
    rw [add_mul (A+2*height), mul_assoc (kh p)]
    exact add_le_add_left (le_mul_of_one_le_right (by linarith) (by linarith [hz.log])) _)
  change Mom _ _ (fun y => readout G K (Real.log K) d z k (renew (axes K) x y)) _
  simp_rw [renew_readout hg hz.zone]
  exact ht

lemma readout_mom {p : ℕ} (hp : 1 ≤ p) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {G : ℂ → ℂ} {K : ℕ} {z : ℂ}, Rsv.IsLogGamma G → Close K z →
    ∀ (d : ℕ → ℝ) (k : Bool),
    Mom (cube (Fin (K+1))) p (readout G K (Real.log K) d z k) (B * Real.log K) := by
  obtain ⟨B,hb,he⟩ := fixed_readout_mom hp
  exact ⟨B,hb,fun hg hz d k => Mom.mixed _ (readout_ct hg hz.zone _ d k).aestronglyMeasurable
    (he hg hz d k)⟩
end Osc
end
end PartRead

section PartRegular
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
variable {ι : Type} [Fintype ι] {D : Set ℂ} {F : (ι → ℝ) → ℂ → ℂ} {f : ℂ → ℂ}
  {q : ℂ → ℝ} {K : ℝ} {W : (ι → ℝ) → ℂ}

lemma one_minus_heat {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-(x^2)) ≤ x := by
  rcases le_total x 1 with h|h
  · nlinarith [Real.add_one_le_exp (-(x^2))]
  linarith [Real.exp_pos (-(x^2))]

lemma approx_value {G : ℂ → ℂ} (hg : Gain D q K) (ht : Test D f K)
    {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z ∈ D) :
    ‖barD f z * logDeriv G z * (1 - (damp q G R z:ℂ))‖ ≤
      (K*R) * (Real.sqrt (q z)*‖deriv G z‖) := by
  have hk := ht.nn
  have hq := (hg.qpos ht.nn z hz).le
  have hl : 1 - damp q G R z ≤ R * Real.sqrt (q z) * ‖G z‖ := by
    have he := one_minus_heat (show 0 ≤ R * Real.sqrt (q z) * ‖G z‖ by positivity)
    rwa [mul_pow,mul_pow, Real.sq_sqrt hq, mul_assoc] at he
  by_cases hh : G z = 0
  · simp only [logDeriv_apply,hh,div_zero,mul_zero,zero_mul,norm_zero]; positivity
  rw [norm_mul,norm_mul,logDeriv_apply,norm_div,← ofReal_one,← ofReal_sub,norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (damp_le hq G R))]
  apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ht.bound z hz) hR) (by positivity))
  have hn := norm_pos_iff.mpr hh
  exact le_of_eq (by field_simp)

lemma approx_bound {G : ℂ → ℂ} (hg : Gain D q K) (ht : Test D f K)
    (ha : AnalyticOnNhd ℂ G D) {R : ℝ} (hR : 0 ≤ R) :
    ‖approx D q f G R‖ ≤ (K*R) * ∫ z in D, Real.sqrt (q z) * ‖deriv G z‖ := by
  have hq : ContinuousOn q D := fun z hz => (hg.sm z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv G) D := fun z hz =>
    (ha z hz).deriv.continuousAt.continuousWithinAt
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le
    (((hq.sqrt.mul hd.norm).integrableOn_compact ht.comp).const_mul _)
    ((ae_restrict_mem ht.comp.measurableSet).mono fun _ hz => approx_value hg ht hR hz)

namespace Pack
variable (h : Pack D F)
include h

def errorSize (D : Set ℂ) (K R : ℝ) :=
  (768*K^3*R^(-(1/48):ℝ)/mass) * (4 * volume.real D)

lemma error (hg : Gain D q K) (ht : Test D f K) (hw : Rooted F f W)
    {R : ℝ} (hR : 0 < R) :
    Mom (cube ι) 4 (fun x => W x - regular D q f F R x) (errorSize D K R) := by
  have hk := ht.nn
  have hp := mass_pos
  exact h.weight_moment.scale_major (by positivity)
    ((h.rooted_meas hg ht hw).sub (h.regular_meas hg ht R)) (h.error_bound hg ht hw hR)

lemma reg_mom (hg : Gain D q K) (ht : Test D f K) {A R : ℝ}
    (hR : 0 ≤ R) (ha : 0 ≤ A)
    (hb : ∀ z ∈ D, Mom (cube ι) 4 (fun x => Real.sqrt (q z) * ‖deriv (F x) z‖) A) :
    Mom (cube ι) 4 (regular D q f F R) (K*R/mass * (A * volume.real D)) := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simp [h.comp.measure_lt_top]⟩
  have hq : ContinuousOn (fun u : (ι → ℝ) × ℂ => q u.2) (Set.univ ×ˢ D) :=
    (show ContinuousOn q D from fun z hz => (hg.sm z hz).continuousAt.continuousWithinAt).comp
      continuous_snd.continuousOn (fun _ hu => hu.2)
  have hi : Mom (cube ι) 4 (fun x => ∫ z in D, Real.sqrt (q z)*‖deriv (F x) z‖)
      (A * volume.real D) := by
    have hh := Mom.integral (F := fun x z => Real.sqrt (q z)*‖deriv (F x) z‖) (by decide : 1 ≤ 4)
      ha (joint_aesm h.comp (hq.sqrt.mul h.derivs.norm))
      ((ae_restrict_mem h.comp.measurableSet).mono hb)
    simpa [Measure.real] using hh
  have hk := ht.nn
  have hp := mass_pos
  apply hi.scale_major (by positivity) (h.regular_meas hg ht R)
  refine Eventually.of_forall fun x => ?_
  rw [regular,norm_div,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos hp,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (approx_bound hg ht (h.hol x) hR) hp.le
end Pack
end Osc
end
end PartRegular

section PartLow
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
variable {ι : Type} [Fintype ι] {D : Set ℂ} {F : (ι → ℝ) → ℂ → ℂ} {f : ℂ → ℂ}
  {q : ℂ → ℝ} {K : ℝ} {W : (ι → ℝ) → ℂ}

lemma low_bound {G : ℂ → ℂ} (hg : Gain D q K) (ht : Test D f K)
    (ha : AnalyticOnNhd ℂ G D) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ‖approx D q f G R - approx D q f G r‖ ≤
      (4*K^2 * volume.real D)*Real.log (R/r) := by
  have hc : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc r R) :=
    ((continuousOn_id (s := Set.Icc r R)).inv₀ (fun x hx => (hr.trans_le hx.1).ne')).integrableOn_compact isCompact_Icc
  have he : Real.log (R/r) = ∫ t in Set.Icc r R, t⁻¹ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
      integral_inv_of_pos hr (hr.trans_le hR)]
  rw [← hg.pulse_diff ht ha hr.le hR,he,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hc.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
  have hp := hr.trans_le ht'.1
  apply (hg.pulse_bound ht ha t hp).trans
  have hv : (∫ z in D, damp q G (t/2) z) ≤ volume.real D := by
    have hj : IntegrableOn (fun _ : ℂ => (1:ℝ)) D := continuousOn_const.integrableOn_compact ht.comp
    exact (setIntegral_mono_on ((hg.damp_cont ha _).integrableOn_compact ht.comp) hj
      ht.comp.measurableSet (fun z hz => damp_le (hg.qpos ht.nn z hz).le G _)).trans_eq
        (by simp)
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)

namespace Pack
variable (h : Pack D F)
include h

lemma low (hg : Gain D q K) (ht : Test D f K) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    Mom (cube ι) 4 (fun x => regular D q f F R x - regular D q f F r x)
      ((4*K^2 * volume.real D)*Real.log (R/r)/mass) := by
  have hl := Real.log_nonneg ((one_le_div hr).mpr hR)
  have hp := mass_pos
  apply Mom.from_const (by decide) (by positivity) ((h.regular_meas hg ht R).sub (h.regular_meas hg ht r))
  refine Eventually.of_forall fun x => ?_
  change ‖regular D q f F R x - regular D q f F r x‖ ≤ _
  rw [regular,regular,← sub_div,neg_sub_neg,norm_div,norm_real,
    Real.norm_eq_abs,abs_of_pos hp,norm_sub_rev]
  exact div_le_div_of_nonneg_right (low_bound hg ht (h.hol x) hr hR) hp.le

lemma local_moment (hg : Gain D q K) (ht : Test D f K) (hw : Rooted F f W)
    {A : ℝ} (ha : 1 ≤ A)
    (hb : ∀ z ∈ D, Mom (cube ι) 4 (fun x => Real.sqrt (q z) * ‖deriv (F x) z‖) A) :
    Mom (cube ι) 4 W ((K + 4*K^2*Real.log A + 3072*K^3)*volume.real D / mass) := by
  have hp := zero_lt_one.trans_le ha
  have hs := h.reg_mom hg ht (inv_pos.mpr hp).le hp.le hb
  have hl := h.low hg ht (inv_pos.mpr hp) (inv_le_one_of_one_le₀ ha)
  have he := h.error hg ht hw zero_lt_one
  apply ((hs.via_diff hl).via_diff he).weak
  simp only [errorSize, one_div,inv_inv,Real.one_rpow]
  apply le_of_eq
  have := mass_pos
  field_simp
  ring
end Pack
end Osc
end
end PartLow
