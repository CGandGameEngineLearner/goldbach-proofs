import Conjectures.TriangleLogSaving.Br01.Z22Signal
import Conjectures.TriangleLogSaving.Br01.Z12Grid

section PartGramTame
noncomputable section
namespace Osc
variable {B H : ℝ} {X Y : ℝ → Vec}

lemma Tame.gram (hx : Tame 1 B X) (hy : Tame 1 H Y) :
    Tame 1 (4*(B*H)) (fun t => Osc.gram (Y t) (X t)) := by
  have hn := hx.nn;have hm := hy.nn
  refine ⟨by positivity,?_,fun t ht => ?_,fun t ht s hs => ?_⟩
  · have := hx.ct;have := hy.ct
    unfold Osc.gram;fun_prop
  · exact (gram_bound (hx.val t ht) (hy.val t ht)).trans (by linarith [mul_nonneg hn hm])
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Osc.gram (Y s) (X t)) _).trans
  rw [← gram_sub,← sub_gram]
  exact (add_le_add (gram_bound (hx.val t ht) (hy.lip _ ht _ hs))
    (gram_bound (hx.lip _ ht _ hs) (hy.val s hs))).trans_eq (by ring)

lemma Tame.weak {E : Type} [NormedAddCommGroup E] {f : ℝ → E} {h h' : ℝ}
    (hf : Tame h B f) (hb : 0 ≤ h') (hh : h ≤ h') (he : B ≤ H) : Tame h' H f :=
  ⟨hf.nn.trans he,hf.ct,fun t ht => (hf.val _ ht).trans he,
    fun t ht s hs => (hf.lip _ ht _ hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hh he hf.nn hb) (abs_nonneg _))⟩

lemma Tame.covar (hx : Tame 1 B X) :
    Tame 1 (4*(B*B)) (fun t => Osc.covar (X t)) := by
  have h := hx.gram hx
  refine ⟨h.nn,?_,fun t ht => (realGram_le _).trans (h.val _ ht),fun t ht s hs => ?_⟩
  · have := h.ct
    exact (Complex.continuous_re.comp this.fst).prodMk this.snd
  rw [Osc.covar,Osc.covar,← realGram_sub]
  exact (realGram_le _).trans (h.lip _ ht _ hs)
end Osc
end
end PartGramTame

section PartSignalControl
noncomputable section
namespace Osc
open Band Complex
variable {p q : Ray} {j D s P : ℝ}

lemma node_size (h : ‖slide j p‖ ≤ D) :
    ‖node j p‖ ≤ D ∧ ‖mate j p‖ ≤ D := by simpa [node,mate] using h
lemma signal_cost (hd : 1 ≤ D) (hp : ‖slide j p‖ ≤ D) (hs : Peak (signal j p) s) :
    Cost (signal j p) (fee D) s := by
  rw [signal_four] at hs ⊢
  exact four_cost hd (node_size hp).1 (node_size hp).2 (by simp;linarith) (by simp;linarith) hs

lemma interfer_cost (hd : 1 ≤ D) (hp : ‖slide j p‖ ≤ D) (hq : ‖slide j q‖ ≤ D)
    (hs : Peak (interfer j p q) s) : Cost (interfer j p q) (fee D) s := by
  rw [interfer_four] at hs ⊢
  exact four_cost hd (node_size hp).1 (node_size hp).2 (node_size hq).1 (node_size hq).2 hs

lemma signal_horiz (hs : Peak (signal j p) s) : |horiz p| ≤ s := by
  have hh := hs.le 0 ⟨le_rfl,zero_le_one⟩
  rw [signal_zero,norm_mul,norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num] at hh
  linarith [abs_nonneg (horiz p)]

lemma signal_travel (hs : Cost (signal j p) P s) : |travel j p| ≤ P*s := by
  have hh := hs.speed 0 ⟨le_rfl,zero_le_one⟩
  rw [signal_slope,norm_mul,norm_real,Real.norm_eq_abs,norm_mul,norm_I,mul_one,
    show ‖(2:ℂ)‖ = 2 by norm_num] at hh
  linarith [abs_nonneg (travel j p)]

lemma interfer_horiz (hs : Peak (interfer j p q) s) :
    |horiz q - horiz p| ≤ s := by
  have hh := hs.le 0 ⟨le_rfl,zero_le_one⟩
  rw [interfer,signal_zero,signal_zero,← mul_sub,← ofReal_sub,norm_mul,norm_real,Real.norm_eq_abs,
    show ‖(2:ℂ)‖ = 2 by norm_num] at hh
  rw [abs_sub_comm];linarith [abs_nonneg (horiz p - horiz q)]

lemma interfer_travel (hs : Cost (interfer j p q) P s) :
    |travel j q - travel j p| ≤ P*s := by
  have hh := hs.speed 0 ⟨le_rfl,zero_le_one⟩
  rw [interfer_slope,norm_mul,norm_real,Real.norm_eq_abs,norm_mul,norm_I,mul_one,
    show ‖(2:ℂ)‖ = 2 by norm_num] at hh
  rw [abs_sub_comm];linarith [abs_nonneg (travel j p - travel j q)]

lemma single_cost {k : ℝ} (hz : p.1 ∈ tile k 4) :
    ∃ s, Cost (signal k p) (fee 8) s := by
  obtain ⟨s,hs⟩ := peak_exists (signal_diff k p).continuous
  have he := tile_ball _ _ hz
  rw [Metric.mem_closedBall,dist_eq_norm,show (2:ℝ)*4 = 8 by norm_num] at he
  exact ⟨s,signal_cost (by norm_num) he hs⟩

lemma pair_cost {k : ℝ} (hp : p.1 ∈ tile j 4) (hq : q.1 ∈ tile k 4)
    (hd : |k-j|+8 ≤ D) : ∃ s, Cost (interfer j p q) (fee D) s := by
  obtain ⟨s,hs⟩ := peak_exists (interfer_ct j p q)
  have he := tile_ball _ _ hp
  have hf := tile_ball _ _ hq
  rw [Metric.mem_closedBall,dist_eq_norm] at he hf
  refine ⟨s,interfer_cost (by linarith [abs_nonneg (k-j)]) (by unfold slide;linarith [abs_nonneg (k-j)]) ?_ hs⟩
  apply (norm_sub_le_norm_sub_add_norm_sub q.1 (k:ℂ) j).trans
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs]
  linarith
end Osc
end
end PartSignalControl

section PartBrisk
noncomputable section
namespace Osc
open Complex
open scoped ComplexConjugate
variable {A B D s j P : ℝ} {z : ℂ} {p q : Ray}

lemma Tame.zero {E : Type} [NormedAddCommGroup E] (hn : 0 ≤ B) :
    Tame 1 B (fun _ => (0:E)) := by
  refine ⟨hn,continuous_const,fun _ _ => (norm_zero).trans_le hn,fun _ _ _ _ => ?_⟩
  rw [sub_self,norm_zero];positivity

lemma Tame.pair {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ → E} {g : ℝ → F} (hf : Tame 1 B f) (hg : Tame 1 B g) :
    Tame 1 B (fun t => (f t,g t)) := by
  refine ⟨hf.nn,hf.ct.prodMk hg.ct,fun _ ht => max_le (hf.val _ ht) (hg.val _ ht),fun t ht v hv => ?_⟩
  exact max_le (hf.lip t ht v hv) (hg.lip t ht v hv)

lemma Tame.bar {f : ℝ → ℂ} (hf : Tame 1 B f) : Tame 1 B (fun t => conj (f t)) := by
  refine ⟨hf.nn,continuous_star.comp hf.ct,fun t ht => ?_,fun t ht v hv => ?_⟩
  · rw [norm_conj];exact hf.val _ ht
  rw [← map_sub,norm_conj];exact hf.lip _ ht _ hv

lemma Tame.minus {f : ℝ → ℂ} (hf : Tame 1 B f) : Tame 1 B (fun t => -f t) := by
  refine ⟨hf.nn,hf.ct.neg,fun t ht => ?_,fun t ht v hv => ?_⟩
  · rw [norm_neg];exact hf.val _ ht
  rw [neg_sub_neg,norm_sub_rev];exact hf.lip _ ht _ hv

lemma Band.Cost.tame {f : ℝ → ℂ} (h : Band.Cost f P s) (hb : P*s ≤ B) :
    Tame 1 B f := by
  have hs : s ≤ B := (le_mul_of_one_le_left h.peak.nn h.large).trans hb
  refine ⟨h.peak.nn.trans hs,h.ct,fun t ht => (h.peak.le _ ht).trans hs,fun t ht v hv => ?_⟩
  rw [one_mul]
  exact (h.lip _ ht _ hv).trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

lemma chirp_bound (hz : z.re ≤ 4) (t : ℝ) (ht : t ∈ interval) :
    ‖chirp z t‖ ≤ Real.exp 4 := by
  rw [chirp,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hz ht.1).trans
    (mul_le_of_le_one_left (by norm_num) ht.2))

lemma chirp_lip (hz : z.re ≤ 4) (hn : ‖z‖ ≤ D)
    {t v : ℝ} (ht : t ∈ interval) (hv : v ∈ interval) :
    ‖chirp z t-chirp z v‖ ≤ D*Real.exp 4*|t-v| := by
  have hr : Runs (chirp z) (fun t => z*chirp z t) := by
    have hh := Band.stem_runs 1 z 0
    rw [show Band.stem 1 z 0 = chirp z by ext1;simp [Band.stem,chirp],
      show Band.stem 1 z (0+1) = (fun t => z*chirp z t) by ext1;simp [Band.stem,chirp]] at hh
    exact hh
  exact hr.lip (fun t ht => Jet.bound_mul hn (chirp_bound hz _ ht)) ht hv

lemma probe_tame (hz : z.re ≤ 4) (hn : ‖z‖ ≤ D) (hb : (1+D)*Real.exp 4 ≤ B)
    {a : ℂ} (ha : ‖a‖ = 1) : Tame 1 B (fun t => a*t*chirp z t) := by
  have hd : 0 ≤ D := (norm_nonneg _).trans hn
  have hs : Real.exp 4 ≤ B := (le_mul_of_one_le_left (Real.exp_pos _).le
    (by linarith : 1 ≤ 1+D)).trans hb
  refine ⟨(Real.exp_pos _).le.trans hs,by unfold chirp;fun_prop,fun t ht => ?_,fun t ht v hv => ?_⟩
  · rw [norm_mul,norm_mul,ha,one_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((chirp_bound hz _ ht).trans hs)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (a*v*chirp z t) _).trans
  rw [← sub_mul,← mul_sub,← ofReal_sub,← mul_sub,norm_mul,norm_mul,norm_mul,norm_mul,ha,
    one_mul,one_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hv.1]
  apply (add_le_add (mul_le_mul_of_nonneg_left (chirp_bound hz _ ht) (abs_nonneg _))
    ((mul_le_of_le_one_left (norm_nonneg _) hv.2).trans (chirp_lip hz hn ht hv))).trans
  exact (le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (hb.trans_eq (one_mul B).symm) (abs_nonneg _))
end Osc
end
end PartBrisk

section PartPorts
noncomputable section
namespace Osc
open Complex
open scoped ComplexConjugate
variable {B D s j P : ℝ} {p q : Ray}

def taps (j : ℝ) (p : Ray) (v : ℝ) := ((probeD j p v).1,conj (probeD j p v).2)
def port (j : ℝ) (p : Ray) (v : ℝ) : Vec := (signal j p v,taps j p v,0)
def back (x : Vec) : Vec := (-x.1,x.2.2,x.2.1)
def stern (j : ℝ) (p : Ray) (v : ℝ) : Vec := back (port j p v)
def spanVec (j : ℝ) (p q : Ray) (v : ℝ) : Vec := port j p v + stern j q v

lemma port_tie (j : ℝ) (p : Ray) (v : ℝ) : port j p v = tie (atom j p v) 0 := by
  simp [port,tie,taps,atom];rfl
lemma span_def (j : ℝ) (p q : Ray) (v : ℝ) :
    spanVec j p q v = (interfer j p q v,taps j p v,taps j q v) := by
  simp [spanVec,port,stern,back,interfer,sub_eq_add_neg]
lemma span_tie (j : ℝ) (p q : Ray) (v : ℝ) :
    spanVec j p q v = tie (atom j p v) (atom j q v) := by rw [span_def];rfl

lemma taps_tame (hi : |p.1.im| ≤ 4) (hd : ‖slide j p‖ ≤ D) (hb : (1+D)*Real.exp 4 ≤ B) :
    Tame 1 B (taps j p) := by
  have h₁ : (node j p).re ≤ 4 := by simp [node,slide];linarith [(abs_le.mp hi).1]
  have h₂ : (-node j p).re ≤ 4 := by simp [node,slide];exact (abs_le.mp hi).2
  have hn := (node_size hd).1
  exact (probe_tame h₁ hn hb norm_I).pair
    (probe_tame h₂ ((norm_neg _).trans_le hn) hb (show ‖-I‖=1 by simp)).bar

lemma port_tame (hi : |p.1.im| ≤ 4) (hd : ‖slide j p‖ ≤ D) (hb : (1+D)*Real.exp 4 ≤ B)
    (hs : Band.Cost (signal j p) P s) (he : P*s ≤ B) :
    Tame 1 B (port j p) :=
  (hs.tame he).pair ((taps_tame hi hd hb).pair (Tame.zero (hs.tame he).nn))

lemma stern_tame (hi : |p.1.im| ≤ 4) (hd : ‖slide j p‖ ≤ D) (hb : (1+D)*Real.exp 4 ≤ B)
    (hs : Band.Cost (signal j p) P s) (he : P*s ≤ B) :
    Tame 1 B (stern j p) :=
  (hs.tame he).minus.pair ((Tame.zero (hs.tame he).nn).pair (taps_tame hi hd hb))

lemma span_tame (hi : |p.1.im| ≤ 4) (hi' : |q.1.im| ≤ 4)
    (hd : ‖slide j p‖ ≤ D) (hd' : ‖slide j q‖ ≤ D) (hb : (1+D)*Real.exp 4 ≤ B)
    (hs : Band.Cost (interfer j p q) P s) (he : P*s ≤ B) :
    Tame 1 B (spanVec j p q) := by
  rw [show spanVec j p q = _ from funext (span_def j p q)]
  exact (hs.tame he).pair ((taps_tame hi hd hb).pair (taps_tame hi' hd' hb))
end Osc
end
end PartPorts

section PartFlat
noncomputable section
namespace Osc
open Complex Finset
open scoped ComplexConjugate

def basePhase (G : ℂ → ℂ) (c : ℝ) (r : ℕ) := (Rsv.th G c).re - c*Real.log r
def shade (G : ℂ → ℂ) (c : ℝ) (r : ℕ) := cis (basePhase G c r)
def origin (b c : ℝ) := 2*Real.pi*b - c*Real.log 2

def flatArg (G : ℂ → ℂ) (K : ℕ) (c b u : ℝ) (z : ℂ) (r a : ℕ) :=
  (basePhase G c r + a*origin b c + spike u a:ℝ) + z*(freq (Real.log K) (r*2^a):ℂ)
def flatFac (v : ℝ) (s : ℂ) (k : Bool) := if k then s*v else 1
def flatWave (G : ℂ → ℂ) (K : ℕ) (c b u : ℝ) (z : ℂ) (r a : ℕ) (s : ℂ) (k : Bool) :=
  Complex.exp (flatArg G K c b u z r a * s) * flatFac (freq (Real.log K) (r*2^a)) s k /
    (Real.sqrt (r*2^a:ℕ):ℂ)
def flatWing (G : ℂ → ℂ) (K : ℕ) (c b u : ℝ) (z : ℂ) (r : ℕ) (s : ℂ) (k : Bool) :=
  ∑ a ∈ powers K r, flatWave G K c b u z r a s k

structure Site (K : ℕ) (c : ℝ) (z : ℂ) : Prop where
  mid : Zone K (c:ℂ)
  touch : Close K (chart (Real.log K) c z)
  width : ‖z‖ ≤ 30*Real.log K
  thin : |z.im| ≤ 4

variable {K r : ℕ} {c b u : ℝ} {z s : ℂ} {G : ℂ → ℂ}

lemma shade_norm (G : ℂ → ℂ) (c : ℝ) (r : ℕ) : ‖shade G c r‖ = 1 := cis_norm _

lemma center_real (hg : Rsv.IsLogGamma G) (c : ℝ) :
    ((Rsv.th G c).re:ℂ) = Rsv.th G c :=
  Complex.ext rfl (by rw [ofReal_im,Rsv.theta_real G hg])

lemma Site.arg_id (hp : Site K c z) (hg : Rsv.IsLogGamma G) (b u : ℝ)
    (hr : Odd r) (a : ℕ) :
    let w := chart (Real.log K) c z
    waveArg G (tune u) b w (r*2^a) - flatArg G K c b u z r a =
      Rsv.th G w - Rsv.th G c - (Real.log K:ℂ)*(w-(c:ℂ)) := by
  have hh : 0 < Real.log K := by linarith [hp.touch.log]
  have hn : 0 < r := by rw [Nat.odd_iff] at hr;omega
  simp only [waveArg,flatArg,basePhase,tune,spike,origin,val_odd hr a,freq,loc,chart,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity : (r:ℝ)≠0)
    (by positivity : (2:ℝ)^a≠0),Real.log_pow]
  simp only [ofReal_add,ofReal_sub,ofReal_mul,ofReal_div,ofReal_natCast,ofReal_one,ofReal_ofNat]
  rw [center_real hg]
  have hn' : (Real.log K:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  field_simp
  ring

lemma Site.arg_bound (hp : Site K c z) (hg : Rsv.IsLogGamma G) (b u : ℝ)
    (hr : Odd r) (a : ℕ) :
    ‖waveArg G (tune u) b (chart (Real.log K) c z) (r*2^a) - flatArg G K c b u z r a‖ ≤
      270/K := by
  have hh : 0 < Real.log K := by linarith [hp.touch.log]
  have he : ‖chart (Real.log K) c z - c‖ ≤ 30 := by
    rw [chart,add_sub_cancel_left,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
    exact hp.width
  rw [hp.arg_id hg b u hr a]
  exact (linear hg hp.touch.zone hp.mid).trans ((mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 9/K by positivity)).trans_eq (by ring))
end Osc
end
end PartFlat
