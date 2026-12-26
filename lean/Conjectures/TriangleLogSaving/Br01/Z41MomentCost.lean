import Conjectures.TriangleLogSaving.Br01.Z40Fund
import Conjectures.TriangleLogSaving.Br01.Z39Weigh

section PartMomentCost
noncomputable section
namespace Osc
open MeasureTheory
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {b : Base} {A B C D : ℝ} {p n : ℕ}
    {F G H J : X K → ℂ} {i j k l : ℤ}

def ev (F : X K → ℂ) := ∫ x, F x ∂law K
def ip (F G : X K → ℂ) := ev (paired F G)
def corr (s : Finset ℕ) (F G : X K → ℂ) :=
  ip F G - ip (project s F) (project s G)

lemma Base.three (b : Base) (hi : i+2 ≤ l) (hj : j+2 ≤ l) (hk : k+2 ≤ l) :
    b.w i + b.w j + b.w k ≤ b.w l :=
  b.add_le (b.add (k := l-1) (by omega) (by omega)) le_rfl (by omega) (by omega)

lemma Base.thru {T : Type} [NormedAddCommGroup T] (b : Base) {u v w z : T}
    (hu : ‖u-v‖ ≤ b.w i) (hv : ‖v-w‖ ≤ b.w j) (hw : ‖z-w‖ ≤ b.w k)
    (hi : i+2 ≤ l) (hj : j+2 ≤ l) (hk : k+2 ≤ l) :
    ‖u-z‖ ≤ b.w l := by
  rw [show u-z = (u-v)+(v-w)-(z-w) by abel]
  exact b.lift_sub (b.lift_add hu hv (k := l-1) (by omega) (by omega)) hw (by omega) (by omega)

lemma Mom.thru (hf : Mom (law K) p (fun x => F x-G x) (b.w i))
    (hg : Mom (law K) p (fun x => G x-H x) (b.w j))
    (hh : Mom (law K) p (fun x => J x-H x) (b.w k))
    (hi : i+2 ≤ l) (hj : j+2 ≤ l) (hk : k+2 ≤ l) :
    Mom (law K) p (fun x => F x-J x) (b.w l) := by
  simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right] using
    ((hf.add hg).sub hh).weak (b.three hi hj hk)

lemma Mom.ev_sub (hf : Mom (law K) p F A) (hg : Mom (law K) p G B)
    (he : Mom (law K) n (fun x => F x-G x) C) : ‖ev F - ev G‖ ≤ C := by
  rw [ev,ev,← integral_sub hf.int hg.int]
  exact he.mean

lemma Mom.project_diff (hf : Mom (law K) p F A) (hg : Mom (law K) p G B)
    (s : Finset ℕ)
    (he : Mom (law K) n (fun x => project s F x-project s G x) C) : ‖ev F - ev G‖ ≤ C := by
  rw [ev,ev,project_mean s hf.int,project_mean s hg.int]
  exact (hf.reduce s).ev_sub (hg.reduce s) he

lemma Mom.ip_diff (hf : Mom (law K) 2 F A) (hg : Mom (law K) 2 G B)
    (hh : Mom (law K) 2 H C) (hj : Mom (law K) 2 J D)
    {M N : ℝ} (hf' : Mom (law K) 2 (fun x => F x-H x) M)
    (hg' : Mom (law K) 2 (fun x => G x-J x) N) :
    ‖ip F G-ip H J‖ ≤ M*B + C*N :=
  (hf.mul (p := 1) hg.conj).ev_sub (hh.mul (p := 1) hj.conj)
    (hf'.product_sub (n := 1) hg' hh hg)

lemma corr_ev (s : Finset ℕ) (hf : Mom (law K) 4 F A) (hg : Mom (law K) 4 G B) :
    corr s F G = ev (depart s F G) := by
  have hx := (hf.mul_one hg.conj).reduce s
  have hy := (hf.reduce s).mul_one (hg.reduce s).conj
  unfold corr ip ev depart
  rw [project_mean s (show Integrable (paired F G) _ from (hf.mul_one hg.conj).int)]
  exact (integral_sub hx.int hy.int).symm

lemma ip_swap (F G : X K → ℂ) : ip G F = conj (ip F G) := by
  rw [ip,ip,ev,ev,← integral_conj]
  simp [paired,mul_comm]

lemma corr_swap (s : Finset ℕ) (F G : X K → ℂ) : ‖corr s G F‖ = ‖corr s F G‖ := by
  rw [corr,corr,ip_swap F G,ip_swap (project s F) (project s G),← map_sub,Complex.norm_conj]

lemma Mom.short (h : Mom (law K) 4 F A) : Mom (law K) 2 F A :=
  h.smaller (by decide) (by decide)
end Osc
end
end PartMomentCost

section PartTransfer
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S T : Spec K} {b : Base} {j k l v : ℝ} {a c : ℤ} {f g : ℂ → ℂ}

def Spec.correlation (S : Spec K) (j k : ℝ) (f g : ℂ → ℂ) :=
  corr S.g.body (S.reader j f) (S.reader k g)

lemma Bench.ip_error (h : Bench S b j) (h' : Bench S b k)
    (hf : Weigh j l f) (hg : Weigh k l g) (hl : l ≤ b.w 3000000)
    (ha : Level S b v a) {w : ℝ} (hc : Level S b w c) :
    ‖ip (S.reader j f) (S.reader k g) -
      ip (S.smooth b j v f) (S.smooth b k w g)‖ ≤ b.w (-390000000) := by
  have hm := (h.reader hf).short.ip_diff (h'.reader hg).short
    (h.smooth hf hl ha).short (h'.smooth hg hl hc).short
    (h.error hf hl ha).short (h'.error hg hl hc).short
  rw [b.prod,b.prod] at hm
  exact hm.trans (b.add (by decide) (by decide))

lemma Bench.corr_error (h : Bench S b j) (h' : Bench S b k)
    (hf : Weigh j l f) (hg : Weigh k l g) (hl : l ≤ b.w 3000000)
    (ha : Level S b j a) (hc : Level S b k c) :
    ‖S.correlation j k f g -
      corr S.g.body (S.smooth b j j f) (S.smooth b k k g)‖ ≤ b.w (-380000000) := by
  have hm := (h.mean hf).short.ip_diff (h'.mean hg).short
    ((h.smooth hf hl ha).reduce S.g.body).short ((h'.smooth hg hl hc).reduce S.g.body).short
    (h.mean_error hf hl ha).short (h'.mean_error hg hl hc).short
  rw [b.prod,b.prod] at hm
  rw [Spec.correlation,corr,corr,sub_sub_sub_comm]
  exact b.lift_sub (h.ip_error h' hf hg hl ha hc) (hm.trans (b.add (k := -390000000)
    (by decide) (by decide))) (by decide) (by decide)

lemma Bench.corr_size (h : Bench S b j) (h' : Bench S b k)
    (hf : Weigh j l f) (hg : Weigh k l g) :
    ‖S.correlation j k f g‖ ≤ b.w 7 := by
  have hv := (h.reader hf).mul_one (h'.reader hg).conj
  have hx := (h.mean hf).mul_one (h'.mean hg).conj
  exact b.lift_sub (hv.mean.trans_eq (b.prod _ _))
    (hx.mean.trans_eq (b.prod _ _)) le_rfl le_rfl

lemma Bench.mean_diff (h : Bench S b j) (h' : Bench T b j) (hf : Weigh j l f)
    (hl : l ≤ b.w 3000000) (ha : Level S b j 525000) (hc : Level T b j 525000) :
    Mom (law K) 2 (fun x => S.mean j f x - T.mean j f x) (b.w (-610000)) :=
  (h.mean_error hf hl ha).short.thru (h.exchange h' hf ha hc)
    (h'.mean_error hf hl hc).short (by decide) (by decide) (by decide)

lemma Bench.diagonal (h : Bench S b j) (h' : Bench T b j) (hf : Weigh j l f)
    (hl : l ≤ b.w 3000000) (ha : Level S b j 525000) (hc : Level T b j 525000) :
    ‖ev (S.reader j f)-ev (T.reader j f)‖ ≤ b.w (-610000) := by
  rw [ev,ev,project_mean S.g.body (h.reader hf).int,project_mean T.g.body (h'.reader hf).int]
  exact (h.mean hf).ev_sub (h'.mean hf) (h.mean_diff h' hf hl ha hc)
end Osc
end
end PartTransfer

section PartTruePair
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S T : Spec K} {b : Base} {j k l : ℝ} {a c m u : ℤ} {f g : ℂ → ℂ}

lemma Bench.near_ip (h : Bench S b j) (g₁ : Bench S b k)
    (h' : Bench T b j) (g₂ : Bench T b k)
    (hf : Weigh j l f) (hg : Weigh k l g) (hu : l ≤ b.w 3000000)
    (hl : Level S b j 525000) (hk : Level S b k 525000)
    (hl' : Level T b j 525000) (hk' : Level T b k 525000) (hd : |k-j| ≤ b.w 1000) :
    ‖ip (S.reader j f) (S.reader k g) - ip (T.reader j f) (T.reader k g)‖ ≤
      b.w (-490000) := by
  refine b.thru (h.ip_error g₁ hf hg hu hl hl) ?_ (h'.ip_error g₂ hf hg hu hl' hl')
    (j := -500000) (by decide) (by decide) (by decide)
  have h₁ := (h.smooth hf hu hl).mul_one (g₁.smooth hg hu hl).conj
  have h₂ := (h'.smooth hf hu hl').mul_one (g₂.smooth hg hu hl').conj
  rw [ip,ip,ev,ev,project_mean S.g.body (show Integrable (paired _ _) _ from h₁.int),
    project_mean T.g.body (show Integrable (paired _ _) _ from h₂.int)]
  exact (h₁.reduce S.g.body).ev_sub (h₂.reduce T.g.body)
    (h.exchangeTwo g₁ h' g₂ hf hg hl hk hl' hk' hd)

lemma Bench.near (h : Bench S b j) (g₁ : Bench S b k)
    (h' : Bench T b j) (g₂ : Bench T b k)
    (hf : Weigh j l f) (hg : Weigh k l g) (hu : l ≤ b.w 3000000)
    (hl : Level S b j 525000) (hk : Level S b k 525000)
    (hl' : Level T b j 525000) (hk' : Level T b k 525000) (hd : |k-j| ≤ b.w 1000) :
    ‖S.correlation j k f g-T.correlation j k f g‖ ≤ b.w (-480000) := by
  have ht := (h.mean hf).short.ip_diff (g₁.mean hg).short (h'.mean hf).short
    (g₂.mean hg).short (h.mean_diff h' hf hu hl hl') (g₁.mean_diff g₂ hg hu hk hk')
  rw [b.prod,b.prod] at ht
  rw [Spec.correlation,Spec.correlation,corr,corr,sub_sub_sub_comm]
  exact b.lift_sub (h.near_ip g₁ h' g₂ hf hg hu hl hk hl' hk' hd)
    (ht.trans (b.add (k := -600000) (by decide) (by decide))) (by decide) (by decide)

lemma Bench.far (h : Bench S b j) (h' : Bench S b k) (hf : Weigh j l f)
    (hg : Weigh k l g) (hu : l ≤ b.w 3000000) (hl : Level S b j a) (hk : Level S b k c)
    (hd : Apart b K j k a c m) (hs : u = 0 ∨ a = 525000 ∧ u = 650000) :
    ‖S.correlation j k f g‖ ≤ b.w (410-m-min m u) := by
  have he := (h.apart h' hf hg hl hk hd hs).mean
  have hc := h.corr_error h' hf hg hu hl hk
  have ht := corr_ev S.g.body (h.smooth hf hu hl) (h'.smooth hg hu hk)
  rw [ht] at hc
  have hm := hd.small
  have ha := hl.lo
  exact (norm_le_norm_sub_add _ _).trans (b.add_le hc he (by omega) (by omega))
end Osc
end
end PartTruePair

section PartAimLip
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j k q : ℝ} {a i : ℤ}

lemma aim_eq (j : ℝ) (p : Ray) (r : ℝ) :
    Osc.aim j p r = (cis (horiz p*r)+cis (-(horiz p*r)))*Osc.plain j p := by
  simp [aim,plain,Jet.dot,balanced,Jet.plus,token,solo]

lemma aim_le (j : ℝ) (p : Ray) (r : ℝ) : ‖Osc.aim j p r‖ ≤ 2*‖Osc.plain j p‖ := by
  rw [aim_eq,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_add_le _ _).trans (by rw [cis_norm,cis_norm];norm_num)

lemma aim_lip (j : ℝ) (p : Ray) (r s : ℝ) :
    ‖Osc.aim j p r-Osc.aim j p s‖ ≤ (2*(‖Osc.plain j p‖*|horiz p|))*|r-s| := by
  rw [aim_eq,aim_eq,← sub_mul,norm_mul,add_sub_add_comm]
  apply (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (cis_lip _ _) (cis_lip _ _))) (norm_nonneg _)).trans_eq
  rw [neg_sub_neg,abs_sub_comm (horiz p*s),← mul_sub,abs_mul];ring

lemma Tip.slope (h : Tip S b j a p q) :
    ‖Osc.plain j p‖*(1+|horiz p|) ≤ b.w 250*slow (horiz p) := by
  let s := zoom b q h.cost.peak.nn
  have he : s.y = 1+q := rfl
  have hb := h.buffered he
  have hh := (normal_box (s.one_le (by decide)) hb.norm le_rfl).lt
  have hg := Scale.alone_gain (s := s) h.cost.peak he.ge
  have hp : 1+|horiz p| ≤ s.y := (add_le_add le_rfl (signal_horiz h.cost.peak)).trans_eq he.symm
  have ht := s.timesL b.w2 (s.timesPow le_rfl (s.nn 20 2) 2) (sq_nonneg _)
  apply (mul_le_mul hh hp (by positivity) ((norm_nonneg _).trans hh)).trans
  rw [mul_right_comm]
  exact hb.left.absorb.save h.armed.toRich (s.times ht s.w1.ge s.y_pos.le) hg
    (mul_nonneg (by positivity) s.y_pos.le) (by decide) (by decide)

lemma Tip.aim_move (h : Tip S b j a p q)
    (hh : Mom (law K) 8 (fun x => S.bias b j x-S.bias b k x) (b.w i)) :
    Mom (law K) 2 (fun x => Osc.aim j p (S.bias b j x)-Osc.aim j p (S.bias b k x))
      (b.w (i+251)*soft p) := by
  have he (k : ℝ) : Continuous (fun x => Osc.aim j p (S.bias b k x)) := by
    simp only [aim_eq]
    exact ((cis_cont.comp (continuous_const.mul (S.bias_ct b k))).add
      (cis_cont.comp (continuous_const.mul (S.bias_ct b k)).neg)).mul continuous_const
  have hx := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show |horiz p| ≤ 1+|horiz p| from le_add_of_nonneg_left zero_le_one) (norm_nonneg (Osc.plain j p)))
    (by norm_num : (0:ℝ) ≤ 2))
  have hu : 2*(‖Osc.plain j p‖*|horiz p|) ≤ b.w 251*soft p := by
    apply hx.trans
    apply (mul_le_mul b.w2 h.slope (by positivity) (b.nn _)).trans
    rw [← mul_assoc,b.prod]
    exact mul_le_mul_of_nonneg_left (soft_ge _) (b.nn _)
  apply ((hh.smaller (by decide : 1 ≤ 2) (by decide)).to_norm.scale_major
    (by positivity : 0 ≤ 2*(‖Osc.plain j p‖*|horiz p|))
    ((he j).sub (he k)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => aim_lip j p _ _))).weak
  exact (mul_le_mul_of_nonneg_right hu (b.nn _)).trans_eq
    (by rw [mul_comm _ (b.w i),← mul_assoc,b.prod])
end Osc
end
end PartAimLip

section PartShiftBell
noncomputable section
namespace Osc
open Complex

def halfStep (l : ℝ) := Real.pi/l
def little (j l : ℝ) (z : ℂ) := localBell j z * taper l z * tone l z

variable {T l : ℝ}
lemma half_le (hl : 2 ≤ l) : |halfStep l| ≤ 2 := by
  rw [halfStep,abs_of_pos (div_pos Real.pi_pos (by linarith)),div_le_iff₀ (by linarith)]
  linarith [Real.pi_lt_four]

lemma tone_step (hl : 1 ≤ l) (z : ℂ) : tone l (z+halfStep l) = -tone l z := by
  have he : (l:ℂ)*halfStep l = Real.pi := by
    exact_mod_cast (show l * halfStep l = Real.pi by
      rw [halfStep,mul_div_cancel₀ _ (by linarith : l ≠ 0)])
  rw [tone,mul_add,Complex.exp_add,mul_assoc I (l:ℂ) (halfStep l:ℂ),he,mul_comm I (Real.pi:ℂ),
    Complex.exp_pi_mul_I,mul_neg_one];rfl

lemma little_bright (j : ℝ) (hl : 1 ≤ l) : Bright l (little j l) 4000 :=
  (((Bright.of_mild hl (localBell_mild j)).mul (bright_taper hl)).mul
    (bright_tone hl)).weaken (by linarith) (by norm_num)

lemma little_bar (j : ℝ) (hl : 1 ≤ l) (z : ℂ) :
    barD (little j l) z = (edge (z.re-j)*taper l z +
      localBell j z*(I*l*(cutSlope (l*z.im):ℂ)))*tone l z := by
  have h := (localBell_mild j).sm.differentiable one_ne_zero z
  have g := (bright_taper hl).sm.differentiable one_ne_zero z
  have e := (bright_tone hl).sm.differentiable one_ne_zero z
  unfold little
  have hh : DifferentiableAt ℝ (fun z => localBell j z * taper l z) z := h.mul g
  rw [barD_mul hh e,barD_mul h g,tone_bar,Pi.zero_apply,mul_zero,add_zero,
    localBell_bar,taper_bar hl]

lemma little_step (j : ℝ) (hl : 1 ≤ l) (z : ℂ) :
    little (j+halfStep l) l (z+halfStep l) = -little j l z ∧
    barD (little (j+halfStep l) l) (z+halfStep l) = -barD (little j l) z := by
  rw [little_bar _ hl,little_bar _ hl]
  simp [little,tone_step hl,localBell,taper]

lemma window_bar (j : ℝ) (ht : 1 ≤ T) (hl : 1 ≤ l) (z : ℂ) :
    barD (piece j T l) z = barD (wideBell T) z*little j l z +
      wideBell T z * barD (little j l) z := by
  have he : piece j T l = fun z => wideBell T z*little j l z := by
    funext w;unfold piece flat wideBell little localBell taper;ring
  rw [he,barD_mul ((wideBell_mild ht).sm.differentiable one_ne_zero z)
    ((little_bright j hl).sm.differentiable one_ne_zero z)]
end Osc
end
end PartShiftBell

section PartShiftPrice
noncomputable section
namespace Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j t : ℝ} {a i e : ℤ}

lemma soft_move (t : ℝ) (p : Ray) : soft (move t p) = soft p := rfl

lemma Point.jump_size (h : Point S b p) (hl : Level S b j a) (ht : p.1 ∈ tile j 4) :
    Mom (law K) 2 (S.jump j p) (b.w 256*soft p) := by
  have hh := h.flip.size hl ht
  rw [soft_flip] at hh
  exact ((h.size hl ht).sub hh).weak (b.pair (soft_pos _).le le_rfl le_rfl)

lemma Point.jump_move (h : Point S b p) (h' : Point S b (move t p))
    (hl : Level S b j a) (hl' : Level S b (j+t) a)
    (ht : p.1 ∈ tile j 4) (hr : Mom (law K) 8
      (fun x => S.bias b j x - S.bias b (j+t) x) (b.w i))
    (he : a-2340000+2 ≤ e) (hi : i+253 ≤ e) :
    Mom (law K) 2 (fun x => S.jump j p x - S.jump (j+t) (move t p) x)
      (b.w e * soft p) := by
  by_cases hp : Lite b p
  · have ha := h.aim hl ht hp
    have hb := h'.aim hl' ((move_tile t j p.1).mpr ht) hp
    simp only [move_aim,soft_move] at hb
    obtain ⟨q,hq⟩ := (h.spot hp).tip hl ht
    have hc := hq.aim_move hr
    exact (ha.link hc (soft_pos _).le (k := e-1) (by omega) (by omega)).parallel hb
      (soft_pos _).le (by omega) (by omega)
  have hx := hl.lo
  exact ((h.jump_tail hl hp).sub (h'.jump_tail hl' hp)).weak
    (b.pair (soft_pos _).le (by omega) (by omega))
end Osc
end
end PartShiftPrice

section PartShiftFace
noncomputable section
namespace Osc
open Complex
variable {T l : ℝ} {b : Base}
lemma wide_dist (ht : 1 ≤ T) (hl : 2 ≤ l) (z : ℂ) :
    ‖wideBell T z - wideBell T (z+halfStep l)‖ ≤ 8/T := by
  rw [wideBell,wideBell,← ofReal_sub,norm_real,Real.norm_eq_abs,add_re,ofReal_re]
  apply (bell_lip _ _).trans
  rw [← sub_div,sub_add_cancel_left,abs_div,abs_neg,abs_of_pos (by linarith : 0 < T),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [half_le hl]) (by linarith)

lemma wide_diff (ht : 1 ≤ T) (z w : ℂ) :
    ‖barD (wideBell T) z-barD (wideBell T) w‖ ≤ 4/T := by
  rw [wideBell_bar,wideBell_bar,← sub_div,norm_div,← ofReal_sub,norm_real,Real.norm_eq_abs,
    norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < T)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [edge_abs (z.re/T),edge_abs (w.re/T)])) (by linarith)

lemma bar_step (ht : 1 ≤ T) (hl : 2 ≤ l) (j : ℝ) (z : ℂ) :
    ‖barD (piece j T l) z + barD (piece (j+halfStep l) T l) (z+halfStep l)‖ ≤
      (100000/T)*strip l z := by
  by_cases hz : z ∈ band l
  · have h₀ : 1 ≤ l := by linarith
    have hu := little_bright j h₀
    rw [window_bar _ ht h₀,window_bar _ ht h₀,(little_step j h₀ z).1,
      (little_step j h₀ z).2,mul_neg,mul_neg,add_add_add_comm,← sub_eq_add_neg,← sub_eq_add_neg,
      ← sub_mul,← sub_mul,strip_on hz]
    apply (Jet.bound_add (Jet.bound_mul (wide_diff ht _ _) (hu.val z hz))
      (Jet.bound_mul (wide_dist ht hl z) (hu.slope z hz))).trans
    field_simp
    linarith
  have hx : z+halfStep l ∉ band l := by simpa [band] using hz
  have h₁ := (weigh_piece j ht hl).sharp z
  have h₂ := (weigh_piece (j+halfStep l) ht hl).sharp (z+halfStep l)
  rw [strip_off hz,mul_zero] at h₁ ⊢
  rw [strip_off hx,mul_zero] at h₂
  exact (Jet.bound_add h₁ h₂).trans_eq (add_zero _)

lemma move_front (ht : 1 ≤ T) (hl : 2 ≤ l) (j : ℝ) (p : Ray) :
    ‖Osc.front (piece j T l) p + Osc.front (piece (j+halfStep l) T l) (move (halfStep l) p)‖ ≤
      frontCost/T * basic l 1 p := by
  have hm := mass_pos
  have hn := zero_lt_one.trans_le ht
  have hp := (strip_bound (zero_le_two.trans hl) p.1).1
  simp only [front,move,← add_mul,← add_div,← neg_add,norm_mul,norm_div,norm_neg,
    norm_real,Real.norm_eq_abs,abs_of_pos hm]
  apply (mul_le_mul (div_le_div_of_nonneg_right (bar_step ht hl j p.1) hm.le)
    (spear_le _) (norm_nonneg _) (by positivity)).trans
  rw [frontCost,basic,growth,pow_one]
  field_simp
  nlinarith [mul_nonneg hp (norm_nonneg p.2.2)]

lemma Fund.move_front (h : Fund b) (ht : 1 ≤ T) (hl : 2 ≤ l) (j : ℝ) (p : Ray)
    (hb : b.w 2300000 ≤ T) :
    ‖Osc.front (piece j T l) p + Osc.front (piece (j+halfStep l) T l) (move (halfStep l) p)‖ ≤
      b.w (-2299999) * basic l 1 p := by
  apply (Osc.move_front ht hl j p).trans
  exact mul_le_mul_of_nonneg_right ((div_le_div₀ (b.nn _) h.face (b.p _) hb).trans_eq
    (b.div _ _)) (basic_nn (zero_le_two.trans hl) ..)
end Osc
end
end PartShiftFace

section PartShifted
noncomputable section
namespace Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j T l : ℝ} {a i e : ℤ}

lemma Mom.join_faces {A : Type} [MeasurableSpace A] {μ : Measure A} {n : ℕ}
    {F G : A → ℂ} {u v : ℂ} {U V : ℝ}
    (h : Mom μ n (fun x => u*(F x-G x)) U) (g : Mom μ n (fun x => (u+v)*G x) V) :
    Mom μ n (fun x => u*F x + v*G x) (U+V) := by
  convert h.add g using 1
  funext x;ring

lemma Bench.half (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T)
    (hj : Level S b j a) (hk : Level S b (j+halfStep l) a)
    (hr : Mom (law K) 8 (fun x => S.bias b j x - S.bias b (j+halfStep l) x) (b.w i))
    (he : a-2340000+2 ≤ e) (hi : i+253 ≤ e) (he' : -2000000 ≤ e) :
    let k := j+halfStep l
    Mom (law K) 2 (fun x => S.focus b j j (piece j T l) x + S.focus b k k (piece k T l) x)
      (b.w (e+30)) := by
  let k := j+halfStep l
  let m := move (halfStep l)
  let f := piece j T l
  let g := piece k T l
  have hf := weigh_piece j ht hl
  have hg := weigh_piece k ht hl
  have hm := move_mp j (horizon b) (halfStep l)
  have ha := h.cell.jump hf b
  have hc := (h'.cell.jump hg b).shift hm
  have hh : Mom (law K) 2 (fun x =>
      (S.focus b j j f x+S.focus b j j f x)+(S.focus b k k g x+S.focus b k k g x))
      (b.w (e+30)) := by
    refine (h.fund.single hl j).apply (ha.plus hc) (by decide) (i := e+3) ?_ (by omega)
    filter_upwards [h.ae,hm.quasiMeasurePreserving.ae h'.ae] with p hp hp'
    have hw := hp.1.jump_move hp'.1 hj hk hp.2 hr he hi
    have hs := hp'.1.jump_size hk hp'.2
    rw [soft_move] at hs
    have h₁ := hw.face (h.fund.front hf p) (soft_basic l p)
    have h₂ := hs.face (h.fund.move_front ht hl j p hb) (soft_basic l p)
    exact (h₁.join_faces h₂).weak (b.pair (alone_nn (zero_le_two.trans hl) _ _) (by omega) (by omega))
  dsimp only
  apply Mom.halve
  convert hh using 1
  funext x
  exact add_add_add_comm _ _ _ _
end Osc
end
end PartShifted
