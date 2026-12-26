import Conjectures.TriangleLogSaving.Br01.Z28Reflect
import Conjectures.TriangleLogSaving.Br01.Z23GramTame

section PartOffset
noncomputable section
namespace Osc
open MeasureTheory Filter Jet

def weightJet (d : Draw) : Jet := ⟨1,d.2.1,d.2.2,d.2.1*d.2.2⟩
lemma weight_tint (d : Draw) : token d = (weightJet d).tint (cis d.1) := by simp [weightJet,token,tint]

structure Offset {X : Type} [MeasurableSpace X] (μ : Measure X) (d : X → Draw) (B : ℝ) : Prop where
  ge : 1 ≤ B
  m : AEStronglyMeasurable (fun x => (d x).1) μ
  y : Mom μ 8 (fun x => (d x).2.1) B
  z : Mom μ 8 (fun x => (d x).2.2) B

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {d e : X → Draw} {B D : ℝ}

lemma Offset.bare (hd : Offset μ d B) : Cloud μ 4 (fun x => weightJet (d x)) (B^2) := by
  have hh : B ≤ B^2 := by nlinarith [hd.ge]
  exact ⟨Mom.const (by decide) (norm_one.trans_le (hd.ge.trans hh)),
    (hd.y.weak hh).smaller (by decide) (by decide),(hd.z.weak hh).smaller (by decide) (by decide),
    (hd.y.mul hd.z).weak (by rw [pow_two])⟩

lemma Offset.tok (hd : Offset μ d B) : Cloud μ 2 (fun x => token (d x)) (B^2) := by
  simp_rw [weight_tint]
  exact (hd.bare.scale (Mom.cis_unit (by decide) hd.m)).weak (mul_one _).le

lemma Offset.bare_diff (hd : Offset μ d B) (he : Offset μ e B)
    (hy : Mom μ 8 (fun x => (d x).2.1-(e x).2.1) D)
    (hz : Mom μ 8 (fun x => (d x).2.2-(e x).2.2) D) :
    Cloud μ 4 (fun x => (weightJet (d x)).diff (weightJet (e x))) (2*B*D) := by
  have hn := hy.nn;have hb := hd.ge
  have hh : D ≤ 2*B*D := by nlinarith
  refine ⟨Mom.const (by decide) (show ‖(1:ℂ)-1‖ ≤ 2*B*D by simpa using hn.trans hh),
    (hy.weak hh).smaller (by decide) (by decide),(hz.weak hh).smaller (by decide) (by decide),?_⟩
  have hv := (hy.mul (p := 4) hd.z).add (he.y.mul hz)
  convert hv.weak (le_of_eq (by ring : D*B+B*D=2*B*D)) using 1
  ext1 x; simp only [weightJet,diff];ring

lemma Offset.tok_diff (hd : Offset μ d B) (he : Offset μ e B)
    (hs : Mom μ 4 (fun x => (d x).1-(e x).1) D)
    (hy : Mom μ 8 (fun x => (d x).2.1-(e x).2.1) D)
    (hz : Mom μ 8 (fun x => (d x).2.2-(e x).2.2) D) :
    Cloud μ 2 (fun x => (token (d x)).diff (token (e x))) (3*B^2*D) := by
  simp_rw [weight_tint,tint_diff]
  have hn := hs.nn
  apply (((hd.bare_diff he hy hz).scale (Mom.cis_unit (by decide) hd.m)).add
    (he.bare.scale (Mom.cis_diff hd.m he.m hs))).weak
  linarith only [mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith [hd.ge]) hn]
end Osc
end
end PartOffset

section PartMask
noncomputable section
namespace Osc
open Band
variable {j s P l x y : ℝ} {p q : Ray}

def mask (j : ℝ) (p q : Ray) :=
  slow (horiz p) / slow (horiz q) * fade (horiz q - horiz p) *
    fade (travel j q - travel j p)

lemma mask_pos (j : ℝ) (p q : Ray) : 0 < mask j p q :=
  mul_pos (mul_pos (div_pos (slow_pos _) (slow_pos _)) (fade_pos _)) (fade_pos _)

lemma joint_mask (n : ℕ) (p q : Ray) :
    joint l n j p q = basic l n p * basic l n q * mask j p q := by
  unfold joint mask;ring

lemma slow_gain (hs : Peak (signal j p) s) : 1 ≤ slow (horiz p)*(1+s) := by
  rw [slow,le_inv_mul_iff₀ (by positivity),mul_one]
  linarith [signal_horiz hs]

lemma slow_ratio (he : |y-x| ≤ s) : 1 ≤ slow x/slow y * (1+s) := by
  rw [slow,slow,div_inv_eq_mul,mul_assoc,le_inv_mul_iff₀ (by positivity),mul_one]
  have ht : |x| ≤ |y-x|+|y| := by
    simpa [abs_sub_comm x y] using abs_add_le (x-y) y
  nlinarith [abs_nonneg (y-x),abs_nonneg y]

lemma fade_gain (hs : |x| ≤ s) : 1 ≤ fade x*(1+s)^2 := by
  rw [fade,le_inv_mul_iff₀ (by positivity),mul_one]
  nlinarith [abs_nonneg x,sq_abs x,pow_le_pow_left₀ (abs_nonneg _) hs 2]

lemma mask_gain (hs : Cost (interfer j p q) P s) :
    1 ≤ mask j p q * (P^2*(1+s)^5) := by
  have he := interfer_horiz hs.peak
  have hp : 0 ≤ s := hs.peak.nn
  have hh : 1 ≤ P := hs.large
  have ht := fade_gain ((interfer_travel hs).trans
    (show P*s ≤ P*(1+s) by nlinarith))
  have hu := fade_gain ((interfer_travel hs).trans
    (show P*s ≤ P*(1+s)-1 by nlinarith))
  rw [add_sub_cancel] at hu
  exact (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (slow_ratio he) (fade_gain he)) hu).trans_eq
      (by unfold mask; ring)

lemma prod_gain (p : Ray) (n m : ℕ) :
    basic l (n+m) p = basic l n p * growth m p.2.2 := by
  rw [basic,basic,growth,growth,growth,pow_add,mul_assoc]
end Osc
end
end PartMask

section PartTransport
noncomputable section
namespace Osc
open Jet MeasureTheory
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {a : X → Jet} {J : Jet}
    {s : Scale} {i j k l u w : ℤ} {U M V : ℝ} {n : ℕ}

lemma Shield.min {W : ℝ} (h : Shield s V i) (g : Shield s W i) : Shield s (min V W) i := by
  rcases le_total V W with h'|h'
  · rwa [min_eq_left h']
  rwa [min_eq_right h']

lemma Cloud.pay (h : Cloud μ p a U) (hr : Rich s.b) (hu : U ≤ s.w u 4)
    (hs : Shield s V i) (hg : 1 ≤ M*s.w w 5)
    (hb : Box J (10*(s.w j 2)^2*(s.w k 2)^n*Real.exp (-V))) (hn : n ≤ 2)
    (he : 4+2*j+k*n+u+w+17*i ≤ l) :
    Cloud μ p (fun x => (a x).dot J) (s.b.w l * M) := by
  apply (h.dot hb).weak
  rw [mul_assoc _ (Real.exp _) U, mul_comm (Real.exp _) U,← mul_assoc,← mul_assoc,mul_assoc 4 _ U]
  have h₁ := s.timesPow le_rfl (s.nn j 2) 2
  have h₂ := s.timesPow le_rfl (s.nn k 2) n
  have h₃ := s.timesL (hr.num (show (10:ℝ) ≤ 10^80 by norm_num)) h₁ (sq_nonneg _)
  have h₄ := s.times h₃ h₂ (pow_nonneg (s.nn _ _) _)
  have h₅ := s.times h₄ hu h.p.nn
  have ht := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10)
    (sq_nonneg (s.w j 2))) (pow_nonneg (s.nn k 2) n)) h.p.nn
  have h₆ := s.timesL (hr.num (show (4:ℝ) ≤ 10^80 by norm_num)) h₅ ht
  apply hs.absorb.save hr h₆ hg (mul_nonneg (by norm_num) ht) (by omega)
  have hh : i * ((2*2+2*n+4+5:ℕ):ℤ) ≤ i*17 :=
    mul_le_mul_of_nonneg_left (by omega) hs.pos
  push_cast at hh ⊢
  linarith only [hh,he]

lemma Cloud.lower (h : Cloud μ p a U) (hr : Rich s.b) (hu : U ≤ s.w u 4)
    {v : Cov} (hs : Shield s v.1 i) (hg : 1 ≤ M*s.w w 5) (hj : 0 ≤ j)
    (hv : ‖v‖ ≤ s.w j 2) (he : 4+2*j+u+w+17*i ≤ l) :
    Cloud μ p (fun x => (a x).dot (normal v)) (s.b.w l * M) := by
  refine h.pay (k := 0) (n := 0) (j := j) hr hu hs hg ?_ (by decide) (by simpa)
  rw [pow_zero,mul_one]
  apply (normal_box (s.one_le hj) hv le_rfl).weak
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

lemma Cloud.first (h : Cloud μ p a U) (hr : Rich s.b) (hu : U ≤ s.w u 4)
    {v z : Cov} (hp : Buffer s v z i j k) (hg : 1 ≤ M*s.w w 5) (hj : 0 ≤ j)
    (he : 4+2*j+k+u+w+17*i ≤ l) :
    Cloud μ p (fun x => (a x).dot ((normal z).diff (normal v))) (s.b.w l * M) := by
  refine h.pay (k := k) (n := 1) (j := j) hr hu (hp.left.min hp.right) hg ?_ (by decide) (by simpa)
  rw [pow_one]
  apply (normal_diff (s.one_le hj) hp.norm hp.norm' (min_le_left _ _) (min_le_right _ _) hp.error).weak
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_right _ (s.nn _ _)
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)


lemma Cloud.second (h : Cloud μ p a U) (hr : Rich s.b) (hu : U ≤ s.w u 4)
    {v e : Cov} (hp : Buffer s v (v+e) i j k) (hm : Buffer s v (v-e) i j k)
    (hg : 1 ≤ M*s.w w 5) (hj : 0 ≤ j)
    (he : 4+2*j+2*k+u+w+17*i ≤ l) :
    Cloud μ p (fun x => (a x).dot (Jet.second (normal (v+e)) (normal v) (normal (v-e))))
      (s.b.w l * M) := by
  refine h.pay (k := k) (n := 2) (j := j) hr hu ((hm.right.min hp.left).min hp.right) hg
    ?_ le_rfl (by push_cast;linarith only [he])
  exact normal_second (s.one_le hj) hp.norm hm.norm' hp.norm'
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (min_le_right _ _) (by simpa using hp.error)

lemma Scale.gain {A : ℝ} {n : ℕ} (h : 1 ≤ A*s.w u n) (hw : u ≤ w) (hn : n ≤ 5) :
    1 ≤ A*s.w w 5 := by
  have ht : 0 ≤ A := by
    by_contra! hh;linarith [mul_neg_of_neg_of_pos hh (s.pos u n)]
  exact h.trans (mul_le_mul_of_nonneg_left (s.le hw hn) ht)

lemma Scale.alone_gain {j q : ℝ} {r : Ray} (hs : Peak (signal j r) q) (hy : 1+q ≤ s.y) :
    1 ≤ slow (horiz r)*s.w 0 5 := by
  refine Scale.gain (u := 0) (n := 1) ?_ le_rfl (by decide)
  rw [s.w1]
  exact (slow_gain hs).trans (mul_le_mul_of_nonneg_left hy (slow_pos _).le)


lemma Scale.pair_gain {j q v : ℝ} {r p : Ray} (hs : Band.Cost (interfer j r p) v q)
    (hv : v ≤ s.b.w 4005) (hy : 1+q ≤ s.y) : 1 ≤ mask j r p*s.w 8010 5 := by
  have he := pow_le_pow_left₀ (zero_le_one.trans hs.large) hv 2
  rw [s.b.pow] at he
  exact (mask_gain hs).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul he (pow_le_pow_left₀ (by linarith [hs.peak.nn]) hy 5) (by have := hs.peak.nn;positivity)
      (s.b.nn _)) (mask_pos _ _ _).le)

lemma Scale.far_gain {j q k v : ℝ} {r p : Ray} (hs : Peak (signal j r) q)
    (ht : Peak (signal k p) v) (hy : 1+q+v ≤ s.y) :
    1 ≤ slow (horiz r)*slow (horiz p)*s.w 0 5 := by
  have hu := one_le_mul_of_one_le_of_one_le (slow_gain hs) (slow_gain ht)
  rw [mul_mul_mul_comm] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (mul_pos (slow_pos _) (slow_pos _)).le)
  have h₁ : 1+q ≤ s.y := by linarith [ht.nn]
  have h₂ : 1+v ≤ s.y := by linarith [hs.nn]
  apply (mul_le_mul h₁ h₂ (by linarith [ht.nn]) s.y_pos.le).trans
  rw [← sq,Scale.w,s.b.w0,one_mul]
  exact pow_le_pow_right₀ s.ge (by decide)
end Osc
end
end PartTransport

section PartQuote
noncomputable section
namespace Osc
open Jet MeasureTheory

def gaussian (d : Draw) (v : Cov) := (token d).dot (normal v)
def connected (d : Draw) (v w : Cov) := (gaussian d w).diff (gaussian d v)
lemma connected_eq (d : Draw) (v w : Cov) :
    connected d v w = (token d).dot ((normal w).diff (normal v)) := dot_sub _ _ _

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d e : X → Draw} {v z : Cov} {s : Scale} {i j k l u w : ℤ} {M U : ℝ}

lemma Scale.sq_le (s : Scale) : s.y^2 ≤ s.w 0 4 := by
  rw [Scale.w,s.b.w0,one_mul];exact pow_le_pow_right₀ s.ge (by decide)

lemma Scale.diff_le (hr : Rich s.b) (u : ℤ) :
    3*s.y^2*s.w u 1 ≤ s.w (u+1) 4 := by
  have ht := hr.num (show (3:ℝ) ≤ 10^80 by norm_num)
  have h : 3*s.y^2 ≤ s.w 1 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  exact (s.times h le_rfl (s.nn u 1)).trans (s.le (by omega) (by decide))

lemma Offset.lower (h : Offset μ d s.y) (hr : Rich s.b)
    (hs : Shield s v.1 i) (hg : 1 ≤ M*s.w w 5) (hj : 0 ≤ j)
    (hv : ‖v‖ ≤ s.w j 2) (he : 4+2*j+w+17*i ≤ l) :
    Cloud μ 2 (fun x => gaussian (d x) v) (s.b.w l * M) :=
  h.tok.lower hr s.sq_le hs hg hj hv (by omega)

lemma Offset.connected (h : Offset μ d s.y) (hr : Rich s.b)
    (hp : Buffer s v z i j k) (hg : 1 ≤ M*s.w w 5) (hj : 0 ≤ j)
    (he : 4+2*j+k+w+17*i ≤ l) :
    Cloud μ 2 (fun x => Osc.connected (d x) v z) (s.b.w l * M) := by
  simp_rw [connected_eq]
  exact h.tok.first hr s.sq_le hp hg hj (by omega)

lemma Cloud.combine (hr : Rich s.b)
    (h : Offset μ d s.y) (h' : Cloud μ 2 (fun x => (token (d x)).diff (token (e x))) U)
    (hu : U ≤ s.w u 4) (hp : Buffer s v z i j k)
    (hg : 1 ≤ M*s.w w 5) (hj : 0 ≤ j) (hm : 0 ≤ M)
    (he : 5+2*j+k+w+17*i ≤ l) (he' : 5+2*j+u+w+17*i ≤ l) :
    Cloud μ 2 (fun x => (gaussian (d x) z).diff (gaussian (e x) v)) (s.b.w l * M) := by
  have ha := h.connected hr hp hg hj (show 4+2*j+k+w+17*i ≤ l-1 by omega)
  have hb := h'.lower hr hu hp.left hg hj hp.norm (l := l-1) (by omega)
  have hw := (ha.add hb).weak (show _ ≤ s.b.w l*M by
    rw [← add_mul];exact mul_le_mul_of_nonneg_right (s.b.add (by omega) (by omega)) hm)
  convert hw using 1
  ext1 x
  rw [← sub_dot]
  apply Jet.ext <;> simp only [connected,gaussian,plus,diff] <;> ring
end Osc
end
end PartQuote

section PartOpposite
noncomputable section
namespace Osc
open Jet MeasureTheory

def reverseShift (d : Draw) : Draw := ⟨d.1,-d.2.1,d.2.2⟩

lemma reverse_normal (d : Draw) (v : Cov) :
    gaussian d (flipCov v) = flipJet (gaussian (reverseShift d) v) := by
  rw [gaussian,flipCov_normal]
  apply Jet.ext <;> simp [gaussian,flipJet,token,dot,reverseShift] <;> ring

lemma connected_reverse (d : Draw) (v w : Cov) :
    (connected d (flipCov v) (flipCov w)).m = -(Osc.connected (reverseShift d) v w).m := by
  rw [connected,reverse_normal,reverse_normal,flipJet_diff];rfl

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d e : X → Draw} {v z : Cov} {s : Scale} {i j k l u w : ℤ} {M : ℝ}

lemma swing_id (d e : Draw) (v z : Cov) :
    (connected d v (v+z)).m - (connected e (flipCov v) (flipCov (v-z))).m =
      ((token d).dot (second (normal (v+z)) (normal v) (normal (v-z)))).m +
      (((token (reverseShift e)).diff (token d)).dot ((normal (v-z)).diff (normal v))).m := by
  rw [connected_reverse,connected_eq,connected_eq,second,← dot_add,← sub_dot]
  simp only [diff,plus];ring

lemma Offset.swing (h : Offset μ d s.y) (h' : Offset μ (reverseShift ∘ e) s.y)
    (hr : Rich s.b) (hp : Buffer s v (v+z) i j k) (hm : Buffer s v (v-z) i j k)
    (hg : 1 ≤ M*s.w w 5) (hj : 0 ≤ j) (hM : 0 ≤ M)
    (hs : Mom μ 4 (fun x => (e x).1-(d x).1) (s.w u 1))
    (hy : Mom μ 8 (fun x => -(e x).2.1-(d x).2.1) (s.w u 1))
    (hz : Mom μ 8 (fun x => (e x).2.2-(d x).2.2) (s.w u 1))
    (he : 5+2*j+2*k+w+17*i ≤ l) (he' : 6+2*j+k+u+w+17*i ≤ l) :
    Mom μ 2 (fun x => (Osc.connected (d x) v (v+z)).m -
      (Osc.connected (e x) (flipCov v) (flipCov (v-z))).m) (s.b.w l * M) := by
  have ha := h.tok.second hr s.sq_le hp hm hg hj (l := l-1) (by omega)
  have hb := (h'.tok_diff h hs hy hz).first hr (Scale.diff_le hr u) hm hg hj (l := l-1) (by omega)
  simp_rw [swing_id]
  apply (ha.m.add hb.m).weak
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (s.b.add (by omega) (by omega)) hM

lemma Offset.zero {A : ℝ} (ha : 1 ≤ A) :
    Offset μ (fun _ => 0) A :=
  ⟨ha,aestronglyMeasurable_const,Mom.const (by decide) (norm_zero.trans_le (zero_le_one.trans ha)),
    Mom.const (by decide) (norm_zero.trans_le (zero_le_one.trans ha))⟩

lemma Offset.simple (h : Offset μ d s.y) (hr : Rich s.b) (hp : Buffer s v z i j k)
    (hg : 1 ≤ M*s.w w 5) (hj : 0 ≤ j) (hm : 0 ≤ M)
    (hs : Mom μ 4 (fun x => (d x).1) (s.w u 1))
    (hy : Mom μ 8 (fun x => (d x).2.1) (s.w u 1))
    (hz : Mom μ 8 (fun x => (d x).2.2) (s.w u 1))
    (he : 5+2*j+k+w+17*i ≤ l) (he' : 6+2*j+u+w+17*i ≤ l) :
    Cloud μ 2 (fun x => (gaussian (d x) z).diff (normal v)) (s.b.w l * M) := by
  have ha := h.tok_diff (Offset.zero s.ge) (D := s.w u 1)
    (by simpa) (by simpa) (by simpa)
  have hh := Cloud.combine hr h ha (Scale.diff_le hr u) hp hg hj hm he (l := l) (by omega)
  have ht : gaussian 0 v = normal v := by
    rw [gaussian,token_zero];apply Jet.ext <;> simp [Jet.id,dot]
  simpa only [ht] using hh
end Osc
end
end PartOpposite

section PartBalanced
noncomputable section
namespace Osc
open MeasureTheory Jet

def solo (s : ℝ) (y : ℂ) : Draw := (s,y,0)
def balanced (d : Draw) := (token d).plus (token (-d))

lemma cis_cancel (s t : ℝ) : cis s + cis (-s) - (cis t + cis (-t)) =
    (cis s-cis t)*(cis 0 - cis (-(s+t))) := by
  rw [cis_zero,mul_sub,mul_one,sub_mul,← cis_add,← cis_add,show s+ -(s+t) = -t by ring,
    show t+ -(s+t) = -s by ring];ring

lemma balance_eq (s t : ℝ) (y : ℂ) :
    (balanced (solo s y)).diff (balanced (solo t 0)) =
    ⟨(cis s-cis t)*(cis 0 - cis (-(s+t))), y*(cis s - cis (-s)),0,0⟩ := by
  apply Jet.ext <;> simp only [balanced,diff,plus,token,solo,Prod.fst_neg,Prod.snd_neg]
  · exact cis_cancel s t
  all_goals ring

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s t : X → ℝ} {y : X → ℂ} {A D : ℝ}

lemma balance_diff (hs : Mom μ 4 s A) (ht : Mom μ 4 t A) (hd : Mom μ 4 (fun x => s x-t x) D)
    (hy : Mom μ 4 y D) :
    Cloud μ 2 (fun x => (balanced (solo (s x) (y x))).diff (balanced (solo (t x) 0))) (D*(A+A)) := by
  have hn := mul_nonneg hd.nn (add_nonneg hs.nn hs.nn)
  have hm := Mom.cis_diff hs.meas ht.meas hd
  have hb := Mom.cis_diff (aestronglyMeasurable_const (b := (0:ℝ)))
    (hs.meas.add ht.meas).neg (D := A+A) (n := 4) (μ := μ) (by simpa using hs.add ht)
  have hc := Mom.cis_diff hs.meas hs.meas.neg (D := A+A) (n := 4) (by simpa using hs.add hs)
  simp_rw [balance_eq]
  exact ⟨hm.mul hb,hy.mul hc,Mom.const (by decide) (norm_zero.trans_le hn),
    Mom.const (by decide) (norm_zero.trans_le hn)⟩

lemma plus_dot (a b c : Jet) : (a.plus b).dot c = (a.dot c).plus (b.dot c) := by
  apply Jet.ext <;> simp only [plus,dot] <;> ring

lemma balance_gaussian (s : ℝ) (y : ℂ) (v : Cov) :
    ((balanced (solo s y)).dot (normal v)).l =
      (gaussian (solo s y) v).l - (gaussian (solo (-s) y) (flipCov v)).l := by
  rw [balanced,plus_dot,reverse_normal]
  simp [plus,flipJet,gaussian,reverseShift,solo,token,dot];ring
end Osc
end
end PartBalanced
