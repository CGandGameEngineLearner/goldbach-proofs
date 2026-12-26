import Conjectures.TriangleLogSaving.Br01.Z34Tip
import Conjectures.TriangleLogSaving.Br01.Z35Flips
import Conjectures.TriangleLogSaving.Br01.Z13Odds

section PartLocalClt
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p r : Ray} {j k : ℝ} {a c : ℤ}

lemma Spot.residue (h : Spot S b p) (hl : Level S b j a) :
    Mom (law K) 8 (S.residue j p) (b.w 60000000000) := by
  let s : Scale := ⟨b,1,le_rfl⟩
  have he := hl.dust h.armed h.site (h.load.trans (b.le (by decide)))
  have hr := h.armed.toReady
  have hc := hr.lone (f := S.leftCol j p) (z := s) (s.cast (h.left hl (by decide)))
  have hd := b.lift_add he (hc.trans_eq (s.w0 _)) (k := 52000000000) (by decide) (by decide)
  have ha (t : Finset ℕ) (ht : t ⊆ axes K) (hb : ∑ i ∈ t, (i:ℝ)⁻¹ ≤ S.g.debt) :=
    hr.stream (f := S.leftCol j p) (z := s) ht hb (fun i hi => s.cast
      (h.left hl (odds_mem.mp (axes_sub (ht hi))).1))
  have h₁ := ha _ S.g.left_sub S.g.left_cost
  have h₂ := ha _ S.g.right_sub S.g.right_cost
  rw [s.w0] at h₁ h₂
  exact (((Mom.const (by decide : 1 ≤ 8) hd).add h₁).add h₂).weak
    (b.add_le (b.add (k := 53000000000) (by decide) (by decide)) le_rfl (by decide) (by decide))

lemma Spot.offset (h : Spot S b p) (hl : Level S b j a) :
    Offset (law K) (S.residue j p) (b.w 60000000000) :=
  let he := h.residue hl
  ⟨b.ge (by decide),he.fst.meas,he.snd.fst,he.snd.snd⟩

lemma Spot.bridge (h : Spot S b p) (hr : Spot S b r) (hl : Level S b j a)
    (hk : Level S b k c) :
    Offset (law K) (S.bridge j k p r) (b.w 60000000000) := by
  have h₁ := h.offset hl
  have h₂ := hr.offset hk
  refine ⟨h₁.ge,?_,?_,?_⟩ <;> simp only [Spec.bridge_exp,Spec.shiftX,Spec.shiftY]
  · exact h₁.m.sub h₂.m
  · exact h₁.y
  · exact h₂.y.conj

lemma Spot.note (h : Spot S b p) (hl : Level S b j a) :
    Mom (law K) 2 (fun x => S.avgNote j p x - S.mainNote j p x) (b.w (-500000000000)) := by
  have hc := h.armed.toReady.compare (f := S.leftCol j p)
    (fun i hi => (h.left hl (odds_mem.mp (axes_sub (S.g.body_sub hi))).1).trans
      (b.le (by decide))) (h.offset hl)
  simp only [S.avgNote_eq j h.site]
  exact hc.l

lemma Spot.two (h : Spot S b p) (hr : Spot S b r) (hl : Level S b j a)
    (hk : Level S b k c) :
    Mom (law K) 2 (fun x => S.avgTwo j k p r x - S.mainTwo j k p r x)
      (b.w (-500000000000)) := by
  have hf : ∀ i ∈ S.g.body, ‖(S.leftCol j p + S.rightCol k r) i‖ ≤ b.w 60000000000 := by
    intro i hi
    have ht := (odds_mem.mp (axes_sub (S.g.body_sub hi))).1
    exact b.lift_add (h.left hl ht) (hr.right hk ht) (by decide) (by decide)
  have hc := h.armed.toReady.compare hf (h.bridge hr hl hk)
  simp only [S.avgTwo_eq j k h.site hr.site]
  exact hc.m
end Osc
end
end PartLocalClt

section PartConditional
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X)
variable {A B E : Type} [MeasurableSpace A] [MeasurableSpace B] [NormedAddCommGroup E]
    {μ : Measure A} {ν : Measure B} {n : ℕ} {V : ℝ}

lemma Mom.pull {f : B → E} {g : A → B} (h : Mom ν n f V) (hg : MeasurePreserving g μ ν) :
    Mom μ n (f ∘ g) V := by
  have hx := h.mem.comp_measurePreserving hg
  refine ⟨h.pos,hx,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_comp_measurePreserving h.meas hg,
    toReal_eLpNorm]
  exact h.le

lemma Mom.over [NormedSpace ℝ E] [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {f : A × B → E} (h : Mom (μ.prod ν) n f V) :
    Mom μ n (fun x => ∫ y, f (x,y) ∂ν) V := by
  apply Mom.from_mono h.pos h.nn h.int.integral_prod_left.aestronglyMeasurable
    h.power_int.integral_prod_left
  · filter_upwards [h.power_int.prod_right_ae,h.int.prod_right_ae] with x hx hy
    simpa using integral_power h.pos hy.aestronglyMeasurable hx
  rw [← integral_prod _ h.power_int]
  exact h.power

variable {K : ℕ}
lemma renew_mp (s : Finset ℕ) : MeasurePreserving (Function.uncurry (renew (K := K) s))
    ((law K).prod (law K)) (law K) := choose_preserving _

lemma Mom.reduce {f : X K → E} [NormedSpace ℝ E] (h : Mom (law K) n f V) (s : Finset ℕ) :
    Mom (law K) n (fun x => ∫ y, f (renew s x y) ∂law K) V :=
  (h.pull (renew_mp s)).over
end Osc
end
end PartConditional

section PartCrude
noncomputable section
namespace Osc
open MeasureTheory Complex
open scoped ComplexConjugate
open PrimeRows (X)

def fieldRate := (fixed_readout_mom (p := 4) (by decide)).choose

structure Point {K : ℕ} (S : Spec K) (b : Base) (p : Ray) : Prop where
  armed : Armed S b
  rate : fieldRate ≤ b.w 1
  site : Site K S.c p.1
  time : p.2.1 ∈ Set.Icc 0 (horizon b)

variable {K : ℕ} {S : Spec K} {b : Base} {p r : Ray} {a c : ℤ} {j k : ℝ}
lemma Point.spot (h : Point S b p) (hp : Lite b p) : Spot S b p :=
  ⟨h.armed,h.site,h.time,hp⟩
lemma Point.flip (h : Point S b p) : Point S b (flipRay p) :=
  ⟨h.armed,h.rate,h.site,h.time⟩

def Spec.preNote (S : Spec K) (j : ℝ) (p : Ray) (y : X K) :=
  note (S.alpha j) (held S.G K (tune S.u) S.c (fun _ => S.b) y) p

lemma Point.coarse (h : Point S b p) (hl : Level S b j a) :
    Mom (law K) 4 (S.preNote j p) (b.w 3000000) := by
  let z := chart (Real.log K) S.c p.1
  let f := fun (k : Bool) (y : X K) =>
    readout S.G K (Real.log K) (tune S.u) z k (lock (fun _ => S.b) y)
  have hc (k : Bool) : Continuous (f k) :=
    (readout_ct S.hg h.site.touch.zone _ _ _).comp (lock_ct _)
  have hm : Mom (law K) 4 (f true) (fieldRate*Real.log K) :=
    (fixed_readout_mom (p := 4) (by decide)).choose_spec.2 S.hg h.site.touch _ _ _
  have ha := hm.const_mul (S.alpha j:ℂ)
  rw [norm_real,Real.norm_eq_abs] at ha
  have hh := ha.weak (b.mul_le (hl.alpha h.armed.toReady)
    (b.mul_le h.rate h.armed.log.le S.g.logpos.le (k := 2400001) le_rfl) hm.nn
    (k := 3000000) (by have := hl.hi;omega))
  have he : S.preNote j p = (fun y =>
      osc p.2.1 p.2.2 (S.alpha j * f false y) (S.alpha j * f true y)) := by
    ext1 y
    unfold Spec.preNote note held model
    rw [localF_der S.hg _ _ h.site.touch.zone]
    rfl
  rw [he]
  apply hh.via
  · exact (osc_ct.comp (continuous_const.prodMk
      ((continuous_const.mul (hc false)).prodMk (continuous_const.mul (hc true))))).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun _ => (osc_norm ..).le

lemma Point.note (h : Point S b p) (hl : Level S b j a) :
    Mom (law K) 2 (S.avgNote j p) (b.w 3000000) :=
  ((h.coarse hl).reduce S.g.body).smaller (by decide) (by decide)

lemma Point.two (h : Point S b p) (hr : Point S b r) (hl : Level S b j a)
    (hk : Level S b k c) :
    Mom (law K) 2 (S.avgTwo j k p r) (b.w 6000000) :=
  (((h.coarse hl).mul_one (hr.coarse hk).conj).reduce S.g.body).weak (b.prod _ _).le
end Osc
end
end PartCrude

section PartSoft
noncomputable section
namespace Osc
open MeasureTheory
variable {K : ℕ} {S : Spec K} {b : Base} {p r : Ray} {i j k : ℤ}

def soft (p : Ray) := slow (horiz p)*growth 24 p.2.2
def double (p r : Ray) := soft p * soft r

lemma soft_pos (p : Ray) : 0 < soft p := mul_pos (slow_pos _) (growth_pos ..)
lemma soft_ge (p : Ray) : slow (horiz p) ≤ soft p :=
  le_mul_of_one_le_right (slow_pos _).le (growth_one ..)
lemma double_pos (p r : Ray) : 0 < double p r := mul_pos (soft_pos _) (soft_pos _)
lemma double_ge (p r : Ray) : slow (horiz p)*slow (horiz r) ≤ double p r :=
  mul_le_mul (soft_ge p) (soft_ge r) (slow_pos _).le (soft_pos _).le
lemma soft_flip (p : Ray) : soft (flipRay p) = soft p := by
  simp [soft,slow,growth,horiz,flipRay]
lemma double_flip (p r : Ray) : double (flipRay p) r = double p r := by rw [double,soft_flip,double]

lemma Point.slow (h : Point S b p) :
    1 ≤ Osc.slow (horiz p) * (b.w 25000000000*(1+‖p.2.2‖)) := by
  rw [Osc.slow,le_inv_mul_iff₀ (by positivity),mul_one,horiz,abs_mul,mul_add,mul_one]
  apply add_le_add (b.ge (by decide))
  rw [mul_comm]
  exact mul_le_mul ((abs_of_nonneg h.time.1).trans_le (h.time.2.trans
    (b.le (by decide)))) (norm_fst_le p.2.2) (abs_nonneg _) (b.nn _)

lemma Point.soft_bound (h : Point S b p) : growth 23 p.2.2 ≤ b.w 25000000000*soft p := by
  apply (le_mul_of_one_le_left (growth_pos _ _).le h.slow).trans_eq
  rw [soft,growth,growth,pow_succ]
  ring

lemma Point.soft_lb (h : Point S b p) : b.w (-25000000000) ≤ soft p := by
  rw [← b.inv,inv_le_iff_one_le_mul₀' (b.p _)]
  exact (growth_one ..).trans h.soft_bound

lemma Base.left_reduce (b : Base) {x y : ℝ} {i : ℤ} (h : b.w i*x ≤ b.w i*y) : x ≤ y :=
  le_of_mul_le_mul_left h (b.p i)

lemma Point.huge (h : Point S b p) (hx : ¬ Lite b p) : b.w 400000000000 ≤ soft p := by
  unfold Lite at hx
  have he : b.w 20000000000 ≤ 1+‖p.2.2‖ := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact le_of_not_ge hx
  have ht := pow_le_pow_left₀ (b.nn _) he 23
  rw [b.pow] at ht
  have big := ht.trans h.soft_bound
  have lt : b.w 25000000000 * b.w 400000000000 ≤ b.w 25000000000 * soft p := by
    rw [b.prod]
    exact (b.le (by decide)).trans big
  exact b.left_reduce lt

lemma Point.double_lb (h : Point S b p) (hr : Point S b r) :
    b.w (-50000000000) ≤ double p r := by
  have hm := mul_le_mul h.soft_lb hr.soft_lb (b.nn _) (soft_pos _).le
  rw [b.prod] at hm;exact hm

lemma Point.large_pair (h : Point S b p) (hr : Point S b r) (hx : ¬ (Lite b p ∧ Lite b r)) :
    b.w 375000000000 ≤ double p r := by
  by_cases hp : Lite b p
  · have hm := mul_le_mul h.soft_lb (hr.huge (fun hh => hx ⟨hp,hh⟩)) (b.nn _) (soft_pos _).le
    rw [b.prod] at hm;exact hm
  have hm := mul_le_mul (h.huge hp) hr.soft_lb (b.nn _) (soft_pos _).le
  rw [b.prod] at hm;exact hm
end Osc
end
end PartSoft

section PartRates
noncomputable section
namespace Osc
open MeasureTheory
variable {A : Type} [MeasurableSpace A] {μ : Measure A} {n : ℕ}
    {F G H : A → ℂ} {X Y : ℝ} {b : Base} {i j k : ℤ}

lemma Base.weight (b : Base) (hx : b.w j ≤ X) (hi : i ≤ k+j) :
    b.w i ≤ b.w k*X :=
  (b.le hi).trans ((b.prod _ _).symm.trans_le (mul_le_mul_of_nonneg_left hx (b.nn _)))

lemma Base.pair (b : Base) (hx : 0 ≤ X) (hi : i+1 ≤ k) (hj : j+1 ≤ k) :
    b.w i*X + b.w j*X ≤ b.w k*X := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (b.add hi hj) hx

lemma Mom.pad (h : Mom μ n F (b.w i*X)) (hx : 0 ≤ X) (hi : i ≤ j) :
    Mom μ n F (b.w j*X) := h.weak (mul_le_mul_of_nonneg_right (b.le hi) hx)

lemma Mom.enlarge (h : Mom μ n F (b.w i*X)) (hx : X ≤ Y) :
    Mom μ n F (b.w i*Y) := h.weak (mul_le_mul_of_nonneg_left hx (b.nn _))

lemma Mom.link (h : Mom μ n (fun x => F x-G x) (b.w i*X))
    (g : Mom μ n (fun x => G x-H x) (b.w j*X)) (hx : 0 ≤ X)
    (hi : i+1 ≤ k) (hj : j+1 ≤ k) :
    Mom μ n (fun x => F x-H x) (b.w k*X) := by
  simpa only [sub_add_sub_cancel] using (h.add g).weak (b.pair hx hi hj)

lemma Mom.swap (h : Mom μ n (fun x => F x-G x) X) :
    Mom μ n (fun x => G x-F x) X := by simpa only [neg_sub] using h.flip

lemma Mom.parallel (h : Mom μ n (fun x => F x-G x) (b.w i*X))
    (g : Mom μ n (fun x => H x-G x) (b.w j*X)) (hx : 0 ≤ X)
    (hi : i+1 ≤ k) (hj : j+1 ≤ k) :
    Mom μ n (fun x => F x-H x) (b.w k*X) := h.link g.swap hx hi hj

lemma Mom.product_sub {f g u v : A → ℂ} {U V : ℝ}
    (h : Mom μ (2*n) (fun x => f x-u x) X)
    (h' : Mom μ (2*n) (fun x => g x-v x) Y)
    (hu : Mom μ (2*n) u U) (hg : Mom μ (2*n) g V) :
    Mom μ n (fun x => f x * starRingEnd ℂ (g x) - u x * starRingEnd ℂ (v x)) (X*V+U*Y) := by
  have ht := (h.mul hg.conj).add (hu.mul h'.conj)
  convert ht using 1
  ext1 x;rw [map_sub];ring
end Osc
end
end PartRates
