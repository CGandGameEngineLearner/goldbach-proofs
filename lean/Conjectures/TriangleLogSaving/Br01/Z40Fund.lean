import Conjectures.TriangleLogSaving.Br01.Z37ActualSingle
import Conjectures.TriangleLogSaving.Br01.Z39Weigh
import Conjectures.TriangleLogSaving.Br01.Z19RayTime

section PartFund
noncomputable section
namespace Osc
open MeasureTheory Filter

def countRate := held_count.choose
structure Fund (b : Base) : Prop extends Rich b where
  rate : fieldRate ≤ b.w 1
  count : countRate ≤ b.w 1
  face : frontCost ≤ b.w 1
  area : planeCost ≤ b.w 1
  invmass : mass⁻¹ ≤ b.w 1
  one : bill 1 ≤ b.w 1
  many : bill 25 ≤ b.w 1
  log : lg (horizon b) ≤ b.w 1

structure Bench {K : ℕ} (S : Spec K) (b : Base) (j : ℝ) : Prop where
  cell : Cell K S.c j
  site : ∀ z ∈ tile j 4, Site K S.c z
  armed : Armed S b
  fund : Fund b

structure Weight {P : Type} [MeasurableSpace P] (b : Base) (ν : Measure P)
    (R : P → ℝ) : Prop where
  nn : ∀ p, 0 ≤ R p
  int : Integrable R ν
  cost : (∫ p, R p ∂ν) ≤ b.w 20

def duet (l : ℝ) (w : Ray × Ray) := alone l 25 w.1 * alone l 25 w.2
def combo (j l : ℝ) (w : Ray × Ray) := joint l 1 j w.1 w.2 + duet l w

variable {K : ℕ} {S : Spec K} {b : Base} {j k l : ℝ}
lemma Bench.ae (h : Bench S b j) :
    ∀ᵐ p ∂rays j (horizon b), Point S b p ∧ p.1 ∈ tile j 4 := by
  filter_upwards [rays_ae j (horizon b)] with p hp
  exact ⟨⟨h.armed,h.fund.rate,h.site _ hp.1,hp.2⟩,hp.1⟩

lemma horizon_nonneg (b : Base) : 0 ≤ horizon b := b.nn _
lemma horizon_ge (b : Base) : 1 ≤ horizon b := b.ge (by decide)
lemma alone_ge {R : ℝ} (hr : 1 ≤ R) (hl : 2 ≤ l) (j : ℝ) :
    (∫ p, alone l 25 p ∂rays j R) ≤ 48 * bill 25 * (lg R)^2 :=
  alone_cost hl (zero_lt_one.trans_le hr) _ _
lemma joint_ge {R : ℝ} (hr : 1 ≤ R) (hl : 2 ≤ l) (j k : ℝ) :
    (∫ pq, joint l 1 j pq.1 pq.2 ∂(rays j R).prod (rays k R)) ≤
      11520 * (bill 1)^2 * (lg R)^3 :=
  joint_cost hl (zero_lt_one.trans_le hr) _ _ _

lemma Fund.alone (h : Fund b) (hl : 2 ≤ l) (j : ℝ) :
    (∫ p, Osc.alone l 25 p ∂rays j (horizon b)) ≤ b.w 5 := by
  have he := b.mul_le (h.num (show (48:ℝ) ≤ 10^80 by norm_num)) h.many
    (zero_le_one.trans (bill_le _).2) (k := 2) le_rfl
  have hx := pow_le_pow_left₀ (zero_le_one.trans (lg_one (horizon_nonneg b))) h.log 2
  exact (alone_ge (horizon_ge b) hl j).trans
    (b.mul_le he (hx.trans_eq (b.pow _ _)) (sq_nonneg _) (by decide))

lemma Fund.single (h : Fund b) (hl : 2 ≤ l) (j : ℝ) :
    Weight b (rays j (horizon b)) (Osc.alone l 25) :=
  ⟨alone_nn (zero_le_two.trans hl) _,alone_int (zero_le_two.trans hl) ..,
    (h.alone hl j).trans (b.le (by decide))⟩

lemma Fund.duet (h : Fund b) (hl : 2 ≤ l) (j k : ℝ) :
    Weight b ((rays j (horizon b)).prod (rays k (horizon b))) (Osc.duet l) := by
  have hp := h.single hl j
  have hr := h.single hl k
  refine ⟨fun w => mul_nonneg (hp.nn _) (hr.nn _),hp.int.mul_prod hr.int,?_⟩
  unfold Osc.duet
  rw [integral_prod_mul]
  exact b.mul_le (h.alone hl _) (h.alone hl _) (integral_nonneg hr.nn) (by decide)

lemma Fund.joined (h : Fund b) (hl : 2 ≤ l) (j k : ℝ) :
    (∫ w, joint l 1 j w.1 w.2 ∂(rays j (horizon b)).prod (rays k (horizon b))) ≤ b.w 6 := by
  have h₁ := b.mul_le (h.num (show (11520:ℝ) ≤ 10^80 by norm_num))
    ((pow_le_pow_left₀ (zero_le_one.trans (bill_le _).2) h.one 2).trans_eq (b.pow _ _))
    (sq_nonneg _) (k := 3) (by decide)
  have hp := zero_le_one.trans (lg_one (horizon_nonneg b))
  have h₂ := b.mul_le h₁ ((pow_le_pow_left₀ hp h.log 3).trans_eq (b.pow _ _))
    (pow_nonneg hp _) (k := 6) (by decide)
  exact (joint_ge (horizon_ge b) hl j k).trans h₂

lemma Fund.combo (h : Fund b) (hl : 2 ≤ l) (j k : ℝ) :
    Weight b ((rays j (horizon b)).prod (rays k (horizon b))) (Osc.combo j l) := by
  have hd := h.duet hl j k
  have hn := zero_le_two.trans hl
  have hj : Integrable (fun w => joint l 1 j w.1 w.2)
      ((rays j (horizon b)).prod (rays k (horizon b))) := joint_int hn 1 j k (horizon b)
  unfold Osc.combo
  refine ⟨fun w => add_nonneg (joint_bounds hn 1 j w.1 w.2).1 (hd.nn w),hj.add hd.int,?_⟩
  rw [integral_add hj hd.int]
  refine b.add_le (h.joined hl j k) ?_ (by decide) (j := 10) (by decide)
  unfold Osc.duet
  rw [integral_prod_mul]
  exact b.mul_le (h.alone hl _) (h.alone hl _) (integral_nonneg (h.single hl k).nn) le_rfl
end Osc
end
end PartFund

section PartFaces
noncomputable section
namespace Osc
open MeasureTheory Filter
variable {X P : Type} [MeasurableSpace X] [MeasurableSpace P] {μ : Measure X}
    {ν : Measure P} {b : Base} {i k : ℤ} {n : ℕ}
    {F : X → ℂ} {A : X → P → ℂ} {R : P → ℝ}

lemma Weight.apply [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (h : Weight b ν R) (hf : Form μ ν F A) (hn : 1 ≤ n)
    (hh : ∀ᵐ p ∂ν, Mom μ n (fun x => A x p) (b.w i*R p))
    (he : i+21 ≤ k) : Mom μ n F (b.w k) := by
  apply (hf.cost hn (b.nn _) h.nn h.int hh).weak
  exact b.mul_le le_rfl (b.add_le h.cost b.w0.ge (k := 21) le_rfl (by decide))
    (add_nonneg (integral_nonneg h.nn) zero_le_one) he

lemma soft_basic (l : ℝ) (p : Ray) : basic l 1 p * soft p = alone l 25 p := by
  simp only [basic,soft,alone,growth,show (25:ℕ) = 1+24 by decide,pow_add]
  ring

lemma double_basic (l : ℝ) (w : Ray × Ray) :
    (basic l 1 w.1*basic l 1 w.2)*double w.1 w.2 = duet l w := by
  rw [double,mul_mul_mul_comm,soft_basic,soft_basic,duet]

lemma blend_basic (l j : ℝ) (w : Ray × Ray) :
    (basic l 1 w.1*basic l 1 w.2)*blend j w.1 w.2 = combo j l w := by
  rw [blend,mul_add,double_basic,combo,joint_mask]

lemma Mom.face {U V B : ℝ} {z : ℂ} (h : Mom μ n F (b.w i*U))
    (hz : ‖z‖ ≤ b.w k*V) (he : V*U = B) :
    Mom μ n (fun x => z*F x) (b.w (k+i)*B) := by
  apply (h.const_mul z).weak
  exact (mul_le_mul_of_nonneg_right hz h.nn).trans_eq (by rw [mul_mul_mul_comm,b.prod,he])

variable {j j' l : ℝ} {f g : ℂ → ℂ}

lemma Fund.front (h : Fund b) (hf : Weigh j l f) (p : Ray) :
    ‖Osc.front f p‖ ≤ b.w 1*basic l 1 p :=
  (hf.front p).trans (mul_le_mul_of_nonneg_right h.face (basic_nn (zero_le_two.trans hf.freq) ..))

lemma Fund.pair (h : Fund b) (hf : Weigh j l f) (hg : Weigh j' l g) (w : Ray × Ray) :
    ‖frontPair f g w‖ ≤ b.w 2*(basic l 1 w.1*basic l 1 w.2) := by
  rw [frontPair,norm_mul,Complex.norm_conj]
  exact (mul_le_mul (h.front hf w.1) (h.front hg w.2) (norm_nonneg _)
    ((norm_nonneg _).trans (h.front hf w.1))).trans_eq (by rw [mul_mul_mul_comm,b.prod];rfl)
end Osc
end
end PartFaces

section PartPrices
noncomputable section
namespace Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S T : Spec K} {b : Base} {a c m u : ℤ} {j k l : ℝ} {f g : ℂ → ℂ}

lemma Bench.focus (h : Bench S b j) (hf : Weigh j l f) (hl : Level S b j a) :
    Mom (law K) 2 (S.focus b j j f) (b.w 300) := by
  apply (h.fund.single hf.freq j).apply (h.cell.focus hf b j).form (by decide)
    (i := 1+255) _ (by decide)
  filter_upwards [h.ae] with p hp
  exact (hp.1.size hl hp.2).face (h.fund.front hf p) (soft_basic l p)

lemma Bench.exchange (h : Bench S b j) (h' : Bench T b j) (hf : Weigh j l f)
    (hl : Level S b j 525000) (hl' : Level T b j 525000) :
    Mom (law K) 2 (fun x => S.focus b j j f x - T.focus b j j f x) (b.w (-620000)) := by
  have he := (h.cell.focus hf b j).form.diff (h'.cell.focus hf b j).form
  apply (h.fund.single hf.freq j).apply he (by decide) (i := 1+ -630000) _ (by decide)
  filter_upwards [h.ae,h'.ae] with p hp hp'
  simp only [← mul_sub]
  exact (hp.1.exchange hp'.1 hl hl' hp.2).face (h.fund.front hf p) (soft_basic l p)

lemma Bench.exchangeTwo (h : Bench S b j) (g₁ : Bench S b k)
    (h' : Bench T b j) (g₂ : Bench T b k)
    (hf : Weigh j l f) (hg : Weigh k l g)
    (hl : Level S b j 525000) (hk : Level S b k 525000)
    (hl' : Level T b j 525000) (hk' : Level T b k 525000) (hd : |k-j| ≤ b.w 1000) :
    Mom (law K) 2 (fun x =>
      project S.g.body (paired (S.smooth b j j f) (S.smooth b k j g)) x -
      project T.g.body (paired (T.smooth b j j f) (T.smooth b k j g)) x) (b.w (-500000)) := by
  have he := (h.cell.focusTwo g₁.cell hf hg b j j).diff (h'.cell.focusTwo g₂.cell hf hg b j j)
  apply (h.fund.combo hf.freq j k).apply he (by decide) (i := 2+ -510000) _ (by decide)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.ae,
    Measure.quasiMeasurePreserving_snd.ae g₁.ae,
    Measure.quasiMeasurePreserving_fst.ae h'.ae,
    Measure.quasiMeasurePreserving_snd.ae g₂.ae] with w hp hr hp' hr'
  simp only [← mul_sub]
  exact (hp.1.exchangeTwo hr.1 hp'.1 hr'.1 hl hk hl' hk' hp.2 hr.2 hd).face
    (h.fund.pair hf hg w) (blend_basic l j w)

lemma Bench.apart (h : Bench S b j) (h' : Bench S b k) (hf : Weigh j l f)
    (hg : Weigh k l g) (hl : Level S b j a) (hk : Level S b k c)
    (hd : Apart b K j k a c m) (hu : u = 0 ∨ a = 525000 ∧ u = 650000) :
    Mom (law K) 1 (depart S.g.body (S.smooth b j j f) (S.smooth b k k g))
      (b.w (400-m-min m u)) := by
  apply Mom.halve
  apply (h.fund.duet hf.freq j k).apply (h.cell.swing h'.cell hf hg b)
    le_rfl (i := 2+(370-m-min m u)) _ (by omega)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.ae,
    Measure.quasiMeasurePreserving_snd.ae h'.ae] with w hp hr
  exact (hp.1.swing hr.1 hl hk hp.2 hr.2 hd hu).face (h.fund.pair hf hg w) (double_basic l w)
end Osc
end
end PartPrices

section PartRegularPrice
noncomputable section
namespace Osc
open MeasureTheory
variable {K : ℕ} {S : Spec K} {b : Base} {j k l : ℝ} {a : ℤ} {f : ℂ → ℂ}

lemma Base.root48 (b : Base) (i j : ℤ) (he : (i:ℝ)*(-(1/48)) = j) :
    b.w i ^ (-(1/48):ℝ) = b.w j := by
  unfold Base.w
  rw [← Real.rpow_intCast_mul b.pos.le,he,Real.rpow_intCast]

lemma Fund.regular_error (h : Fund b) (j : ℝ) :
    Pack.errorSize (tile j 4) (b.w 27000000) (horizon b) ≤ b.w (-400000000) := by
  have he : horizon b ^ (-(1/48):ℝ) = b.w (-500000000) :=
    b.root48 _ _ (by norm_num)
  have h₁ := b.mul_le (h.num (show (768:ℝ) ≤ 10^80 by norm_num))
    ((b.pow 27000000 3).le) (pow_nonneg (b.nn _) _) (k := 81000001) (by decide)
  have h₂ := b.mul_le h₁ he.le (Real.rpow_nonneg (horizon_nonneg _) _)
    (k := -418999999) (by decide)
  have h₃ := b.mul_le h₂ h.invmass (inv_nonneg.mpr mass_pos.le)
    (k := -418999998) (by decide)
  have h₄ := b.mul_le (h.num (show (4:ℝ) ≤ 10^80 by norm_num))
    ((tile_vol j).trans h.area) measureReal_nonneg (k := 2) le_rfl
  rw [Pack.errorSize,div_eq_mul_inv]
  exact b.mul_le h₃ h₄ (by positivity) (by decide)

lemma Level.gain (h : Level S b k a) (hr : Ready S.g b) (D : Set ℂ) :
    Gain D (fun _ => S.alpha k^2) (b.w 27000000) := by
  apply const_gain
  rw [Spec.alpha,← mul_inv,inv_pow,← div_eq_mul_inv]
  have hp := mul_pos (Real.sqrt_pos.mpr S.g.logpos) h.pos
  apply (one_le_div (pow_pos hp 2)).mpr
  have he := b.mul_le hr.sqrt.le ((S.amp_le k).trans
    (hr.num (show (6:ℝ) ≤ 10^80 by norm_num))) h.pos.le (k := 1200001) le_rfl
  exact (pow_le_pow_left₀ hp.le he 2).trans ((b.pow _ _).trans_le (b.le (by decide)))

lemma Fund.test (h : Fund b) (hf : Weigh j l f) (hl : l ≤ b.w 3000000) :
    Test (tile j 4) f (b.w 27000000) :=
  hf.test.weak (b.mul_le (h.num (show (10:ℝ)^18 ≤ 10^80 by norm_num))
    ((pow_le_pow_left₀ (zero_le_two.trans hf.freq) hl 8).trans_eq (b.pow _ _))
    (pow_nonneg (zero_le_two.trans hf.freq) _) (by decide))

lemma Pack.error_ge {ι : Type} [Fintype ι] {D : Set ℂ} {F : (ι → ℝ) → ℂ → ℂ}
    {q : ℂ → ℝ} {A R : ℝ} {W : (ι → ℝ) → ℂ} (h : Pack D F) (hg : Gain D q A)
    (ht : Test D f A) (hw : Rooted F f W) (hR : 1 ≤ R) :
    Mom (cube ι) 4 (fun x => W x - regular D q f F R x) (Pack.errorSize D A R) :=
  h.error hg ht hw (zero_lt_one.trans_le hR)

lemma Bench.error (h : Bench S b j) (hf : Weigh j l f) (hl : l ≤ b.w 3000000)
    (ha : Level S b k a) :
    Mom (law K) 4 (fun x => S.reader j f x - S.smooth b j k f x) (b.w (-400000000)) := by
  have ht := h.fund.test hf hl
  have hr := (h.cell.held_table S.hg (tune S.u) (fun _ => S.b)).rooted (ht.sub.trans interior_subset)
  exact ((h.cell.held_pack S.hg _ _).error_ge (ha.gain h.armed.toReady _) ht hr
    (horizon_ge b)).weak (h.fund.regular_error j)
end Osc
end
end PartRegularPrice

section PartReader
noncomputable section
namespace Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j k l : ℝ} {a : ℤ} {f : ℂ → ℂ}

def Spec.mean (S : Spec K) (j : ℝ) (f : ℂ → ℂ) := project S.g.body (S.reader j f)

lemma Bench.log (h : Bench S b j) : Real.log (Real.log K) ≤ b.w 1 := by
  have hh : Real.log K ≤ horizon b := h.armed.log.trans_le (b.le (by decide))
  exact ((Real.log_le_log S.g.logpos (hh.trans (le_add_of_nonneg_left zero_le_one))).trans
    (le_add_of_nonneg_left zero_le_one)).trans h.fund.log

lemma Bench.count (h : Bench S b j) :
    Mom (law K) 4 (S.reader j (cover j)) (b.w 2) := by
  have hm := held_count.choose_spec.2 S.hg h.cell (tune S.u) (fun _ => S.b)
  exact hm.weak (b.mul_le h.fund.count h.log (Real.log_nonneg (by linarith [h.cell.log])) le_rfl)

lemma Bench.dom (h : Bench S b j) (hm : AEStronglyMeasurable (S.reader j f) (law K))
    (hd : ∀ z ∈ tile j 4, ‖f z‖ ≤ 10^12 * (cover j z).re) :
    Mom (law K) 4 (S.reader j f) (b.w 3) := by
  have he := (h.cell.held_table S.hg (tune S.u) (fun _ => S.b)).dominated (by positivity) hd
  exact (h.count.to_norm.scale_major (by positivity : (0:ℝ) ≤ 10^12)
    hm (Eventually.of_forall he)).weak
    (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) le_rfl)

lemma Bench.reader (h : Bench S b j) (hf : Weigh j l f) :
    Mom (law K) 4 (S.reader j f) (b.w 3) := by
  have ht := hf.test
  have hr := (h.cell.held_table S.hg (tune S.u) (fun _ => S.b)).rooted (ht.sub.trans interior_subset)
  exact h.dom ((h.cell.held_pack S.hg _ _).rooted_meas (unit_gain ht.one) ht hr)
    (fun z _ => hf.dom z)

lemma Bench.mean (h : Bench S b j) (hf : Weigh j l f) : Mom (law K) 4 (S.mean j f) (b.w 3) :=
  (h.reader hf).reduce _

lemma Bench.smooth (h : Bench S b j) (hf : Weigh j l f) (hl : l ≤ b.w 3000000)
    (ha : Level S b k a) : Mom (law K) 4 (S.smooth b j k f) (b.w 4) :=
  ((h.reader hf).via_diff (h.error hf hl ha).swap).weak (b.add le_rfl (by decide))

lemma project_sub {F G : X K → ℂ} {n : ℕ} {A B : ℝ} (s : Finset ℕ)
    (hf : Mom (law K) n F A) (hg : Mom (law K) n G B) :
    project s (fun x => F x-G x) =ᵐ[law K] fun x => project s F x - project s G x := by
  filter_upwards [(hf.pull (renew_mp s)).int.prod_right_ae,
    (hg.pull (renew_mp s)).int.prod_right_ae] with x hx hy
  exact integral_sub hx hy

lemma Bench.mean_error (h : Bench S b j) (hf : Weigh j l f) (hl : l ≤ b.w 3000000)
    (ha : Level S b k a) :
    Mom (law K) 4 (fun x => S.mean j f x - S.focus b j k f x) (b.w (-400000000)) :=
  ((h.error hf hl ha).reduce S.g.body).eq_ae
    (project_sub _ (h.reader hf) (h.smooth hf hl ha))
end Osc
end
end PartReader
