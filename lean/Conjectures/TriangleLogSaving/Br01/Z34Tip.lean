import Conjectures.TriangleLogSaving.Br01.Z33Gates

section PartTip
noncomputable section
namespace Osc
open Complex MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ}

structure Tip (S : Spec K) (b : Base) (j : ℝ) (a : ℤ) (p : Ray) (q : ℝ) : Prop where
  armed : Armed S b
  level : Level S b j a
  site : Site K S.c p.1
  tile : p.1 ∈ Osc.tile j 4
  cheap : Spec.loadRow p ≤ b.w 1000000000000
  cost : Band.Cost (signal j p) (Band.fee 8) q

def zoom (b : Base) (q : ℝ) (hq : 0 ≤ q) : Scale := ⟨b,1+q,by linarith⟩
variable {S : Spec K} {s : Scale} {b : Base} {j k q : ℝ} {a : ℤ} {p : Ray}

lemma fee8 (hr : Rich b) : Band.fee 8 ≤ b.w 1 := hr.num (by norm_num [Band.fee])
lemma probe8 (hr : Rich b) : (1+8)*Real.exp 4 ≤ b.w 1 := by
  rw [show Real.exp 4 = Real.exp 1^4 by rw [← Real.exp_nat_mul];norm_num]
  apply hr.num
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
  linarith

lemma tile_slide (ht : p.1 ∈ tile j 4) : ‖slide j p‖ ≤ 8 := by
  have hh := tile_ball j 4 ht
  rwa [Metric.mem_closedBall,dist_eq_norm,show (2:ℝ)*4 = 8 by norm_num] at hh

namespace Tip
variable (h : Tip S b j a p q)

lemma cheap' (h : Tip S b j a p q) : Spec.loadRow p ≤ b.w 1100000000000 :=
  h.cheap.trans (b.le (by decide))
lemma live (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    (1+8)*Real.exp 4 ≤ s.w 4 1 ∧ Band.fee 8*q ≤ s.w 4 1 := by
  have he := fee8 h.armed.toRich
  refine ⟨(probe8 h.armed.toRich).trans (s.cost (by decide) _),?_⟩
  have hh := s.timesL he (s.w1.ge : s.y ≤ s.w 0 1) s.y_pos.le
  exact (mul_le_mul_of_nonneg_left (by linarith : q ≤ s.y)
    (zero_le_one.trans h.cost.large)).trans (hh.trans (s.le (by decide) le_rfl))

lemma port (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Tame 1 (s.w 4 1) (Osc.port j p) :=
  port_tame h.site.thin (tile_slide h.tile) (h.live hy).1 h.cost (h.live hy).2
lemma stern (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Tame 1 (s.w 4 1) (Osc.stern j p) :=
  stern_tame h.site.thin (tile_slide h.tile) (h.live hy).1 h.cost (h.live hy).2

lemma gate (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Gate S s j (S.raw p) (Osc.port j p) a (Spec.loadRow p) :=
  ⟨h.armed,h.level,S.aligned h.site j,h.cheap',(h.port hy).weak zero_le_one le_rfl (s.le (by decide) le_rfl)⟩
lemma price (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Proxy S.g S.η j (S.leftCol j p) (Osc.port j p) (s.w 4 1) (s.w (drift 4 a) 1) :=
  (S.aligned h.site j).price h.armed.toReady h.cheap' (by decide) (h.port hy) h.level.amp h.level.hi
lemma price' (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Proxy S.g S.η j (S.rightCol j p) (Osc.stern j p) (s.w 4 1) (s.w (drift 4 a) 1) :=
  (S.aligned_rev h.site j).price h.armed.toReady h.cheap' (by decide) (h.stern hy) h.level.amp h.level.hi

lemma buffered (h : Tip S s.b j a p q) (hy : s.y = 1+q) :
    Buffer s (ideal (Osc.port j p)) (S.V j p) 10 20 (a-2390000) := by
  have hh := h.price hy.ge
  have hs := shield_of h.armed.toRich (by decide : (0:ℤ) ≤ 1) hy.le hh.tune rfl h.cost (fee8 h.armed.toRich)
  exact (hh.buffer h.armed.toReady h.level.lo h.level.hi (by decide) (by decide) hs).pad
    (by decide) (by decide) (by unfold loss;omega)
end Tip
end Osc
end
end PartTip

section PartResidual
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Spec K} {s : Scale} {b : Base} {j q : ℝ} {a : ℤ} {p : Ray}

namespace Spec
def shiftX (S : Spec K) (j : ℝ) (p : Ray) (x : X K) := (S.residue j p x).1
def shiftY (S : Spec K) (j : ℝ) (p : Ray) (x : X K) := (S.residue j p x).2.1
def prediction (S : Spec K) (b : Base) (j : ℝ) (p : Ray) (x : X K) :=
  horiz p * S.bias b j x
lemma residue_ct (S : Spec K) (j : ℝ) (p : Ray) : Continuous (S.residue j p) :=
  (continuous_const.add (stream_ct _ _ _)).add (stream_ct _ _ _)
lemma residue_solo (S : Spec K) (j : ℝ) (p : Ray) (x : X K) :
    S.residue j p x = solo (S.shiftX j p x) (S.shiftY j p x) :=
  Prod.ext rfl (Prod.ext rfl (S.residue_end j p x))
lemma residue_eq (S : Spec K) (j : ℝ) (p : Ray) (x : X K) :
    S.residue j p x = S.dust j p + S.marginal j (S.raw p) x := by
  simp only [residue,marginal,leftCol,add_assoc]
end Spec

namespace Tip

lemma residual (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Mom (law K) 8 (fun x => S.residue j p x - solo (S.prediction s.b j p x) 0)
      (s.w (-1190000) 1) := by
  have hd := Mom.const (μ := law K) (by decide : 1 ≤ 8) (h.level.dust h.armed h.site h.cheap')
  have ht := hd.add (h.gate hy).exact
  simp only [Spec.bias_top h.level] at ht
  simp only [Spec.prediction,Spec.residue_eq,add_sub_assoc]
  exact ht.weak (s.plus (s.cast le_rfl) le_rfl (by decide) (by decide) (by decide) le_rfl)

lemma bias (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Mom (law K) 8 (S.prediction s.b j p) (s.w (a-1180000) 1) := by
  have ht := (h.gate hy).top.fst
  simp only [Spec.bias_top h.level,solo] at ht
  exact ht.weak (s.le (by omega) le_rfl)

lemma errX (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Mom (law K) 8 (fun x => S.shiftX j p x-S.prediction s.b j p x) (s.w (-1190000) 1) :=
  (h.residual hy).fst
lemma y (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Mom (law K) 8 (S.shiftY j p) (s.w (-1190000) 1) := by
  have ht := (h.residual hy).snd.fst
  simpa only [Spec.shiftY,solo,Prod.snd_sub,Prod.fst_sub,sub_zero] using! ht

lemma x (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Mom (law K) 8 (S.shiftX j p) (s.w (a-1180000) 1) := by
  have ht := h.errX hy
  have hb := (h.gate hy).top.fst
  simp only [Spec.bias_top h.level,solo] at hb
  have hx : Mom (law K) 8 (S.prediction s.b j p) (s.w (a-1194996) 1) := hb
  exact (hx.via_diff ht).weak (s.add (by omega) (by have := h.level.lo;omega) le_rfl le_rfl)

lemma offset (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Offset (law K) (S.residue j p) s.y := by
  have hm := (S.residue_ct j p).aestronglyMeasurable (μ := law K)
  refine ⟨s.ge,hm.fst,(h.y hy).weak ((s.le (by decide) le_rfl).trans_eq s.w1),?_⟩
  simp only [S.residue_end]
  exact Mom.const (by decide) (norm_zero.trans_le s.y_pos.le)
end Tip
end Osc
end
end PartResidual

section PartSpot
noncomputable section
namespace Osc
open MeasureTheory Complex
variable {K r : ℕ} {S : Spec K} {b : Base} {p : Ray} {j : ℝ} {a : ℤ}

def horizon (b : Base) := b.w 24000000000
def Lite (b : Base) (p : Ray) := ‖p.2.2‖ ≤ b.w 20000000000
structure Spot (S : Spec K) (b : Base) (p : Ray) : Prop where
  armed : Armed S b
  site : Site K S.c p.1
  time : p.2.1 ∈ Set.Icc 0 (horizon b)
  mild : Lite b p

lemma Lite.flip : Lite b (flipRay p) ↔ Lite b p := by simp [Lite,flipRay]
lemma Spot.flip (h : Spot S b p) : Spot S b (flipRay p) :=
  ⟨h.armed,h.site,h.time,Lite.flip.mpr h.mild⟩

lemma Spot.load (h : Spot S b p) : Spec.loadRow p ≤ b.w 50000000000 := by
  have ht : |p.2.1| ≤ b.w 24000000000 := (abs_of_nonneg h.time.1).trans_le h.time.2
  have ha := (arrow_norm p).trans (b.mul_le (b.mul_le b.w2 ht (abs_nonneg _)
    (k := 24000000001) le_rfl) h.mild (norm_nonneg _) (k := 44000000001) le_rfl)
  exact b.add_le b.w0.ge (b.mul_le b.w2 ha (norm_nonneg _) (k := 44000000002) le_rfl)
    (by decide) (by decide)

lemma Spot.tip (h : Spot S b p) (hl : Level S b j a) (ht : p.1 ∈ tile j 4) :
    ∃ q, Tip S b j a p q := by
  obtain ⟨q,hq⟩ := single_cost (p := p) ht
  exact ⟨q,h.armed,hl,h.site,ht,h.load.trans (b.le (by decide)),hq⟩

lemma Spot.raw (h : Spot S b p) (hr : 0 < r) :
    ‖S.raw p r‖ ≤ b.w 50000000001 := by
  have hh (z : ℂ) (hz : z = I ∨ z = -I) (k : Bool) :
      ‖S.arm p r z k-(0:ℂ)‖ ≤ height/Real.sqrt r := by
    rw [sub_zero];exact h.site.touch.wing_le S.hg _ _ hr hz k
  have hc := leg_diff p (F := fun _ => 0) (H := fun _ => 0)
    (hh I (Or.inl rfl)) (hh (-I) (Or.inr rfl))
  rw [show leg p (fun _ => 0) (fun _ => 0) = 0 from by simp [leg],sub_zero] at hc
  rw [Spec.raw,norm_smul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp : 0 < Real.sqrt r := by positivity
  apply (mul_le_mul_of_nonneg_left hc hp.le).trans
  rw [mul_left_comm, mul_div_cancel₀ _ hp.ne']
  exact b.mul_le h.load h.armed.height height_pos.le le_rfl

lemma Spot.left (h : Spot S b p) (hl : Level S b j a) (hr : 0 < r) :
    ‖S.leftCol j p r‖ ≤ b.w 51000000000 := by
  rw [Spec.leftCol,Spec.col_norm]
  apply (div_le_div₀ (b.nn _) (h.raw hr) (b.p _) hl.amp).trans
  rw [b.div]
  exact b.le (by have := hl.hi;omega)

lemma Spot.right (h : Spot S b p) (hl : Level S b j a) (hr : 0 < r) :
    ‖S.rightCol j p r‖ ≤ b.w 51000000000 := by
  rw [Spec.rightCol,Spec.col_norm,Spec.rev,back_norm,← Spec.col_norm]
  exact h.left hl hr
end Osc
end
end PartSpot

section PartCltPrice
noncomputable section
namespace Osc
open MeasureTheory Finset Jet
variable {K : ℕ} {g : Grid K} {b : Base} {r : ℕ}

def stakes (b : Base) := stake (b.w 60000000000)
lemma stakes_nn (b : Base) (r : ℕ) : 0 ≤ stakes b r := by
  exact mul_nonneg (mul_nonneg zero_le_two (b.nn _)) (by positivity)

lemma Ready.stakes_le (h : Ready g b) (hr : r ∈ g.body) :
    stakes b r ≤ b.w (-1100000000000) := by
  have hh := (inv_le_inv₀ ((b.p _).trans_le (h.size r hr)) (b.p _)).mpr (h.size r hr)
  rw [b.inv] at hh
  unfold stakes stake
  exact b.mul_le (b.mul_le b.w2 le_rfl (b.nn _) (k := 60000000001) le_rfl)
    hh (by positivity) (by decide)

lemma Ready.stakes_sq (h : Ready g b) :
    ∑ r ∈ g.body, (stakes b r)^2 ≤ b.w 130000000000 := by
  unfold stakes
  rw [stake_sq]
  have hs := b.mul_le b.w2 (le_refl (b.w 60000000000)) (b.nn _) (k := 60000000001) le_rfl
  have ha := (pow_le_pow_left₀ (mul_nonneg zero_le_two (b.nn _)) hs 2).trans_eq (b.pow _ _)
  have hb := g.body_cost.trans (b.mul_le b.w2 h.log.le g.logpos.le (k := 2400001) le_rfl)
  exact b.mul_le ha hb (by positivity) (by decide)

lemma toll_le {a d : ℝ} (ha : 0 ≤ a) (hd : a ≤ d) (he : d ≤ 1) :
    toll a ≤ 3*d*a^2 := by
  have hh : a^2 ≤ d := (pow_le_of_le_one ha (hd.trans he) (by decide : 2 ≠ 0)).trans hd
  unfold toll
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg a),mul_le_mul_of_nonneg_right hd (sq_nonneg a)]

lemma Ready.stakes_toll (h : Ready g b) :
    ∑ r ∈ g.body, toll (stakes b r) ≤ b.w (-950000000000) := by
  apply (sum_le_sum (fun r hr => toll_le (stakes_nn b r) (h.stakes_le hr) (b.small (by decide)))).trans
  rw [← mul_sum]
  exact b.mul_le (b.mul_le (h.toRich.num (by norm_num)) le_rfl (b.nn _)
    (k := -1099999999999) (by decide)) h.stakes_sq (by positivity) (by decide)

lemma Jet.Match.cheap {a c : Jet} {s e : ℝ} (h : Match a c s e) (hr : Rich b)
    (hs : s ≤ b.w 130000000000) (hs0 : 0 ≤ s)
    (he : e ≤ b.w (-950000000000)) (he0 : 0 ≤ e) :
    Box (a.diff c) (b.w (-680000000000)) := by
  have h₁ := b.add_le b.w0.ge hs (k := 130000000001) (by decide) le_rfl
  have h₂ := b.mul_le (hr.num (show (3:ℝ) ≤ 10^80 by norm_num)) hs hs0 (k := 130000000001) le_rfl
  have h₃ := b.add_le (b.add_le b.w0.ge h₂ (k := 130000000002) (by decide) le_rfl)
    ((pow_le_pow_left₀ hs0 hs 2).trans_eq (b.pow _ _)) (k := 260000000001) (by decide) (by decide)
  exact h.error.relax (he.trans (b.le (by decide))) (b.mul_le h₁ he he0 (by decide))
    (b.mul_le h₃ he he0 (by decide))
end Osc
end
end PartCltPrice

section PartCentral
noncomputable section
namespace Osc
open MeasureTheory Finset Jet
open PrimeRows (X)
variable {K : ℕ} {g : Grid K} {b : Base} {r : ℕ} {f : ℕ → Vec} {d : X K → Draw}

lemma Ready.central (h : Ready g b) (hf : ∀ r ∈ g.body, ‖f r‖ ≤ b.w 60000000000) :
    Box ((actual (law K) (Osc.stream K g.body f)).diff (normal (actualCov g f)))
      (b.w (-680000000000)) := by
  have hj := (ix_inj (K := K)).mono (show (g.body:Set ℕ) ⊆ odds K from g.body_sub.trans axes_sub)
  have hb : ∀ r ∈ g.body, Axis (play K f r) (stakes b r) := by
    intro r hr
    apply play_axis
    rw [h.sqrt,b.inv]
    exact b.mul_le le_rfl (hf r hr) (norm_nonneg _) (by decide)
  have hm := jet_sum hj hb
  rw [stream_cov] at hm
  have hx : 0 ≤ ∑ r ∈ g.body, toll (stakes b r) := by
    apply sum_nonneg
    intro r _
    have := stakes_nn b r
    unfold toll;positivity
  exact hm.cheap h.toRich h.stakes_sq (by positivity) h.stakes_toll hx

lemma Ready.compare (h : Ready g b) (hf : ∀ r ∈ g.body, ‖f r‖ ≤ b.w 60000000000)
    (hd : Offset (law K) d (b.w 60000000000)) :
    Cloud (law K) 2 (fun x => (response g f (d x)).diff (answer g f (d x)))
      (b.w (-500000000000)) := by
  have ht := hd.tok.dot (h.central hf)
  simp only [response,answer,gaussian,dot_sub]
  apply ht.weak
  rw [b.pow,b.prod]
  exact b.mul_le (h.toRich.num (by norm_num)) le_rfl (b.nn _) (by decide)
end Osc
end
end PartCentral
