import Conjectures.TriangleLogSaving.Am15.Z12Gates

section PartResidual
noncomputable section
namespace Many
open Osc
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
    Mom (law K) 8 (S.prediction s.b j p) (s.w (weight a-1180000) 1) := by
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
    Mom (law K) 8 (S.shiftX j p) (s.w (weight a-1180000) 1) := by
  have ht := h.errX hy
  have hb := (h.gate hy).top.fst
  simp only [Spec.bias_top h.level,solo] at hb
  have hx : Mom (law K) 8 (S.prediction s.b j p) (s.w (weight a-1194995) 1) := hb
  exact (hx.via_diff ht).weak (s.add (by omega) (by have := weight_pos a;omega) le_rfl le_rfl)

lemma offset (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Offset (law K) (S.residue j p) s.y := by
  have hm := (S.residue_ct j p).aestronglyMeasurable (μ := law K)
  refine ⟨s.ge,hm.fst,(h.y hy).weak ((s.le (by decide) le_rfl).trans_eq s.w1),?_⟩
  simp only [S.residue_end]
  exact Mom.const (by decide) (norm_zero.trans_le s.y_pos.le)
end Tip
end Many
end
end PartResidual

section PartSpot
noncomputable section
namespace Many
open Osc
open MeasureTheory Complex
variable {K r : ℕ} {S : Spec K} {b : Base} {p : Ray} {j : ℝ} {a : ℤ}

structure Spot (S : Spec K) (b : Base) (p : Ray) : Prop where
  armed : Armed S b
  site : Site K S.c p.1
  time : p.2.1 ∈ Set.Icc 0 (horizon b)
  mild : Lite b p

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
      ‖S.arm p r z k-(0:ℂ)‖ ≤ height S.g.Q/Real.sqrt r := by
    rw [sub_zero];exact wing_le h.site.touch S.hg S.d hr hz k
  have hc := leg_diff p (F := fun _ => 0) (H := fun _ => 0)
    (hh I (Or.inl rfl)) (hh (-I) (Or.inr rfl))
  rw [show leg p (fun _ => 0) (fun _ => 0) = 0 from by simp [leg],sub_zero] at hc
  rw [Spec.raw,norm_smul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp : 0 < Real.sqrt r := by positivity
  apply (mul_le_mul_of_nonneg_left hc hp.le).trans
  rw [mul_left_comm, mul_div_cancel₀ _ hp.ne']
  exact b.mul_le h.load h.armed.height (height_pos _).le le_rfl

lemma Spot.left (h : Spot S b p) (hl : Level S b j a) (hr : 0 < r) :
    ‖S.leftCol j p r‖ ≤ b.w 51000000000 := by
  rw [Spec.leftCol,Spec.col_norm]
  apply (div_le_div₀ (b.nn _) (h.raw hr) (b.p _) hl.main).trans
  rw [b.div]
  exact b.le (by have := hl.hi;omega)

lemma Spot.right (h : Spot S b p) (hl : Level S b j a) (hr : 0 < r) :
    ‖S.rightCol j p r‖ ≤ b.w 51000000000 := by
  rw [Spec.rightCol,Spec.col_norm,Spec.rev,back_norm,← Spec.col_norm]
  exact h.left hl hr
end Many
end
end PartSpot

section PartCltPrice
noncomputable section
namespace Many
open Osc
open MeasureTheory Finset Jet
variable {K : ℕ} {g : Grid K} {b : Base} {r : ℕ}

lemma Grid.body_cost (g : Grid K) : ∑ r ∈ g.body, (r:ℝ)⁻¹ ≤ 2*Real.log K := by
  have hs : g.body ⊆ Icc 1 K := g.body_sub.trans (axes_odd g.lo) |>.trans (filter_subset _ _)
  apply (sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)).trans
  exact (harmonic_upper K).trans (by linarith [g.log])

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

lemma Ready.stakes_toll (h : Ready g b) :
    ∑ r ∈ g.body, toll (stakes b r) ≤ b.w (-950000000000) := by
  apply (sum_le_sum (fun r hr => toll_le (stakes_nn b r) (h.stakes_le hr) (b.small (by decide)))).trans
  rw [← mul_sum]
  exact b.mul_le (b.mul_le (h.toRich.num (by norm_num)) le_rfl (b.nn _)
    (k := -1099999999999) (by decide)) h.stakes_sq (by positivity) (by decide)
end Many
end
end PartCltPrice

section PartCentral
noncomputable section
namespace Many
open Osc
open MeasureTheory Finset Jet
open PrimeRows (X)
variable {K : ℕ} {g : Grid K} {b : Base} {r : ℕ} {f : ℕ → Vec} {d : X K → Draw}

lemma Ready.central (h : Ready g b) (hf : ∀ r ∈ g.body, ‖f r‖ ≤ b.w 60000000000) :
    Box ((actual (law K) (Many.stream g g.body f)).diff (normal (actualCov g f)))
      (b.w (-680000000000)) := by
  have hj := (ix_inj (K := K)).mono (show (g.body:Set ℕ) ⊆ odds K from g.body_sub.trans (axes_odd g.lo))
  have hb : ∀ r ∈ g.body, Axis (play g f r) (stakes b r) := by
    intro r hr
    apply play_axis
    rw [h.sqrt,b.inv]
    exact b.mul_le (b.mul_le h.scale le_rfl (b.nn _) (k := -1199999) le_rfl) (hf r hr) (norm_nonneg _) (by decide)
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
end Many
end
end PartCentral

section PartFlips
noncomputable section
namespace Many
open Osc
open Complex Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {a : ℤ} {j q : ℝ} {p : Ray}

lemma play_flip (S : Spec K) (j : ℝ) (p : Ray) (r : ℕ) (t : ℝ) :
    play S.g (S.leftCol j (flipRay p)) r t = reflectD (play S.g (S.leftCol j p) r t) := by
  rw [play,play,Spec.flip_left,← reflectD_act]
  congr 2
  simp [flipVec]
lemma stream_flip (S : Spec K) (j : ℝ) (p : Ray) (s : Finset ℕ) (x : X K) :
    stream S.g s (S.leftCol j (flipRay p)) x = reflectD (stream S.g s (S.leftCol j p) x) := by
  rw [stream_sum,stream_sum]
  induction s using Finset.induction_on with
  | empty => simp [reflectD];rfl
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,reflectD_add,play_flip,ih]

lemma Spec.residue_flip (S : Spec K) (j : ℝ) (p : Ray) (x : X K) :
    S.residue j (flipRay p) x = reflectD (S.residue j p x) := by
  have hx : S.dust j (flipRay p) = reflectD (S.dust j p) := by
    simp [dust,view,solo,reflectD,flipRay_arrow,show (flipRay p).1=p.1 from rfl]
  simp only [residue,hx,play_flip,stream_flip,reflectD_add]

lemma Tip.flip (h : Tip S b j a p q) : Tip S b j a (flipRay p) q := by
  refine ⟨h.armed,h.level,h.site,h.tile,?_,?_⟩
  · simpa [Spec.loadRow,flipRay_arrow] using h.cheap
  apply signal_cost (by norm_num) (tile_slide (p := flipRay p) h.tile)
  rw [signal_flip]
  obtain ⟨v,hv,he⟩ := h.cost.peak.attained
  exact ⟨⟨v,hv,by simpa using he⟩,fun v hv => by simpa using h.cost.peak.le _ hv⟩
end Many
end
end PartFlips

section PartCapped
noncomputable section
namespace Many
open Osc MeasureTheory
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s t : X → ℝ} {y : X → ℂ} {v z : Cov} {A D M : ℝ} {a : ℤ} {r : Scale}

lemma capped_diff (hs : AEStronglyMeasurable s μ) (ht : AEStronglyMeasurable t μ)
    (hd : Mom μ 4 (fun x => s x-t x) D) (hy : Mom μ 4 y D) :
    Cloud μ 2 (fun x => (balanced (solo (s x) (y x))).diff (balanced (solo (t x) 0))) (D*(1+1)) := by
  have hn := mul_nonneg hd.nn (by norm_num : (0:ℝ) ≤ 1+1)
  have hm := Mom.cis_diff hs ht hd
  have hb := (Mom.cis_unit (by decide : 1 ≤ 4) (aestronglyMeasurable_const (b := (0:ℝ)))).sub
    (Mom.cis_unit (by decide) (hs.add ht).neg)
  have hc := (Mom.cis_unit (by decide : 1 ≤ 4) hs).sub (Mom.cis_unit (by decide) hs.neg)
  simp_rw [balance_eq]
  exact ⟨hm.mul hb,hy.mul hc,Mom.const (by decide) (norm_zero.trans_le hn),
    Mom.const (by decide) (norm_zero.trans_le hn)⟩

lemma balance_cap (hr : Rich r.b) (hp : Buffer r v z 10 20 (a-2390000))
    (hg : 1 ≤ M*r.w 0 5) (hm : 0 ≤ M) (ha : 1180000 ≤ a)
    (hs : AEStronglyMeasurable s μ) (ht : AEStronglyMeasurable t μ)
    (hd : Mom μ 4 (fun x => s x-t x) (r.w (-1190000) 1))
    (hy : Mom μ 8 y (r.w (-1190000) 1)) :
    Cloud μ 2 (fun x => ((balanced (solo (s x) (y x))).dot (normal z)).diff
      ((balanced (solo (t x) 0)).dot (normal v))) (r.b.w (a-2350000) * M) := by
  have hb := balance_bound hs (hy.weak ((r.le (by decide : (-1190000:ℤ) ≤ 0)
    le_rfl).trans_eq r.w1)) r.ge
  have hu := r.plus r.sq_le r.sq_le (k := 1) (p := 4) (by decide) (by decide) le_rfl le_rfl
  have h₁ := hb.first hr hu hp hg (by decide) (l := a-2350001) (by omega)
  have hh := capped_diff hs ht hd (hy.smaller (by decide) (by decide))
  have hx := r.timesR le_rfl (by norm_num;exact r.b.w2 : (1:ℝ)+1 ≤ r.b.w 1)
    (i := -1190000) (n := 1) (by norm_num)
  have h₂ := hh.lower hr (hx.trans (r.le le_rfl (by decide : 1 ≤ 4))) hp.left hg
    (by decide) hp.norm (l := a-2350001) (by omega)
  simp_rw [balance_limit]
  apply (h₁.add h₂).weak
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (r.b.add (by omega) (by omega)) hm

def biasCost (a : ℤ) := if a ≤ 100000 then (525000:ℤ) else max 1180000 a
end Many
end
end PartCapped

section PartAim
noncomputable section
namespace Many
open Osc
open Jet MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {a : ℤ} {j q : ℝ} {p : Ray}

lemma Spec.balanced_main (S : Spec K) (j : ℝ) (p : Ray) (x : X K) :
    S.mainNote j p x - S.mainNote j (flipRay p) x =
      ((balanced (solo (S.shiftX j p x) (S.shiftY j p x))).dot (normal (S.V j p))).l := by
  rw [balance_gaussian,mainNote,mainNote,residue_flip,flip_V,residue_solo]
  simp [reflectD,solo]

lemma Tip.aim (h : Tip S b j a p q) :
    Mom (law K) 2 (fun x => S.mainNote j p x - S.mainNote j (flipRay p) x -
      Osc.aim j p (S.bias b j x)) (b.w (biasCost a-2350000)*slow (horiz p)) := by
  let s := zoom b q h.cost.peak.nn
  have he : s.y = 1+q := rfl
  have hb := h.buffered he
  have hg := Scale.alone_gain (s := s) h.cost.peak he.ge
  have h₁ := (h.x he.ge).smaller (by decide : 1 ≤ 4) (by decide)
  have h₂ := (h.bias he.ge).smaller (by decide : 1 ≤ 4) (by decide)
  have h₃ := (h.errX he.ge).smaller (by decide : 1 ≤ 4) (by decide)
  have hw : a ≤ biasCost a := by unfold biasCost;split <;> omega
  have hf := hb.pad le_rfl le_rfl (show a-2390000 ≤ biasCost a-2390000 by omega)
  simp only [Spec.balanced_main]
  by_cases ha : a ≤ 100000
  · have hx : weight a = biasCost a := by simp [weight,biasCost,ha]
    rw [hx] at h₁ h₂
    exact (balance_price h.armed.toRich hf hg (slow_pos _).le h₁ h₂ h₃ (h.y he.ge)).l
  exact (balance_cap h.armed.toRich hf hg (slow_pos _).le
    (by unfold biasCost;split <;> omega) h₁.meas h₂.meas h₃ (h.y he.ge)).l

lemma Tip.plain (h : Tip S b j a p q) (ha : a ≤ 100000) :
    Mom (law K) 2 (fun x => S.mainNote j p x - Osc.plain j p) (b.w (-650000)*slow (horiz p)) := by
  have hw : weight a = 525000 := by simp [weight,ha]
  let s := zoom b q h.cost.peak.nn
  have he : s.y = 1+q := rfl
  have hx := (h.x he.ge).smaller (by decide : 1 ≤ 4) (by decide)
  have hy := h.y he.ge
  have hd : Mom (law K) 8 (fun x => (S.residue j p x).2.2) (s.w (weight a-1180000) 1) := by
    simp only [S.residue_end];exact Mom.const (by decide) (norm_zero.trans_le (s.nn _ _))
  exact ((h.offset he.ge).simple h.armed.toRich (h.buffered he)
    (Scale.alone_gain (s := s) h.cost.peak he.ge) (by decide) (slow_pos _).le hx
    (hy.weak (s.le (by have := weight_pos a;omega) le_rfl))
    hd (l := -650000) (by omega) (by omega)).l

lemma Tip.main (h : Tip S b j a p q) :
    Mom (law K) 2 (S.mainNote j p) (b.w 250*slow (horiz p)) := by
  let s := zoom b q h.cost.peak.nn
  have he : s.y = 1+q := rfl
  have hb := h.buffered he
  exact ((h.offset he.ge).lower h.armed.toRich hb.right
    (Scale.alone_gain (s := s) h.cost.peak he.ge) (by decide) hb.norm' (l := 250) (by decide)).l
end Many
end
end PartAim

section PartBridge
noncomputable section
namespace Many
open Osc
open Jet MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {a : ℤ} {j k q : ℝ} {p r : Ray}

lemma marginal_join (S : Spec K) (j : ℝ) (p q : Ray) (x : X K) :
    S.marginal j (S.jointRow p q) x =
      S.marginal j (S.raw p) x + dual (S.marginal j (S.raw q) x) := by
  have he : play S.g (S.col j (S.rev q)) 1 0 = dual (play S.g (S.col j (S.raw q)) 1 0) := by
    simp only [play,Spec.col,Spec.rev,← back_smul,act_back]
  have ht (s) := dual_stream S j q s x
  unfold Spec.rightCol Spec.leftCol at ht
  simp only [Spec.marginal,Spec.jointRow,Spec.col_sum,stream_add,play_add,he,ht,dual_add]
  abel
lemma bridge_join (S : Spec K) (j : ℝ) (p q : Ray) (x : X K) :
    S.bridge j j p q x = (S.dust j p+dual (S.dust j q))+S.marginal j (S.jointRow p q) x := by
  rw [Spec.bridge,foldDraw,S.residue_eq,S.residue_eq,dual_add,marginal_join];abel

structure Near (S : Spec K) (b : Base) (j : ℝ) (p r : Ray) (q : ℝ) : Prop where
  armed : Armed S b
  level : Level S b j 100000
  psite : Site K S.c p.1
  rsite : Site K S.c r.1
  cheap : Spec.loadRow p + Spec.loadRow r ≤ b.w 1100000000000
  span : ‖slide j p‖ ≤ b.w 1001 ∧ ‖slide j r‖ ≤ b.w 1001
  cost : Band.Cost (interfer j p r) (Band.fee (b.w 1001)) q
end Many
end
end PartBridge

section PartNear
noncomputable section
namespace Many
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {s : Scale} {j k q : ℝ} {p r : Ray}

lemma near_exists {x y : ℝ} {a : ℤ} (hp : Tip S b j 100000 p x) (hr : Tip S b k a r y)
    (hh : |k-j| ≤ b.w 1000) : ∃ q, Near S b j p r q := by
  have hb := hp.armed.toRich
  have hd := b.add_le hh (hb.num (show (8:ℝ) ≤ 10^80 by norm_num)) (k := 1001) (by decide) (by decide)
  obtain ⟨q,hq⟩ := pair_cost hp.tile hr.tile hd
  exact ⟨q,hp.armed,hp.level,hp.site,hr.site,b.add_le hp.cheap hr.cheap (by decide) (by decide),
    slide_two hb hh hp.tile hr.tile,hq⟩

namespace Near

lemma gate (h : Near S s.b j p r q) (hy : s.y = 1+q) :
    Gate S s j (S.jointRow p r) (spanVec j p r) 100000 (Spec.loadRow p+Spec.loadRow r) := by
  have hb := h.armed.toRich
  refine ⟨h.armed,h.level,S.aligned_joint h.psite h.rsite j,h.cheap,
    span_tame h.psite.thin h.rsite.thin h.span.1 h.span.2
      ((probe_big hb).trans (s.cost le_rfl 1)) h.cost ?_⟩
  have he := s.timesL (fee_big hb) s.w1.ge s.y_pos.le
  exact (mul_le_mul_of_nonneg_left (show q ≤ s.y by linarith)
    (zero_le_one.trans h.cost.large)).trans (he.trans (s.le (by decide) le_rfl))

lemma offset_size (h : Near S s.b j p r q) (hy : s.y = 1+q) :
    Mom (law K) 8 (S.bridge j j p r) (s.w (-660000) 1) := by
  have hp := h.level.dust h.armed h.psite ((le_add_of_nonneg_right
    (show 0 ≤ Spec.loadRow r by unfold Spec.loadRow;positivity)).trans h.cheap)
  have hr := h.level.dust h.armed h.rsite ((le_add_of_nonneg_left
    (show 0 ≤ Spec.loadRow p by unfold Spec.loadRow;positivity)).trans h.cheap)
  have he := s.b.lift_add hp ((dual_norm _).trans_le hr) (k := -2000000000000) (by decide) (by decide)
  have ht := (Mom.const (by decide : 1 ≤ 8) he).add (h.gate hy).all
  rw [show S.bridge j j p r = _ from funext (bridge_join S j p r)]
  exact ht.weak (s.plus (s.cast le_rfl) le_rfl (by decide) (by decide) (by decide) le_rfl)

lemma buffered (h : Near S s.b j p r q) (hy : s.y = 1+q) :
    Buffer s (ideal (spanVec j p r)) (S.pairV j j p r) 5003 10003 (loss 5000 525000) := by
  have g := h.gate hy
  have he := g.align.price h.armed.toReady g.cheap (by decide) g.tame (a := 525000) h.level.amp (by decide)
  have hi : (fun v => (spanVec j p r v).1) = interfer j p r := funext fun v => by rw [span_def]
  have hs := shield_of h.armed.toRich (by decide : (0:ℤ) ≤ 4005) hy.le g.tame hi h.cost
    (fee_big h.armed.toRich)
  have hh := he.buffer h.armed.toReady (by decide) (by decide) (by decide) (by decide) hs
  rw [Spec.pairV,Spec.leftCol,Spec.rightCol,← S.col_sum]
  exact hh.pad (by decide) le_rfl le_rfl

lemma main (h : Near S b j p r q) :
    Mom (law K) 2 (fun x => S.mainTwo j j p r x - twin j p r)
      (b.w (-530000)*mask j p r) := by
  let s := zoom b q h.cost.peak.nn
  have he : s.y = 1+q := rfl
  have hp := h.offset_size he
  have hh := hp.weak ((s.le (by decide) le_rfl).trans_eq s.w1 : s.w (-660000) 1 ≤ s.y)
  have ho : Offset (law K) (S.bridge j j p r) s.y :=
    ⟨s.ge,hp.fst.meas,hh.snd.fst,hh.snd.snd⟩
  exact (ho.simple h.armed.toRich (h.buffered he)
    (Scale.pair_gain (s := s) h.cost (fee_big h.armed.toRich) he.ge) (by decide)
    (mask_pos _ _ _).le (hp.fst.smaller (by decide) (by decide))
    hp.snd.fst hp.snd.snd (l := -530000) (by decide) (by decide)).m
end Near
end Many
end
end PartNear
