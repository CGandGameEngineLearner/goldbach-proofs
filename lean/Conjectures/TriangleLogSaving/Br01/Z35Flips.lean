import Conjectures.TriangleLogSaving.Br01.Z34Tip

section PartFlips
noncomputable section
namespace Osc
open Complex Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {a : ℤ} {j q : ℝ} {p : Ray}

def reflectD (d : Draw) : Draw := (-d.1,d.2.1,-d.2.2)
lemma reflectD_add (d e : Draw) : reflectD (d+e) = reflectD d + reflectD e := by simp [reflectD,add_comm]
lemma reflectD_act (x : Vec) (t : ℝ) : act (flipVec x) t = reflectD (act x t) := by
  simp [act,flipVec,reflectD,duo,oscillate,add_comm]
lemma play_flip (S : Spec K) (j : ℝ) (p : Ray) (r : ℕ) (t : ℝ) :
    play K (S.leftCol j (flipRay p)) r t = reflectD (play K (S.leftCol j p) r t) := by
  rw [play,play,Spec.flip_left,← reflectD_act]
  congr 2
  simp [flipVec]
lemma stream_flip (S : Spec K) (j : ℝ) (p : Ray) (s : Finset ℕ) (x : X K) :
    stream K s (S.leftCol j (flipRay p)) x = reflectD (stream K s (S.leftCol j p) x) := by
  rw [stream_sum,stream_sum]
  induction s using Finset.induction_on with
  | empty => simp [reflectD];rfl
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,reflectD_add,play_flip,ih]

lemma Spec.residue_flip (S : Spec K) (j : ℝ) (p : Ray) (x : X K) :
    S.residue j (flipRay p) x = reflectD (S.residue j p x) := by
  have hx : S.dust j (flipRay p) = reflectD (S.dust j p) := by
    simp [dust,view,solo,reflectD,flipRay_arrow,show (flipRay p).1=p.1 from rfl]
  simp only [residue,hx,play_flip,stream_flip,reflectD_add]

lemma signal_flip (j : ℝ) (p : Ray) : signal j (flipRay p) = -signal j p := by
  ext1 v
  simp [signal,flipRay_arrow,node,mate,slide,show (flipRay p).1=p.1 from rfl,add_comm]

lemma Tip.flip (h : Tip S b j a p q) : Tip S b j a (flipRay p) q := by
  refine ⟨h.armed,h.level,h.site,h.tile,?_,?_⟩
  · simpa [Spec.loadRow,flipRay_arrow] using h.cheap
  apply signal_cost (by norm_num) (tile_slide (p := flipRay p) h.tile)
  rw [signal_flip]
  obtain ⟨v,hv,he⟩ := h.cost.peak.attained
  exact ⟨⟨v,hv,by simpa using he⟩,fun v hv => by simpa using h.cost.peak.le _ hv⟩
end Osc
end
end PartFlips

section PartAim
noncomputable section
namespace Osc
open Jet MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {a : ℤ} {j q : ℝ} {p : Ray}

def aim (j : ℝ) (p : Ray) (r : ℝ) :=
  ((balanced (solo (horiz p*r) 0)).dot (normal (ideal (port j p)))).l
def plain (j : ℝ) (p : Ray) := (normal (ideal (port j p))).l
def twin (j : ℝ) (p q : Ray) := (normal (ideal (spanVec j p q))).m

lemma Spec.balanced_main (S : Spec K) (j : ℝ) (p : Ray) (x : X K) :
    S.mainNote j p x - S.mainNote j (flipRay p) x =
      ((balanced (solo (S.shiftX j p x) (S.shiftY j p x))).dot (normal (S.V j p))).l := by
  rw [balance_gaussian,mainNote,mainNote,residue_flip,flip_V,residue_solo]
  simp [reflectD,solo]

lemma Tip.aim (h : Tip S b j a p q) :
    Mom (law K) 2 (fun x => S.mainNote j p x - S.mainNote j (flipRay p) x -
      Osc.aim j p (S.bias b j x)) (b.w (a-2350000)*slow (horiz p)) := by
  let s := zoom b q h.cost.peak.nn
  have he : s.y = 1+q := rfl
  have hb := h.buffered he
  have hg := Scale.alone_gain (s := s) h.cost.peak he.ge
  have hd := balance_price h.armed.toRich hb hg (slow_pos _).le
    ((h.x he.ge).smaller (by decide) (by decide))
    ((h.bias he.ge).smaller (by decide) (by decide))
    ((h.errX he.ge).smaller (by decide) (by decide)) (h.y he.ge)
  simp only [Spec.balanced_main]
  exact hd.l

lemma Tip.plain (h : Tip S b j a p q) (ha : a ≤ 525000) :
    Mom (law K) 2 (fun x => S.mainNote j p x - Osc.plain j p) (b.w (-650000)*slow (horiz p)) := by
  let s := zoom b q h.cost.peak.nn
  have he : s.y = 1+q := rfl
  have hx := (h.x he.ge).smaller (by decide : 1 ≤ 4) (by decide)
  have hy := h.y he.ge
  have hd : Mom (law K) 8 (fun x => (S.residue j p x).2.2) (s.w (a-1180000) 1) := by
    simp only [S.residue_end];exact Mom.const (by decide) (norm_zero.trans_le (s.nn _ _))
  exact ((h.offset he.ge).simple h.armed.toRich (h.buffered he)
    (Scale.alone_gain (s := s) h.cost.peak he.ge) (by decide) (slow_pos _).le hx
    (hy.weak (s.le (by have := h.level.lo;omega) le_rfl))
    hd (l := -650000) (by omega) (by omega)).l

lemma Tip.main (h : Tip S b j a p q) :
    Mom (law K) 2 (S.mainNote j p) (b.w 250*slow (horiz p)) := by
  let s := zoom b q h.cost.peak.nn
  have he : s.y = 1+q := rfl
  have hb := h.buffered he
  exact ((h.offset he.ge).lower h.armed.toRich hb.right
    (Scale.alone_gain (s := s) h.cost.peak he.ge) (by decide) hb.norm' (l := 250) (by decide)).l
end Osc
end
end PartAim

section PartBridge
noncomputable section
namespace Osc
open Jet MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {a : ℤ} {j k q : ℝ} {p r : Ray}

lemma dual_norm (d : Draw) : ‖dual d‖ = ‖d‖ := by simp [dual,Prod.norm_def,max_comm]
lemma marginal_join (S : Spec K) (j : ℝ) (p q : Ray) (x : X K) :
    S.marginal j (S.jointRow p q) x =
      S.marginal j (S.raw p) x + dual (S.marginal j (S.raw q) x) := by
  have he : play K (S.col j (S.rev q)) 1 0 = dual (play K (S.col j (S.raw q)) 1 0) := by
    simp only [play,Spec.col,Spec.rev,← back_smul,act_back]
  have ht (s) := dual_stream S j q s x
  unfold Spec.rightCol Spec.leftCol at ht
  simp only [Spec.marginal,Spec.jointRow,Spec.col_sum,stream_add,play_add,he,ht,dual_add]
  abel
lemma bridge_join (S : Spec K) (j : ℝ) (p q : Ray) (x : X K) :
    S.bridge j j p q x = (S.dust j p+dual (S.dust j q))+S.marginal j (S.jointRow p q) x := by
  rw [Spec.bridge,foldDraw,S.residue_eq,S.residue_eq,dual_add,marginal_join];abel

lemma fee_big (hr : Rich b) : Band.fee (b.w 1001) ≤ b.w 4005 := by
  rw [Band.fee,b.pow]
  exact b.mul_le (hr.num (show (2000000:ℝ) ≤ 10^80 by norm_num)) le_rfl (b.nn _) (by decide)

lemma probe_big (hr : Rich b) : (1+b.w 1001)*Real.exp 4 ≤ b.w 5000 := by
  have he : Real.exp 4 ≤ b.w 1 := (le_mul_of_one_le_left (Real.exp_pos _).le
    (show (1:ℝ) ≤ 1+8 by norm_num)).trans (probe8 hr)
  exact b.mul_le (b.add_le (b.ge (by decide : (0:ℤ) ≤ 0)) le_rfl (k := 1002)
    (by decide) (by decide)) he (Real.exp_pos _).le (by decide)

lemma slide_two (hb : Rich b) (hh : |k-j| ≤ b.w 1000) (hp : p.1 ∈ tile j 4) (hr : r.1 ∈ tile k 4) :
    ‖slide j p‖ ≤ b.w 1001 ∧ ‖slide j r‖ ≤ b.w 1001 := by
  have hs := (hb.num (show (8:ℝ) ≤ 10^80 by norm_num)).trans (b.le (by decide : (1:ℤ) ≤ 1001))
  refine ⟨(tile_slide hp).trans hs,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (k:ℂ) _).trans
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact b.add_le ((tile_slide hr).trans (hb.num (by norm_num))) hh (by decide) le_rfl

structure Near (S : Spec K) (b : Base) (j : ℝ) (p r : Ray) (q : ℝ) : Prop where
  armed : Armed S b
  level : Level S b j 525000
  psite : Site K S.c p.1
  rsite : Site K S.c r.1
  cheap : Spec.loadRow p + Spec.loadRow r ≤ b.w 1100000000000
  span : ‖slide j p‖ ≤ b.w 1001 ∧ ‖slide j r‖ ≤ b.w 1001
  cost : Band.Cost (interfer j p r) (Band.fee (b.w 1001)) q
end Osc
end
end PartBridge

section PartNear
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {s : Scale} {j k q : ℝ} {p r : Ray}

lemma near_exists {x y : ℝ} {a : ℤ} (hp : Tip S b j 525000 p x) (hr : Tip S b k a r y)
    (hh : |k-j| ≤ b.w 1000) : ∃ q, Near S b j p r q := by
  have hb := hp.armed.toRich
  have hd := b.add_le hh (hb.num (show (8:ℝ) ≤ 10^80 by norm_num)) (k := 1001) (by decide) (by decide)
  obtain ⟨q,hq⟩ := pair_cost hp.tile hr.tile hd
  exact ⟨q,hp.armed,hp.level,hp.site,hr.site,b.add_le hp.cheap hr.cheap (by decide) (by decide),
    slide_two hb hh hp.tile hr.tile,hq⟩

namespace Near

lemma gate (h : Near S s.b j p r q) (hy : s.y = 1+q) :
    Gate S s j (S.jointRow p r) (spanVec j p r) 525000 (Spec.loadRow p+Spec.loadRow r) := by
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
  have he := g.align.price h.armed.toReady g.cheap (by decide) g.tame h.level.amp h.level.hi
  have hi : (fun v => (spanVec j p r v).1) = interfer j p r := funext fun v => by rw [span_def]
  have hs := shield_of h.armed.toRich (by decide : (0:ℤ) ≤ 4005) hy.le g.tame hi h.cost
    (fee_big h.armed.toRich)
  have hh := he.buffer h.armed.toReady h.level.lo h.level.hi (by decide) (by decide) hs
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
end Osc
end
end PartNear

section PartFar
noncomputable section
namespace Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {s : Scale} {a c m : ℤ} {p r : Ray} {j k q v : ℝ}

structure Far (S : Spec K) (b : Base) (j k : ℝ) (a c m : ℤ) (p r : Ray) (q v : ℝ) : Prop where
  left : Tip S b j a p q
  right : Tip S b k c r v
  large : 1000 ≤ m
  small : m ≤ 2399997-max a c
  lo : b.w m ≤ |k-j|
  hi : |k-j| ≤ 40*Real.log K

namespace Spec
def independent (S : Spec K) (j k : ℝ) (p r : Ray) := S.V j p + S.U k r
lemma indep_flip (S : Spec K) (j k : ℝ) (p r : Ray) :
    S.independent j k (flipRay p) r = flipCov (S.independent j k p r) := by
  rw [independent,independent,flip_V,flipCov_add,flip_U]
lemma joint (S : Spec K) (j k : ℝ) (p r : Ray) :
    S.pairV j k p r = S.independent j k p r+S.driftV j k p r := by
  rw [independent,driftV,add_sub_cancel]
end Spec

namespace Far
lemma fitL (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) : 1+q ≤ s.y :=
  by linarith [h.right.cost.peak.nn]
lemma fitR (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) : 1+v ≤ s.y :=
  by linarith [h.left.cost.peak.nn]

lemma cross (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) :
    ‖S.driftV j k p r‖ ≤ s.w (18-m) 2 := by
  have ha := h.left.level.hi;have hc := h.right.level.hi
  have hp := (h.left.price (h.fitL hy)).less (le_max_left a c) (max_le ha hc)
  have hr := (h.right.price' (h.fitR hy)).less (le_max_right a c) (max_le ha hc)
  exact hp.priceFar hr h.left.armed.toReady (h.left.level.lo.trans (le_max_left _ _))
    h.large h.small h.lo h.hi

lemma indep_norm (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) :
    ‖S.independent j k p r‖ ≤ s.w 12 2 := by
  have hp := scale_actual (h.left.price (h.fitL hy)) h.left.armed.toReady
    h.left.level.lo h.left.level.hi
  have hr := scale_actual (h.right.price' (h.fitR hy)) h.right.armed.toReady
    h.right.level.lo h.right.level.hi
  exact s.lift_add hp hr (by decide) (by decide) le_rfl le_rfl

lemma indep_low (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) :
    Shield s (S.independent j k p r).1 12 := by
  have hq := h.left.cost.peak.nn;have hv := h.right.cost.peak.nn
  have hx := h.left.buffered (s := zoom s.b q hq) rfl
  have hz := h.right.buffered (s := zoom s.b v hv) rfl
  rw [Spec.independent,Spec.U_eq]
  exact shield_two hq hv hx.right hz.right hy.le

lemma both (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) :
    let C := S.independent j k p r
    let δ := S.driftV j k p r
    Buffer s C (C+δ) 15 15 (18-m) ∧ Buffer s C (C-δ) 15 15 (18-m) := by
  let C := S.independent j k p r
  let δ := S.driftV j k p r
  have h₁ : 0 ≤ (C+δ).1 := by
    rw [show C+δ = _ from (S.joint j k p r).symm]
    exact actual_nn _ _
  have h₂ : 0 ≤ (C-δ).1 := by
    have he : 0 ≤ (S.pairV j k (flipRay p) r).1 := actual_nn _ _
    rw [S.flip_pairV] at he;exact he
  have hl := h.large
  have he : ‖δ‖ ≤ s.w (18-m) 2 := h.cross hy
  have hb : ‖C‖ ≤ s.w 12 2 := h.indep_norm hy
  have hc : Shield s C.1 12 := h.indep_low hy
  have ha : ‖C+δ-C‖ ≤ s.w (18-m) 2 := by simpa using he
  have hd : ‖C-δ-C‖ ≤ s.w (18-m) 2 := by simpa [sub_right_comm] using he
  have hu := hc.weaken le_rfl (show (12:ℤ) ≤ 15 by decide)
  have hm := hb.trans (s.le (show (12:ℤ) ≤ 15 by decide) le_rfl)
  exact ⟨⟨hu,(hc.transfer h₁ ha (by omega)).weaken le_rfl (by decide),hm,
      s.lift_add hb he (by decide) (by omega) le_rfl le_rfl,ha⟩,
    ⟨hu,(hc.transfer h₂ hd (by omega)).weaken le_rfl (by decide),hm,
      s.lift_sub hb he (by decide) (by omega) le_rfl le_rfl,hd⟩⟩
end Far
end Osc
end
end PartFar

section PartFarOffsets
noncomputable section
namespace Osc
open MeasureTheory
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {s : Scale} {a c m : ℤ} {p r : Ray} {j k q v : ℝ}

namespace Spec
lemma bridge_exp (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :
    S.bridge j k p r x =
      (S.shiftX j p x-S.shiftX k r x,S.shiftY j p x,conj (S.shiftY k r x)) := by
  simp [bridge,S.residue_solo,foldDraw,dual,solo,sub_eq_add_neg]
lemma bridge_ref (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :
    S.bridge j k (flipRay p) r x =
      (-S.shiftX j p x-S.shiftX k r x,S.shiftY j p x,conj (S.shiftY k r x)) := by
  rw [bridge,residue_flip,residue_solo,residue_solo]
  simp [foldDraw,reflectD,solo,dual,sub_eq_add_neg]

def gap (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :=
  S.mainTwo j k p r x - S.mainNote j p x * conj (S.mainNote k r x)

lemma gap_eq (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :
    S.gap j k p r x =
      (connected (S.bridge j k p r x) (S.independent j k p r) (S.pairV j k p r)).m := by
  rw [gap,main_split];rfl
end Spec

namespace Far
lemma offsets (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) :
    Offset (law K) (S.bridge j k p r) s.y ∧
      Offset (law K) (reverseShift ∘ S.bridge j k (flipRay p) r) s.y := by
  have h₁ := h.left.offset (h.fitL hy)
  have h₂ := h.right.offset (h.fitR hy)
  have h₃ := h.left.flip.offset (h.fitL hy)
  refine ⟨⟨s.ge,?_,?_,?_⟩,⟨s.ge,?_,?_,?_⟩⟩ <;>
    simp only [Spec.bridge_exp,Function.comp_def,reverseShift,Spec.shiftX,Spec.shiftY]
  · exact h₁.m.sub h₂.m
  · exact h₁.y
  · exact h₂.y.conj
  · exact h₃.m.sub h₂.m
  · exact h₃.y.flip
  · exact h₂.y.conj

lemma shifts (h : Far S s.b j k 525000 c m p r q v) (hy : s.y = 1+q+v) :
    let d := S.bridge j k p r
    let e := S.bridge j k (flipRay p) r
    Mom (law K) 4 (fun x => (e x).1-(d x).1) (s.w (-650000) 1) ∧
    Mom (law K) 8 (fun x => -(e x).2.1-(d x).2.1) (s.w (-650000) 1) ∧
    Mom (law K) 8 (fun x => (e x).2.2-(d x).2.2) (s.w (-650000) 1) := by
  have hx := (h.left.x (h.fitL hy)).smaller (by decide : 1 ≤ 4) (by decide)
  have hu := h.left.y (h.fitL hy)
  simp only [Spec.bridge_ref]
  simp only [Spec.bridge_exp,sub_sub_sub_cancel_right,sub_self]
  exact ⟨(hx.flip.sub hx).weak (s.add (by decide) (by decide) le_rfl le_rfl),
    (hu.flip.sub hu).weak (s.add (by decide) (by decide) le_rfl le_rfl),
    Mom.const (by decide) (norm_zero.trans_le (s.nn _ _))⟩
end Far
end Osc
end
end PartFarOffsets
