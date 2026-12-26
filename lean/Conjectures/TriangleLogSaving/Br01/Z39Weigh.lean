import Conjectures.TriangleLogSaving.Br01.Z38Piece
import Conjectures.TriangleLogSaving.Br01.Z35Flips
import Conjectures.TriangleLogSaving.Br01.Z37ActualSingle

section PartWeigh
noncomputable section
namespace Osc
open Complex
open scoped ComplexConjugate

structure Weigh (j l : ℝ) (f : ℂ → ℂ) : Prop where
  freq : 2 ≤ l
  test : Test (tile j 4) f (smoothBudget l)
  support : tsupport f ⊆ tile j 1 ∩ band l
  bright : Bright l f (10^12)

variable {j T l A B : ℝ} {f : ℂ → ℂ}

lemma Bright.weaken (hf : Bright l f A) (hl : 0 ≤ l) (hB : A ≤ B) : Bright l f B :=
  ⟨hf.nn.trans hB,hf.sm,fun z hz => (hf.val z hz).trans hB,fun z hz =>
   (hf.slope z hz).trans (mul_le_mul_of_nonneg_right hB hl)⟩

lemma weigh_piece (j : ℝ) (ht : 1 ≤ T) (hl : 2 ≤ l) : Weigh j l (piece j T l) := by
  have hn : 1 ≤ l := by linarith
  refine ⟨hl,piece_test j ht hl,(piece_sup j T l).trans
    (Set.subset_inter (tile_of_flat hl) ((flat_supp j T l).trans Set.inter_subset_right)),?_⟩
  exact ((((Bright.of_mild hn (localBell_mild j)).mul
    (Bright.of_mild hn (wideBell_mild ht))).mul (bright_taper hn)).mul
    (bright_tone hn)).weaken (by linarith) (by norm_num)

lemma weigh_diag (j : ℝ) (ht : 1 ≤ T) (hl : 2 ≤ l) : Weigh j l (diag j T l) := by
  have hn : 1 ≤ l := by linarith
  refine ⟨hl,diag_test j ht hl,(diag_sup j T l).trans
    (Set.subset_inter (tile_of_flat hl) ((flat_supp j T l).trans Set.inter_subset_right)),?_⟩
  have hb := (Bright.of_mild hn (wideBell_mild ht)).mul (bright_taper hn)
  have he : diag j T l = fun z => localBell j z *
      (wideBell T z*taper l z*(wideBell T z*taper l z)) * tone l z * conj (tone l z) := by
    ext1 z;rw [diag,pow_two];rfl
  rw [he]
  exact ((((Bright.of_mild hn (localBell_mild j)).mul (hb.mul hb)).mul
    (bright_tone hn)).mul (bright_dual hn)).weaken (by linarith) (by norm_num)

lemma Weigh.dom (hw : Weigh j l f) (z : ℂ) : ‖f z‖ ≤ 10^12 * (cover j z).re := by
  by_cases hz : z ∈ tsupport f
  · rw [cover_eq (hw.support hz).1,one_re,mul_one]
    exact hw.bright.val _ (hw.support hz).2
  rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
  exact mul_nonneg (by positivity) (cover_nn _ _)

lemma Weigh.sharp (hw : Weigh j l f) (z : ℂ) :
    ‖barD f z‖ ≤ 10^12*strip l z :=
  bright_global hw.bright (hw.support.trans Set.inter_subset_right) z

def frontCost : ℝ := 2*10^12 / mass
lemma frontCost_pos : 0 < frontCost := by have := mass_pos;unfold frontCost;positivity

lemma Weigh.front (hw : Weigh j l f) (p : Ray) : ‖Osc.front f p‖ ≤ frontCost * basic l 1 p := by
  have hm := mass_pos
  have hh := (strip_bound (zero_le_two.trans hw.freq) p.1).1
  rw [Osc.front,norm_mul,norm_div,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos hm]
  apply (mul_le_mul (div_le_div_of_nonneg_right (hw.sharp _) hm.le) (spear_le _) (norm_nonneg _)
    (by positivity)).trans
  rw [frontCost,basic,growth,pow_one]
  field_simp
  nlinarith
end Osc
end
end PartWeigh

section PartFarBound
noncomputable section
namespace Osc.Far
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {a c m : ℤ} {p r : Ray} {j k q v : ℝ}

lemma main (h : Far S b j k a c m p r q v) :
    Mom (law K) 2 (S.gap j k p r)
      (b.w (350-m)*(slow (horiz p)*slow (horiz r))) := by
  let s : Scale := ⟨b,1+q+v,by linarith [h.left.cost.peak.nn,h.right.cost.peak.nn]⟩
  have he : s.y = 1+q+v := rfl
  have hg := Scale.far_gain (s := s) h.left.cost.peak h.right.cost.peak he.ge
  have hc := (h.offsets he).1.connected h.left.armed.toRich (h.both he).1 hg
    (by decide) (l := 350-m) (by omega)
  rw [← S.joint] at hc
  rw [show S.gap j k p r = _ from funext (S.gap_eq j k p r)]
  exact hc.m

lemma symm (h : Far S b j k 525000 c m p r q v) :
    Mom (law K) 2 (fun x => S.gap j k p r x - S.gap j k (flipRay p) r x)
      (b.w (350-m-min m 650000)*(slow (horiz p)*slow (horiz r))) := by
  let s : Scale := ⟨b,1+q+v,by linarith [h.left.cost.peak.nn,h.right.cost.peak.nn]⟩
  have he : s.y = 1+q+v := rfl
  have hg := Scale.far_gain (s := s) h.left.cost.peak h.right.cost.peak he.ge
  obtain ⟨h₁,h₂,h₃⟩ := h.shifts he
  have hx := h.offsets he
  have hc := hx.1.swing hx.2 h.left.armed.toRich (h.both he).1 (h.both he).2 hg
    (by decide) (mul_pos (slow_pos _) (slow_pos _)).le h₁ h₂ h₃
    (l := 350-m-min m 650000) (by omega) (by omega)
  simp only [Spec.gap_eq,S.indep_flip,S.flip_pairV]
  rw [← S.joint] at hc
  exact hc
end Osc.Far
end
end PartFarBound

section PartRayShift
noncomputable section
namespace Osc
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

lemma gau_neg : MeasurePreserving (fun x => -x) gau gau :=
  ⟨measurable_id.neg,by simp [gau,gaussianReal_map_neg]⟩

lemma flip_mp (j R : ℝ) : MeasurePreserving flipRay (rays j R) (rays j R) :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (gau_neg.prod gau_neg))

def move (t : ℝ) (p : Ray) : Ray := (p.1+t,p.2)
lemma move_tile (t j : ℝ) (z : ℂ) : z+t ∈ tile (j+t) 4 ↔ z ∈ tile j 4 := by
  simp [tile]

lemma move_mp (j R t : ℝ) : MeasurePreserving (move t) (rays j R) (rays (j+t) R) := by
  have he := (measurePreserving_add_right (volume : Measure ℂ) (t:ℂ)).restrict_preimage
    (tile_comp (j+t) 4).measurableSet
  have hs : (fun z : ℂ => z+t) ⁻¹' tile (j+t) 4 = tile j 4 := Set.ext (move_tile t j)
  rw [hs] at he
  exact he.prod (MeasurePreserving.id _)

lemma move_port (t j : ℝ) (p : Ray) : port (j+t) (move t p) = port j p := by
  have he : slide (j+t) (move t p) = slide j p := by simp [slide,move]
  ext1 x
  simp only [port,signal,node,mate,probeD,taps,he,show arrow (move t p) = arrow p from rfl]

lemma move_aim (t j : ℝ) (p : Ray) (r : ℝ) : aim (j+t) (move t p) r = aim j p r := by
  rw [aim,move_port];rfl
end Osc
end
end PartRayShift

section PartSensor
noncomputable section
namespace Osc
open MeasureTheory
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {a c j k l : ℝ} {f g : ℂ → ℂ}

def paired {A : Type} (W Z : A → ℂ) (x : A) := W x * conj (Z x)
def depart (s : Finset ℕ) (W Z : X K → ℂ) (x : X K) :=
  project s (paired W Z) x - paired (project s W) (project s Z) x

namespace Spec
variable (S : Spec K)
def subject := held S.G K (tune S.u) S.c (fun _ => S.b)
def reader (j : ℝ) (f : ℂ → ℂ) := tally (tile j 4) S.subject f
def smooth (b : Base) (j a : ℝ) (f : ℂ → ℂ) :=
  regular (tile j 4) (fun _ => S.alpha a^2) f S.subject (horizon b)
def focus (b : Base) (j a : ℝ) (f : ℂ → ℂ) :=
  project S.g.body (S.smooth b j a f)
def scanline (a : ℝ) (f : ℂ → ℂ) (x : X K) := scan f (S.alpha a) (S.subject x)
end Spec

def frontPair (f g : ℂ → ℂ) (w : Ray × Ray) := front f w.1 * conj (front g w.2)

lemma Cell.sensor (h : Cell K S.c j) (hf : Weigh j l f) (b : Base) (a : ℝ) :
    Repr (law K) (rays j (horizon b)) (S.smooth b j a f) (S.scanline a f) :=
  regular_repr (h.held_pack S.hg _ _) hf.test (b.nn _) _

lemma Cell.focus (h : Cell K S.c j) (hf : Weigh j l f) (b : Base) (a : ℝ) :
    Repr (law K) (rays j (horizon b)) (S.focus b j a f)
      (fun x p => front f p * S.avgNote a p x) := by
  have he : down S.g.body (S.scanline a f) = (fun x p => front f p * S.avgNote a p x) := by
    funext x p
    rw [down,Spec.avgNote,← integral_const_mul];rfl
  rw [← he]
  exact (h.sensor hf b a).down _

lemma Cell.focusTwo (h : Cell K S.c j) (h' : Cell K S.c k)
    (hf : Weigh j l f) (hg : Weigh k l g) (b : Base) (a c : ℝ) :
    Form (law K) ((rays j (horizon b)).prod (rays k (horizon b)))
      (project S.g.body (paired (S.smooth b j a f) (S.smooth b k c g)))
      (fun x w => frontPair f g w * S.avgTwo a c w.1 w.2 x) := by
  have he : down S.g.body (cross (S.scanline a f) (S.scanline c g)) =
      (fun x w => frontPair f g w * S.avgTwo a c w.1 w.2 x) := by
    funext x w
    rw [down,Spec.avgTwo,← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    simp only [cross,Spec.scanline,scan,frontPair,map_mul,Spec.subject,Spec.scene];ring
  rw [← he]
  exact ((h.sensor hf b a).cross (h'.sensor hg b c)).down _
end Osc
end
end PartSensor

section PartGapCost
noncomputable section
namespace Osc
open MeasureTheory
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p r : Ray} {j k : ℝ} {a c : ℤ}

def Spec.avgGap (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :=
  S.avgTwo j k p r x - S.avgNote j p x * conj (S.avgNote k r x)

def Spec.avgSwing (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :=
  S.avgGap j k p r x - S.avgGap j k (flipRay p) r x

lemma Point.tailGap (h : Point S b p) (hr : Point S b r) (hl : Level S b j a)
    (hk : Level S b k c) (hp : ¬ (Lite b p ∧ Lite b r)) :
    Mom (law K) 1 (S.avgGap j k p r) (b.w (-300000000000)*double p r) := by
  have ha := (h.two hr hl hk).smaller (by decide : 1 ≤ 1) (by decide)
  have hb := ((h.note hl).mul (p := 1) (hr.note hk).conj).weak (b.prod _ _).le
  exact (ha.sub hb).weak ((b.add (k := 6000001) le_rfl le_rfl).trans
    (b.weight (h.large_pair hr hp) (by decide)))

lemma Point.cltGap (h : Point S b p) (hr : Point S b r) (hl : Level S b j a)
    (hk : Level S b k c) (hp : Lite b p ∧ Lite b r) :
    Mom (law K) 1 (fun x => S.avgGap j k p r x - S.gap j k p r x)
      (b.w (-300000000000)*double p r) := by
  have ha := (h.spot hp.1).note hl
  have hb := (hr.spot hp.2).note hk
  have hu := ((h.note hl).via_diff ha.swap).weak (b.add (k := 3000001) le_rfl (by decide))
  have ht := ha.product_sub (n := 1) hb hu (hr.note hk)
  rw [b.prod,b.prod] at ht
  have hy := ht.weak (b.add (k := -490000000000) (by decide) (by decide))
  have hz := ((h.spot hp.1).two (hr.spot hp.2) hl hk).smaller (by decide : 1 ≤ 1) (by decide)
  simp only [Spec.avgGap, Spec.gap,sub_sub_sub_comm (S.avgTwo j k p r _) (S.avgNote j p _ * _)]
  exact (hz.sub hy).weak ((b.add (k := -480000000000) (by decide) (by decide)).trans
    (b.weight (h.double_lb hr) (by decide)))
end Osc
end
end PartGapCost

section PartActualFar
noncomputable section
namespace Osc
open MeasureTheory
variable {K : ℕ} {S : Spec K} {b : Base} {p r : Ray} {j k q v : ℝ} {a c m u : ℤ}

structure Apart (b : Base) (K : ℕ) (j k : ℝ) (a c m : ℤ) : Prop where
  large : 1000 ≤ m
  small : m ≤ 2399997-max a c
  lo : b.w m ≤ |k-j|
  hi : |k-j| ≤ 40*Real.log K

lemma Far.swing (h : Far S b j k a c m p r q v) (hu : u = 0 ∨ a = 525000 ∧ u = 650000) :
    Mom (law K) 1 (fun x => S.gap j k p r x - S.gap j k (flipRay p) r x)
      (b.w (360-m-min m u)*double p r) := by
  rcases hu with rfl | ⟨rfl,rfl⟩
  · have hf : Far S b j k a c m (flipRay p) r q v :=
      ⟨h.left.flip,h.right,h.large,h.small,h.lo,h.hi⟩
    have hl := h.large
    have ht := hf.main.enlarge (double_ge ..)
    rw [double_flip] at ht
    exact (((h.main.enlarge (double_ge ..)).sub ht).weak
      (b.pair (double_pos ..).le (by omega) (by omega))).smaller (by decide) (by decide)
  exact ((h.symm.enlarge (double_ge ..)).pad (double_pos ..).le (by omega)).smaller
    (by decide) (by decide)

lemma Point.swing (h : Point S b p) (hr : Point S b r) (hl : Level S b j a)
    (hk : Level S b k c) (ht : p.1 ∈ tile j 4) (hv : r.1 ∈ tile k 4)
    (hd : Apart b K j k a c m) (hu : u = 0 ∨ a = 525000 ∧ u = 650000) :
    Mom (law K) 1 (S.avgSwing j k p r) (b.w (370-m-min m u)*double p r) := by
  have hu' := hd.small
  have ha := hl.lo
  have he : -200000000000+1 ≤ 370-m-min m u := by omega
  by_cases hp : Lite b p ∧ Lite b r
  · obtain ⟨q,hq⟩ := (h.spot hp.1).tip hl ht
    obtain ⟨v,hv'⟩ := (hr.spot hp.2).tip hk hv
    have hf : Far S b j k a c m p r q v := ⟨hq,hv',hd.large,hd.small,hd.lo,hd.hi⟩
    have hh := h.flip.cltGap hr hl hk ⟨Lite.flip.mpr hp.1,hp.2⟩
    rw [double_flip] at hh
    have hm := (h.cltGap hr hl hk hp).sub hh
    simp only [sub_sub_sub_comm (S.avgGap j k p r _) (S.gap j k p r _)] at hm
    exact ((hf.swing hu).via_diff (f := S.avgSwing j k p r) (hm.weak
      (b.pair (double_pos ..).le (k := -200000000000) (by decide) (by decide)))).weak
      (b.pair (double_pos ..).le (by omega) he)
  have hh := h.flip.tailGap hr hl hk (fun hx => hp ⟨Lite.flip.mp hx.1,hx.2⟩)
  rw [double_flip] at hh
  exact ((h.tailGap hr hl hk hp).sub hh).weak (b.pair (double_pos ..).le (by omega) (by omega))
end Osc
end
end PartActualFar

section PartDepart
noncomputable section
namespace Osc
open MeasureTheory
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j k l : ℝ} {f g : ℂ → ℂ}

lemma Mom.halve {A : Type} [MeasurableSpace A] {μ : Measure A} {n : ℕ}
    {W : A → ℂ} {B : ℝ} (h : Mom μ n (fun x => W x + W x) B) : Mom μ n W B := by
  have hh := h.const_mul (2:ℂ)⁻¹
  rw [show (fun x => (2:ℂ)⁻¹ * (W x + W x)) = W from by funext x;ring,norm_inv,
    Complex.norm_ofNat] at hh
  exact hh.weak (mul_le_of_le_one_left h.nn (by norm_num))

lemma Cell.jump (h : Cell K S.c j) (hf : Weigh j l f) (b : Base) :
    Form (law K) (rays j (horizon b)) (fun x => S.focus b j j f x + S.focus b j j f x)
      (fun x p => front f p * S.jump j p x) := by
  have hx := (h.focus hf b j).form
  have he : (fun x p => front f p * S.avgNote j p x +
      front f (flipRay p) * S.avgNote j (flipRay p) x) =
      (fun x p => front f p * S.jump j p x) := by
    funext x p;rw [Spec.jump,flipRay_front];ring
  rw [← he]
  exact hx.plus (hx.shift (flip_mp _ _))

lemma Cell.gap (h : Cell K S.c j) (h' : Cell K S.c k)
    (hf : Weigh j l f) (hg : Weigh k l g) (b : Base) :
    Form (law K) ((rays j (horizon b)).prod (rays k (horizon b)))
      (depart S.g.body (S.smooth b j j f) (S.smooth b k k g))
      (fun x w => frontPair f g w * S.avgGap j k w.1 w.2 x) := by
  have ha := h.focusTwo h' hf hg b j k
  have hb := (h.focus hf b j).cross (h'.focus hg b k)
  have he := ha.diff hb
  have hi : (fun x w => frontPair f g w * S.avgTwo j k w.1 w.2 x -
      cross (fun y p => front f p * S.avgNote j p y)
        (fun y r => front g r * S.avgNote k r y) x w) =
      (fun x w => frontPair f g w * S.avgGap j k w.1 w.2 x) := by
    funext x w; simp only [cross,Spec.avgGap,frontPair,map_mul];ring
  rw [← hi];exact he

lemma Cell.swing (h : Cell K S.c j) (h' : Cell K S.c k)
    (hf : Weigh j l f) (hg : Weigh k l g) (b : Base) :
    let D := depart S.g.body (S.smooth b j j f) (S.smooth b k k g)
    Form (law K) ((rays j (horizon b)).prod (rays k (horizon b))) (fun x => D x+D x)
      (fun x w => frontPair f g w * S.avgSwing j k w.1 w.2 x) := by
  have ha := h.gap h' hf hg b
  have he : (fun x w => frontPair f g w * S.avgGap j k w.1 w.2 x +
      frontPair f g (flipRay w.1,w.2) * S.avgGap j k (flipRay w.1) w.2 x) =
      (fun x w => frontPair f g w * S.avgSwing j k w.1 w.2 x) := by
    funext x w;simp only [Spec.avgSwing,frontPair,flipRay_front];ring
  rw [← he]
  exact ha.plus (ha.shift ((flip_mp _ _).prod (MeasurePreserving.id _)))
end Osc
end
end PartDepart
