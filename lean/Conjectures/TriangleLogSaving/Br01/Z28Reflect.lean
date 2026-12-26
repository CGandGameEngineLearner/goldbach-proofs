import Conjectures.TriangleLogSaving.Br01.Z27Armor
import Conjectures.TriangleLogSaving.Br01.Z09Lp

section PartReflect
noncomputable section
namespace Osc
open Finset Complex
open scoped ComplexConjugate

def flipRay (p : Ray) : Ray := (p.1,p.2.1,-p.2.2)
def flipVec (x : Vec) : Vec := (-x.1,x.2.1,-x.2.2)
def flipCov (v : Cov) : Cov := (v.1,-v.2.1,v.2.2.1,-v.2.2.2)
def flipJet (a : Jet) : Jet := ⟨a.p,-a.l,a.r,-a.m⟩

lemma flipRay_arrow (p : Ray) : arrow (flipRay p) = -arrow p := by
  simp [arrow,flipRay,horiz,vert];ring
lemma flipRay_front (f : ℂ → ℂ) (p : Ray) : front f (flipRay p) = -front f p := by
  simp [front,flipRay,spear];ring
lemma flipRay_raw {K : ℕ} (S : Spec K) (p : Ray) (r : ℕ) :
    S.raw (flipRay p) r = flipVec (S.raw p r) := by
  simp [Spec.raw,leg,flipRay_arrow,flipVec,Spec.arm,show (flipRay p).1 = p.1 from rfl]
  ring

lemma flipCov_norm (v : Cov) : ‖flipCov v‖ = ‖v‖ := by simp [flipCov,Prod.norm_def]
lemma flipCov_add (v w : Cov) : flipCov (v+w) = flipCov v + flipCov w := by
  simp [flipCov,add_comm]
lemma flipCov_smul (c : ℝ) (v : Cov) : flipCov (c • v) = c • flipCov v := by
  simp [flipCov]
lemma flipCov_normal (v : Cov) : normal (flipCov v) = flipJet (normal v) := by
  apply Jet.ext <;> simp [flipCov,normal,flipJet] <;> ring
lemma flipJet_diff (a b : Jet) :
    (flipJet a).diff (flipJet b) = flipJet (a.diff b) := by
  apply Jet.ext <;> simp [flipJet,Jet.diff] <;> ring
lemma flipVec_covar (x : Vec) : covar (flipVec x) = flipCov (covar x) := by
  simp [covar,flipVec,flipCov,realGram,gram]
  exact ⟨by ring, by ring⟩

lemma covar_parallelogram (x y : Vec) :
    covar (x-y) = (covar x + covar y) - (covar (x+y) - (covar x + covar y)) := by
  simp only [covar,gram_sub,sub_gram,gram_add,add_gram,realGram_sub,realGram_add];abel

variable {K : ℕ}

lemma cov_flip (g : Grid K) (f : ℕ → Vec) :
    actualCov g (fun r => flipVec (f r)) = flipCov (actualCov g f) := by
  unfold actualCov Grid.comb
  induction g.body using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];simp [flipCov];rfl
  | insert r s hr ih =>
    rw [sum_insert hr,sum_insert hr,flipCov_add,ih,flipCov_smul]
    simp only [flipVec_covar]

lemma cov_minus (g : Grid K) (f h : ℕ → Vec) :
    actualCov g (f-h) = (actualCov g f+actualCov g h) -
      (actualCov g (f+h) - (actualCov g f+actualCov g h)) := by
  unfold actualCov
  rw [← g.comb_add,← g.comb_sub,← g.comb_sub]
  exact congrArg _ (funext fun r => covar_parallelogram _ _)

namespace Spec
variable (S : Spec K)
def leftCol (j : ℝ) (p : Ray) := S.col j (S.raw p)
def rightCol (j : ℝ) (p : Ray) := S.col j (S.rev p)
def V (j : ℝ) (p : Ray) := actualCov S.g (S.leftCol j p)
def U (j : ℝ) (p : Ray) := actualCov S.g (S.rightCol j p)
def pairV (j k : ℝ) (p q : Ray) := actualCov S.g (S.leftCol j p + S.rightCol k q)
def driftV (j k : ℝ) (p q : Ray) := S.pairV j k p q - (S.V j p + S.U k q)

lemma flip_left (j : ℝ) (p : Ray) (r : ℕ) :
    S.leftCol j (flipRay p) r = flipVec (S.leftCol j p r) := by
  simp [leftCol,col,flipRay_raw,flipVec]
lemma flip_pair_col (j k : ℝ) (p q : Ray) :
    S.leftCol j (flipRay p)+S.rightCol k q =
      fun r => flipVec ((S.leftCol j p-S.rightCol k q) r) := by
  ext1 r
  rw [Pi.add_apply,flip_left,Pi.sub_apply]
  simp [flipVec,leftCol,rightCol,col,rev,back,raw,leg,sub_eq_add_neg,add_comm]
lemma flip_V (j : ℝ) (p : Ray) :
    S.V j (flipRay p) = flipCov (S.V j p) := by
  rw [V,V,show S.leftCol j (flipRay p) = _ from funext (S.flip_left j p),cov_flip]

lemma flip_U (j : ℝ) (p : Ray) : flipCov (S.U j p) = S.U j p := by
  rw [U,← cov_flip]
  unfold actualCov
  apply congrArg S.g.comb
  ext1 r
  rw [flipVec_covar]
  simp [flipCov,covar,realGram,gram,rightCol,col,rev,back,raw,leg]

lemma flip_pairV (j k : ℝ) (p q : Ray) :
    S.pairV j k (flipRay p) q =
      flipCov (S.V j p + S.U k q - S.driftV j k p q) := by
  rw [pairV,flip_pair_col,cov_flip,cov_minus];rfl
end Spec
end Osc
end
end PartReflect

section PartHolder
noncomputable section
namespace Osc
open MeasureTheory
open scoped ENNReal
variable {X E : Type} [MeasurableSpace X] [NormedField E] {μ : Measure X}
    {p q : ℕ} {A B : ℝ} {f g : X → E}

lemma mom_half (hp : 1 ≤ p) : ENNReal.HolderTriple ↑(2*p:ℕ) ↑(2*p:ℕ) (p:ℝ≥0∞) := by
  have hn : (p:ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : p≠0)
  constructor
  rw [← two_mul, Nat.cast_mul,Nat.cast_ofNat,ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

lemma Mom.mul (hf : Mom μ (2*p) f A) (hg : Mom μ (2*p) g B) :
    Mom μ p (fun x => f x * g x) (A*B) := by
  have hp : 1 ≤ p := by have := hf.pos;omega
  letI := mom_half hp
  refine ⟨hp,hf.mem.mul hg.mem,?_⟩
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.mem.ne hg.mem.ne)
    (eLpNorm_smul_le_mul_eLpNorm (p := ↑(2*p:ℕ)) (q := ↑(2*p:ℕ)) (r := (p:ℝ≥0∞)) hf.meas hg.meas)
  rw [ENNReal.toReal_mul] at he
  exact he.trans (mul_le_mul hf.le hg.le lpNorm_nonneg hf.nn)

lemma Mom.cmul (hf : Mom μ p f A) (c : E) :
    Mom μ p (fun x => f x * c) (‖c‖*A) := by
  simpa only [mul_comm c] using hf.const_mul c

lemma Mom.mul_one [IsProbabilityMeasure μ] (hf : Mom μ 4 f A) (hg : Mom μ 4 g B) :
    Mom μ 2 (fun x => f x * g x) (A*B) := hf.mul hg

lemma Mom.conj {f : X → ℂ} (hf : Mom μ p f A) : Mom μ p (fun x => starRingEnd ℂ (f x)) A :=
  hf.via hf.meas.star (Filter.Eventually.of_forall fun x => (Complex.norm_conj (f x)).le)

lemma Mom.cast {f : X → ℝ} (hf : Mom μ p f A) : Mom μ p (fun x => (f x:ℂ)) A :=
  hf.via (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.meas)
    (Filter.Eventually.of_forall fun x => (Complex.norm_real _).le)

lemma Mom.times_norm (hf : Mom μ (2*p) f A) (hg : Mom μ (2*p) g B) :
    Mom μ p (fun x => ‖f x‖ * ‖g x‖) (A*B) := hf.to_norm.mul hg.to_norm
end Osc
end
end PartHolder

section PartCloud
noncomputable section
namespace Osc
open MeasureTheory Filter Jet

structure Cloud {X : Type} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (a : X → Jet) (B : ℝ) : Prop where
  p : Mom μ n (fun x => (a x).p) B
  l : Mom μ n (fun x => (a x).l) B
  r : Mom μ n (fun x => (a x).r) B
  m : Mom μ n (fun x => (a x).m) B

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {n k : ℕ} {A B D : ℝ}
    {a b : X → Jet} {f g : X → ℂ} {u v : X → ℝ}

lemma Cloud.weak (h : Cloud μ n a A) (he : A ≤ B) : Cloud μ n a B :=
  ⟨h.p.weak he,h.l.weak he,h.r.weak he,h.m.weak he⟩
lemma Cloud.small [IsProbabilityMeasure μ] (h : Cloud μ n a A) (hk : 1 ≤ k) (hn : k ≤ n) :
    Cloud μ k a A :=
  ⟨h.p.smaller hk hn,h.l.smaller hk hn,h.r.smaller hk hn,h.m.smaller hk hn⟩
lemma Cloud.add (ha : Cloud μ n a A) (hb : Cloud μ n b B) :
    Cloud μ n (fun x => (a x).plus (b x)) (A+B) :=
  ⟨ha.p.add hb.p,ha.l.add hb.l,ha.r.add hb.r,ha.m.add hb.m⟩
lemma Cloud.scale (ha : Cloud μ (2*n) a A) (hf : Mom μ (2*n) f B) :
    Cloud μ n (fun x => (a x).tint (f x)) (A*B) :=
  ⟨ha.p.mul hf,ha.l.mul hf,ha.r.mul hf,ha.m.mul hf⟩

lemma Cloud.dot (ha : Cloud μ n a A) {b : Jet} (hb : Box b B) :
    Cloud μ n (fun x => (a x).dot b) (4*(B*A)) := by
  have hn := mul_nonneg ((norm_nonneg _).trans hb.pt) ha.p.nn
  have h (u : X → ℂ) (z : ℂ) (hu : Mom μ n u A) (hz : ‖z‖ ≤ B) :=
    (hu.cmul z).weak (mul_le_mul_of_nonneg_right hz hu.nn)
  have hp := h _ _ ha.p hb.pt
  have hl := (h _ _ ha.l hb.pt).add (h _ _ ha.p hb.lt)
  have hr := (h _ _ ha.r hb.pt).add (h _ _ ha.p hb.rt)
  have hm := (((h _ _ ha.m hb.pt).add (h _ _ ha.p hb.mt)).add (h _ _ ha.l hb.rt)).add
    (h _ _ ha.r hb.lt)
  exact ⟨hp.weak (by linarith),hl.weak (by linarith),hr.weak (by linarith),hm.weak (by linarith)⟩

lemma Mom.cis_unit [IsProbabilityMeasure μ] (hn : 1 ≤ n) (hu : AEStronglyMeasurable u μ) :
    Mom μ n (fun x => cis (u x)) 1 :=
  Mom.from_const hn zero_le_one (cis_cont.comp_aestronglyMeasurable hu)
    (Eventually.of_forall fun _ => (cis_norm _).le)
lemma Mom.cis_diff (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hd : Mom μ n (fun x => u x-v x) D) :
    Mom μ n (fun x => cis (u x)-cis (v x)) D :=
  hd.via ((cis_cont.comp_aestronglyMeasurable hu).sub (cis_cont.comp_aestronglyMeasurable hv))
    (Eventually.of_forall fun x => cis_lip _ _)
lemma Mom.const [IsProbabilityMeasure μ] (hn : 1 ≤ n) {E : Type} [NormedAddCommGroup E]
    {z : E} (hz : ‖z‖ ≤ B) : Mom μ n (fun _ => z) B :=
  Mom.from_const hn ((norm_nonneg _).trans hz) aestronglyMeasurable_const (Eventually.of_forall fun _ => hz)
end Osc
end
end PartCloud
